#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Deeper World — bezpieczne pogłębianie płaskiego świata Minecraft Java 1.21.1 (NeoForge).

Co robi:
  1. Robi kopię zapasową świata (poza folderem saves/, żeby nie było jej widać w grze).
  2. Generuje mod NeoForge (bez kodu, tylko dane) nadpisujący dimension type "minecraft:overworld"
     z niższym min_y — dzięki temu świat sięga niżej. Istniejące chunki zachowują swoje absolutne
     współrzędne Y, więc budynki zostają dokładnie tam, gdzie były.
  3. Patchuje istniejące chunki (region/*.mca):
       - dodaje nowe sekcje pod starym dnem wypełnione wg podanego profilu (np. bedrock/deepslate/stone/dirt),
       - zamienia stary bedrock na dnie (np. Y=-64) na wybrany blok (np. dirt),
       - usuwa Heightmaps (gra przeliczy je bez ostrzeżeń), przesuwa PostProcessing/CarvingMasks,
       - aktualizuje yPos.
  4. Patchuje level.dat: dokłada nowe warstwy do generatora superflat, żeby NOWE chunki
     generowały się na tej samej wysokości co stare (bez "klifu").
  5. Alternatywnie generuje datapack (opcja --datapack) zamiast moda.

Użycie (CLI):
  python deeper_world.py "C:\\...\\saves\\MojSwiat" [--new-min-y -304] [--below "bedrock:1,deepslate:102,stone:100,dirt:37"]
                          [--floor dirt] [--dry-run] [--no-install-mod] [--datapack] [--relight] [--force]
Bez argumentów uruchamia się proste okienko (GUI).
"""

from __future__ import annotations

import argparse
import datetime as _dt
import gzip
import io
import json
import math
import os
import random
import shutil
import struct
import sys
import time
import zipfile
import zlib
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Tuple

TOOL_NAME = "Substrata"
TOOL_VERSION = "3.0.0"
SUPPORTED_DATAVERSION = 3955          # Minecraft 1.21.1 (wersja referencyjna dla trybu "deepen" z modem)
MIN_SUPPORTED_DATAVERSION = 2860      # 1.18 — minimalna wersja dla trybu "deepen"
MAX_SUPPORTED_DATAVERSION = 3955      # 1.21.1 — maks. wersja dla trybu "deepen" z modem NeoForge

# Rodziny formatu świata (dla trybu "raise" wspieramy wszystkie):
FAM_OLD = "old"          # <= 1.12.2 (numeryczne ID bloków, Level.Blocks)
FAM_F13 = "f13"          # 1.13 - 1.15.2 (palety, upakowanie bitów Z przelewaniem między longami)
FAM_F16 = "f16"          # 1.16 - 1.17.1 (palety, upakowanie BEZ przelewania; 1.17: entities/ osobno)
FAM_MODERN = "modern"    # 1.18+ ("sections" bez Level, ujemne Y)

DV_FLATTENING = 1451     # 17w47a — początek palet
DV_NONSPAN = 2529        # 20w17a — koniec przelewania bitów między longami
DV_NEWCHUNK = 2844       # 21w43a — nowy układ chunka (bez "Level")

# znane DataVersion -> nazwa wydania (do wyświetlania; pośrednie = snapshoty)
DV_NAMES = [
    (100, "1.9"), (169, "1.9"), (184, "1.9.4"), (512, "1.10.2"), (922, "1.11.2"),
    (1139, "1.12"), (1241, "1.12.1"), (1343, "1.12.2"), (1519, "1.13"), (1628, "1.13.1"),
    (1631, "1.13.2"), (1952, "1.14"), (1976, "1.14.4"), (2225, "1.15"), (2230, "1.15.2"),
    (2566, "1.16"), (2578, "1.16.2"), (2586, "1.16.5"), (2724, "1.17"), (2730, "1.17.1"),
    (2860, "1.18"), (2975, "1.18.2"), (3105, "1.19"), (3218, "1.19.3"), (3337, "1.19.4"),
    (3463, "1.20"), (3465, "1.20.1"), (3578, "1.20.2"), (3700, "1.20.4"), (3839, "1.20.6"),
    (3953, "1.21"), (3955, "1.21.1"), (4080, "1.21.2"), (4082, "1.21.3"), (4189, "1.21.4"),
    (4325, "1.21.5"), (4435, "1.21.6"), (4438, "1.21.7"), (4440, "1.21.8"), (4554, "1.21.9"),
    (4556, "1.21.10"), (4671, "1.21.11"), (4786, "26.1"), (4788, "26.1.1"), (4790, "26.1.2"),
    (4903, "26.2"),
]


def family_of(dv: int) -> str:
    if dv < DV_FLATTENING:
        return FAM_OLD
    if dv < DV_NONSPAN:
        return FAM_F13
    if dv < DV_NEWCHUNK:
        return FAM_F16
    return FAM_MODERN


def version_name_of(dv: int) -> str:
    if dv <= 0:
        return "≤1.8"
    name = None
    for v, n in DV_NAMES:
        if dv >= v:
            name = n
        else:
            break
    if name is None:
        return f"DataVersion {dv}"
    exact = any(v == dv for v, _ in DV_NAMES)
    if not exact:
        if dv > DV_NAMES[-1][0]:
            return f"nowsza niż {name} (DataVersion {dv})"
        return f"~{name} (DataVersion {dv})"
    return name

# ----------------------------------------------------------------------------------------------
# Logowanie
# ----------------------------------------------------------------------------------------------

_log_sink: Callable[[str], None] = lambda s: print(s, flush=True)
_LANG = "en"  # domyślnie angielski (wersja publiczna); GUI/CLI mogą przełączyć na "pl"


def set_lang(lang: str) -> None:
    global _LANG
    _LANG = "pl" if str(lang).lower().startswith("pl") else "en"


def T(pl: str, en: str) -> str:
    """Komunikat dwujęzyczny — zwraca wersję wg aktualnego języka."""
    return pl if _LANG == "pl" else en


def log(msg: str = "") -> None:
    _log_sink(msg)


class ToolError(Exception):
    """Błąd, który przerywa działanie z czytelnym komunikatem."""


# ----------------------------------------------------------------------------------------------
# NBT — własna, kompletna implementacja (big-endian, Java modified UTF-8)
# ----------------------------------------------------------------------------------------------

TAG_END, TAG_BYTE, TAG_SHORT, TAG_INT, TAG_LONG, TAG_FLOAT, TAG_DOUBLE, TAG_BYTE_ARRAY, \
    TAG_STRING, TAG_LIST, TAG_COMPOUND, TAG_INT_ARRAY, TAG_LONG_ARRAY = range(13)


class TByte(int):
    TID = TAG_BYTE


class TShort(int):
    TID = TAG_SHORT


class TInt(int):
    TID = TAG_INT


class TLong(int):
    TID = TAG_LONG


class TFloat(float):
    TID = TAG_FLOAT


class TDouble(float):
    TID = TAG_DOUBLE


class TByteArray(bytes):
    TID = TAG_BYTE_ARRAY


class TString(str):
    TID = TAG_STRING


class TList(list):
    TID = TAG_LIST

    def __init__(self, etype: int = TAG_END, items=None):
        super().__init__(items or [])
        self.etype = etype


class TCompound(dict):
    TID = TAG_COMPOUND


class TIntArray(list):
    TID = TAG_INT_ARRAY


class TLongArray(list):
    TID = TAG_LONG_ARRAY


def mutf8_decode(b: bytes) -> str:
    """Java 'modified UTF-8' -> str (obsługa \\xC0\\x80 jako NUL i par zastępczych CESU-8)."""
    try:
        s = b.decode("utf-8")
        if "\ud800" <= "" or True:
            return s
    except UnicodeDecodeError:
        pass
    b = b.replace(b"\xc0\x80", b"\x00")
    s = b.decode("utf-8", errors="surrogatepass")
    # Połącz pary zastępcze (CESU-8) w prawdziwe znaki
    out = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if "\ud800" <= c <= "\udbff" and i + 1 < n and "\udc00" <= s[i + 1] <= "\udfff":
            hi = ord(c) - 0xD800
            lo = ord(s[i + 1]) - 0xDC00
            out.append(chr(0x10000 + (hi << 10) + lo))
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def mutf8_encode(s: str) -> bytes:
    """str -> Java 'modified UTF-8'."""
    out = bytearray()
    for ch in s:
        cp = ord(ch)
        if cp == 0:
            out += b"\xc0\x80"
        elif cp < 0x80:
            out.append(cp)
        elif cp < 0x800:
            out.append(0xC0 | (cp >> 6))
            out.append(0x80 | (cp & 0x3F))
        elif cp < 0x10000:
            out.append(0xE0 | (cp >> 12))
            out.append(0x80 | ((cp >> 6) & 0x3F))
            out.append(0x80 | (cp & 0x3F))
        else:
            cp -= 0x10000
            hi = 0xD800 + (cp >> 10)
            lo = 0xDC00 + (cp & 0x3FF)
            for sur in (hi, lo):
                out.append(0xE0 | (sur >> 12))
                out.append(0x80 | ((sur >> 6) & 0x3F))
                out.append(0x80 | (sur & 0x3F))
    return bytes(out)


class NBTReader:
    __slots__ = ("buf", "pos")

    def __init__(self, buf: bytes):
        self.buf = buf
        self.pos = 0

    def _unpack(self, fmt: str, size: int):
        v = struct.unpack_from(fmt, self.buf, self.pos)[0]
        self.pos += size
        return v

    def read_string(self) -> TString:
        n = self._unpack(">H", 2)
        raw = self.buf[self.pos:self.pos + n]
        if len(raw) != n:
            raise ToolError("NBT: ucięty string")
        self.pos += n
        return TString(mutf8_decode(raw))

    def read_payload(self, tid: int):
        if tid == TAG_BYTE:
            return TByte(self._unpack(">b", 1))
        if tid == TAG_SHORT:
            return TShort(self._unpack(">h", 2))
        if tid == TAG_INT:
            return TInt(self._unpack(">i", 4))
        if tid == TAG_LONG:
            return TLong(self._unpack(">q", 8))
        if tid == TAG_FLOAT:
            return TFloat(self._unpack(">f", 4))
        if tid == TAG_DOUBLE:
            return TDouble(self._unpack(">d", 8))
        if tid == TAG_BYTE_ARRAY:
            n = self._unpack(">i", 4)
            if n < 0 or self.pos + n > len(self.buf):
                raise ToolError("NBT: zła długość byte array")
            v = TByteArray(self.buf[self.pos:self.pos + n])
            self.pos += n
            return v
        if tid == TAG_STRING:
            return self.read_string()
        if tid == TAG_LIST:
            etype = self._unpack(">B", 1)
            n = self._unpack(">i", 4)
            if n < 0:
                raise ToolError("NBT: zła długość listy")
            lst = TList(etype)
            if n > 0 and etype == TAG_END:
                raise ToolError("NBT: lista typu End o niezerowej długości")
            for _ in range(n):
                lst.append(self.read_payload(etype))
            return lst
        if tid == TAG_COMPOUND:
            comp = TCompound()
            while True:
                t = self._unpack(">B", 1)
                if t == TAG_END:
                    return comp
                name = self.read_string()
                comp[str(name)] = self.read_payload(t)
        if tid == TAG_INT_ARRAY:
            n = self._unpack(">i", 4)
            if n < 0 or self.pos + 4 * n > len(self.buf):
                raise ToolError("NBT: zła długość int array")
            v = TIntArray(struct.unpack_from(">%di" % n, self.buf, self.pos))
            self.pos += 4 * n
            return v
        if tid == TAG_LONG_ARRAY:
            n = self._unpack(">i", 4)
            if n < 0 or self.pos + 8 * n > len(self.buf):
                raise ToolError("NBT: zła długość long array")
            v = TLongArray(struct.unpack_from(">%dq" % n, self.buf, self.pos))
            self.pos += 8 * n
            return v
        raise ToolError(f"NBT: nieznany typ tagu {tid}")


def nbt_load(buf: bytes) -> Tuple[str, TCompound]:
    """Czyta nazwany tag główny (TAG_Compound). Zwraca (nazwa, compound)."""
    r = NBTReader(buf)
    tid = r._unpack(">B", 1)
    if tid != TAG_COMPOUND:
        raise ToolError(f"NBT: tag główny nie jest Compound (typ {tid})")
    name = r.read_string()
    comp = r.read_payload(TAG_COMPOUND)
    return str(name), comp


def _tid_of(v) -> int:
    t = getattr(type(v), "TID", None)
    if t is None:
        raise ToolError(f"NBT: nieobsługiwany obiekt {type(v)}")
    return t


class NBTWriter:
    __slots__ = ("out",)

    def __init__(self):
        self.out = bytearray()

    def write_string(self, s: str) -> None:
        b = mutf8_encode(s)
        if len(b) > 65535:
            raise ToolError("NBT: string za długi")
        self.out += struct.pack(">H", len(b)) + b

    def write_payload(self, tid: int, v) -> None:
        o = self.out
        if tid == TAG_BYTE:
            o += struct.pack(">b", int(v))
        elif tid == TAG_SHORT:
            o += struct.pack(">h", int(v))
        elif tid == TAG_INT:
            o += struct.pack(">i", int(v))
        elif tid == TAG_LONG:
            o += struct.pack(">q", int(v))
        elif tid == TAG_FLOAT:
            o += struct.pack(">f", float(v))
        elif tid == TAG_DOUBLE:
            o += struct.pack(">d", float(v))
        elif tid == TAG_BYTE_ARRAY:
            o += struct.pack(">i", len(v)) + bytes(v)
        elif tid == TAG_STRING:
            self.write_string(str(v))
        elif tid == TAG_LIST:
            if len(v) == 0:
                etype = TAG_END  # Java zapisuje pustą listę z typem End (0)
            else:
                etype = _tid_of(v[0])  # typ z elementów (stara pusta lista mogła mieć etype=END)
            o += struct.pack(">Bi", etype, len(v))
            for item in v:
                self.write_payload(etype, item)
        elif tid == TAG_COMPOUND:
            for k, item in v.items():
                it = _tid_of(item)
                o += struct.pack(">B", it)
                self.write_string(k)
                self.write_payload(it, item)
            o += b"\x00"
        elif tid == TAG_INT_ARRAY:
            o += struct.pack(">i", len(v)) + struct.pack(">%di" % len(v), *[int(x) for x in v])
        elif tid == TAG_LONG_ARRAY:
            o += struct.pack(">i", len(v)) + struct.pack(">%dq" % len(v), *[int(x) for x in v])
        else:
            raise ToolError(f"NBT: nieznany typ {tid}")


def nbt_dump(name: str, comp: TCompound) -> bytes:
    w = NBTWriter()
    w.out += b"\x0a"
    w.write_string(name)
    w.write_payload(TAG_COMPOUND, comp)
    return bytes(w.out)


# ----------------------------------------------------------------------------------------------
# Pliki region (Anvil .mca)
# ----------------------------------------------------------------------------------------------

SECTOR = 4096
COMPRESSION_GZIP, COMPRESSION_ZLIB, COMPRESSION_NONE, COMPRESSION_LZ4 = 1, 2, 3, 4
EXTERNAL_FLAG = 0x80


@dataclass
class ChunkEntry:
    x: int                       # lokalne 0..31
    z: int
    timestamp: int
    ctype: int                   # typ kompresji (bez flagi external)
    data: bytes                  # skompresowane dane (bez 4B długości i bajtu typu)
    external: bool = False       # czy był w pliku .mcc
    raw_sectors: Optional[bytes] = None  # jeśli nie da się przetworzyć — przepisz sektory 1:1
    raw_header: Optional[bytes] = None


def _decompress(ctype: int, data: bytes) -> bytes:
    if ctype == COMPRESSION_ZLIB:
        return zlib.decompress(data)
    if ctype == COMPRESSION_GZIP:
        return gzip.decompress(data)
    if ctype == COMPRESSION_NONE:
        return data
    if ctype == COMPRESSION_LZ4:
        raise ToolError("Chunk skompresowany LZ4 (region-file-compression=lz4) — nieobsługiwane. "
                        "Ustaw na serwerze region-file-compression=deflate, wczytaj i zapisz świat, spróbuj ponownie.")
    raise ToolError(f"Nieznany typ kompresji chunka: {ctype}")


def _compress(ctype: int, data: bytes) -> bytes:
    if ctype == COMPRESSION_ZLIB:
        return zlib.compress(data, 6)
    if ctype == COMPRESSION_GZIP:
        return gzip.compress(data, 6)
    if ctype == COMPRESSION_NONE:
        return data
    raise ToolError(f"Nie potrafię zapisać kompresji {ctype}")


def region_load(path: str) -> Dict[Tuple[int, int], ChunkEntry]:
    with open(path, "rb") as f:
        buf = f.read()
    entries: Dict[Tuple[int, int], ChunkEntry] = {}
    if len(buf) == 0:
        return entries
    if len(buf) < 2 * SECTOR:
        raise ToolError(f"{path}: plik region za krótki (uszkodzony?)")
    region_dir = os.path.dirname(path)
    base = os.path.basename(path)  # r.X.Z.mca
    try:
        _, rx, rz, _ = base.split(".")
        rx, rz = int(rx), int(rz)
    except ValueError:
        raise ToolError(f"Zła nazwa pliku region: {base}")
    for i in range(1024):
        off_entry = struct.unpack_from(">I", buf, i * 4)[0]
        sector_off = off_entry >> 8
        sector_cnt = off_entry & 0xFF
        ts = struct.unpack_from(">I", buf, SECTOR + i * 4)[0]
        if sector_off == 0 or sector_cnt == 0:
            continue
        lx, lz = i % 32, i // 32
        start = sector_off * SECTOR
        end = start + sector_cnt * SECTOR
        if start < 2 * SECTOR or start + 5 > len(buf):
            log(f"  ! {base}: chunk ({lx},{lz}) ma zły offset — pomijam (gra też by go zignorowała)")
            continue
        raw = buf[start:min(end, len(buf))]
        length = struct.unpack_from(">i", buf, start)[0]
        if length <= 0 or start + 4 + length > len(buf) or length > sector_cnt * SECTOR - 4:
            log(f"  ! {base}: chunk ({lx},{lz}) ma uszkodzoną długość — przepisuję bajty 1:1")
            entries[(lx, lz)] = ChunkEntry(lx, lz, ts, 0, b"", raw_sectors=raw)
            continue
        ctype_b = buf[start + 4]
        payload = buf[start + 5:start + 4 + length]
        if ctype_b & EXTERNAL_FLAG:
            ctype = ctype_b & 0x7F
            gx, gz = rx * 32 + lx, rz * 32 + lz
            ext = os.path.join(region_dir, f"c.{gx}.{gz}.mcc")
            if not os.path.isfile(ext):
                log(f"  ! {base}: brak pliku zewnętrznego {ext} — przepisuję bajty 1:1")
                entries[(lx, lz)] = ChunkEntry(lx, lz, ts, 0, b"", raw_sectors=raw)
                continue
            with open(ext, "rb") as ef:
                payload = ef.read()
            entries[(lx, lz)] = ChunkEntry(lx, lz, ts, ctype, payload, external=True)
        else:
            entries[(lx, lz)] = ChunkEntry(lx, lz, ts, ctype_b, payload)
    return entries


def region_save(path: str, entries: Dict[Tuple[int, int], ChunkEntry]) -> None:
    """Zapisuje plik region od zera (kompaktowo), przez plik tymczasowy + zamiana."""
    region_dir = os.path.dirname(path)
    base = os.path.basename(path)
    _, rx, rz, _ = base.split(".")
    rx, rz = int(rx), int(rz)
    header_off = bytearray(SECTOR)
    header_ts = bytearray(SECTOR)
    body = bytearray()
    next_sector = 2
    for (lx, lz), e in sorted(entries.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        i = lx + lz * 32
        if e.raw_sectors is not None:
            chunk_bytes = bytes(e.raw_sectors)
        else:
            gx, gz = rx * 32 + lx, rz * 32 + lz
            ext_path = os.path.join(region_dir, f"c.{gx}.{gz}.mcc")
            if 4 + 1 + len(e.data) > 255 * SECTOR:
                # za duży chunk -> plik zewnętrzny .mcc
                tmp = ext_path + ".tmp"
                with open(tmp, "wb") as ef:
                    ef.write(e.data)
                os.replace(tmp, ext_path)
                chunk_bytes = struct.pack(">iB", 1, e.ctype | EXTERNAL_FLAG)
            else:
                if os.path.isfile(ext_path):
                    # był zewnętrzny, teraz mieści się w środku -> usuń stary plik
                    try:
                        os.remove(ext_path)
                    except OSError:
                        pass
                chunk_bytes = struct.pack(">iB", len(e.data) + 1, e.ctype) + e.data
        pad = (-len(chunk_bytes)) % SECTOR
        chunk_bytes = chunk_bytes + b"\x00" * pad
        sectors = len(chunk_bytes) // SECTOR
        if sectors > 255:
            raise ToolError(f"{base}: chunk ({lx},{lz}) za duży nawet po podziale — to nie powinno się zdarzyć")
        struct.pack_into(">I", header_off, i * 4, (next_sector << 8) | sectors)
        struct.pack_into(">I", header_ts, i * 4, e.timestamp & 0xFFFFFFFF)
        body += chunk_bytes
        next_sector += sectors
    tmp = path + ".dw_tmp"
    with open(tmp, "wb") as f:
        f.write(header_off)
        f.write(header_ts)
        f.write(body)
    os.replace(tmp, path)


# ----------------------------------------------------------------------------------------------
# PalettedContainer (block_states) — kodowanie / dekodowanie
# ----------------------------------------------------------------------------------------------

def _ceillog2(n: int) -> int:
    return 0 if n <= 1 else (n - 1).bit_length()


def blockstate_bits(palette_len: int) -> int:
    """Liczba bitów użyta przez grę dla palety bloków danej wielkości (Strategy.SECTION_STATES)."""
    if palette_len <= 1:
        return 0
    b = _ceillog2(palette_len)
    if b <= 4:
        return 4
    if b <= 8:
        return b
    return -1  # paleta globalna (>256 stanów) — nie ruszamy takich sekcji


def unpack_states(longs: List[int], bits: int, count: int = 4096) -> List[int]:
    vpl = 64 // bits
    need = (count + vpl - 1) // vpl
    if len(longs) != need:
        raise ToolError(f"block_states.data ma {len(longs)} longów, oczekiwano {need} (bits={bits})")
    mask = (1 << bits) - 1
    out = [0] * count
    idx = 0
    for L in longs:
        u = L & 0xFFFFFFFFFFFFFFFF
        for _ in range(vpl):
            if idx >= count:
                break
            out[idx] = u & mask
            u >>= bits
            idx += 1
    return out


def pack_states(values: List[int], bits: int) -> List[int]:
    vpl = 64 // bits
    out: List[int] = []
    cur = 0
    shift = 0
    n = 0
    for v in values:
        cur |= (v & ((1 << bits) - 1)) << shift
        shift += bits
        n += 1
        if n == vpl:
            out.append(cur - (1 << 64) if cur >= (1 << 63) else cur)
            cur, shift, n = 0, 0, 0
    if n > 0:
        out.append(cur - (1 << 64) if cur >= (1 << 63) else cur)
    return out


def palette_key(entry: TCompound) -> str:
    """Stabilny klucz stanu bloku (Name + Properties)."""
    name = str(entry.get("Name", ""))
    props = entry.get("Properties")
    if props:
        return name + "[" + ",".join(f"{k}={props[k]}" for k in sorted(props)) + "]"
    return name


def make_state(name: str) -> TCompound:
    return TCompound({"Name": TString(name)})


def state_from_str(spec: str) -> TCompound:
    """'minecraft:oak_door[half=lower,facing=north]' -> stan z Properties."""
    if "[" not in spec:
        return make_state(spec)
    name, _, rest = spec.partition("[")
    props = TCompound()
    for kv in rest.rstrip("]").split(","):
        if "=" in kv:
            k, _, v = kv.partition("=")
            props[k.strip()] = TString(v.strip())
    st = make_state(name)
    if props:
        st["Properties"] = props
    return st


def base_block(spec: str) -> str:
    """Nazwa bloku bez właściwości."""
    return spec.partition("[")[0]


def is_door(name: str) -> bool:
    return base_block(name).endswith("_door")


def is_standing_sign(name: str) -> bool:
    b = base_block(name)
    return b.endswith("_sign") and "wall" not in b and "hanging" not in b


def layer_height(name: str, count: int) -> int:
    """Ile kratek wysokości zajmuje warstwa: drzwi to 2 kratki za sztukę."""
    return count * 2 if is_door(name) else count


# ---- zasady podparcia bloków (żeby nic się nie "rozwaliło" po wejściu do gry) ----
_DIRT_LIKE = {"dirt", "grass_block", "podzol", "coarse_dirt", "rooted_dirt", "moss_block", "mud",
              "muddy_mangrove_roots", "farmland", "mycelium", "pale_moss_block"}
_NEEDS_DIRT = {"dandelion", "poppy", "blue_orchid", "allium", "azure_bluet", "red_tulip", "orange_tulip",
               "white_tulip", "pink_tulip", "oxeye_daisy", "cornflower", "lily_of_the_valley", "wither_rose",
               "torchflower", "short_grass", "grass", "fern", "sweet_berry_bush", "open_eyeblossom",
               "closed_eyeblossom", "pink_petals", "wildflowers", "bush", "firefly_bush"} | \
              {w + "_sapling" for w in ("oak", "spruce", "birch", "jungle", "acacia", "dark_oak", "cherry", "pale_oak")}
_NEEDS_SOUL_SAND = {"nether_wart"}
_BLOCKED = {"sugar_cane", "cactus", "kelp", "kelp_plant", "seagrass", "tall_seagrass", "lily_pad",
            "sunflower", "lilac", "rose_bush", "peony", "tall_grass", "large_fern", "bamboo", "bamboo_sapling",
            "vine", "weeping_vines", "twisting_vines", "weeping_vines_plant", "twisting_vines_plant",
            "chorus_plant", "chorus_flower", "sea_pickle", "pointed_dripstone", "hanging_roots",
            "small_dripleaf", "big_dripleaf", "spore_blossom", "glow_lichen", "sculk_vein", "cave_vines",
            "cave_vines_plant", "pitcher_plant", "pitcher_crop", "attached_melon_stem", "attached_pumpkin_stem",
            "melon_stem", "pumpkin_stem", "cocoa", "scaffolding", "powder_snow", "turtle_egg", "frogspawn",
            "sniffer_egg", "dried_ghast", "leaf_litter", "pale_hanging_moss"} | \
           {c + "_coral" for c in ("tube", "brain", "bubble", "fire", "horn")} | \
           {c + "_coral_fan" for c in ("tube", "brain", "bubble", "fire", "horn")} | \
           {"dead_" + c + "_coral" for c in ("tube", "brain", "bubble", "fire", "horn")}
_NEEDS_SOLID_SUFFIX = ("_door", "_pressure_plate", "_button", "_carpet", "_candle", "_torch", "_rail", "_pot")
_NEEDS_SOLID = {"torch", "soul_torch", "redstone_torch", "lantern", "soul_lantern", "candle", "flower_pot",
                "rail", "powered_rail", "detector_rail", "activator_rail", "redstone_wire", "snow",
                "repeater", "comparator", "lever", "lightning_rod", "moss_carpet", "pale_moss_carpet"}
_NON_SOLID_EXTRA = {"air", "water", "lava", "cave_air", "void_air"}


def _short(name: str) -> str:
    return base_block(name).removeprefix("minecraft:")


def _needs_solid(name: str) -> bool:
    s = _short(name)
    return s in _NEEDS_SOLID or s.endswith(_NEEDS_SOLID_SUFFIX) or is_standing_sign(name)


def _is_solid(name: str) -> bool:
    s = _short(name)
    if s in _NON_SOLID_EXTRA or s in _NEEDS_DIRT or s in _NEEDS_SOUL_SAND or s in _BLOCKED:
        return False
    if _needs_solid(name):
        return False
    return True


def validate_fill(below: List[Tuple[str, int]], scatter: List[Tuple[str, int, int, float]]) -> List[str]:
    """Sprawdza, czy warstwy/rudy nie postawią bloków, które same się zniszczą. Zwraca listę błędów."""
    errs: List[str] = []
    expanded: List[str] = []
    for name, h in below:  # od dołu; drzwi liczone podwójnie (para lower/upper tego samego bloku)
        expanded.extend([name] * layer_height(name, h))
    for i, name in enumerate(expanded):
        s = _short(name)
        under = expanded[i - 1] if i > 0 else "minecraft:bedrock"
        if s in _BLOCKED:
            errs.append(T(f"„{s}” nie utrzyma się jako warstwa (sam się zniszczy/wymaga wody) — wybierz inny blok.",
                          f"“{s}” cannot survive as a layer (it breaks by itself / needs water) — pick another block."))
        elif s in _NEEDS_DIRT and _short(under) not in _DIRT_LIKE:
            errs.append(T(f"„{s}” potrzebuje ziemi (dirt/grass/podzol...) bezpośrednio POD sobą — dodaj warstwę ziemi pod spodem.",
                          f"“{s}” needs dirt (dirt/grass/podzol...) directly BELOW it — add a dirt layer underneath."))
        elif s in _NEEDS_SOUL_SAND and _short(under) != "soul_sand":
            errs.append(T(f"„{s}” potrzebuje soul_sand bezpośrednio pod sobą.",
                          f"“{s}” needs soul_sand directly below it."))
        elif _needs_solid(name) and not is_door(name) and not _is_solid(under) and not (i > 0 and expanded[i - 1] == name):
            errs.append(T(f"„{s}” potrzebuje pełnego bloku pod sobą (pod spodem jest „{_short(under)}”).",
                          f"“{s}” needs a solid block below it (found “{_short(under)}”)."))
        elif is_door(name) and i > 0 and not _is_solid(under) and not is_door(under):
            errs.append(T(f"Drzwi potrzebują pełnego bloku pod sobą (pod spodem jest „{_short(under)}”).",
                          f"A door needs a solid block below it (found “{_short(under)}”)."))
    for name, y1, y2, pct in scatter:
        s = _short(name)
        if s in _BLOCKED or s in _NEEDS_DIRT or s in _NEEDS_SOUL_SAND or _needs_solid(name) or is_door(name):
            errs.append(T(f"Losowe wtręty: „{s}” nie nadaje się (musi to być pełny blok, np. ruda/kamień).",
                          f"Random veins: “{s}” is not suitable (must be a solid block, e.g. an ore)."))
        if y2 < y1:
            errs.append(T(f"Losowe wtręty „{s}”: zakres Y {y1}..{y2} jest odwrócony.",
                          f"Random veins “{s}”: Y range {y1}..{y2} is reversed."))
        if not (0 < pct <= 100):
            errs.append(T(f"Losowe wtręty „{s}”: gęstość musi być w zakresie 0-100%.",
                          f"Random veins “{s}”: density must be within 0-100%."))
    # deduplikacja z zachowaniem kolejności
    seen = set()
    out = []
    for e in errs:
        if e not in seen:
            seen.add(e)
            out.append(e)
    return out


def encode_block_states(states: List[TCompound]) -> TCompound:
    """4096 stanów (y,z,x) -> compound block_states {palette, data?}."""
    palette: List[TCompound] = []
    index: Dict[str, int] = {}
    ids: List[int] = []
    for s in states:
        k = palette_key(s)
        i = index.get(k)
        if i is None:
            i = len(palette)
            index[k] = i
            palette.append(s)
        ids.append(i)
    bits = blockstate_bits(len(palette))
    if bits < 0:
        raise ToolError("Sekcja ma >256 różnych stanów bloków — pomijam")
    comp = TCompound({"palette": TList(TAG_COMPOUND, palette)})
    if bits > 0:
        comp["data"] = TLongArray(pack_states(ids, bits))
    return comp


def decode_block_states(bs: TCompound) -> Optional[List[TCompound]]:
    """block_states -> lista 4096 wpisów palety (referencje). None jeśli paleta globalna."""
    palette = bs.get("palette")
    if not palette:
        return None
    bits = blockstate_bits(len(palette))
    if bits < 0:
        return None
    if bits == 0:
        return [palette[0]] * 4096
    data = bs.get("data")
    if data is None:
        raise ToolError("block_states bez 'data' przy palecie > 1")
    ids = unpack_states(list(data), bits)
    return [palette[i] for i in ids]


# ----------------------------------------------------------------------------------------------
# Profil wypełnienia
# ----------------------------------------------------------------------------------------------

def norm_block(name: str) -> str:
    name = name.strip().lower()
    if not name:
        raise ToolError("Pusta nazwa bloku")
    if ":" not in name:
        name = "minecraft:" + name
    return name


def parse_layers(spec: str) -> List[Tuple[str, int]]:
    """'bedrock:1,deepslate:102,stone:100,dirt:37' -> [(id, height), ...] od dołu."""
    out: List[Tuple[str, int]] = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if ":" in part and part.count(":") >= 1:
            # ostatni ':' oddziela wysokość (np. minecraft:stone:100)
            name, _, h = part.rpartition(":")
        else:
            raise ToolError(f"Zła warstwa '{part}' — format blok:wysokość, np. stone:100")
        try:
            hh = int(h)
        except ValueError:
            raise ToolError(f"Zła wysokość w '{part}'")
        if hh <= 0:
            raise ToolError(f"Wysokość musi być > 0: '{part}'")
        out.append((norm_block(name), hh))
    if not out:
        raise ToolError("Pusta lista warstw")
    return out


def rle(blocks: List[str]) -> List[Tuple[str, int]]:
    out: List[Tuple[str, int]] = []
    for b in blocks:
        if out and out[-1][0] == b:
            out[-1] = (b, out[-1][1] + 1)
        else:
            out.append((b, 1))
    return out


@dataclass
class Plan:
    world: str
    old_min_y: int
    old_height: int
    new_min_y: int
    below: List[Tuple[str, int]]     # warstwy od new_min_y do old_min_y-1 (od dołu)
    floor: Optional[str]             # blok zamiast bedrocka na Y=old_min_y (None = zostaw)
    fill: bool                       # czy w ogóle wypełniać (False = void)
    mode: str = "deepen"             # "deepen" (w dół, mod/datapack) | "raise" (przesuń świat w górę, 100% vanilla)
    family: str = FAM_MODERN         # rodzina formatu świata (ustawiane po wykryciu)
    relight: bool = False
    repair: bool = False
    dry_run: bool = False
    install_mod: bool = True
    use_datapack: bool = False
    force: bool = False
    backup: bool = True
    out_dir: str = ""
    progress_cb: Optional[Callable[[int, int, str], None]] = None  # (zrobione, wszystkie, etykieta)
    scatter: List[Tuple[str, int, int, float]] = field(default_factory=list)  # (blok, y_od, y_do, gęstość %)
    sign_lines: Optional[List[str]] = None  # tekst tabliczek (do 4 linii), tylko światy 1.18+

    @property
    def delta(self) -> int:
        if self.mode == "raise":
            return sum(layer_height(n, h) for n, h in self.below)
        return self.old_min_y - self.new_min_y

    @property
    def new_height(self) -> int:
        if self.mode == "raise":
            return self.old_height  # wysokość wymiaru bez zmian
        return self.old_height + self.delta

    @property
    def top_y(self) -> int:
        return self.old_min_y + self.old_height  # wyłącznie (max build height)

    def column(self) -> Dict[int, str]:
        """Y -> blok (może mieć [właściwości]). Deepen: [new_min_y, old_min_y). Raise: [old_min_y, old_min_y+delta).
        Drzwi zajmują 2 kratki (dolna/górna połówka)."""
        col: Dict[int, str] = {}
        y = self.old_min_y if self.mode == "raise" else self.new_min_y
        for name, h in self.below:
            if is_door(name):
                base = base_block(name)
                for _ in range(h):
                    col[y] = f"{base}[half=lower,facing=north,hinge=left,open=false,powered=false]"
                    col[y + 1] = f"{base}[half=upper,facing=north,hinge=left,open=false,powered=false]"
                    y += 2
            else:
                for _ in range(h):
                    col[y] = name
                    y += 1
        return col

    def progress(self, cur: int, total: int, label: str) -> None:
        if self.progress_cb:
            try:
                self.progress_cb(cur, total, label)
            except Exception:
                pass


# ----------------------------------------------------------------------------------------------
# Przesuwanie współrzędnych Y w NBT (tryb "raise")
# ----------------------------------------------------------------------------------------------

# klucze-IntArray[3] będące pozycją bloku (bump [1])
_POS_IA3_KEYS = {"pos", "flower_pos", "FlowerPos", "exit_portal", "ExitPortal", "source_pos", "block_pos"}
# klucze-int będące współrzędną Y
_Y_INT_KEYS = {"TileY", "SleepingY", "SpawnY", "CY", "ApproachAngryAtY", "HomePosY", "TravelPosY", "BoundY", "AY",
               "source_ground_y", "PosY", "ground_y"}


def bump_y(tag, delta: int) -> None:
    """Rekurencyjnie podbija współrzędne Y o delta w kompletach NBT (entity, block entity, POI, struktury...).
    Reguły są celowo wąskie (konkretne nazwy pól), żeby nie ruszyć niczego, co Y nie jest."""
    tid = _tid_of(tag)
    if tid == TAG_COMPOUND:
        for k, v in list(tag.items()):
            vt = _tid_of(v)
            if k == "Pos" and vt == TAG_LIST and len(v) == 3 and v.etype == TAG_DOUBLE:
                v[1] = TDouble(float(v[1]) + delta)
            elif k in _POS_IA3_KEYS and vt == TAG_INT_ARRAY and len(v) == 3:
                v[1] = int(v[1]) + delta
            elif k in _Y_INT_KEYS and vt == TAG_INT:
                tag[k] = TInt(int(v) + delta)
            elif k == "BB" and vt == TAG_INT_ARRAY and len(v) == 6:
                v[1] = int(v[1]) + delta
                v[4] = int(v[4]) + delta
            elif vt in (TAG_COMPOUND, TAG_LIST):
                bump_y(v, delta)
        # trójki x/y/z (block entities, block_ticks) oraz X/Y/Z (leash itp.)
        for kx, ky, kz in (("x", "y", "z"), ("X", "Y", "Z")):
            if kx in tag and ky in tag and kz in tag \
                    and _tid_of(tag[ky]) == TAG_INT and _tid_of(tag[kx]) == TAG_INT:
                tag[ky] = TInt(int(tag[ky]) + delta)
    elif tid == TAG_LIST and tag.etype in (TAG_COMPOUND, TAG_LIST):
        for v in tag:
            bump_y(v, delta)


# ----------------------------------------------------------------------------------------------
# Patchowanie chunków
# ----------------------------------------------------------------------------------------------

@dataclass
class Stats:
    regions: int = 0
    chunks_total: int = 0
    chunks_patched: int = 0
    chunks_raw: int = 0
    chunks_old_format: int = 0
    chunks_repaired: int = 0
    floor_replaced: int = 0
    sections_added: int = 0
    warnings: int = 0


def make_sign_be(dv: int, x: int, y: int, z: int, lines: List[str]) -> TCompound:
    """Block entity stojącej tabliczki z tekstem — format zależny od wersji świata."""
    lines = (list(lines) + ["", "", "", ""])[:4]
    be = TCompound({"id": TString("minecraft:sign"), "x": TInt(x), "y": TInt(y), "z": TInt(z),
                    "keepPacked": TByte(0)})
    if dv >= 3463:  # 1.20+: front_text/back_text
        if dv >= 4325:  # 1.21.5+: komponenty tekstowe jako zwykłe stringi
            msgs = [TString(l) for l in lines]
            empty = [TString("") for _ in range(4)]
        else:
            msgs = [TString(json.dumps({"text": l}, ensure_ascii=False)) for l in lines]
            empty = [TString('{"text":""}') for _ in range(4)]
        be["is_waxed"] = TByte(1)  # zawoskowana: tekst nie do edycji, stabilny
        be["front_text"] = TCompound({"messages": TList(TAG_STRING, msgs),
                                      "color": TString("black"), "has_glowing_text": TByte(0)})
        be["back_text"] = TCompound({"messages": TList(TAG_STRING, empty),
                                     "color": TString("black"), "has_glowing_text": TByte(0)})
    else:  # 1.8-1.19.x: Text1..Text4 (JSON)
        for i, l in enumerate(lines, 1):
            be[f"Text{i}"] = TString(json.dumps({"text": l}, ensure_ascii=False))
        be["Color"] = TString("black")
        be["GlowingText"] = TByte(0)
    return be


def _sign_rows_of(col: Dict[int, str], lo: int, hi: int) -> List[int]:
    """Y w [lo, hi) na których warstwa to stojąca tabliczka."""
    return [y for y in range(lo, hi) if is_standing_sign(col.get(y, ""))]


def _scatter_rows(plan: Plan) -> Dict[int, List[Tuple[TCompound, float]]]:
    """Y -> lista (stan, gęstość 0..1) aktywnych losowych wtrętów na tej wysokości."""
    rows: Dict[int, List[Tuple[TCompound, float]]] = {}
    for name, y1, y2, pct in plan.scatter:
        st = state_from_str(name)
        for y in range(min(y1, y2), max(y1, y2) + 1):
            rows.setdefault(y, []).append((st, pct / 100.0))
    return rows


def _section_states_for(plan: Plan, sec_y: int, col: Dict[int, str],
                        cx: int = 0, cz: int = 0,
                        scatter_rows: Optional[Dict[int, List[Tuple[TCompound, float]]]] = None) -> List[TCompound]:
    states: List[TCompound] = []
    cache: Dict[str, TCompound] = {}
    for ly in range(16):
        y = sec_y * 16 + ly
        name = col.get(y, "minecraft:air")
        st = cache.get(name)
        if st is None:
            st = state_from_str(name)
            cache[name] = st
        row = [st] * 256
        if scatter_rows and y in scatter_rows and name != "minecraft:air":
            # deterministycznie per (chunk, y): ta sama konfiguracja -> ten sam świat
            rng = random.Random((cx * 0x9E3779B1 ^ cz * 0x85EBCA77 ^ y * 0xC2B2AE3D) & 0xFFFFFFFF)
            for ore_st, p in scatter_rows[y]:
                for i in range(256):
                    if rng.random() < p:
                        row[i] = ore_st
        states.extend(row)
    return states


def patch_chunk(root: TCompound, plan: Plan, stats: Stats, col: Dict[int, str]) -> bool:
    """Modyfikuje NBT chunka w miejscu. Zwraca True, jeśli coś zmieniono."""
    dv = int(root.get("DataVersion", 0))
    if dv < MIN_SUPPORTED_DATAVERSION or "Level" in root:
        stats.chunks_old_format += 1
        return False
    changed = False
    old_min_sec = plan.old_min_y // 16
    new_min_sec = plan.new_min_y // 16
    delta_secs = old_min_sec - new_min_sec

    sections: TList = root.get("sections", TList(TAG_COMPOUND))
    by_y: Dict[int, TCompound] = {}
    for s in sections:
        by_y[int(s.get("Y", 0))] = s
    has_terrain = any("block_states" in s for s in sections)

    ypos = root.get("yPos")
    if ypos is not None and int(ypos) != old_min_sec:
        if int(ypos) == new_min_sec:
            # chunk już ma nowe dno. Tryb naprawy: jeśli CAŁY dolny zakres to czyste powietrze
            # (świat był otwarty bez moda i gra wyrzuciła dolne sekcje), wypełnij ponownie.
            if plan.repair and plan.fill and has_terrain and _deep_range_is_void(by_y, new_min_sec, old_min_sec):
                for sec_y in range(new_min_sec, old_min_sec):
                    sec = by_y.get(sec_y)
                    if sec is None:
                        sec = TCompound({"Y": TByte(sec_y)})
                        by_y[sec_y] = sec
                        sections.append(sec)
                    sec["block_states"] = encode_block_states(_section_states_for(plan, sec_y, col))
                    if "biomes" not in sec:
                        sec["biomes"] = TCompound({"palette": TList(TAG_STRING, [TString("minecraft:plains")])})
                    sec.pop("SkyLight", None)
                    sec.pop("BlockLight", None)
                    stats.sections_added += 1
                sections.sort(key=lambda s: int(s.get("Y", 0)))
                sections.etype = TAG_COMPOUND
                root["sections"] = sections
                root.pop("Heightmaps", None)
                if "isLightOn" in root:
                    root["isLightOn"] = TByte(0)  # przelicz światło tego chunka
                stats.chunks_repaired += 1
                return True
            return False
        raise ToolError(f"Chunk ma yPos={int(ypos)} zamiast {old_min_sec} — świat ma inną wysokość niż zakładam. "
                        f"Użyj --old-min-y {int(ypos) * 16}.")

    # 1) Wypełnienie nowych sekcji + zamiana dna
    if plan.fill and has_terrain:
        cx, cz = int(root.get("xPos", 0)), int(root.get("zPos", 0))
        srows = _scatter_rows(plan)
        # biomy: skopiuj z najniższej istniejącej sekcji z blokami
        biome_src = None
        for y in sorted(by_y):
            if "block_states" in by_y[y] and "biomes" in by_y[y]:
                biome_src = by_y[y]["biomes"]
                break
        for sec_y in range(new_min_sec, old_min_sec):
            states = _section_states_for(plan, sec_y, col, cx, cz, srows)
            bs = encode_block_states(states)
            sec = by_y.get(sec_y)
            if sec is None:
                sec = TCompound({"Y": TByte(sec_y)})
                by_y[sec_y] = sec
                sections.append(sec)
            if "block_states" in sec:
                # sekcja już miała bloki (nie powinno się zdarzyć przy pogłębianiu) — nie nadpisuj
                continue
            sec["block_states"] = bs
            if biome_src is not None and "biomes" not in sec:
                sec["biomes"] = _deepcopy_tag(biome_src)
            elif "biomes" not in sec:
                sec["biomes"] = TCompound({"palette": TList(TAG_STRING, [TString("minecraft:plains")])})
            stats.sections_added += 1
            changed = True
        # zamiana bedrocka na dnie (tylko warstwa Y == old_min_y)
        if plan.floor:
            sec = by_y.get(old_min_sec)
            if sec is not None and "block_states" in sec:
                states = decode_block_states(sec["block_states"])
                if states is None:
                    log(f"  ! chunk ({root.get('xPos')},{root.get('zPos')}): sekcja dna ma paletę globalną — pomijam zamianę bedrocka")
                    stats.warnings += 1
                else:
                    floor_state = make_state(plan.floor)
                    n = 0
                    for i in range(256):  # y lokalne 0 => indeksy 0..255
                        st = states[i]
                        if str(st.get("Name", "")) == "minecraft:bedrock":
                            states[i] = floor_state
                            n += 1
                    if n:
                        try:
                            sec["block_states"] = encode_block_states(states)
                            stats.floor_replaced += n
                            changed = True
                        except ToolError as e:
                            log(f"  ! chunk ({root.get('xPos')},{root.get('zPos')}): {e}")
                            stats.warnings += 1
        sections.sort(key=lambda s: int(s.get("Y", 0)))
        # upewnij się, że lista ma właściwy typ elementów
        sections.etype = TAG_COMPOUND
        root["sections"] = sections
        # tabliczki w warstwach: dołóż block entities z tekstem
        sign_ys = _sign_rows_of(col, plan.new_min_y, plan.old_min_y)
        if sign_ys:
            bes = root.get("block_entities")
            if not isinstance(bes, TList):
                bes = TList(TAG_COMPOUND)
                root["block_entities"] = bes
            for y in sign_ys:
                for lz in range(16):
                    for lx in range(16):
                        bes.append(make_sign_be(dv, cx * 16 + lx, y, cz * 16 + lz, plan.sign_lines or []))
            changed = True

    # 2) Heightmaps — usuń (gra przeliczy po cichu z prawdziwych bloków)
    if "Heightmaps" in root:
        del root["Heightmaps"]
        changed = True

    # 3) PostProcessing / Lights — listy indeksowane sekcją od dołu -> dołóż puste na początek
    for key in ("PostProcessing", "Lights"):
        lst = root.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            new = TList(lst.etype)
            for _ in range(delta_secs):
                new.append(TList(TAG_END))
            new.extend(lst)
            root[key] = new
            changed = True

    # 4) CarvingMasks (tylko proto-chunki) — bitset indeksowany (y - minY) << 8 -> przesuń
    cm = root.get("CarvingMasks")
    if isinstance(cm, TCompound) and cm:
        shift_bits = plan.delta * 256
        for k, arr in list(cm.items()):
            if isinstance(arr, TLongArray):
                cm[k] = _shift_bitset(arr, shift_bits)
        changed = True

    # 5) yPos
    if ypos is not None:
        root["yPos"] = TInt(new_min_sec)
        changed = True

    # 6) opcjonalne przeliczenie światła
    if plan.relight and "isLightOn" in root and int(root["isLightOn"]) != 0:
        root["isLightOn"] = TByte(0)
        changed = True

    return changed


def _section_is_air(sec: TCompound) -> bool:
    bs = sec.get("block_states")
    if bs is None:
        return True
    pal = bs.get("palette")
    if pal is None or len(pal) == 0:
        return True
    return len(pal) == 1 and str(pal[0].get("Name", "")) == "minecraft:air"


# ----------------------------------------------------------------------------------------------
# Stare formaty (1.8-1.17): upakowanie bitów, sekcje "Level"
# ----------------------------------------------------------------------------------------------

def unpack_spanning(longs: List[int], bits: int, count: int = 4096) -> List[int]:
    """Upakowanie sprzed 20w17a: wartości przelewają się między longami (ciągły strumień bitów)."""
    mask = (1 << bits) - 1
    out = [0] * count
    for i in range(count):
        bitpos = i * bits
        j, off = bitpos >> 6, bitpos & 63
        v = (longs[j] & 0xFFFFFFFFFFFFFFFF) >> off
        if off + bits > 64:
            v |= (longs[j + 1] & 0xFFFFFFFFFFFFFFFF) << (64 - off)
        out[i] = v & mask
    return out


def pack_spanning(values: List[int], bits: int) -> List[int]:
    total = (len(values) * bits + 63) // 64
    arr = [0] * total
    for i, v in enumerate(values):
        bitpos = i * bits
        j, off = bitpos >> 6, bitpos & 63
        arr[j] |= (v & ((1 << bits) - 1)) << off
        if off + bits > 64:
            arr[j + 1] |= (v & ((1 << bits) - 1)) >> (64 - off)
    return [x - (1 << 64) if (x & 0xFFFFFFFFFFFFFFFF) >= (1 << 63) else x
            for x in (a & 0xFFFFFFFFFFFFFFFF for a in arr)]


def legacy_section_bits(palette_len: int) -> int:
    return max(4, _ceillog2(palette_len))


def decode_legacy_states(sec: TCompound, spanning: bool) -> Optional[List[int]]:
    """Sekcja 1.13-1.17 {Palette, BlockStates} -> 4096 indeksów palety (None gdy brak danych)."""
    pal = sec.get("Palette")
    bs = sec.get("BlockStates")
    if pal is None or bs is None:
        return None
    bits = legacy_section_bits(len(pal))
    if spanning:
        return unpack_spanning(list(bs), bits)
    return unpack_states(list(bs), bits)


def encode_legacy_states(ids: List[int], palette_len: int, spanning: bool) -> TLongArray:
    bits = legacy_section_bits(palette_len)
    if spanning:
        return TLongArray(pack_spanning(ids, bits))
    return TLongArray(pack_states(ids, bits))


def legacy_palette_is_air(sec: TCompound) -> bool:
    pal = sec.get("Palette")
    if pal is None:
        return True
    return all(str(p.get("Name", "")) == "minecraft:air" for p in pal)


def shift_legacy_heightmaps(hm: TCompound, delta: int, spanning: bool) -> None:
    """Level.Heightmaps (1.13-1.17): 256 wartości po 9 bitów; wartość = y_najwyższego+1 (0 = brak)."""
    for k, arr in list(hm.items()):
        if not isinstance(arr, TLongArray) or len(arr) == 0:
            continue
        try:
            vals = unpack_spanning(list(arr), 9, 256) if spanning else unpack_states(list(arr), 9, 256)
        except (ToolError, IndexError):
            del hm[k]
            continue
        vals = [min(v + delta, 511) if v > 0 else 0 for v in vals]
        hm[k] = TLongArray(pack_spanning(vals, 9) if spanning else pack_states(vals, 9))


def raise_chunk_f13(root: TCompound, plan: Plan, stats: Stats, col: Dict[int, str]) -> bool:
    """Tryb 'raise' dla chunków 1.13-1.17 (Level wrapper, palety)."""
    level = root.get("Level")
    if not isinstance(level, TCompound):
        stats.chunks_old_format += 1
        return False
    dv = int(root.get("DataVersion", 0))
    spanning = dv < DV_NONSPAN
    ds = plan.delta // 16
    base = plan.old_min_y  # dla czystych starych światów 0

    sections: TList = level.get("Sections", TList(TAG_COMPOUND))
    has_terrain = any("Palette" in s or "Blocks" in s for s in sections)
    new_sections = TList(TAG_COMPOUND)
    light_only: List[TCompound] = []
    for s in sections:
        y = int(s.get("Y", 0))
        if "Palette" not in s and "BlockStates" not in s:
            light_only.append(s)  # wpisy tylko-światło (Y=-1/16) zostają bez zmian
            continue
        ny = y + ds
        if ny > 15:
            if not legacy_palette_is_air(s):
                raise ToolError(f"chunk ({level.get('xPos')},{level.get('zPos')}): bloki w sekcji Y={y} "
                                f"wyszłyby ponad świat (0..255) — zmniejsz wysokość podniesienia")
            continue
        s["Y"] = TByte(ny)
        new_sections.append(s)
    by_y = {int(s["Y"]): s for s in new_sections}

    if has_terrain:
        cx, cz = int(level.get("xPos", 0)), int(level.get("zPos", 0))
        srows = _scatter_rows(plan)
        for sec_y in range(0, ds):
            # profil względem dna chunka
            pal_names: List[str] = []
            pal_index: Dict[str, int] = {}

            def _idx(name: str) -> int:
                i = pal_index.get(name)
                if i is None:
                    i = len(pal_names)
                    pal_index[name] = i
                    pal_names.append(name)
                return i

            ids: List[int] = []
            for ly in range(16):
                y_abs = base + sec_y * 16 + ly
                name = col.get(y_abs, "minecraft:air") if plan.fill else "minecraft:air"
                idx = _idx(name)
                row = [idx] * 256
                if srows and y_abs in srows and name != "minecraft:air":
                    rng = random.Random((cx * 0x9E3779B1 ^ cz * 0x85EBCA77 ^ y_abs * 0xC2B2AE3D) & 0xFFFFFFFF)
                    for ore_st, p in srows[y_abs]:
                        oidx = _idx(palette_key(ore_st))
                        for i in range(256):
                            if rng.random() < p:
                                row[i] = oidx
                ids.extend(row)
            pal = TList(TAG_COMPOUND, [state_from_str(n) for n in pal_names])
            sec = by_y.get(sec_y)
            if sec is None:
                sec = TCompound({"Y": TByte(sec_y)})
                by_y[sec_y] = sec
                new_sections.append(sec)
            sec["Palette"] = pal
            sec["BlockStates"] = encode_legacy_states(ids, len(pal_names), spanning)
            sec["SkyLight"] = TByteArray(b"\x00" * 2048)
            sec["BlockLight"] = TByteArray(b"\x00" * 2048)
            stats.sections_added += 1
        # stary bedrock (był na y=0, teraz sekcja ds, lokalne y=0) -> floor
        if plan.fill and plan.floor:
            sec = by_y.get(ds)
            if sec is not None and "Palette" in sec:
                ids = decode_legacy_states(sec, spanning)
                if ids is not None:
                    pal = sec["Palette"]
                    bed_idx = [i for i, p in enumerate(pal) if str(p.get("Name", "")) == "minecraft:bedrock"]
                    if bed_idx:
                        floor_idx = None
                        for i, p in enumerate(pal):
                            if palette_key(p) == palette_key(make_state(plan.floor)):
                                floor_idx = i
                                break
                        if floor_idx is None:
                            floor_idx = len(pal)
                            pal.append(make_state(plan.floor))
                        n = 0
                        bset = set(bed_idx)
                        for i in range(256):
                            if ids[i] in bset:
                                ids[i] = floor_idx
                                n += 1
                        if n:
                            sec["BlockStates"] = encode_legacy_states(ids, len(pal), spanning)
                            stats.floor_replaced += n
    if has_terrain and plan.fill:
        sign_ys = _sign_rows_of(col, base, base + plan.delta)
        if sign_ys:
            tes = level.get("TileEntities")
            if not isinstance(tes, TList):
                tes = TList(TAG_COMPOUND)
                level["TileEntities"] = tes
            for y in sign_ys:
                for lz in range(16):
                    for lx in range(16):
                        tes.append(make_sign_be(dv, cx * 16 + lx, y, cz * 16 + lz, plan.sign_lines or []))
    new_sections.extend(light_only)
    new_sections.sort(key=lambda s: int(s.get("Y", 0)))
    new_sections.etype = TAG_COMPOUND
    level["Sections"] = new_sections

    hm = level.get("Heightmaps")
    if isinstance(hm, TCompound):
        shift_legacy_heightmaps(hm, plan.delta, spanning)
    if "HeightMap" in level and isinstance(level["HeightMap"], TIntArray):  # relikt po konwersji
        level["HeightMap"] = TIntArray([min(v + plan.delta, 255) if v > 0 else 0 for v in level["HeightMap"]])

    biomes = level.get("Biomes")
    if isinstance(biomes, TIntArray) and len(biomes) == 1024:  # 3D (1.15+), komórki 4x4x4
        d4 = plan.delta // 4
        new_b = [0] * 1024
        for i in range(1024):
            y = i >> 4
            src_y = y - d4
            src = (src_y << 4) | (i & 15) if src_y >= 0 else (i & 15)  # dół kopiuje biom dna
            new_b[i] = biomes[src]
        level["Biomes"] = TIntArray(new_b)

    for key in ("ToBeTicked", "LiquidsToBeTicked", "PostProcessing", "Lights"):
        lst = level.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            n = len(lst)
            new = TList(lst.etype)
            for _ in range(min(ds, n)):
                new.append(TList(TAG_END))
            for i, inner in enumerate(lst):
                if i + ds < n:
                    new.append(inner)
                elif isinstance(inner, TList) and len(inner) > 0:
                    stats.warnings += 1
            level[key] = new

    ud = level.get("UpgradeData")
    if isinstance(ud, TCompound):
        idx = ud.get("Indices")
        if isinstance(idx, TCompound) and idx:
            new_idx = TCompound()
            for k, v in idx.items():
                try:
                    new_idx[str(int(k) + ds)] = v
                except ValueError:
                    new_idx[k] = v
            ud["Indices"] = new_idx
    if "CarvingMasks" in level:
        del level["CarvingMasks"]  # proto-chunki; superflat nie ma jaskiń — bezpieczniej usunąć
        stats.warnings += 1

    for key in ("TileEntities", "Entities", "TileTicks", "LiquidTicks"):
        lst = level.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            bump_y(lst, plan.delta)
    st_ = level.get("Structures")
    if isinstance(st_, TCompound):
        starts = st_.get("Starts")
        if isinstance(starts, TCompound) and starts:
            bump_y(starts, plan.delta)
    return True


# numeryczne ID bloków dla światów <=1.12
OLD_IDS = {
    "minecraft:air": (0, 0), "minecraft:stone": (1, 0), "minecraft:granite": (1, 1), "minecraft:diorite": (1, 3),
    "minecraft:andesite": (1, 5), "minecraft:grass_block": (2, 0), "minecraft:grass": (2, 0),
    "minecraft:dirt": (3, 0), "minecraft:cobblestone": (4, 0), "minecraft:bedrock": (7, 0),
    "minecraft:sand": (12, 0), "minecraft:gravel": (13, 0), "minecraft:sandstone": (24, 0),
    "minecraft:obsidian": (49, 0), "minecraft:clay": (82, 0), "minecraft:netherrack": (87, 0),
    "minecraft:hardened_clay": (172, 0), "minecraft:terracotta": (172, 0),
    "minecraft:deepslate": (1, 0), "minecraft:tuff": (1, 0), "minecraft:calcite": (1, 0),
    "minecraft:coal_ore": (16, 0), "minecraft:iron_ore": (15, 0), "minecraft:gold_ore": (14, 0),
    "minecraft:diamond_ore": (56, 0), "minecraft:redstone_ore": (73, 0), "minecraft:lapis_ore": (21, 0),
    "minecraft:emerald_ore": (129, 0), "minecraft:coal_block": (173, 0), "minecraft:iron_block": (42, 0),
    "minecraft:gold_block": (41, 0), "minecraft:diamond_block": (57, 0), "minecraft:emerald_block": (133, 0),
    "minecraft:tnt": (46, 0), "minecraft:glowstone": (89, 0), "minecraft:sea_lantern": (169, 0),
    "minecraft:bricks": (45, 0), "minecraft:stone_bricks": (98, 0), "minecraft:mossy_cobblestone": (48, 0),
    "minecraft:snow_block": (80, 0), "minecraft:ice": (79, 0), "minecraft:packed_ice": (174, 0),
    "minecraft:bone_block": (216, 0), "minecraft:end_stone": (121, 0), "minecraft:quartz_block": (155, 0),
    "minecraft:planks": (5, 0), "minecraft:oak_planks": (5, 0), "minecraft:spruce_planks": (5, 1),
    "minecraft:birch_planks": (5, 2), "minecraft:jungle_planks": (5, 3), "minecraft:acacia_planks": (5, 4),
    "minecraft:dark_oak_planks": (5, 5), "minecraft:oak_log": (17, 0), "minecraft:wool": (35, 0),
    "minecraft:white_wool": (35, 0), "minecraft:glass": (20, 0), "minecraft:bookshelf": (47, 0),
    "minecraft:soul_sand": (88, 0), "minecraft:red_sandstone": (179, 0), "minecraft:prismarine": (168, 0),
    "minecraft:magma_block": (213, 0), "minecraft:nether_bricks": (112, 0), "minecraft:slime_block": (165, 0),
}


def _nibble_set(arr: bytearray, i: int, v: int) -> None:
    if i & 1:
        arr[i >> 1] = (arr[i >> 1] & 0x0F) | ((v & 0xF) << 4)
    else:
        arr[i >> 1] = (arr[i >> 1] & 0xF0) | (v & 0xF)


def raise_chunk_old(root: TCompound, plan: Plan, stats: Stats, col: Dict[int, str]) -> bool:
    """Tryb 'raise' dla chunków <=1.12 (numeryczne ID, Level.Blocks)."""
    level = root.get("Level")
    if not isinstance(level, TCompound):
        stats.chunks_old_format += 1
        return False
    ds = plan.delta // 16
    base = plan.old_min_y

    sections: TList = level.get("Sections", TList(TAG_COMPOUND))
    has_terrain = len(sections) > 0
    new_sections = TList(TAG_COMPOUND)
    for s in sections:
        y = int(s.get("Y", 0))
        ny = y + ds
        blocks = s.get("Blocks")
        if ny > 15:
            nonair = blocks is not None and any(b != 0 for b in blocks)
            if not nonair and s.get("Add"):
                nonair = any(b != 0 for b in s["Add"])
            if nonair:
                raise ToolError(f"chunk ({level.get('xPos')},{level.get('zPos')}): bloki w sekcji Y={y} "
                                f"wyszłyby ponad świat (0..255) — zmniejsz wysokość podniesienia")
            continue
        s["Y"] = TByte(ny)
        new_sections.append(s)
    by_y = {int(s["Y"]): s for s in new_sections}

    if has_terrain:
        floor_id = OLD_IDS.get(plan.floor or "", None)
        cx, cz = int(level.get("xPos", 0)), int(level.get("zPos", 0))
        srows = _scatter_rows(plan)

        def _old_id(spec: str) -> Tuple[int, int]:
            b = base_block(spec)
            if b.endswith("_door"):
                return 64, (8 if "half=upper" in spec else 0)  # drewniane drzwi
            if is_standing_sign(spec):
                return 63, 0  # stojąca tabliczka
            if b in OLD_IDS:
                return OLD_IDS[b]
            stats.warnings += 1
            return 1, 0  # nieznany blok -> kamień

        for sec_y in range(0, ds):
            blocks = bytearray(4096)
            data = bytearray(2048)
            for ly in range(16):
                y_abs = base + sec_y * 16 + ly
                name = col.get(y_abs, "minecraft:air") if plan.fill else "minecraft:air"
                bid, meta = _old_id(name) if name != "minecraft:air" else (0, 0)
                row_ids = [(bid, meta)] * 256
                if srows and y_abs in srows and name != "minecraft:air":
                    rng = random.Random((cx * 0x9E3779B1 ^ cz * 0x85EBCA77 ^ y_abs * 0xC2B2AE3D) & 0xFFFFFFFF)
                    for ore_st, p in srows[y_abs]:
                        oid = _old_id(palette_key(ore_st))
                        for i in range(256):
                            if rng.random() < p:
                                row_ids[i] = oid
                for i in range(256):
                    idx = ly * 256 + i
                    b_, m_ = row_ids[i]
                    blocks[idx] = b_
                    if m_:
                        _nibble_set(data, idx, m_)
            sec = by_y.get(sec_y)
            if sec is None:
                sec = TCompound({"Y": TByte(sec_y)})
                by_y[sec_y] = sec
                new_sections.append(sec)
            sec["Blocks"] = TByteArray(bytes(blocks))
            sec["Data"] = TByteArray(bytes(data))
            sec["SkyLight"] = TByteArray(b"\x00" * 2048)
            sec["BlockLight"] = TByteArray(b"\x00" * 2048)
            stats.sections_added += 1
        # stary bedrock (id 7) na dawnym y=0 -> floor
        if plan.fill and plan.floor and floor_id:
            sec = by_y.get(ds)
            if sec is not None and "Blocks" in sec:
                blocks = bytearray(sec["Blocks"])
                data = bytearray(sec.get("Data", b"\x00" * 2048))
                n = 0
                for i in range(256):
                    if blocks[i] == 7:
                        blocks[i] = floor_id[0]
                        _nibble_set(data, i, floor_id[1])
                        n += 1
                if n:
                    sec["Blocks"] = TByteArray(bytes(blocks))
                    sec["Data"] = TByteArray(bytes(data))
                    stats.floor_replaced += n
    new_sections.sort(key=lambda s: int(s.get("Y", 0)))
    new_sections.etype = TAG_COMPOUND
    level["Sections"] = new_sections
    if has_terrain and plan.fill:
        sign_ys = _sign_rows_of(col, base, base + plan.delta)
        if sign_ys:
            tes = level.get("TileEntities")
            if not isinstance(tes, TList):
                tes = TList(TAG_COMPOUND)
                level["TileEntities"] = tes
            dv_c = int(root.get("DataVersion", 0))
            for y in sign_ys:
                for lz in range(16):
                    for lx in range(16):
                        tes.append(make_sign_be(dv_c, cx * 16 + lx, y, cz * 16 + lz, plan.sign_lines or []))

    if isinstance(level.get("HeightMap"), TIntArray):
        level["HeightMap"] = TIntArray([min(v + plan.delta, 255) if v > 0 else 0 for v in level["HeightMap"]])

    for key in ("TileEntities", "Entities", "TileTicks"):
        lst = level.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            bump_y(lst, plan.delta)
    return True


def raise_chunk(root: TCompound, plan: Plan, stats: Stats, col: Dict[int, str]) -> bool:
    """Tryb 'raise': przesuwa zawartość chunka o plan.delta w górę (w tych samych granicach wymiaru),
    wypełnia dół profilem, podbija Y w block_entities/tickach/strukturach. Zwraca True jeśli zmieniono."""
    dv = int(root.get("DataVersion", 0))
    if dv < MIN_SUPPORTED_DATAVERSION or "Level" in root:
        stats.chunks_old_format += 1
        return False
    ds = plan.delta // 16
    min_sec = plan.old_min_y // 16
    max_sec = min_sec + plan.old_height // 16  # wyłącznie

    sections: TList = root.get("sections", TList(TAG_COMPOUND))
    has_terrain = any("block_states" in s for s in sections)
    if not has_terrain:
        # chunk bez bloków (proto) — tylko przesuń maski/listy
        pass

    # 1) przesuń sekcje z blokami; wpisy tylko-światło odrzuć (światło przeliczymy)
    new_sections = TList(TAG_COMPOUND)
    for s in sections:
        y = int(s.get("Y", 0))
        if "block_states" not in s and "biomes" not in s:
            continue  # wpis tylko-światło
        s.pop("BlockLight", None)
        s.pop("SkyLight", None)
        ny = y + ds
        if ny >= max_sec:
            if not _section_is_air(s):
                raise ToolError(f"chunk ({root.get('xPos')},{root.get('zPos')}): bloki w sekcji Y={y} "
                                f"wyszłyby ponad świat po przesunięciu — zmniejsz wysokość podniesienia")
            continue  # pusta sekcja znika za sufitem
        s["Y"] = TByte(ny)
        new_sections.append(s)
    by_y: Dict[int, TCompound] = {int(s["Y"]): s for s in new_sections}

    # 2) wypełnij dół profilem [min_sec, min_sec+ds)
    if has_terrain:
        cx, cz = int(root.get("xPos", 0)), int(root.get("zPos", 0))
        srows = _scatter_rows(plan)
        biome_src = None
        for y in sorted(by_y):
            if "biomes" in by_y[y]:
                biome_src = by_y[y]["biomes"]
                break
        for sec_y in range(min_sec, min_sec + ds):
            if plan.fill:
                states = _section_states_for(plan, sec_y, col, cx, cz, srows)  # col == nowy dół
            else:
                states = [make_state("minecraft:air")] * 4096
            sec = by_y.get(sec_y)
            if sec is None:
                sec = TCompound({"Y": TByte(sec_y)})
                by_y[sec_y] = sec
                new_sections.append(sec)
            sec["block_states"] = encode_block_states(states)
            if biome_src is not None and "biomes" not in sec:
                sec["biomes"] = _deepcopy_tag(biome_src)
            elif "biomes" not in sec:
                sec["biomes"] = TCompound({"palette": TList(TAG_STRING, [TString("minecraft:plains")])})
            stats.sections_added += 1
        # 3) stary bedrock (był na old_min_y, teraz na old_min_y+delta) -> floor
        if plan.fill and plan.floor:
            old_bottom_sec = min_sec + ds
            sec = by_y.get(old_bottom_sec)
            if sec is not None and "block_states" in sec:
                states = decode_block_states(sec["block_states"])
                if states is not None:
                    floor_state = make_state(plan.floor)
                    n = 0
                    for i in range(256):  # lokalne y=0 == old_min_y+delta
                        if str(states[i].get("Name", "")) == "minecraft:bedrock":
                            states[i] = floor_state
                            n += 1
                    if n:
                        try:
                            sec["block_states"] = encode_block_states(states)
                            stats.floor_replaced += n
                        except ToolError as e:
                            log(f"  ! chunk ({root.get('xPos')},{root.get('zPos')}): {e}")
                            stats.warnings += 1
    new_sections.sort(key=lambda s: int(s.get("Y", 0)))
    new_sections.etype = TAG_COMPOUND
    root["sections"] = new_sections
    if has_terrain and plan.fill:
        # tabliczki w warstwach: block entities z tekstem
        sign_ys = _sign_rows_of(col, plan.old_min_y, plan.old_min_y + plan.delta)
        if sign_ys:
            bes = root.get("block_entities")
            if not isinstance(bes, TList):
                bes = TList(TAG_COMPOUND)
                root["block_entities"] = bes
            cx, cz = int(root.get("xPos", 0)), int(root.get("zPos", 0))
            for y in sign_ys:
                for lz in range(16):
                    for lx in range(16):
                        bes.append(make_sign_be(dv, cx * 16 + lx, y, cz * 16 + lz, plan.sign_lines or []))

    # 4) Heightmaps precz (przeliczą się), światło od zera
    root.pop("Heightmaps", None)
    if "isLightOn" in root:
        root["isLightOn"] = TByte(0)

    # 5) PostProcessing: rotacja indeksów o ds (długość bez zmian)
    for key in ("PostProcessing", "Lights"):
        lst = root.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            n = len(lst)
            new = TList(lst.etype)
            for _ in range(min(ds, n)):
                new.append(TList(TAG_END))
            for i, inner in enumerate(lst):
                if i + ds < n:
                    new.append(inner)
                elif isinstance(inner, TList) and len(inner) > 0:
                    log(f"  ! chunk ({root.get('xPos')},{root.get('zPos')}): niepusty {key}[{i}] wypadłby za świat — pomijam wpis")
                    stats.warnings += 1
            root[key] = new

    # 6) CarvingMasks: bitset w górę
    cm = root.get("CarvingMasks")
    if isinstance(cm, TCompound) and cm:
        for k, arr in list(cm.items()):
            if isinstance(arr, TLongArray):
                cm[k] = _shift_bitset(arr, plan.delta * 256)

    # 7) block_entities / ticki / struktury: podbij Y
    for key in ("block_entities", "block_ticks", "fluid_ticks"):
        lst = root.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            bump_y(lst, plan.delta)
    st = root.get("structures")
    if isinstance(st, TCompound):
        starts = st.get("starts")
        if isinstance(starts, TCompound) and starts:
            bump_y(starts, plan.delta)
    ubl = root.get("UpgradeData")
    if isinstance(ubl, TCompound):
        pass  # brak współrzędnych Y do ruszenia
    return True


def scan_ceiling(world: str, plan: Plan) -> List[Tuple[int, int, int]]:
    """Zwraca listę (chunkX, chunkZ, blokowe_Y_sekcji) tam, gdzie po podniesieniu bloki wyszłyby ponad świat."""
    limit_sec = (plan.old_min_y + plan.old_height) // 16 - plan.delta // 16  # sekcje >= limit_sec są problemem
    bad: List[Tuple[int, int, int]] = []
    region_dir = overworld_paths(world)["region"]
    if not os.path.isdir(region_dir):
        return bad
    files = sorted(f for f in os.listdir(region_dir) if f.endswith(".mca"))
    for i, fn in enumerate(files, 1):
        plan.progress(i, len(files), T("skanowanie góry świata", "scanning the top of the world"))
        for (lx, lz), e in region_load(os.path.join(region_dir, fn)).items():
            if e.raw_sectors is not None:
                continue
            try:
                _, root = nbt_load(_decompress(e.ctype, e.data))
            except Exception:
                continue
            level = root.get("Level")
            if isinstance(level, TCompound):  # stary format
                cx, cz = int(level.get("xPos", 0)), int(level.get("zPos", 0))
                for s in level.get("Sections", []):
                    if int(s.get("Y", 0)) < limit_sec:
                        continue
                    blocks = s.get("Blocks")
                    if blocks is not None:
                        if any(b != 0 for b in blocks):
                            bad.append((cx, cz, int(s["Y"]) * 16))
                            break
                    elif not legacy_palette_is_air(s):
                        bad.append((cx, cz, int(s["Y"]) * 16))
                        break
            else:
                for s in root.get("sections", []):
                    if int(s.get("Y", 0)) >= limit_sec and not _section_is_air(s):
                        bad.append((int(root.get("xPos", 0)), int(root.get("zPos", 0)), int(s["Y"]) * 16))
                        break
    return bad


def raise_aux_region_file(path: str, delta: int, dry_run: bool) -> int:
    """Podbija Y we wszystkich chunkach pliku region entities/. Zwraca liczbę zmienionych chunków."""
    entries = region_load(path)
    n = 0
    for e in entries.values():
        if e.raw_sectors is not None:
            continue
        try:
            raw = _decompress(e.ctype, e.data)
            _, root = nbt_load(raw)
        except Exception:
            continue
        bump_y(root, delta)
        ctype = e.ctype if e.ctype in (COMPRESSION_ZLIB, COMPRESSION_GZIP, COMPRESSION_NONE) else COMPRESSION_ZLIB
        e.ctype = ctype
        e.data = _compress(ctype, nbt_dump("", root))
        n += 1
    if n and not dry_run:
        region_save(path, entries)
    return n


def raise_poi_region_file(path: str, delta: int, dry_run: bool) -> int:
    """POI: sekcje są słownikiem {str(sectionY): {...Records[].pos}} — przeklucz i podbij pos."""
    ds = delta // 16
    entries = region_load(path)
    n = 0
    for e in entries.values():
        if e.raw_sectors is not None:
            continue
        try:
            _, root = nbt_load(_decompress(e.ctype, e.data))
        except Exception:
            continue
        secs = root.get("Sections")
        if isinstance(secs, TCompound) and secs:
            new = TCompound()
            for k, v in secs.items():
                try:
                    nk = str(int(k) + ds)
                except ValueError:
                    nk = k
                bump_y(v, delta)
                new[nk] = v
            root["Sections"] = new
        ctype = e.ctype if e.ctype in (COMPRESSION_ZLIB, COMPRESSION_GZIP, COMPRESSION_NONE) else COMPRESSION_ZLIB
        e.ctype = ctype
        e.data = _compress(ctype, nbt_dump("", root))
        n += 1
    if n and not dry_run:
        region_save(path, entries)
    return n


def _deep_range_is_void(by_y: Dict[int, TCompound], new_min_sec: int, old_min_sec: int) -> bool:
    """True, jeśli każda sekcja w [new_min_sec, old_min_sec) nie istnieje albo jest w całości powietrzem."""
    for sec_y in range(new_min_sec, old_min_sec):
        sec = by_y.get(sec_y)
        if sec is None or "block_states" not in sec:
            continue
        pal = sec["block_states"].get("palette")
        if pal is None or len(pal) == 0:
            continue
        if len(pal) == 1 and str(pal[0].get("Name", "")) == "minecraft:air":
            continue
        return False
    return True


def _shift_bitset(arr: TLongArray, shift_bits: int) -> TLongArray:
    if shift_bits <= 0 or len(arr) == 0:
        return arr
    big = 0
    for i, L in enumerate(arr):
        big |= (L & 0xFFFFFFFFFFFFFFFF) << (64 * i)
    big <<= shift_bits
    n = (big.bit_length() + 63) // 64
    n = max(n, len(arr) + (shift_bits + 63) // 64)
    out = []
    for i in range(n):
        w = (big >> (64 * i)) & 0xFFFFFFFFFFFFFFFF
        out.append(w - (1 << 64) if w >= (1 << 63) else w)
    return TLongArray(out)


def _deepcopy_tag(v):
    t = _tid_of(v)
    if t == TAG_COMPOUND:
        return TCompound({k: _deepcopy_tag(x) for k, x in v.items()})
    if t == TAG_LIST:
        return TList(v.etype, [_deepcopy_tag(x) for x in v])
    if t in (TAG_INT_ARRAY, TAG_LONG_ARRAY):
        return type(v)(list(v))
    return v  # niemutowalne


def process_region_file(path: str, plan: Plan, stats: Stats, col: Dict[int, str]) -> None:
    entries = region_load(path)
    stats.regions += 1
    modified = False
    for key, e in entries.items():
        stats.chunks_total += 1
        if e.raw_sectors is not None:
            stats.chunks_raw += 1
            continue
        try:
            raw = _decompress(e.ctype, e.data)
            _, root = nbt_load(raw)
        except ToolError:
            raise
        except Exception as ex:  # uszkodzony chunk — zostaw bajty 1:1
            log(f"  ! {os.path.basename(path)} chunk {key}: nie da się odczytać ({ex}) — zostawiam bez zmian")
            stats.chunks_raw += 1
            stats.warnings += 1
            hdr = struct.pack(">iB", len(e.data) + 1, e.ctype | (EXTERNAL_FLAG if e.external else 0))
            e.raw_sectors = hdr + (b"" if e.external else e.data)
            if e.external:
                e.raw_sectors = struct.pack(">iB", 1, e.ctype | EXTERNAL_FLAG)
            continue
        if plan.mode == "raise":
            dv_c = int(root.get("DataVersion", 0))
            if "Level" in root:
                fam_c = family_of(dv_c) if dv_c > 0 else FAM_OLD
                fn_patch = raise_chunk_old if fam_c == FAM_OLD else raise_chunk_f13
            else:
                fn_patch = raise_chunk
        else:
            fn_patch = patch_chunk
        if fn_patch(root, plan, stats, col):
            stats.chunks_patched += 1
            modified = True
            new_raw = nbt_dump("", root)
            ctype = e.ctype if e.ctype in (COMPRESSION_ZLIB, COMPRESSION_GZIP, COMPRESSION_NONE) else COMPRESSION_ZLIB
            e.ctype = ctype
            e.data = _compress(ctype, new_raw)
    if modified and not plan.dry_run:
        region_save(path, entries)


# ----------------------------------------------------------------------------------------------
# level.dat
# ----------------------------------------------------------------------------------------------

def load_level_dat(path: str) -> TCompound:
    with open(path, "rb") as f:
        raw = f.read()
    try:
        raw = gzip.decompress(raw)
    except OSError:
        pass  # niespakowany
    _, root = nbt_load(raw)
    return root


def save_level_dat(path: str, root: TCompound) -> None:
    raw = nbt_dump("", root)
    tmp = path + ".dw_tmp"
    with open(tmp, "wb") as f:
        f.write(gzip.compress(raw, 6))
    if os.path.exists(path + "_old"):
        try:
            os.remove(path + "_old")
        except OSError:
            pass
    try:
        os.replace(path, path + "_old")
    except OSError:
        pass
    os.replace(tmp, path)


def overworld_stem(level: TCompound) -> Optional[TCompound]:
    data = level.get("Data")
    if not isinstance(data, TCompound):
        return None
    wgs = data.get("WorldGenSettings")
    if not isinstance(wgs, TCompound):
        return None
    dims = wgs.get("dimensions")
    if not isinstance(dims, TCompound):
        return None
    ow = dims.get("minecraft:overworld")
    return ow if isinstance(ow, TCompound) else None


def overworld_paths(world: str) -> Dict[str, str]:
    """Lokalizacje danych overworldu. Od 26.1 wymiary żyją w dimensions/minecraft/overworld/,
    a gracze w players/data/ — wcześniej wszystko było w korzeniu świata."""
    new_base = os.path.join(world, "dimensions", "minecraft", "overworld")
    out = {}
    for key, legacy, modern in (
        ("region", os.path.join(world, "region"), os.path.join(new_base, "region")),
        ("entities", os.path.join(world, "entities"), os.path.join(new_base, "entities")),
        ("poi", os.path.join(world, "poi"), os.path.join(new_base, "poi")),
        ("playerdata", os.path.join(world, "playerdata"), os.path.join(world, "players", "data")),
    ):
        out[key] = modern if os.path.isdir(modern) and not os.path.isdir(legacy) else legacy
    return out


def wgs_external_path(world: str) -> str:
    """Od 26.1 ustawienia generatora żyją w osobnym pliku zamiast w level.dat."""
    return os.path.join(world, "data", "minecraft", "world_gen_settings.dat")


def load_wgs_external(world: str) -> Optional[Tuple[TCompound, TCompound]]:
    """Zwraca (root, overworld_compound) z data/minecraft/world_gen_settings.dat albo None."""
    p = wgs_external_path(world)
    if not os.path.isfile(p):
        return None
    with open(p, "rb") as f:
        raw = f.read()
    try:
        raw = gzip.decompress(raw)
    except OSError:
        pass
    _, root = nbt_load(raw)
    data = root.get("data")
    if not isinstance(data, TCompound):
        return None
    dims = data.get("dimensions")
    if not isinstance(dims, TCompound):
        return None
    ow = dims.get("minecraft:overworld")
    if not isinstance(ow, TCompound):
        return None
    return root, ow


def save_wgs_external(world: str, root: TCompound) -> None:
    p = wgs_external_path(world)
    raw = nbt_dump("", root)
    tmp = p + ".dw_tmp"
    with open(tmp, "wb") as f:
        f.write(gzip.compress(raw, 6))
    os.replace(tmp, p)


def current_flat_layers(level: TCompound) -> Optional[List[Tuple[str, int]]]:
    """Aktualne warstwy generatora superflat z level.dat (None jeśli to nie flat)."""
    ow = overworld_stem(level)
    if ow is None:
        return None
    gen = ow.get("generator")
    if not isinstance(gen, TCompound) or str(gen.get("type", "")) != "minecraft:flat":
        return None
    settings = gen.get("settings")
    if not isinstance(settings, TCompound) or not isinstance(settings.get("layers"), TList):
        return None
    return [(str(L.get("block", "minecraft:air")), int(L.get("height", 0))) for L in settings["layers"]]


def parse_flat_string(opts: str) -> Tuple[List[Tuple[str, int]], str, str]:
    """Superflat preset <=1.12 (wersja 3): 'version;layers;biome;structures'.
    Warstwa: [ilość*]blok[:meta], od dołu do góry. Zwraca (layers, biome, structures)."""
    if not opts.strip():
        return [("minecraft:bedrock", 1), ("minecraft:dirt", 2), ("minecraft:grass", 1)], "1", "village"
    parts = opts.split(";")
    if len(parts) < 2:
        raise ToolError(f"Nie rozumiem generatorOptions: '{opts}'")
    layers_s = parts[1] if parts[0].strip().isdigit() else parts[0]
    biome = parts[2] if len(parts) > 2 else "1"
    structures = parts[3] if len(parts) > 3 else ""
    layers: List[Tuple[str, int]] = []
    for spec in layers_s.split(","):
        spec = spec.strip()
        if not spec:
            continue
        cnt = 1
        for sep in ("*", "x"):
            if sep in spec:
                a, _, b = spec.partition(sep)
                if a.strip().isdigit():
                    cnt = int(a.strip())
                    spec = b.strip()
                break
        layers.append((spec, cnt))
    return layers, biome, structures


def build_flat_string(layers: List[Tuple[str, int]], biome: str, structures: str) -> str:
    parts = []
    for name, h in layers:
        parts.append(f"{h}*{name}" if h > 1 else name)
    s = "3;" + ",".join(parts) + ";" + biome
    if structures:
        s += ";" + structures
    return s


def expand_profile_for_generator(below: List[Tuple[str, int]]) -> List[str]:
    """Profil -> lista bloków dla generatora superflat: drzwi zamieniamy na powietrze x2
    (generator nie umie stawiać drzwi), właściwości obcinamy do czystej nazwy."""
    out: List[str] = []
    for n, h in below:
        if is_door(n):
            out.extend(["minecraft:air"] * (2 * h))
        else:
            out.extend([base_block(n)] * h)
    return out


def patch_flat_layers_legacy(level: TCompound, plan: Plan, fam: str) -> Optional[List[Tuple[str, int]]]:
    """Dokłada warstwy do generatora superflat w starych level.dat (<=1.15)."""
    data = level.get("Data")
    if not isinstance(data, TCompound):
        return None
    if str(data.get("generatorName", "")).lower() != "flat":
        return None
    old_prof = [(n, h) for n, h in plan.below]  # od dołu
    if fam == FAM_OLD:
        opts = str(data.get("generatorOptions", ""))
        layers, biome, structures = parse_flat_string(opts)
        expanded: List[str] = []
        for n, h in layers:
            expanded.extend([n] * h)
        if plan.fill and plan.floor and expanded and expanded[0].split(":")[-1].split("*")[-1].endswith("bedrock"):
            expanded[0] = plan.floor
        new_expanded = (expand_profile_for_generator(old_prof) if plan.fill
                        else ["minecraft:air"] * plan.delta)
        new_expanded.extend(expanded)
        runs = rle(new_expanded)
        data["generatorOptions"] = TString(build_flat_string(runs, biome, structures))
        return runs
    # FAM_F13: generatorOptions to compound {layers:[{block,height}],biome,...}
    # UWAGA: serwery dedykowane 1.13-1.15 przez bug MC-134900 zapisują tylko string
    # "flat_world_options" — wtedy odtwarzamy pełny compound z tego stringa (pusty = classic_flat).
    opts = data.get("generatorOptions")
    if not isinstance(opts, TCompound):
        opts = TCompound()
        data["generatorOptions"] = opts
    layers = opts.get("layers")
    if not isinstance(layers, TList):
        fwo = str(opts.get("flat_world_options", ""))
        parsed, biome, structures = parse_flat_string(fwo)
        layers = TList(TAG_COMPOUND)
        for n, h in parsed:
            nn = n if ":" in n else ("minecraft:" + n)
            if nn == "minecraft:grass":
                nn = "minecraft:grass_block"
            layers.append(TCompound({"block": TString(nn), "height": TInt(h)}))
        opts["layers"] = layers
        if "biome" not in opts:
            opts["biome"] = TString(biome if ":" in biome else "minecraft:plains")
        if "structures" not in opts:
            st = TCompound()
            for s in (structures.split(",") if structures else ["village"]):
                s = s.strip().split("(")[0]
                if s:
                    st[s] = TCompound()
            opts["structures"] = st
        opts.pop("flat_world_options", None)
    expanded = []
    for L in layers:
        expanded.extend([str(L.get("block", "minecraft:air"))] * int(L.get("height", 0)))
    if plan.fill and plan.floor and expanded and expanded[0] == "minecraft:bedrock":
        expanded[0] = plan.floor
    new_expanded = (expand_profile_for_generator(old_prof) if plan.fill
                    else ["minecraft:air"] * plan.delta)
    new_expanded.extend(expanded)
    runs = rle(new_expanded)
    new_list = TList(TAG_COMPOUND)
    for name, h in runs:
        new_list.append(TCompound({"block": TString(name), "height": TInt(h)}))
    opts["layers"] = new_list
    return runs


def patch_flat_layers(level: TCompound, plan: Plan) -> Optional[List[Tuple[str, int]]]:
    """Dokłada warstwy do generatora superflat (WorldGenSettings w level.dat)."""
    ow = overworld_stem(level)
    if ow is None:
        raise ToolError("level.dat: brak Data.WorldGenSettings.dimensions.minecraft:overworld")
    return patch_flat_layers_ow(ow, plan)


def patch_flat_layers_ow(ow: TCompound, plan: Plan) -> Optional[List[Tuple[str, int]]]:
    """Rdzeń: dokłada warstwy do kompundu dimensions.minecraft:overworld. None gdy nie-flat."""
    gen = ow.get("generator")
    if not isinstance(gen, TCompound) or str(gen.get("type", "")) != "minecraft:flat":
        return None
    settings = gen.get("settings")
    if not isinstance(settings, TCompound):
        raise ToolError("level.dat: generator flat bez 'settings'")
    layers = settings.get("layers")
    if not isinstance(layers, TList):
        raise ToolError("level.dat: generator flat bez 'layers'")
    old_expanded: List[str] = []
    for L in layers:
        b = str(L.get("block", "minecraft:air"))
        h = int(L.get("height", 0))
        old_expanded.extend([b] * h)
    if plan.fill:
        new_expanded = expand_profile_for_generator(plan.below)
        if plan.floor and old_expanded and old_expanded[0] == "minecraft:bedrock":
            old_expanded[0] = plan.floor
        new_expanded.extend(old_expanded)
    else:
        new_expanded = ["minecraft:air"] * plan.delta + old_expanded
    new_runs = rle(new_expanded)
    new_list = TList(TAG_COMPOUND)
    for name, h in new_runs:
        new_list.append(TCompound({"block": TString(name), "height": TInt(h)}))
    settings["layers"] = new_list
    return new_runs


# ----------------------------------------------------------------------------------------------
# Mod / datapack
# ----------------------------------------------------------------------------------------------

DIMENSION_TYPE_OVERWORLD_1_21_1 = {
    "ambient_light": 0.0,
    "bed_works": True,
    "coordinate_scale": 1.0,
    "effects": "minecraft:overworld",
    "has_ceiling": False,
    "has_raids": True,
    "has_skylight": True,
    "height": 384,
    "infiniburn": "#minecraft:infiniburn_overworld",
    "logical_height": 384,
    "min_y": -64,
    "monster_spawn_block_light_limit": 0,
    # UWAGA: od 1.20.5 pola IntProvidera są inline (bez "value") — zweryfikowane z vanilla 1.21.1 overworld.json
    "monster_spawn_light_level": {
        "type": "minecraft:uniform",
        "max_inclusive": 7,
        "min_inclusive": 0,
    },
    "natural": True,
    "piglin_safe": False,
    "respawn_anchor_works": False,
    "ultrawarm": False,
}

MOD_ID = "deeperworld"
DATA_PACK_FORMAT_1_21_1 = 48
RESOURCE_PACK_FORMAT_1_21_1 = 34

# format datapacków wg DataVersion (dla trybu deepen na 1.18-1.21.8)
DATA_PACK_FORMATS = [
    (2860, 8), (2975, 9), (3105, 10), (3337, 12), (3463, 15), (3578, 18),
    (3698, 26), (3837, 41), (3953, 48), (4080, 57), (4189, 61), (4325, 71),
    (4435, 80), (4438, 81),
]
MAX_DEEPEN_DATAVERSION = 4440  # 1.21.8; w 1.21.9+ zmienił się format pack.mcmeta, a w 1.21.11+ dimension_type


def data_pack_format_for(dv: int) -> int:
    fmt = 48
    for v, f in DATA_PACK_FORMATS:
        if dv >= v:
            fmt = f
    return fmt


def dimension_type_json(plan: Plan, dv: int = SUPPORTED_DATAVERSION) -> str:
    d = dict(DIMENSION_TYPE_OVERWORLD_1_21_1)
    d["min_y"] = plan.new_min_y
    d["height"] = plan.new_height
    d["logical_height"] = plan.new_height
    if dv < 3105:      # 1.18.x: pola monster_spawn_* jeszcze nie istniały
        d.pop("monster_spawn_light_level", None)
        d.pop("monster_spawn_block_light_limit", None)
    elif dv < 3837:    # 1.19 - 1.20.4: IntProvider w formie z "value"
        d["monster_spawn_light_level"] = {
            "type": "minecraft:uniform",
            "value": {"max_inclusive": 7, "min_inclusive": 0},
        }
    return json.dumps(d, indent=2)


def mods_toml(plan: Plan) -> str:
    return f'''# Wygenerowane przez Deeper World {TOOL_VERSION}
modLoader="lowcodefml"
loaderVersion="[1,)"
license="CC0-1.0"

[[mods]]
modId="{MOD_ID}"
version="1.0.{abs(plan.new_min_y)}"
displayName="Deeper World (overworld min_y={plan.new_min_y})"
description=\'\'\'Nadpisuje minecraft:overworld dimension type: min_y={plan.new_min_y}, height={plan.new_height}. Wygenerowane narzędziem Deeper World.\'\'\'

[[dependencies.{MOD_ID}]]
modId="minecraft"
type="required"
versionRange="[1.21,1.21.2)"
ordering="NONE"
side="BOTH"
'''


def build_mod_jar(plan: Plan, jar_path: str) -> None:
    """Mod NeoForge bez kodu (lowcodefml). Celowo BEZ pack.mcmeta — NeoForge 21.1 generuje metadane
    paczki moda w locie (ResourcePackLoader.readWithOptionalMeta) i oznacza ją jako kompatybilną."""
    os.makedirs(os.path.dirname(jar_path), exist_ok=True)
    with zipfile.ZipFile(jar_path, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("META-INF/MANIFEST.MF",
                   "Manifest-Version: 1.0\r\nImplementation-Title: Deeper World\r\n"
                   f"Implementation-Version: 1.0.{abs(plan.new_min_y)}\r\n\r\n")
        z.writestr("META-INF/neoforge.mods.toml", mods_toml(plan))
        z.writestr("data/minecraft/dimension_type/overworld.json", dimension_type_json(plan))


def build_datapack(plan: Plan, dp_dir: str, dv: int = SUPPORTED_DATAVERSION) -> None:
    os.makedirs(os.path.join(dp_dir, "data", "minecraft", "dimension_type"), exist_ok=True)
    with open(os.path.join(dp_dir, "pack.mcmeta"), "w", encoding="utf-8") as f:
        f.write(json.dumps({"pack": {"description": f"Deeper World: overworld min_y={plan.new_min_y}",
                                     "pack_format": data_pack_format_for(dv)}}, indent=2))
    with open(os.path.join(dp_dir, "data", "minecraft", "dimension_type", "overworld.json"), "w", encoding="utf-8") as f:
        f.write(dimension_type_json(plan, dv))


# ----------------------------------------------------------------------------------------------
# Wykrywanie parametrów świata
# ----------------------------------------------------------------------------------------------

def detect_world(world: str, target_min_y: Optional[int] = None) -> Tuple[int, int, int, str, str]:
    """Zwraca (old_min_y, data_version_level, sample_chunks, generator_type, family).

    Jeśli część chunków ma już docelowe yPos (świat był przetworzony, ale potem otwarty BEZ moda —
    gra obcina wtedy dolne sekcje wczytanych chunków), pozwalamy na tryb naprawy: chunki 'stare'
    zostaną uzupełnione, 'nowe' pominięte."""
    level_path = os.path.join(world, "level.dat")
    if not os.path.isfile(level_path):
        raise ToolError(T(f"Nie znaleziono level.dat w {world} — wskaż folder świata (ten z level.dat).", f"No level.dat found in {world} — pick the world folder (the one containing level.dat)."))
    level = load_level_dat(level_path)
    data = level.get("Data", TCompound())
    dv = int(data.get("DataVersion", 0))
    fam = family_of(dv)
    gen_type = ""
    if fam in (FAM_OLD, FAM_F13):
        # 1.15 i starsze: Data.generatorName ("flat"/"default"/...)
        gname = str(data.get("generatorName", "")).lower()
        gen_type = "minecraft:flat" if gname == "flat" else (("minecraft:" + gname) if gname else "")
    else:
        ow = overworld_stem(level)
        if ow is None and fam == FAM_MODERN:
            ext = load_wgs_external(world)  # 26.1+
            if ext is not None:
                ow = ext[1]
        if ow is not None:
            gen = ow.get("generator")
            if isinstance(gen, TCompound):
                gen_type = str(gen.get("type", ""))
            t = str(ow.get("type", ""))
            if fam == FAM_MODERN and t and t != "minecraft:overworld" and not isinstance(ow.get("type"), TCompound):
                raise ToolError(f"Overworld używa dimension type '{t}' zamiast 'minecraft:overworld'. "
                                f"To narzędzie nadpisuje tylko minecraft:overworld — nie ruszam.")
    if fam != FAM_MODERN:
        # stare światy: dno zawsze 0, wysokość 256; policz próbkę chunków dla informacji
        region_dir = overworld_paths(world)["region"]
        sampled = 0
        if os.path.isdir(region_dir):
            for fn in sorted(os.listdir(region_dir)):
                if not fn.endswith(".mca"):
                    continue
                for e in region_load(os.path.join(region_dir, fn)).values():
                    if e.raw_sectors is not None:
                        continue
                    try:
                        _, root = nbt_load(_decompress(e.ctype, e.data))
                    except Exception:
                        continue
                    if "Level" not in root:
                        raise ToolError(T("Chunki nie mają struktury 'Level', a DataVersion wskazuje starą wersję — świat wygląda na niespójny.", "Chunks lack the 'Level' structure while DataVersion indicates an old version — the world looks inconsistent."))
                    sampled += 1
                    if sampled >= 24:
                        break
                if sampled >= 24:
                    break
        return 0, dv, sampled, gen_type, fam
    region_dir = overworld_paths(world)["region"]
    ypos_values: Dict[int, int] = {}
    sampled = 0
    if os.path.isdir(region_dir):
        # próbkuj równomiernie: po kilkanaście chunków z każdego pliku region
        for fn in sorted(os.listdir(region_dir)):
            if not fn.endswith(".mca"):
                continue
            entries = region_load(os.path.join(region_dir, fn))
            per_file = 0
            for e in entries.values():
                if e.raw_sectors is not None:
                    continue
                try:
                    _, root = nbt_load(_decompress(e.ctype, e.data))
                except Exception:
                    continue
                if "yPos" in root:
                    yp = int(root["yPos"])
                    ypos_values[yp] = ypos_values.get(yp, 0) + 1
                    sampled += 1
                    per_file += 1
                if per_file >= 24:
                    break
    if len(ypos_values) > 1:
        target_sec = None if target_min_y is None else target_min_y // 16
        if len(ypos_values) == 2 and target_sec in ypos_values:
            other = [y for y in ypos_values if y != target_sec][0]
            log(T(f"  UWAGA: część chunków ma już nowe dno (yPos {target_sec}), a część stare (yPos {other}). Świat był chyba otwarty bez moda — TRYB NAPRAWY: uzupełnię chunki ze starym dnem, resztę pominę.",
                  f"  NOTE: some chunks already have the new bottom (yPos {target_sec}) and some the old one (yPos {other}). The world was probably opened without the mod — REPAIR MODE: refilling old-bottom chunks, skipping the rest."))
            return other * 16, dv, sampled, gen_type, fam
        raise ToolError(T(f"Chunki mają różne yPos: {ypos_values} — świat wygląda na niespójny. Przywróć kopię zapasową albo użyj --old-min-y ręcznie.",
                          f"Chunks have mixed yPos: {ypos_values} — the world looks inconsistent. Restore a backup or pass --old-min-y manually."))
    old_min_y = (next(iter(ypos_values)) * 16) if ypos_values else -64
    return old_min_y, dv, sampled, gen_type, fam


def find_mods_dir(world: str) -> Optional[str]:
    """Znajdź folder 'mods' instancji/serwera.
    - Serwer:  <serwer>/world           -> <serwer>/mods        (mods obok world)
    - Klient:  <inst>/saves/NazwaSwiata -> <inst>/mods          (mods dwa poziomy wyżej)
    Sprawdzamy 1 i 2 poziomy w górę; najpierw istniejący 'mods', potem markery serwera/klienta."""
    world = os.path.abspath(world.rstrip("\\/"))
    up1 = os.path.dirname(world)
    up2 = os.path.dirname(up1)
    candidates = [c for c in (up1, up2) if c]
    # 1) istniejący folder mods (najbliższy wygrywa)
    for base in candidates:
        m = os.path.join(base, "mods")
        if os.path.isdir(m):
            return m
    # 2) markery instancji (serwer albo klient) -> tam ma powstać mods
    markers = ("server.jar", "server.properties", "user_jvm_args.txt", "run.bat", "run.sh",
               "launcher_profiles.json", "options.txt", "instance.cfg", "minecraftinstance.json")
    for base in candidates:
        if any(os.path.exists(os.path.join(base, mk)) for mk in markers):
            return os.path.join(base, "mods")
    return None


def world_is_open(world: str) -> bool:
    lock = os.path.join(world, "session.lock")
    if not os.path.exists(lock):
        return False
    try:
        with open(lock, "r+b"):
            return False
    except (PermissionError, OSError):
        return True


# ----------------------------------------------------------------------------------------------
# Główny przebieg
# ----------------------------------------------------------------------------------------------

def make_backup(world: str) -> str:
    world = os.path.abspath(world)
    name = os.path.basename(world.rstrip("\\/"))
    saves = os.path.dirname(world)
    inst = os.path.dirname(saves)
    stamp = _dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    dest_root = os.path.join(inst, "deeper_world_backups")
    try:
        os.makedirs(dest_root, exist_ok=True)
        dest = os.path.join(dest_root, f"{name}_{stamp}")
        shutil.copytree(world, dest)
        return dest
    except OSError as e:
        log(f"  (nie mogę zapisać kopii w {dest_root}: {e} — robię ZIP obok świata)")
    dest = os.path.join(saves, f"{name}_backup_{stamp}.zip")
    with zipfile.ZipFile(dest, "w", zipfile.ZIP_STORED) as z:
        for dp, _, files in os.walk(world):
            for f in files:
                p = os.path.join(dp, f)
                z.write(p, os.path.relpath(p, world))
    return dest


def describe_column(plan: Plan) -> List[str]:
    lines = []
    y = plan.new_min_y
    for name, h in plan.below:
        hh = layer_height(name, h)
        a, b = y, y + hh - 1
        lines.append(f"    Y {b:>5} .. {a:>5}  {name}  ({hh})" if hh > 1 else f"    Y {a:>5}          {name}")
        y += hh
    if plan.floor:
        lines.append(T(f"    Y {plan.old_min_y:>5}          {plan.floor}  (zamiast starego bedrocka)",
                       f"    Y {plan.old_min_y:>5}          {plan.floor}  (replaces the old bedrock)"))
    else:
        lines.append(T(f"    Y {plan.old_min_y:>5}          (stare dno bez zmian)",
                       f"    Y {plan.old_min_y:>5}          (old floor unchanged)"))
    lines.append(T(f"    Y {plan.old_min_y + 1:>5} .. {plan.top_y - 1:>5}  istniejący świat — bez zmian",
                   f"    Y {plan.old_min_y + 1:>5} .. {plan.top_y - 1:>5}  existing world — unchanged"))
    return list(reversed(lines))


def run_raise(plan: Plan, world: str, marker: str, prev_marker: Optional[dict], dv: int) -> None:
    """Tryb 'raise': przesuwa cały świat w górę o plan.delta i wypełnia dół profilem.
    W 100% waniliowe — bez moda i bez datapacka, na zawsze."""
    delta = plan.delta
    if delta <= 0 or delta % 16 != 0:
        raise ToolError(T(f"Suma warstw ({delta}) musi być dodatnią wielokrotnością 16 (np. 240). Popraw wysokości warstw.", f"Layer total ({delta}) must be a positive multiple of 16 (e.g. 240). Fix the layer heights."))
    if plan.fill:
        _errs = validate_fill(plan.below, plan.scatter)
        fill_lo, fill_hi = plan.old_min_y, plan.old_min_y + delta
        for _n, _y1, _y2, _p in plan.scatter:
            if _y2 < fill_lo or _y1 >= fill_hi:
                _errs.append(T(f"Losowe wtręty „{_short(_n)}”: zakres Y {_y1}..{_y2} leży poza nowym dołem ({fill_lo}..{fill_hi - 1}).",
                               f"Random veins “{_short(_n)}”: Y range {_y1}..{_y2} is outside the new bottom ({fill_lo}..{fill_hi - 1})."))
        if _errs:
            raise ToolError(chr(10).join(_errs))
    top = plan.old_min_y + plan.old_height
    stand = plan.old_min_y + 4  # typowa powierzchnia superflat: -60 (1.18+) albo 4 (stare)
    log("")
    log(T(f"TRYB: PODNIESIENIE ŚWIATA o {delta} kratek (bez modów — na stałe).", f"MODE: RAISE THE WORLD by {delta} blocks (no mods — permanent)."))
    log(T(f"Granice wymiaru bez zmian: {plan.old_min_y}..{top - 1}. Wszystko, co stoi, przesuwa się o +{delta} Y.", f"Dimension bounds unchanged: {plan.old_min_y}..{top - 1}. Everything moves up by +{delta} Y."))
    log(T(f"Powierzchnia (typowo Y={stand}) wyląduje na Y={stand + delta}; nad głową zostanie ~{top - (stand + delta)} kratek nieba.", f"The surface (typically Y={stand}) will land at Y={stand + delta}; ~{top - (stand + delta)} blocks of sky left above."))
    if plan.fill:
        log(T("Nowy dół (od dna świata w górę):", "New bottom (from the world floor up):"))
        y = plan.old_min_y
        for name, h in plan.below:
            hh = layer_height(name, h)
            log(f"    Y {y:>5} .. {y + hh - 1:>5}  {name}  ({hh})" if hh > 1 else f"    Y {y:>5}          {name}")
            y += hh
        if plan.floor:
            log(T(f"    Y {plan.old_min_y + delta:>5}          {plan.floor}  (zamiast starego bedrocka)", f"    Y {plan.old_min_y + delta:>5}          {plan.floor}  (replaces the old bedrock)"))
    else:
        log(T("Nowy dół: pustka (void).", "New bottom: void."))
    log("")

    region_dir = overworld_paths(world)["region"]
    files = sorted(f for f in os.listdir(region_dir) if f.endswith(".mca")) if os.path.isdir(region_dir) else []

    # 0) skan sufitu: czy coś wystaje ponad (top - delta)?
    log(T(f"Sprawdzam, czy nic nie stoi powyżej Y={top - delta - 1} (to by wyszło ponad świat)...", f"Checking nothing is built above Y={top - delta - 1} (it would end up above the world)..."))
    bad = scan_ceiling(world, plan)
    if bad:
        for cx, cz, by in bad[:10]:
            log(T(f"  ! bloki na wysokości ~Y={by}..{by + 15} w chunku ({cx},{cz}) (okolice bloku x={cx * 16}, z={cz * 16})", f"  ! blocks at ~Y={by}..{by + 15} in chunk ({cx},{cz}) (near block x={cx * 16}, z={cz * 16})"))
        raise ToolError(T(f"Znalazłem zabudowę w {len(bad)} chunkach powyżej Y={top - delta - 1} — po podniesieniu o {delta} wyszłaby ponad świat. Zmniejsz wysokość podniesienia albo usuń/obniż te bloki.",
                          f"Found builds in {len(bad)} chunks above Y={top - delta - 1} — raising by {delta} would push them above the world. Lower the raise amount or remove/lower those blocks."))
    log(T("  OK — nic nie wystaje.", "  OK — nothing sticks out."))

    if plan.dry_run:
        log(T("=== TRYB PODGLĄDU (dry-run) — nic nie zapisuję ===", "=== PREVIEW MODE (dry-run) — nothing is written ==="))
    elif plan.backup:
        log(T("Robię kopię zapasową świata...", "Creating a world backup..."))
        b = make_backup(world)
        log(T(f"  kopia: {b}", f"  backup: {b}"))

    col = plan.column() if plan.fill else {}
    stats = Stats()

    def write_marker(stage: str) -> None:
        with open(marker, "w", encoding="utf-8") as f:
            json.dump({
                "tool": f"{TOOL_NAME} {TOOL_VERSION}", "date": _dt.datetime.now().isoformat(timespec="seconds"), "stage": stage,
                "mode": "raise", "raised_by": delta, "old_min_y": plan.old_min_y, "new_min_y": plan.old_min_y,
                "new_height": plan.old_height, "below": plan.below, "floor": plan.floor, "fill": plan.fill,
            }, f, indent=2, ensure_ascii=False)

    if not plan.dry_run:
        write_marker("w_trakcie")

    # 1) level.dat: warstwy superflat + spawn + gracz
    level_path = os.path.join(world, "level.dat")
    level = load_level_dat(level_path)
    external_wgs_root: Optional[TCompound] = None
    if plan.family in (FAM_OLD, FAM_F13):
        new_layers = patch_flat_layers_legacy(level, plan, plan.family)
    elif overworld_stem(level) is not None:
        new_layers = patch_flat_layers(level, plan)
    else:
        ext = load_wgs_external(world)  # 26.1+: ustawienia generatora w osobnym pliku
        if ext is not None:
            external_wgs_root, ext_ow = ext
            new_layers = patch_flat_layers_ow(ext_ow, plan)
            if new_layers is not None:
                log(T("world_gen_settings.dat: znaleziono generator w osobnym pliku (26.1+).", "world_gen_settings.dat: generator found in the separate file (26.1+)."))
        else:
            new_layers = None
            log(T("level.dat: brak ustawień generatora — warstw nie ruszam (nowe chunki mogą nie pasować).", "level.dat: no generator settings found — layers untouched (new chunks may not match)."))
    if new_layers is None:
        log(T("level.dat: generator NIE jest superflat — warstw nie ruszam (nowe chunki: inny generator).", "level.dat: generator is NOT superflat — layers untouched (new chunks: another generator)."))
    else:
        log(T("level.dat: nowe warstwy superflat (od dołu): ", "level.dat: new superflat layers (bottom-up): ") + ", ".join(f"{n.split(':', 1)[-1]}x{h}" for n, h in new_layers))
    data = level.get("Data")
    if isinstance(data, TCompound):
        if "SpawnY" in data:
            data["SpawnY"] = TInt(int(data["SpawnY"]) + delta)
            log(T(f"level.dat: SpawnY -> {int(data['SpawnY'])}", f"level.dat: SpawnY -> {int(data['SpawnY'])}"))
        sp = data.get("spawn")  # 26.x: {pos:[I;x,y,z],yaw,pitch,dimension}
        if isinstance(sp, TCompound) and isinstance(sp.get("pos"), TIntArray) and len(sp["pos"]) == 3:
            bump_y(sp, delta)
            log(f"level.dat: spawn.pos -> {list(sp['pos'])}")
        player = data.get("Player")
        if isinstance(player, TCompound):
            bump_y(player, delta)
            log(T("level.dat: pozycja gracza (single-player) przesunięta", "level.dat: single-player position shifted"))
    if not plan.dry_run:
        save_level_dat(level_path, level)
        if external_wgs_root is not None:
            save_wgs_external(world, external_wgs_root)

    # 2) chunki
    log(T(f"Przetwarzam {len(files)} plików region...", f"Processing {len(files)} region files..."))
    t0 = time.time()
    for i, fn in enumerate(files, 1):
        process_region_file(os.path.join(region_dir, fn), plan, stats, col)
        plan.progress(i, len(files), T("przesuwanie chunków", "shifting chunks"))
        if i % 10 == 0 or i == len(files):
            log(f"  {i}/{len(files)}  chunki: {stats.chunks_total}, zmienione: {stats.chunks_patched}  ({time.time() - t0:.0f}s)")
    log(T(f"Chunki: {stats.chunks_total} łącznie, {stats.chunks_patched} przesuniętych, {stats.sections_added} sekcji dodanych, {stats.floor_replaced} bedrocka zamienionego, ostrzeżeń: {stats.warnings}",
          f"Chunks: {stats.chunks_total} total, {stats.chunks_patched} shifted, {stats.sections_added} sections added, {stats.floor_replaced} bedrock replaced, warnings: {stats.warnings}"))

    # 3) entity (osobne pliki region)
    ent_dir = overworld_paths(world)["entities"]
    if os.path.isdir(ent_dir):
        efiles = sorted(f for f in os.listdir(ent_dir) if f.endswith(".mca"))
        n = 0
        for i, fn in enumerate(efiles, 1):
            n += raise_aux_region_file(os.path.join(ent_dir, fn), delta, plan.dry_run)
            plan.progress(i, len(efiles), T("przesuwanie entity", "shifting entities"))
        log(T(f"Entity: {n} chunków entity przesuniętych (itemy, ramki, zwierzęta, wieśniacy...).", f"Entities: {n} entity chunks shifted (items, frames, animals, villagers...)."))

    # 4) POI (łóżka, miejsca pracy wieśniaków, portale...)
    poi_dir = overworld_paths(world)["poi"]
    if os.path.isdir(poi_dir):
        pfiles = sorted(f for f in os.listdir(poi_dir) if f.endswith(".mca"))
        n = 0
        for i, fn in enumerate(pfiles, 1):
            n += raise_poi_region_file(os.path.join(poi_dir, fn), delta, plan.dry_run)
            plan.progress(i, len(pfiles), T("przesuwanie POI", "shifting POI"))
        log(T(f"POI: {n} chunków POI przesuniętych.", f"POI: {n} POI chunks shifted."))

    # 5) gracze (playerdata/*.dat)
    pd_dir = overworld_paths(world)["playerdata"]
    if os.path.isdir(pd_dir):
        n = 0
        for fn in os.listdir(pd_dir):
            if not fn.endswith(".dat"):
                continue
            p = os.path.join(pd_dir, fn)
            try:
                with open(p, "rb") as f:
                    raw = f.read()
                was_gz = True
                try:
                    raw = gzip.decompress(raw)
                except OSError:
                    was_gz = False
                _, root = nbt_load(raw)
                bump_y(root, delta)
                out = nbt_dump("", root)
                if not plan.dry_run:
                    with open(p, "wb") as f:
                        f.write(gzip.compress(out, 6) if was_gz else out)
                n += 1
            except Exception as e:
                log(T(f"  ! {fn}: nie mogę przetworzyć ({e}) — gracz może wpaść pod ziemię, użyj /tp", f"  ! {fn}: cannot process ({e}) — the player may fall underground, use /tp"))
                stats.warnings += 1
        log(T(f"Gracze: {n} plików playerdata przesuniętych.", f"Players: {n} playerdata files shifted."))

    # 6) mapy (chorągiewki/ramki na mapach mają pozycje z Y)
    data_dir = os.path.join(world, "data")
    if os.path.isdir(data_dir):
        n = 0
        # villages*.dat (<=1.13): pole ACY to SUMA Y wszystkich drzwi — nie da się go poprawnie
        # przesunąć jednym dodaniem. Kasujemy plik; serwer odbudowuje wioski z drzwi automatycznie.
        for fn in list(os.listdir(data_dir)):
            if fn.startswith("villages") and fn.endswith(".dat"):
                if not plan.dry_run:
                    os.remove(os.path.join(data_dir, fn))
                log(T(f"Dane świata: usunięto {fn} (wioski odbudują się same po starcie).", f"World data: removed {fn} (villages rebuild automatically on start)."))
        for fn in os.listdir(data_dir):
            is_map = fn.startswith("map_") and fn.endswith(".dat")
            if not is_map and fn != "raids.dat":
                continue
            p = os.path.join(data_dir, fn)
            try:
                with open(p, "rb") as f:
                    raw = f.read()
                was_gz = True
                try:
                    raw = gzip.decompress(raw)
                except OSError:
                    was_gz = False
                _, root = nbt_load(raw)
                bump_y(root, delta)
                out = nbt_dump("", root)
                if not plan.dry_run:
                    with open(p, "wb") as f:
                        f.write(gzip.compress(out, 6) if was_gz else out)
                n += 1
            except Exception:
                pass
        if n:
            log(T(f"Dane świata: {n} plików (mapy/raids) przesuniętych.", f"World data: {n} files (maps/raids) shifted."))

    if not plan.dry_run:
        write_marker("gotowe")

    log("")
    log(T("GOTOWE.", "DONE.") if not plan.dry_run else T("Podgląd zakończony (nic nie zmieniono).", "Preview finished (nothing changed)."))
    log(T("Świat jest w 100% waniliowy — NIE potrzebuje żadnego moda ani datapacka.", "The world is 100% vanilla — it does NOT need any mod or datapack."))
    log(T(f"Po wejściu do gry staniesz na Y={stand + delta} (F3), a w dół wykopiesz się aż do bedrocka na {plan.old_min_y}.", f"In game you will stand at Y={stand + delta} (F3) and can dig down to bedrock at {plan.old_min_y}."))
    log(T("Jeśli coś nie gra: przywróć kopię zapasową z deeper_world_backups.", "If something is wrong: restore the backup from deeper_world_backups."))


def run(plan: Plan) -> None:
    world = os.path.abspath(plan.world)
    log(TOOL_NAME)
    log(T(f"Świat: {world}", f"World: {world}"))
    if world_is_open(world):
        raise ToolError(T("Świat jest otwarty w grze (session.lock zablokowany). Wyjdź ze świata / zamknij Minecrafta i spróbuj ponownie.", "The world is open in the game (session.lock is locked). Leave the world / close Minecraft and try again."))

    marker = os.path.join(world, "substrata.json")
    legacy_marker = os.path.join(world, "deeper_world.json")
    if not os.path.exists(marker) and os.path.exists(legacy_marker):
        marker_read = legacy_marker
    else:
        marker_read = marker
    prev_marker = None
    if os.path.exists(marker_read):
        with open(marker_read, "r", encoding="utf-8") as f:
            prev_marker = json.load(f)
        if not plan.force:
            raise ToolError(T(f"Ten świat był już przetworzony ({prev_marker.get('date')}). Jeśli chcesz uruchomić ponownie (np. NAPRAWA po otwarciu świata bez moda), użyj --force.", f"This world was already processed ({prev_marker.get('date')}). To run again (e.g. REPAIR after opening without the mod), use --force."))

    old_min_y, dv, sampled, gen_type, fam = detect_world(world, plan.new_min_y)
    log(T(f"DataVersion świata: {dv}", f"World DataVersion: {dv}"))
    if plan.mode == "raise":
        pass  # tryb raise działa na każdej wersji — bramki niżej dotyczą tylko "deepen"
    elif dv > MAX_DEEPEN_DATAVERSION and not plan.force:
        raise ToolError(T(f"Świat jest w wersji {version_name_of(dv)} — w 1.21.9+ zmienił się format datapacków, a w 1.21.11+ format dimension_type. Pogłębianie obsługuje wersje 1.18-1.21.8; dla nowszych użyj trybu podniesienia świata (--raise).",
                          f"This world is version {version_name_of(dv)} — 1.21.9+ changed the datapack format and 1.21.11+ the dimension_type format. Deepening supports 1.18-1.21.8; for newer versions use raise mode (--raise)."))
    if plan.mode != "raise" and plan.install_mod and not plan.use_datapack and not (3953 <= dv <= MAX_SUPPORTED_DATAVERSION):
        log(T(f"  UWAGA: mod NeoForge jest przygotowany pod 1.21/1.21.1, a świat to {version_name_of(dv)} — przełączam na datapack (bezpieczniejszy dla tej wersji).",
              f"  NOTE: the NeoForge mod targets 1.21/1.21.1 and this world is {version_name_of(dv)} — switching to a datapack (safer for this version)."))
        plan.install_mod = False
        plan.use_datapack = True
    if plan.mode != "raise" and dv != SUPPORTED_DATAVERSION:
        log(T(f"  UWAGA: wersja świata {version_name_of(dv)} (testowana głównie 1.21.1) — po przeróbce sprawdź w grze.", f"  NOTE: world version {version_name_of(dv)} (mainly tested on 1.21.1) — verify in game after processing."))
    if plan.old_min_y is None:
        plan.old_min_y = old_min_y
    elif plan.old_min_y != old_min_y and sampled:
        raise ToolError(T(f"Podano --old-min-y {plan.old_min_y}, ale chunki wskazują {old_min_y}.", f"--old-min-y {plan.old_min_y} given, but chunks indicate {old_min_y}."))
    log(T(f"Obecne dno świata (min_y): {plan.old_min_y}  (na podstawie {sampled} chunków)", f"Current world bottom (min_y): {plan.old_min_y}  (based on {sampled} chunks)"))
    log(T(f"Wersja świata: {version_name_of(dv)}  |  Generator overworldu: {gen_type or '?'}", f"World version: {version_name_of(dv)}  |  Overworld generator: {gen_type or '?'}"))
    plan.family = fam
    if fam != FAM_MODERN:
        plan.old_height = 256
        if plan.mode != "raise":
            raise ToolError(T(f"Świat jest w wersji {version_name_of(dv)} — pogłębianie w dół (ujemne Y) istnieje dopiero od Minecrafta 1.18. Dla tej wersji użyj trybu podniesienia świata (--raise).",
                              f"This world is version {version_name_of(dv)} — deepening (negative Y) only exists since Minecraft 1.18. Use raise mode (--raise) for this version."))

    if plan.mode == "raise":
        run_raise(plan, world, marker, prev_marker, dv)
        return

    if plan.new_min_y % 16 != 0:
        raise ToolError(T("Nowe min_y musi być wielokrotnością 16 (np. -128, -192, -304).", "New min_y must be a multiple of 16 (e.g. -128, -192, -304)."))
    if plan.repair and plan.old_min_y == plan.new_min_y:
        # świat już pogłębiony; naprawiamy chunki z pustym dołem — potrzebujemy pierwotnego dna z markera
        if not prev_marker or prev_marker.get("new_min_y") != plan.new_min_y:
            raise ToolError(T("Tryb naprawy wymaga pliku deeper_world.json z poprzedniego uruchomienia w folderze świata.", "Repair mode requires the deeper_world.json marker from a previous run in the world folder."))
        plan.old_min_y = int(prev_marker["old_min_y"])
        plan.old_height = int(prev_marker["new_height"]) - (plan.old_min_y - plan.new_min_y)
        log(T(f"TRYB NAPRAWY: pierwotne dno {plan.old_min_y}, docelowe {plan.new_min_y} (z deeper_world.json)", f"REPAIR MODE: original bottom {plan.old_min_y}, target {plan.new_min_y} (from deeper_world.json)"))
    if plan.new_min_y >= plan.old_min_y:
        raise ToolError(T(f"Nowe min_y ({plan.new_min_y}) musi być niższe niż obecne ({plan.old_min_y}). (Świat już pogłębiony? Jeśli był otwarty bez moda i stracił dół — użyj --force --repair.)",
                          f"New min_y ({plan.new_min_y}) must be lower than the current one ({plan.old_min_y}). (World already deepened? If it was opened without the mod and lost its depth — use --force --repair.)"))
    if plan.new_min_y < -2032:
        raise ToolError(T("min_y nie może być niższe niż -2032.", "min_y cannot be lower than -2032."))
    total_below = sum(h for _, h in plan.below)
    if plan.fill and total_below != plan.delta:
        raise ToolError(T(f"Suma warstw pod starym dnem = {total_below}, a musi być dokładnie {plan.delta} (od {plan.new_min_y} do {plan.old_min_y - 1}). Popraw wysokości warstw albo nowe min_y.",
                          f"Layer total below the old floor = {total_below}, but it must be exactly {plan.delta} (from {plan.new_min_y} to {plan.old_min_y - 1}). Fix layer heights or the new min_y."))
    if plan.new_height % 16 != 0:
        raise ToolError(T(f"Nowa wysokość {plan.new_height} nie jest wielokrotnością 16 — sprawdź --old-height.", f"New height {plan.new_height} is not a multiple of 16 — check --old-height."))
    if plan.fill:
        _errs = validate_fill(plan.below, plan.scatter)
        fill_lo, fill_hi = plan.new_min_y, plan.old_min_y
        for _n, _y1, _y2, _p in plan.scatter:
            if _y2 < fill_lo or _y1 >= fill_hi:
                _errs.append(T(f"Losowe wtręty „{_short(_n)}”: zakres Y {_y1}..{_y2} leży poza nowym dołem ({fill_lo}..{fill_hi - 1}).",
                               f"Random veins “{_short(_n)}”: Y range {_y1}..{_y2} is outside the new bottom ({fill_lo}..{fill_hi - 1})."))
        if _errs:
            raise ToolError(chr(10).join(_errs))

    log("")
    log(T(f"Nowe dno: {plan.new_min_y}, wysokość świata: {plan.new_height} (góra bez zmian: {plan.top_y})", f"New bottom: {plan.new_min_y}, world height: {plan.new_height} (top unchanged: {plan.top_y})"))
    if plan.fill:
        log(T("Kolumna (od góry):", "Column (top to bottom):"))
        for line in describe_column(plan):
            log(line)
    else:
        log(T("Pod starym dnem będzie pusto (void).", "Below the old floor there will be void."))
    log("")

    col = plan.column() if plan.fill else {}

    if plan.dry_run:
        log(T("=== TRYB PODGLĄDU (dry-run) — nic nie zapisuję ===", "=== PREVIEW MODE (dry-run) — nothing is written ==="))

    # kopia zapasowa
    if not plan.dry_run and plan.backup:
        log(T("Robię kopię zapasową świata...", "Creating a world backup..."))
        b = make_backup(world)
        log(T(f"  kopia: {b}", f"  backup: {b}"))

    # level.dat
    level_path = os.path.join(world, "level.dat")
    level = load_level_dat(level_path)
    new_layers: Optional[List[Tuple[str, int]]] = None
    already_padded = False
    cur = current_flat_layers(level)
    if cur is not None:
        if prev_marker and prev_marker.get("layers_after") and [tuple(x) for x in prev_marker["layers_after"]] == cur:
            already_padded = True
        else:
            # zabezpieczenie strukturalne: jeśli obecne warstwy zaczynają się dokładnie od naszego profilu
            # (i jest ich więcej niż sam profil), to były już dołożone — nie dokładaj drugi raz
            cur_expanded: List[str] = []
            for n, h in cur:
                cur_expanded.extend([n] * h)
            prof_expanded: List[str] = []
            for n, h in (plan.below if plan.fill else [("minecraft:air", plan.delta)]):
                prof_expanded.extend([n] * h)
            if plan.fill and plan.floor:
                prof_expanded.append(plan.floor)
            if prev_marker and len(cur_expanded) > len(prof_expanded) and cur_expanded[:len(prof_expanded)] == prof_expanded:
                already_padded = True
        if already_padded:
            new_layers = cur
            log(T("level.dat: warstwy superflat są już dołożone (z poprzedniego uruchomienia) — nie ruszam.", "level.dat: superflat layers already extended (previous run) — leaving as is."))
    def write_marker(stage: str, installed: Optional[str]) -> None:
        with open(marker, "w", encoding="utf-8") as f:
            json.dump({
                "tool": f"{TOOL_NAME} {TOOL_VERSION}", "date": _dt.datetime.now().isoformat(timespec="seconds"), "stage": stage,
                "old_min_y": plan.old_min_y, "new_min_y": plan.new_min_y, "new_height": plan.new_height,
                "below": plan.below, "floor": plan.floor, "fill": plan.fill, "installed": installed,
                "layers_after": new_layers,
            }, f, indent=2, ensure_ascii=False)

    if not already_padded:
        new_layers = patch_flat_layers(level, plan)
        if new_layers is None:
            log(T("level.dat: generator NIE jest superflat — pomijam warstwy (nowe chunki generuje inny generator; pod nim będzie pusto).", "level.dat: generator is NOT superflat — skipping layers (new chunks use another generator)."))
        else:
            log("level.dat: nowe warstwy superflat (od dołu): " + ", ".join(f"{n.split(':',1)[-1]}x{h}" for n, h in new_layers))
            if not plan.dry_run:
                # marker NAJPIERW (żeby przerwane uruchomienie nie doprowadziło do podwójnego dołożenia warstw)
                write_marker("w_trakcie", None)
                save_level_dat(level_path, level)
    if not plan.dry_run:
        write_marker("w_trakcie", None)

    # region
    region_dir = overworld_paths(world)["region"]
    stats = Stats()
    if os.path.isdir(region_dir):
        files = sorted(f for f in os.listdir(region_dir) if f.endswith(".mca"))
        log(T(f"Przetwarzam {len(files)} plików region...", f"Processing {len(files)} region files..."))
        t0 = time.time()
        for i, fn in enumerate(files, 1):
            process_region_file(os.path.join(region_dir, fn), plan, stats, col)
            if i % 10 == 0 or i == len(files):
                log(f"  {i}/{len(files)}  chunki: {stats.chunks_total}, zmienione: {stats.chunks_patched}  ({time.time() - t0:.0f}s)")
    else:
        log(T("Brak folderu region — świat bez chunków?", "No region folder — a world without chunks?"))
    log(T(f"Chunki: {stats.chunks_total} łącznie, {stats.chunks_patched} zmienionych, {stats.sections_added} sekcji dodanych, {stats.floor_replaced} bloków bedrocka na dnie zamienionych, {stats.chunks_raw} przepisanych 1:1, {stats.chunks_old_format} w starym formacie, naprawionych (pusty dół): {stats.chunks_repaired}, ostrzeżeń: {stats.warnings}",
          f"Chunks: {stats.chunks_total} total, {stats.chunks_patched} changed, {stats.sections_added} sections added, {stats.floor_replaced} floor bedrock replaced, {stats.chunks_raw} copied 1:1, {stats.chunks_old_format} old-format, repaired (empty bottom): {stats.chunks_repaired}, warnings: {stats.warnings}"))

    # mod / datapack
    out_dir = plan.out_dir or os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "output")
    jar_name = f"deeperworld-{abs(plan.new_min_y)}-1.21.1.jar"
    jar_path = os.path.join(out_dir, jar_name)
    dp_dir = os.path.join(out_dir, "datapack", "deeper_world")
    if not plan.dry_run:
        build_mod_jar(plan, jar_path)
        build_datapack(plan, dp_dir, dv)
    log("")
    log(T(f"Mod NeoForge: {jar_path}", f"NeoForge mod: {jar_path}"))
    log(T(f"Datapack (alternatywa): {dp_dir}", f"Datapack (alternative): {dp_dir}"))

    installed_to = None
    if plan.use_datapack:
        target = os.path.join(world, "datapacks", "deeper_world")
        if not plan.dry_run:
            if os.path.isdir(target):
                shutil.rmtree(target)
            shutil.copytree(dp_dir, target)
        installed_to = target
        log(T(f"Datapack zainstalowany w świecie: {target}", f"Datapack installed in the world: {target}"))
    elif plan.install_mod:
        mods_dir = find_mods_dir(world)
        if mods_dir:
            if not plan.dry_run:
                os.makedirs(mods_dir, exist_ok=True)
                # usuń stare wersje moda
                for f in os.listdir(mods_dir):
                    if f.startswith("deeperworld-") and f.endswith(".jar"):
                        os.remove(os.path.join(mods_dir, f))
                shutil.copy2(jar_path, os.path.join(mods_dir, jar_name))
            installed_to = os.path.join(mods_dir, jar_name)
            log(T(f"Mod skopiowany do: {installed_to}", f"Mod copied to: {installed_to}"))
        else:
            log(T(f"Nie znalazłem folderu 'mods' obok świata ani instancji — skopiuj {jar_name} do folderu mods ręcznie (dla serwera: obok pliku server.jar; dla klienta: w .minecraft lub folderze paczki).",
                  f"Could not find a 'mods' folder next to the world or instance — copy {jar_name} into the mods folder manually (server: next to server.jar; client: in .minecraft or the modpack folder)."))

    if not plan.dry_run:
        write_marker("gotowe", installed_to)

    log("")
    log(T("GOTOWE.", "DONE.") if not plan.dry_run else T("Podgląd zakończony (nic nie zmieniono).", "Preview finished (nothing changed)."))
    log(T("Po uruchomieniu gry sprawdź: F3 -> Y, oraz czy da się postawić blok np. na Y=" + str(plan.new_min_y + 5) + ".", "In game, check F3 -> Y and try placing a block at e.g. Y=" + str(plan.new_min_y + 5) + "."))
    log(T("Jeśli coś nie gra: usuń mod z folderu mods i przywróć kopię zapasową.", "If something is wrong: remove the mod from mods and restore the backup."))


# ----------------------------------------------------------------------------------------------
# CLI / GUI
# ----------------------------------------------------------------------------------------------

DEFAULT_NEW_MIN_Y = -304
DEFAULT_BELOW = "bedrock:1,deepslate:102,stone:100,dirt:37"
DEFAULT_FLOOR = "dirt"


def build_plan_from_args(a) -> Plan:
    mode = "raise" if a.raise_by else "deepen"
    fill = not a.void
    if fill:
        below = parse_layers(a.below)
        total = sum(layer_height(n, h) for n, h in below)
        if mode == "raise" and a.raise_by != total:
            raise ToolError(T(f"--raise {a.raise_by} nie zgadza się z sumą warstw --below ({total}).",
                              f"--raise {a.raise_by} does not match the --below layer total ({total})."))
    else:
        below = [("minecraft:air", a.raise_by)] if mode == "raise" else []
    floor = None if (a.floor.strip().lower() in ("", "keep", "zostaw", "none")) else norm_block(a.floor)
    scatter = []
    for spec in a.scatter:
        parts = spec.rsplit(":", 3)
        if len(parts) != 4:
            raise ToolError(T(f"--scatter: zły format '{spec}' (blok:y1:y2:procent)",
                              f"--scatter: bad format '{spec}' (block:y1:y2:percent)"))
        scatter.append((norm_block(parts[0]), int(parts[1]), int(parts[2]), float(parts[3])))
    sign_lines = [l for l in a.sign_text.split("|")][:4] if a.sign_text else None
    return Plan(world=a.world, old_min_y=a.old_min_y, old_height=a.old_height, new_min_y=a.new_min_y,
                below=below, floor=floor if fill else None, fill=fill, mode=mode,
                relight=a.relight, repair=a.repair, dry_run=a.dry_run,
                install_mod=not a.no_install_mod, use_datapack=a.datapack, force=a.force,
                backup=not a.no_backup, out_dir=a.out or "", scatter=scatter, sign_lines=sign_lines)


def main_cli(argv: List[str]) -> int:
    p = argparse.ArgumentParser(
        description="Substrata — expand a flat Minecraft world downward without touching any builds. "
                    "Works with worlds from 1.8/1.12 up to the newest version, on any loader "
                    "(vanilla / Fabric / Forge / NeoForge).")
    p.add_argument("world", help="world folder (the one containing level.dat)")
    p.add_argument("--raise", dest="raise_by", type=int, default=0, metavar="N",
                   help="RAISE MODE: shift the whole world up by N blocks (multiple of 16, e.g. 240) "
                        "and fill the bottom with --below layers. 100%% vanilla — no mod/datapack, any version.")
    p.add_argument("--new-min-y", type=int, default=DEFAULT_NEW_MIN_Y,
                   help=f"deepen mode: new world bottom, multiple of 16 (default {DEFAULT_NEW_MIN_Y}; MC 1.18-1.21.8)")
    p.add_argument("--old-min-y", type=int, default=None, help="current bottom (auto-detected by default)")
    p.add_argument("--old-height", type=int, default=384, help="current world height (default 384 = -64..320)")
    p.add_argument("--below", default=DEFAULT_BELOW,
                   help="bottom-up layers to add, block:height,... (sum must equal the added depth)")
    p.add_argument("--floor", default=DEFAULT_FLOOR,
                   help="what to replace the old floor bedrock with (default dirt; 'keep' = leave it)")
    p.add_argument("--void", action="store_true", help="do not fill — leave void below the old floor")
    p.add_argument("--relight", action="store_true", help="force light recalculation for all chunks")
    p.add_argument("--repair", action="store_true",
                   help="REPAIR: the world was opened without the mod and lost its depth — refill empty-bottom chunks (use with --force)")
    p.add_argument("--dry-run", action="store_true", help="only show what would happen")
    p.add_argument("--no-install-mod", action="store_true", help="do not copy the mod into the mods folder")
    p.add_argument("--datapack", action="store_true",
                   help="deepen mode: install a world datapack instead of the NeoForge mod (works on every loader)")
    p.add_argument("--no-backup", action="store_true", help="skip the backup (NOT recommended)")
    p.add_argument("--force", action="store_true")
    p.add_argument("--out", default="", help="output folder for the generated mod/datapack")
    p.add_argument("--scatter", action="append", default=[], metavar="BLOCK:Y1:Y2:PCT",
                   help="random veins, e.g. diamond_ore:-250:-200:3 (repeatable)")
    p.add_argument("--sign-text", default="", metavar="L1|L2|L3|L4",
                   help="text for sign layers (up to 4 lines separated by |)")
    p.add_argument("--lang", default="en", choices=["en", "pl"], help="log language (default en)")
    a = p.parse_args(argv)
    set_lang(a.lang)
    # log także do pliku (exe jest okienkowy — bez tego tryb CLI byłby niemy)
    logf = None
    try:
        logf = open(os.path.join(a.world, "substrata_log.txt"), "a", encoding="utf-8")
        logf.write(f"\n===== {_dt.datetime.now().isoformat(timespec='seconds')} args: {argv} =====\n")
    except OSError:
        pass
    global _log_sink
    prev_sink = _log_sink

    def tee(s: str) -> None:
        prev_sink(s)
        if logf:
            logf.write(s + "\n")
            logf.flush()
    _log_sink = tee
    try:
        run(build_plan_from_args(a))
    except ToolError as e:
        log(f"\nBŁĄD: {e}")
        return 2
    finally:
        _log_sink = prev_sink
        if logf:
            logf.close()
    return 0


GEAR_PNG_B64 = "iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAAQMElEQVR4nO1be4xU13n/zuPemVnAYVnYLakfPGzsbqT8k9hpcaW1I4XKUiulbQb7jzhm1wbUOgFsVLV1Vc2uqqaRWhwgcaOFBHBcqTaTtpFayaotxazU0CTuvyE2Nm9qwsIC9b5m7nlVv+/euzu7wO4stjcu9EhXLPee873O9z5nBM37CGLTps36Wl/27Om3RCLMP0238BDzhahSqci+vj7/B93bVhV09BXnTAghMH4hRFAqEnVrvv/P+3cez+fOB12a5mkcOXKEmdVC3FUsliqJkWCcv4UQKI4K5EbtABEdz+feVALIRxDhznoybm1iHFFQ6VvhQvAK32ieh54vRIOdnam6+7BGSqWJEuh+ij8EwjvhkzWNc+djSJrnEYjMjXz72AigUqlIOC/82+QSUS6XoerYbUEiJNefyd+w+zpbIz4imiZR0hzGdO88k7fOGKBqteoa36/v2fZSFBe+bJI63mc+gFwUF5RJ6v9wcN/Ox5uBcyM0fSABdFUqeqCvz/7hhq+tLRRLf+HGxre88v1vHQOBjcQxAb29gUSa0PT0/MmiMeUeDl48TCGsJREegNe/JjGICkH8jIQ4LGR4o8WpN/bt+9th/ogd7u0VjczluB/9ytdWq5bS7npt/K//6cC3Due0fmgC6MoArt+w5X4ZRa9GUdxmkuSiN+6LB1/c+eP0e68rl9fLXBiPbnx2LXnaQJIe0VLfLqQk7xxZO7OZax2RVIqC92S9PUueXiVJB17Z+/zhSaYP+q5Kr2Kantj2oIzUD6M4XmpMMuSNeeTggd1vNisEMSv3sKu+Ps/M6+jfhRCt1hijtIqEkNY688fVfbv25tMf697+OaHFXxHRF8CIs5acs14IgUeEALUPHPunEMI5gSAhyCFDCiFIpbRUWrPgiOj1YMNfvrx/x0/zNeWerRu1iv4+BK+ddUZHURRCuOyt+R0IIaf9xgVQqcjQ2xse637mt4VW/yKEaHMO8VuoEIKXUgqltTCJeV6JaIcX9jkp5GallE6SegDTmaMV3vsJpqWUpPXUCGytJczJhYE5aWAgD2HEcUE4SDL4fhn0110w26M4etZZG7z3wCWJglMqAm1Dwbrff3n/N/9D9PaKmYQgZuIf6jY42CnaV115rVhqebg2NmaEFNHkDHAkSCktrDUX40JxqUnq+OCEEAoMYfewi6VSC7UsWEALFiykKI4ojgtTcCVJnUxiaHR0hMZGR2l8fIy1B1oEYYQQ2GlGcYGSeu2i1tFS52xIZZSllKDIB1NsaYlq42NvDB5fvK69/Ui4ngOdNRHq7OwM1WqfL9/9zCaT1H8itVrinYMqZ+EmRWyt8UqppSapQTvwTcHW47hIre0dtLh1CQtAysnUd7oJRFFEYqGg1iVLyPvAArhy+RJdvnSJkqQGISMaBJPUGBdwpnRM7iFrpVbaJPUhknLTwECfq1Qq4gP5gEoWVsqPP/1bqlj8MdQNHvmqtQjEUgrvIWxBS5cto/aO5RQXCuzQGk1gtpGbABxnUq/T4PlzdPHCBbYIKdlBIspMp50jD8zS1WoPVl964T+bCYmiGYK6urr0wMCALT+xdWNULOyxJmG9m0407LhYLNKdd62khYtuIwgjt+t8zqR9X01/LqRGQWEumB4Zfp9OnzpBtVqN/cc1hBl0FAtTq2+qvrhrb07zh54HlLu37IiiwtYsnOWJDDnnWH1vv2MFE+icZWZBaMqEZNWGrddrNVbxnAnMg4kUikX2DTAV9h/eT8BQSrOAz545yWah1ARqRo/waUx9V3X/7u0feh6QDdlVqcj2CxeKIim+K4jaodoIbSAMKo+dbyQcA4SD6f+5coWuXB6i8fFxFlYIUzUT5gymSqUSLW5to08sXszCgCAxGgUJTYBJZJoA04MrHAxx7e7BZctqA6naN5UNSmpylMtlAamGMf2NSEcdiD0p84Z3HsynjMEUJ+344sVBeuftX9CZ0ydoZGQkZUQpTngaH05+QuA5mIs1WMu+gE0nFQJwABdwAjfnFt57pmlMf4O1tFxuemNlM5PgTBBKyk9s+YyOos0mqWOLJWy8WCzR7XfcNWHrqQAkOefp5IljdOrEcTLGpEzKTG1TO58yOKKyzafCwRqsBQzAAszcZIALOIGbna4QEjSBNtAIWpstjGSzkmKASuxQXMtzKod95t0AwakAUi/tnafjx47SpaGhNLxldpzGbEIjhEMFogae1BT5Hb5lQhS8FjAACzBTAabOEjiBO13KUSkwbUrsmEtVKGebgGQIoeQXp0Y+o1XUlaS7r2CbsHt4+9zhpTvv6NixozQ6MsIM5LuGGI2d1lGs4kIJnDjv/RU8+Bvv8C1TCFYnrAUMwAJMwAYO4AJO4AYN7CeEUKANNIJWDt1ZJfmBBEDlcsqAsJvgpIQgD+cHB9XRsZxVMHd4+BdeemR4eEqoCsF7rSMZRbHwzr7mnOkJwX06KhRX4cHfeIdvmIO5WJMLAbAAE7AbcQE3aAAtqUMmJElMayPtMw3RxPfQ09OzaJhue0dJ1eG9C85Z0fFrn6Rfv/3OieoOKjl0cZBOnTzOf0/G6eB0VFDeu6PB0rZX9u94dSaEj3Zvf0Ro2imlWmMNegZCTeYZhu5asYralrZPwfvfZ0/T+V++h4gTpFTCeXd+Eb1/z759+4ZzHm5IA8rlMn8fDYu7oijuQC0CgAhtra1LWOoMBBlbUqdfnnsvzdQa1B7MO2vfrNVqa8E87LOrq6IzO2X7b3yHOZiLNVjbaA6ADRzAlRVLTANoAU3cXXXWg1bQ3MjDTDvMA8gb29EoglY8RHrsyBEjFi1/Pi60bEnqNeu90wsWLqK777l3ImvDLlwYPM/hK999Zl5rhKjj7v33H6hWv3epmQRlIuEqP7lE3Xbbz4SUq6y1XO3lWnDHnStpWXtHHgb5efedt2l0ZBhCsnGhqJP62O4wfO7Zls7O6OQhsiiKGmucPEUW1MQod299M4riz1qbeOecRI6PMHQtArATuQCiKEZ4Wlc9sPt17PDAQHPZWT63vGHLF6K48JoxCRc+ufO71gacPXOKawallNc6lsYk/1Xdv+v+2XAJJFLIJcpPfXVlKVq0olavpV+CWyGj+E5vkhIJuY2EKCBWwxOvXHU3V3ggBmoJlTz61pHGDNDBoydJ/Y0f7N/1+fLBg6q6fv11S9JrCj1b86XurT+K48LD1iRcDucZ4Zr7Otn5wRFC6KgcTxx/N02R06ypTsHvlFE87k1ymoQ6CbjFQpHGzfDJ6ne/fQK8682b+aDSkNMbZYv+c4UTG67E4rQORyoLoTQ0M+I4nvArYBi5PQST2yX3+RGugngRUwZ//vM59/mzNQIwpJDoJzJjqRY4xlkoFLPZgWlqxE9EhbjY8qccLdIKkh8ZaaKa/hsieg68T/QDhPB1k0DFrQ0OJ1hQjonDO90YkqI4nlLIpIUNpwfpeymltWZck0cfL2S5+ZxGtiYABmCRlEUwliZVnnF+YnFrxm9gmkAb6pI8VCa1cXRM0nQZmk5kTZJo8Jrj0fkfqSVwMwO2xqK8uuS+9phWmjIk5+w4jdYGJ7Zo7oPXWMBYKMalUiVOmTO/1VRvQQgtpnScA/OWyuJXdDL0cRsy/yPTeC4js3/RnbWEZ5YxTVMYklK6pBcU2/N3N0Bbepq8oNgOWI27fw2c1x4hWOYh5WWCN+5NTxdACLIQxTFa0THCF05qiqUWHRdLenrXxyTJlKNtNDMaqzWEA62jkiW5FsvQR5gr99kaARiAlZebebUJnI1+CDQ12j8GaAcP4AU8MW9xLMFrPkf39/fbPXv2oI251xv7ugMePNcJg6AjSRJqWbBwQgDo5CD8TITBtGDAUfgTRPRi+6c+NWcfkK0JgAFYeeM37Q4pxjnpBwTTBPyNYTCpjV0VBr2x4JX/7u/vt7d8IqSbSoVFOCyV+ixZPt2RY2OjE1Vg3q9rbW3jxmXjQAWslPpOufzkA9Vq39xTYaW+AxhTYQbGhQQsz0RBC2jKTpe8VEoKGw6jHP5AqXA5P3zsfvZ3Vaz/FV2XPETes+Y+tkPn0wQI9oc2Fjo5Df7BR3FBorCpJ/VHfvjSC0MQ9KFDJB96iHxfXx8Thd59wzv/xcefbivEhVeV1vc34sz7A/fc+xsc81nlpeKc4J2jb03Fmdjfe2X/8/82/fB2+hC3ejksms3Jy91b9xYKxaeSpGbThFDTvfd18rFX45kfenh5K2xqQyTmYsZ795qQ4mVrkp9GxQXn8N3URpfrKP5c8OExKdU6rEPhhX5Zzjw0a0lbG61YuXrKGSKOz95+60gWAcjGcVHX67XvVvfv2thMDaJnEwBVqymyoPc4555K0/y0/j9//hyfA+S2CMLxf3hktLHyrhAYwVEWwERxYZ2Ucp2zzpl6jc/+hVCLcKjphSeT1Nn7NzIP5hYuWsSwG3oN7HveO3+GaVHQOu8lt82C3tNI+0xDNN0QxVW3M1d+FEeFLtNQmaEsRXma9gWZGT4QRQ8PbaxGTcgGNz6h2hmPWWMFTVEmZ6KPl+88mF+9ek3WOkfrPT1vQPmNMjyvQCNUoKY+0HnH4s/jRTM3RWQzApgA5sJ25/mkAmUZn8zikAIakB93wSNLJWnV6jWssmAg7/JOMsh2DcvgJ7VRfodvE9qUqz1gAWZ+7pg6XcO406V8GwW2b0HjR3JFppx50y9t2PLtQrH0NO744Ag8PRhp4x4B1C8dabYGRoaGLtL5c+9RvV7jdywolLXT4LOOZIkWslaUuh3LP0ltbUuzxgdbEM9FsoPa//Klodzh8h2jem38hR8c2P3V2Tz/DQmAbtKjMdEs97f04WjXTXw8LpuJAMw8LkjEuj8LZ1cNODMQhh2GZ8ZOQSA6ini38p0Ek3gPDZr6pHeEcoeJNVib7zpgAjYznzrOqwbfVIl1P2gFzc0ckYnZmEe6Wn7ymdVKiJ8EIlyRyS4kNTCPm85K4bA0vyKDjlB6RWbJkqauyOTagXGdKzK8FKKWUik35arOJB1SKUC55EL4zer3vnkMafZMUUHMJIBb/pJUtbMzhIO9/rHuZyomST6to2iGa3LxDmOS56RUU67JKa1ZI3D7a2RkeE7X5JTWfE3Oe49rcth1a0zSr0T8dWunXJPLtAF1RxSZJBmSQVQOHep1fE1uhiHoFr8oKWcVQF+fR1gBQAAOFIZwD49IXHSJfQjM4zvSd5gMCPzHvX+3zpN/0BqzN4hwNo4LEsdV6VW3ydDX+KSDw53CXKzBWsAALMAE7PTIO6DNpoEbNIAW0ATacuaZpiYyQkFNjlv6svTNfF2e5usHE12VCs6xRLlny3Nf/qM/C+u7t5r1PdsCP91bDd7hW9ZFLs7XDybkXBdAuvBlc5ByflcXKhkoiPj6M/kb7MNma8JHRBP9yk6GBFF0I9/+z/9qrP1I2pUNUhz13FMQaWeDh3CoG/Ctce5N+btBEcTpQlzSQkicQPM7XB7DDyetsafnmx49X4jQi8e/NoRTtdp43/SfznrnBb41zv3/MQ9DzAeSqePj9fP5/wVUz9jNoJMwLgAAAABJRU5ErkJggg=="  # ikona okna (zębatka)


# --- konfiguracja GUI (język, motyw) ---

def config_path() -> str:
    base = os.path.dirname(os.path.abspath(sys.argv[0]))
    if os.access(base, os.W_OK):
        return os.path.join(base, "substrata_config.json")
    return os.path.join(os.environ.get("APPDATA", os.path.expanduser("~")), "substrata_config.json")


def load_config() -> dict:
    for p in (config_path(), config_path().replace("substrata_config", "deeper_world_config")):
        try:
            with open(p, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            continue
    return {}


def save_config(cfg: dict) -> None:
    try:
        with open(config_path(), "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=2, ensure_ascii=False)
    except OSError:
        pass


THEMES = {
    "dark": dict(BG="#14161c", PANEL="#1c1f27", PANEL2="#232733", EDGE="#2e3342", TXT="#e8eaf0",
                 DIM="#9aa1b5", ACC="#4f8cff", OK="#4ade80", WARN="#fbbf24", ERR="#f87171", LOGBG="#101218"),
    "light": dict(BG="#eef1f6", PANEL="#ffffff", PANEL2="#e7ebf3", EDGE="#c9d0dd", TXT="#1a1d26",
                  DIM="#5a6172", ACC="#2f6fe4", OK="#15803d", WARN="#b45309", ERR="#dc2626", LOGBG="#f7f8fb"),
}

TR = {
    "pl": {
        "subtitle": "Powiększanie płaskiego świata Minecraft — budynki zostają nietknięte",
        "step1": "1.  Folder świata",
        "step1_sub": "Wskaż folder, w którym leży plik  level.dat  (na serwerze to podfolder „world”, "
                     "w kliencie:  .minecraft\\saves\\NazwaŚwiata).",
        "browse": "Wybierz folder…",
        "no_world": "Nie wybrano świata — kliknij „Wybierz folder…”.",
        "not_dir": "✗ To nie jest folder.",
        "no_leveldat": "✗ Brak pliku level.dat w tym folderze.",
        "hint_server": "  Wygląda na folder serwera — wejdź o poziom głębiej i wskaż podfolder „world”.",
        "hint_client": "  Wygląda na folder gry — wejdź do „saves” i wskaż konkretny świat.",
        "checking": "… sprawdzam świat…",
        "world_ok": "✓ Świat OK:  wersja {ver}  ·  dno {min}  ·  {gen}  ·  {n} chunków sprawdzonych",
        "gen_flat": "superflat",
        "gen_other": "generator {g} (nie-superflat: nowe chunki bez dokładanych warstw!)",
        "step2": "2.  Jak powiększyć świat?",
        "card_raise": "⬆  Podnieś świat",
        "card_raise_l1": "Cały świat (budynki, skrzynie, itemy, zwierzęta, wioski) przesuwa się do góry,",
        "card_raise_l2": "a pod spodem pojawia się nowa ziemia do kopania.",
        "card_raise_l3": "• Bez modów i datapacków — świat zostaje w 100% waniliowy, NA ZAWSZE.",
        "card_raise_l4": "• Zmienia się tylko liczba Y na F3 — niczego nie czuć.",
        "card_raise_l5": "• Działa też na starych wersjach (1.12+). Mniej miejsca na budowanie w niebo.",
        "recommended": "ZALECANE",
        "card_deepen": "⬇  Pogłęb w dół",
        "card_deepen_l1": "Świat sięga niżej (np. do -304). Wszystko stoi tam, gdzie stało — Y bez zmian.",
        "card_deepen_l2": "• Pełna wysokość nieba zostaje.",
        "card_deepen_l3": "• Do świata trafia mały datapack (automatycznie) — działa na Vanilla,",
        "card_deepen_l4": "  Fabric, Forge i NeoForge. Tylko Minecraft 1.18 - 1.21.8.",
        "deepen_old": "✗ Pogłębianie w dół wymaga Minecrafta 1.18+ (starsze wersje nie znają ujemnych Y).\n   Dla tej wersji użyj trybu „Podnieś świat”.",
        "carrier": "Nośnik wysokości świata:",
        "carrier_dp": "datapack w świecie (działa wszędzie: Vanilla / Fabric / Forge / NeoForge)",
        "carrier_mod": "mod NeoForge w folderze mods (tylko NeoForge 1.21/1.21.1)",
        "step3": "3.  Ile i czego dołożyć pod ziemię?",
        "step3_sub": "Warstwy od góry (tuż pod obecnym dnem świata) w dół. Na samym dnie zawsze 1 kratka bedrocka.",
        "add_layer": "＋ Dodaj warstwę",
        "col_block": "Blok",
        "col_count": "Ile kratek",
        "bedrock_row": "bedrock  ×1   (zawsze na samym dnie)",
        "sum_bad_input": "✗ Wpisz poprawne liczby warstw.",
        "sum_ok": "Razem w dół: {t} kratek  ✓ (wielokrotność 16)",
        "sum_bad": "Razem w dół: {t} kratek  ✗ musi być wielokrotnością 16 →",
        "fix16": "Dopasuj do 16",
        "plan_raise": "Po podniesieniu: staniesz na Y={surf}, kopiesz w dół aż do bedrocka na Y={bottom}.  Nad głową zostanie ~{head} kratek.",
        "plan_deepen": "Po pogłębieniu: stoisz jak zawsze, kopiesz w dół aż do bedrocka na Y={bottom}.",
        "preview": "🔍  Podgląd (nic nie zmienia)",
        "execute": "▶  WYKONAJ  (najpierw kopia zapasowa)",
        "advanced": "zaawansowane",
        "settings": "⚙ Ustawienia",
        "adv_void": "pustka zamiast warstw (void)",
        "adv_relight": "wymuś przeliczenie światła",
        "adv_force": "uruchom ponownie mimo znacznika (--force)",
        "adv_repair": "naprawa po otwarciu bez moda (--repair)",
        "adv_floor": "stary bedrock zamień na:",
        "confirm_title": "Potwierdź",
        "confirm_raise": "PODNIOSĘ cały świat do góry (najpierw pełna kopia zapasowa).\n\nMinecraft / serwer musi być WYŁĄCZONY.\nKontynuować?",
        "confirm_deepen": "POGŁĘBIĘ świat w dół (najpierw pełna kopia zapasowa).\n\nMinecraft / serwer musi być WYŁĄCZONY.\nKontynuować?",
        "err_no_world": "Najpierw wskaż folder świata (punkt 1).",
        "err_no_leveldat": "W tym folderze nie ma level.dat — wskaż właściwy folder świata (punkt 1).",
        "err_sum": "Suma warstw musi być dodatnią wielokrotnością 16 (punkt 3 — użyj „Dopasuj do 16”).",
        "err_deepen_old": "Pogłębianie w dół wymaga świata w wersji 1.18+ — dla starszych użyj „Podnieś świat”.",
        "welcome1": "Witaj! Trzy kroki:",
        "welcome2": "Wyłącz Minecrafta / zatrzymaj serwer i wskaż folder świata (ten z level.dat).",
        "welcome3": "Wybierz tryb — „Podnieś świat” działa bez modów, na każdej wersji i loaderze (Vanilla/Fabric/Forge/NeoForge).",
        "welcome4": "Kliknij Podgląd (pokaże plan), a potem WYKONAJ. Kopia zapasowa robi się sama.",
        "set_title": "Ustawienia",
        "set_lang": "Język:",
        "set_theme": "Motyw:",
        "theme_dark": "ciemny",
        "theme_light": "jasny",
        "set_note": "Zmiany zastosują się od razu.",
        "set_ok": "Zapisz",
        "set_cancel": "Anuluj",
        "ver_family_old": "format klasyczny (1.8–1.12)",
        "ver_family_f13": "format 1.13–1.15",
        "ver_family_f16": "format 1.16–1.17",
        "ver_family_modern": "format nowoczesny (1.18+)",
        "ver_unknown": "nieznana wersja (DataVersion {dv})",
        "veins": "Losowe wtręty (rudy)",
        "veins_sub": "Np. diamenty rozsiane po kamieniu: blok, zakres wysokości Y i gęstość w %.",
        "add_vein": "＋ Dodaj wtręt",
        "vein_from": "od Y", "vein_to": "do Y", "vein_pct": "gęstość %",
        "sign_btn": "✎ Tekst",
        "sign_title": "Tekst tabliczek",
        "sign_note": "Do 4 linii po 15 znaków — ten tekst dostanie każda tabliczka w tej warstwie.",
        "door_x2": "(drzwi = 2 kratki, razem {n})",
        "valid_bad": "Zabezpieczenie: {msg}",
    },
    "en": {
        "subtitle": "Expand a flat Minecraft world — your builds stay untouched",
        "step1": "1.  World folder",
        "step1_sub": "Pick the folder that contains  level.dat  (on a server it's the \"world\" subfolder, "
                     "on a client:  .minecraft\\saves\\WorldName).",
        "browse": "Browse…",
        "no_world": "No world selected — click \"Browse…\".",
        "not_dir": "✗ Not a folder.",
        "no_leveldat": "✗ No level.dat in this folder.",
        "hint_server": "  Looks like a server folder — go one level deeper and pick the \"world\" subfolder.",
        "hint_client": "  Looks like a game folder — open \"saves\" and pick a world.",
        "checking": "… checking world…",
        "world_ok": "✓ World OK:  version {ver}  ·  bottom {min}  ·  {gen}  ·  {n} chunks sampled",
        "gen_flat": "superflat",
        "gen_other": "generator {g} (not superflat: new chunks won't get the added layers!)",
        "step2": "2.  How to expand the world?",
        "card_raise": "⬆  Raise the world",
        "card_raise_l1": "The whole world (builds, chests, items, animals, villages) moves up,",
        "card_raise_l2": "and new ground to dig appears underneath.",
        "card_raise_l3": "• No mods, no datapacks — the world stays 100% vanilla, FOREVER.",
        "card_raise_l4": "• Only the Y number on F3 changes — you won't feel a thing.",
        "card_raise_l5": "• Works on old versions too (1.12+). Less sky room for building up.",
        "recommended": "RECOMMENDED",
        "card_deepen": "⬇  Deepen downward",
        "card_deepen_l1": "The world reaches lower (e.g. to -304). Everything stays at its Y.",
        "card_deepen_l2": "• Full sky height is kept.",
        "card_deepen_l3": "• A small datapack goes into the world (automatic) — works on Vanilla,",
        "card_deepen_l4": "  Fabric, Forge and NeoForge. Minecraft 1.18 - 1.21.8 only.",
        "deepen_old": "✗ Deepening needs Minecraft 1.18+ (older versions have no negative Y).\n   Use \"Raise the world\" for this version.",
        "carrier": "Height carrier:",
        "carrier_dp": "world datapack (works everywhere: Vanilla / Fabric / Forge / NeoForge)",
        "carrier_mod": "NeoForge mod in the mods folder (NeoForge 1.21/1.21.1 only)",
        "step3": "3.  What to add underground?",
        "step3_sub": "Layers listed top (right under the current floor) to bottom. The very bottom is always 1 bedrock.",
        "add_layer": "＋ Add layer",
        "col_block": "Block",
        "col_count": "Blocks",
        "bedrock_row": "bedrock  ×1   (always at the very bottom)",
        "sum_bad_input": "✗ Enter valid layer numbers.",
        "sum_ok": "Total depth: {t} blocks  ✓ (multiple of 16)",
        "sum_bad": "Total depth: {t} blocks  ✗ must be a multiple of 16 →",
        "fix16": "Round to 16",
        "plan_raise": "After raising: you'll stand at Y={surf}, dig down to bedrock at Y={bottom}.  ~{head} blocks of sky left above.",
        "plan_deepen": "After deepening: you stand where you always did, dig down to bedrock at Y={bottom}.",
        "preview": "🔍  Preview (changes nothing)",
        "execute": "▶  RUN  (backup first)",
        "advanced": "advanced",
        "settings": "⚙ Settings",
        "adv_void": "void instead of layers",
        "adv_relight": "force light recalculation",
        "adv_force": "run again despite marker (--force)",
        "adv_repair": "repair after opening without the mod (--repair)",
        "adv_floor": "replace old bedrock with:",
        "confirm_title": "Confirm",
        "confirm_raise": "I will RAISE the whole world (full backup first).\n\nMinecraft / the server must be CLOSED.\nContinue?",
        "confirm_deepen": "I will DEEPEN the world (full backup first).\n\nMinecraft / the server must be CLOSED.\nContinue?",
        "err_no_world": "Pick the world folder first (step 1).",
        "err_no_leveldat": "No level.dat here — pick the correct world folder (step 1).",
        "err_sum": "Layer total must be a positive multiple of 16 (step 3 — use \"Round to 16\").",
        "err_deepen_old": "Deepening needs a 1.18+ world — use \"Raise the world\" for older ones.",
        "welcome1": "Welcome! Three steps:",
        "welcome2": "Close Minecraft / stop the server and pick the world folder (the one with level.dat).",
        "welcome3": "Choose a mode — \"Raise the world\" needs no mods and works on every version and loader (Vanilla/Fabric/Forge/NeoForge).",
        "welcome4": "Click Preview (shows the plan), then RUN. A backup is made automatically.",
        "set_title": "Settings",
        "set_lang": "Language:",
        "set_theme": "Theme:",
        "theme_dark": "dark",
        "theme_light": "light",
        "set_note": "Changes apply immediately.",
        "set_ok": "Save",
        "set_cancel": "Cancel",
        "ver_family_old": "classic format (1.8–1.12)",
        "ver_family_f13": "1.13–1.15 format",
        "ver_family_f16": "1.16–1.17 format",
        "ver_family_modern": "modern format (1.18+)",
        "ver_unknown": "unknown version (DataVersion {dv})",
        "veins": "Random veins (ores)",
        "veins_sub": "E.g. diamonds scattered in the stone: block, Y range and density in %.",
        "add_vein": "＋ Add vein",
        "vein_from": "from Y", "vein_to": "to Y", "vein_pct": "density %",
        "sign_btn": "✎ Text",
        "sign_title": "Sign text",
        "sign_note": "Up to 4 lines of 15 chars — every sign in this layer gets this text.",
        "door_x2": "(door = 2 blocks, total {n})",
        "valid_bad": "Safety check: {msg}",
    },
}

F_UI = ("Segoe UI", 10)
F_SMALL = ("Segoe UI", 9)
F_H1 = ("Segoe UI Semibold", 16)
F_H2 = ("Segoe UI Semibold", 11)
F_MONO = ("Consolas", 9)


# popularne bloki do wyboru w edytorze warstw (per rodzina formatu)
BLOCKS_B64 = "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"


def all_blocks() -> list:
    import base64
    raw = zlib.decompress(base64.b64decode(BLOCKS_B64)).decode()
    return raw.split("\n")


BLOCK_CHOICES_MODERN = ["dirt", "stone", "deepslate", "cobblestone", "andesite", "diorite", "granite",
                        "tuff", "calcite", "sandstone", "gravel", "sand", "netherrack", "obsidian",
                        "moss_block", "mud", "clay", "terracotta", "basalt", "blackstone"]
BLOCK_CHOICES_LEGACY = ["dirt", "stone", "cobblestone", "sandstone", "gravel", "sand", "netherrack",
                        "obsidian", "clay", "hardened_clay"]
# mapowanie nazw na numeryczne ID (świat ≤1.12)
OLD_BLOCK_IDS = {
    "minecraft:air": (0, 0), "minecraft:stone": (1, 0), "minecraft:grass_block": (2, 0), "minecraft:grass": (2, 0),
    "minecraft:dirt": (3, 0), "minecraft:cobblestone": (4, 0), "minecraft:bedrock": (7, 0),
    "minecraft:sand": (12, 0), "minecraft:gravel": (13, 0), "minecraft:sandstone": (24, 0),
    "minecraft:obsidian": (49, 0), "minecraft:netherrack": (87, 0), "minecraft:clay": (82, 0),
    "minecraft:hardened_clay": (172, 0), "minecraft:terracotta": (172, 0),
    "minecraft:deepslate": (1, 0),  # brak w starych wersjach -> zwykły kamień
    "minecraft:tuff": (1, 0), "minecraft:andesite": (1, 5), "minecraft:diorite": (1, 3), "minecraft:granite": (1, 1),
}


def default_profile_for(fam: str, dv: int) -> List[Tuple[str, int]]:
    """Domyślne warstwy (od góry do dołu, bez końcowego bedrocka) wg rodziny świata."""
    if fam == FAM_MODERN:
        return [("dirt", 37), ("stone", 100), ("deepslate", 102)]
    if fam == FAM_F16 and dv >= 2724:  # 1.17 ma deepslate
        return [("dirt", 27), ("stone", 60), ("deepslate", 40)]
    return [("dirt", 27), ("stone", 100)]


def main_gui() -> int:
    while True:
        result = _gui_once()
        if result != "restart":
            return 0


def _gui_once() -> str:
    import queue as _queue
    import threading
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk

    cfg = load_config()
    lang = cfg.get("lang", "en")
    if lang not in TR:
        lang = "pl"
    theme = cfg.get("theme", "dark")
    if theme not in THEMES:
        theme = "dark"
    L = TR[lang]
    C = THEMES[theme]
    set_lang(lang)  # rdzeń loguje w tym samym języku

    def tr(key: str, **fmt) -> str:
        s = L.get(key, TR["pl"].get(key, key))
        return s.format(**fmt) if fmt else s

    try:  # ostry obraz na ekranach HiDPI
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass

    root = tk.Tk()
    root.title(TOOL_NAME)
    root.geometry(cfg.get("geometry", "1000x820"))
    root.minsize(900, 680)
    root.configure(bg=C["BG"])
    outcome = {"value": "quit"}
    if GEAR_PNG_B64:
        try:
            _icon = tk.PhotoImage(data=GEAR_PNG_B64)
            root.iconphoto(True, _icon)
        except Exception:
            pass

    style = ttk.Style(root)
    style.theme_use("clam")
    style.configure(".", background=C["BG"], foreground=C["TXT"], font=F_UI)
    style.configure("TLabel", background=C["BG"], foreground=C["TXT"])
    style.configure("TButton", background=C["PANEL2"], foreground=C["TXT"], borderwidth=0,
                    focusthickness=0, padding=(12, 6))
    style.map("TButton", background=[("active", C["EDGE"]), ("disabled", C["PANEL"])],
              foreground=[("disabled", C["DIM"])])
    style.configure("Accent.TButton", background=C["ACC"], foreground="#ffffff", font=("Segoe UI Semibold", 10))
    style.map("Accent.TButton", background=[("active", C["ACC"]), ("disabled", C["PANEL2"])],
              foreground=[("disabled", C["DIM"])])
    style.configure("TEntry", fieldbackground=C["PANEL2"], foreground=C["TXT"], bordercolor=C["EDGE"],
                    insertcolor=C["TXT"], padding=5)
    style.configure("TSpinbox", fieldbackground=C["PANEL2"], foreground=C["TXT"], bordercolor=C["EDGE"],
                    insertcolor=C["TXT"], arrowcolor=C["TXT"], padding=3)
    style.configure("TCombobox", fieldbackground=C["PANEL2"], foreground=C["TXT"], bordercolor=C["EDGE"],
                    arrowcolor=C["TXT"], padding=4)
    style.map("TCombobox", fieldbackground=[("readonly", C["PANEL2"])])
    style.configure("TCheckbutton", background=C["PANEL"], foreground=C["TXT"])
    style.map("TCheckbutton", background=[("active", C["PANEL"])])
    style.configure("Bar.Horizontal.TProgressbar", background=C["ACC"], troughcolor=C["PANEL2"],
                    bordercolor=C["PANEL"], lightcolor=C["ACC"], darkcolor=C["ACC"])
    # smukłe, płaskie scrollbary bez strzałek
    style.layout("Slim.Vertical.TScrollbar",
                 [("Vertical.Scrollbar.trough", {"children": [("Vertical.Scrollbar.thumb",
                   {"expand": "1", "sticky": "nswe"})], "sticky": "ns"})])
    style.configure("Slim.Vertical.TScrollbar", background=C["EDGE"], troughcolor=C["BG"],
                    bordercolor=C["BG"], arrowsize=0, width=8, relief="flat")
    style.map("Slim.Vertical.TScrollbar", background=[("active", C["ACC"]), ("pressed", C["ACC"])])
    root.option_add("*TCombobox*Listbox.background", C["PANEL2"])
    root.option_add("*TCombobox*Listbox.foreground", C["TXT"])

    # ---------- przewijalna zawartość ----------
    canvas = tk.Canvas(root, bg=C["BG"], highlightthickness=0)
    vsb = ttk.Scrollbar(root, orient="vertical", command=canvas.yview, style="Slim.Vertical.TScrollbar")
    outer = tk.Frame(canvas, bg=C["BG"])
    outer_id = canvas.create_window((0, 0), window=outer, anchor="nw")
    canvas.configure(yscrollcommand=vsb.set)
    vsb.pack(side="right", fill="y")
    canvas.pack(fill="both", expand=True, padx=(14, 0), pady=10)

    def on_conf(_=None):
        canvas.configure(scrollregion=canvas.bbox("all"))
        canvas.itemconfigure(outer_id, width=canvas.winfo_width() - 8)
    outer.bind("<Configure>", on_conf)
    canvas.bind("<Configure>", on_conf)
    def _on_wheel(e):
        try:
            cls = e.widget.winfo_class()
        except Exception:
            return
        if cls in ("Listbox", "Text", "TCombobox", "TSpinbox", "Spinbox", "Scrollbar", "TScrollbar"):
            return  # te widżety przewijają się same — nie ruszaj całej strony
        canvas.yview_scroll(int(-e.delta / 120), "units")
    canvas.bind_all("<MouseWheel>", _on_wheel)

    # ---------- nagłówek ----------
    head = tk.Frame(outer, bg=C["BG"])
    head.pack(fill="x")
    tk.Label(head, text="⚙", bg=C["BG"], fg=C["ACC"], font=("Segoe UI", 22)).pack(side="left", padx=(0, 8))
    hbox = tk.Frame(head, bg=C["BG"])
    hbox.pack(side="left")
    tk.Label(hbox, text=TOOL_NAME, bg=C["BG"], fg=C["TXT"], font=F_H1).pack(anchor="w")
    tk.Label(hbox, text=tr("subtitle"), bg=C["BG"], fg=C["DIM"], font=F_SMALL).pack(anchor="w")

    def open_settings():
        dlg = tk.Toplevel(root)
        dlg.title(tr("set_title"))
        dlg.configure(bg=C["PANEL"])
        dlg.resizable(False, False)
        dlg.transient(root)
        dlg.grab_set()
        v_lang = tk.StringVar(value=lang)
        v_theme = tk.StringVar(value=theme)
        body = tk.Frame(dlg, bg=C["PANEL"])
        body.pack(padx=18, pady=14)

        def radio_row(r, label, var, options):
            tk.Label(body, text=label, bg=C["PANEL"], fg=C["TXT"], font=F_H2).grid(row=r, column=0, sticky="w", pady=(4, 2))
            fr = tk.Frame(body, bg=C["PANEL"])
            fr.grid(row=r, column=1, sticky="w", padx=(16, 0))
            for val, txt_ in options:
                tk.Radiobutton(fr, text=txt_, value=val, variable=var, bg=C["PANEL"], fg=C["TXT"],
                               selectcolor=C["PANEL2"], activebackground=C["PANEL"], activeforeground=C["TXT"],
                               highlightthickness=0, font=F_UI).pack(side="left", padx=(0, 12))
        radio_row(0, tr("set_lang"), v_lang, [("pl", "Polski"), ("en", "English")])
        radio_row(1, tr("set_theme"), v_theme, [("dark", tr("theme_dark")), ("light", tr("theme_light"))])
        tk.Label(body, text=tr("set_note"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL,
                 wraplength=360, justify="left").grid(row=2, column=0, columnspan=2, sticky="w", pady=(10, 4))
        btns = tk.Frame(body, bg=C["PANEL"])
        btns.grid(row=3, column=0, columnspan=2, sticky="e", pady=(8, 0))

        def do_save():
            cfg["lang"] = v_lang.get()
            cfg["theme"] = v_theme.get()
            cfg["geometry"] = root.winfo_geometry()
            save_config(cfg)
            outcome["value"] = "restart"
            dlg.destroy()
            root.destroy()
        ttk.Button(btns, text=tr("set_cancel"), command=dlg.destroy).pack(side="left", padx=(0, 8))
        ttk.Button(btns, text=tr("set_ok"), style="Accent.TButton", command=do_save).pack(side="left")

    ttk.Button(head, text=tr("settings"), command=open_settings).pack(side="right", padx=(0, 12))

    tut = tk.Frame(outer, bg=C["PANEL"], highlightbackground=C["EDGE"], highlightthickness=1)
    tut.pack(fill="x", pady=(10, 0))
    tut_in = tk.Frame(tut, bg=C["PANEL"])
    tut_in.pack(fill="x", padx=12, pady=8)
    for i, key in enumerate(("welcome2", "welcome3", "welcome4")):
        row_ = tk.Frame(tut_in, bg=C["PANEL"])
        row_.pack(fill="x")
        tk.Label(row_, text=f"{i + 1}.", bg=C["PANEL"], fg=C["ACC"], font=("Segoe UI Semibold", 9)).pack(side="left", padx=(0, 6))
        tk.Label(row_, text=tr(key).strip().lstrip("123. "), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL,
                 anchor="w", justify="left").pack(side="left", fill="x")

    def panel(parent, title=None, subtitle=None):
        p = tk.Frame(parent, bg=C["PANEL"], highlightbackground=C["EDGE"], highlightthickness=1)
        inner = tk.Frame(p, bg=C["PANEL"])
        inner.pack(fill="both", expand=True, padx=12, pady=10)
        if title:
            tk.Label(inner, text=title, bg=C["PANEL"], fg=C["TXT"], font=F_H2).pack(anchor="w")
        if subtitle:
            tk.Label(inner, text=subtitle, bg=C["PANEL"], fg=C["DIM"], font=F_SMALL, justify="left").pack(anchor="w", pady=(1, 4))
        return p, inner

    # ---------- 1. świat ----------
    p1, i1 = panel(outer, tr("step1"), tr("step1_sub"))
    p1.pack(fill="x", pady=(10, 0))
    wrow = tk.Frame(i1, bg=C["PANEL"])
    wrow.pack(fill="x", pady=(4, 2))
    v_world = tk.StringVar(value=cfg.get("last_world", ""))
    e_world = ttk.Entry(wrow, textvariable=v_world, font=F_UI)
    e_world.pack(side="left", fill="x", expand=True, ipady=2)
    lbl_status = tk.Label(i1, text=tr("no_world"), bg=C["PANEL"], fg=C["DIM"],
                          font=F_SMALL, justify="left", anchor="w")
    lbl_status.pack(fill="x", pady=(4, 0))

    world_info = {"ok": False, "old_min": -64, "flat": True, "dv": SUPPORTED_DATAVERSION,
                  "fam": FAM_MODERN, "height": 384}

    def fam_label(fam: str) -> str:
        return tr({"old": "ver_family_old", "f13": "ver_family_f13",
                   "f16": "ver_family_f16", "modern": "ver_family_modern"}[fam])

    def validate_world(*_):
        path = v_world.get().strip().strip('"')
        world_info["ok"] = False
        if not path:
            lbl_status.config(text=tr("no_world"), fg=C["DIM"])
            return
        if not os.path.isdir(path):
            lbl_status.config(text=tr("not_dir"), fg=C["ERR"])
            return
        if not os.path.isfile(os.path.join(path, "level.dat")):
            hint = ""
            if os.path.isfile(os.path.join(path, "server.properties")) or os.path.isdir(os.path.join(path, "world")):
                hint = tr("hint_server")
            elif os.path.isdir(os.path.join(path, "saves")):
                hint = tr("hint_client")
            lbl_status.config(text=tr("no_leveldat") + hint, fg=C["ERR"])
            return
        lbl_status.config(text=tr("checking"), fg=C["DIM"])

        def bg():
            try:
                old_min, dv, sampled, gen, fam = detect_world(path)
                flat = (gen == "minecraft:flat")
                gtxt = tr("gen_flat") if flat else tr("gen_other", g=gen or "?")
                ver = f"{version_name_of(dv)} — {fam_label(fam)}"
                msg = tr("world_ok", ver=ver, min=old_min, gen=gtxt, n=sampled)
                prev_fam = world_info.get("fam")
                world_info.update(ok=True, old_min=old_min, flat=flat, dv=dv, fam=fam,
                                  height=384 if fam == FAM_MODERN else 256)
                def apply():
                    lbl_status.config(text=msg, fg=C["OK"] if flat else C["WARN"])
                    if prev_fam != fam or not layer_rows:
                        set_profile(default_profile_for(fam, dv))
                    refresh_mode()
                root.after(0, apply)
            except (ToolError, Exception) as e:  # noqa: BLE001
                root.after(0, lambda e=e: lbl_status.config(text=f"✗ {e}", fg=C["ERR"]))
        threading.Thread(target=bg, daemon=True).start()

    def browse():
        start_dir = os.path.join(os.environ.get("APPDATA", ""), ".minecraft", "saves")
        if not os.path.isdir(start_dir):
            start_dir = os.path.expanduser("~")
        p = filedialog.askdirectory(title=tr("step1"), initialdir=start_dir)
        if p:
            v_world.set(os.path.normpath(p))
            validate_world()

    ttk.Button(wrow, text=tr("browse"), command=browse).pack(side="left", padx=(8, 0))
    e_world.bind("<FocusOut>", validate_world)
    e_world.bind("<Return>", validate_world)

    # ---------- 2. tryb ----------
    p2, i2 = panel(outer, tr("step2"))
    p2.pack(fill="x", pady=(10, 0))
    v_mode = tk.StringVar(value="raise")
    cards = tk.Frame(i2, bg=C["PANEL"])
    cards.pack(fill="x", pady=(6, 2))
    cards.columnconfigure(0, weight=1, uniform="c")
    cards.columnconfigure(1, weight=1, uniform="c")

    def make_card(col, value, title, lines, badge=None):
        card = tk.Frame(cards, bg=C["PANEL2"], highlightbackground=C["EDGE"], highlightthickness=2, cursor="hand2")
        card.grid(row=0, column=col, sticky="nsew", padx=(0 if col == 0 else 8, 8 if col == 0 else 0))
        inner = tk.Frame(card, bg=C["PANEL2"])
        inner.pack(fill="both", expand=True, padx=12, pady=10)
        trow = tk.Frame(inner, bg=C["PANEL2"])
        trow.pack(fill="x")
        tk.Label(trow, text=title, bg=C["PANEL2"], fg=C["TXT"], font=F_H2).pack(side="left")
        if badge:
            tk.Label(trow, text=" " + badge + " ", bg=C["OK"], fg="#10131a", font=("Segoe UI Semibold", 8)).pack(side="right")
        for ln in lines:
            tk.Label(inner, text=ln, bg=C["PANEL2"], fg=C["DIM"], font=F_SMALL, justify="left", anchor="w",
                     wraplength=390).pack(fill="x", pady=(2, 0))

        def select(_=None):
            if value == "deepen" and world_info["ok"] and world_info["fam"] != FAM_MODERN:
                return  # zablokowane dla starych wersji
            v_mode.set(value)
            refresh_mode()
        for w in [card, inner, trow] + list(inner.winfo_children()) + list(trow.winfo_children()):
            w.bind("<Button-1>", select)
        return card

    card_raise = make_card(0, "raise", tr("card_raise"),
                           [tr("card_raise_l1"), tr("card_raise_l2"), tr("card_raise_l3"),
                            tr("card_raise_l4"), tr("card_raise_l5")], badge=tr("recommended"))
    card_deepen = make_card(1, "deepen", tr("card_deepen"),
                            [tr("card_deepen_l1"), tr("card_deepen_l2"), tr("card_deepen_l3"), tr("card_deepen_l4")])
    lbl_deepen_block = tk.Label(i2, text=tr("deepen_old"), bg=C["PANEL"], fg=C["WARN"],
                                font=F_SMALL, justify="left", anchor="w")


    def refresh_mode():
        legacy = world_info["ok"] and world_info["fam"] != FAM_MODERN
        if legacy and v_mode.get() == "deepen":
            v_mode.set("raise")
        card_raise.config(highlightbackground=C["ACC"] if v_mode.get() == "raise" else C["EDGE"])
        card_deepen.config(highlightbackground=C["ACC"] if v_mode.get() == "deepen" else C["EDGE"])
        if legacy:
            lbl_deepen_block.pack(fill="x", pady=(6, 0))
        else:
            lbl_deepen_block.forget()
        refresh_summary()

    # ---------- 3. warstwy (dynamiczny edytor) ----------
    p3, i3 = panel(outer, tr("step3"), tr("step3_sub"))
    p3.pack(fill="x", pady=(10, 0))
    hdr = tk.Frame(i3, bg=C["PANEL"])
    hdr.pack(fill="x", pady=(6, 0))
    tk.Label(hdr, text=tr("col_block"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL, width=24, anchor="w").pack(side="left")
    tk.Label(hdr, text=tr("col_count"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(side="left", padx=(6, 0))
    rows_frame = tk.Frame(i3, bg=C["PANEL"])
    rows_frame.pack(fill="x")
    layer_rows: List[dict] = []

    _all_blocks = all_blocks()

    def block_choices() -> List[str]:
        if world_info["ok"] and world_info["fam"] == FAM_OLD:
            base = sorted({k.removeprefix("minecraft:") for k in OLD_IDS} - {"air", "grass", "terracotta", "tuff", "calcite", "deepslate"})
            return base + ["oak_door", "oak_sign"]
        if world_info["ok"] and world_info["fam"] in (FAM_F13, FAM_F16) and world_info["dv"] < 2724:
            return BLOCK_CHOICES_LEGACY + ["oak_door", "oak_sign"]
        return _all_blocks

    def attach_autocomplete(cb, choices_fn):
        def show_popdown():
            try:
                cb.tk.call("ttk::combobox::Post", cb)   # otwórz listę podpowiedzi bez zabierania focusu
            except tk.TclError:
                pass

        def hide_popdown():
            try:
                cb.tk.call("ttk::combobox::Unpost", cb)
            except tk.TclError:
                pass

        def on_key(e):
            if e.keysym in ("Up", "Down", "Return", "Escape", "Left", "Right", "Tab"):
                return
            typed = cb.get().strip().lower()
            base = choices_fn()
            matches = [b for b in base if typed in b][:400] if typed else base
            cb["values"] = matches
            if typed and matches:
                show_popdown()
                cb.icursor("end")   # kursor zostaje na końcu wpisywanego tekstu
            elif not matches:
                hide_popdown()
            refresh_summary()
        cb.bind("<KeyRelease>", on_key)
        cb.bind("<<ComboboxSelected>>", lambda e: refresh_summary())

    sign_state = {"lines": ["", "", "", ""]}

    def open_sign_dialog():
        dlg = tk.Toplevel(root)
        dlg.title(tr("sign_title"))
        dlg.configure(bg=C["PANEL"])
        dlg.resizable(False, False)
        dlg.transient(root)
        dlg.grab_set()
        body = tk.Frame(dlg, bg=C["PANEL"])
        body.pack(padx=16, pady=12)
        tk.Label(body, text=tr("sign_note"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL,
                 wraplength=340, justify="left").grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
        line_vars = []
        for i in range(4):
            v = tk.StringVar(value=sign_state["lines"][i])
            e = ttk.Entry(body, textvariable=v, width=20, font=("Consolas", 11), justify="center")
            e.grid(row=1 + i, column=0, pady=2, sticky="w")
            line_vars.append(v)
        cv = tk.Canvas(body, width=210, height=170, bg=C["PANEL"], highlightthickness=0)
        cv.grid(row=1, column=1, rowspan=4, padx=(16, 0))

        def draw(*_):
            cv.delete("all")
            # kształt tabliczki: deska + nóżka, czarne obramówki
            cv.create_rectangle(15, 15, 195, 115, fill="#b98a52", outline="#111111", width=3)
            cv.create_rectangle(97, 115, 113, 165, fill="#8a6437", outline="#111111", width=3)
            for i, v in enumerate(line_vars):
                txt_ = v.get()[:15]
                cv.create_text(105, 32 + i * 22, text=txt_, font=("Consolas", 11, "bold"), fill="#101010")
        for v in line_vars:
            v.trace_add("write", draw)
        draw()

        def save():
            sign_state["lines"] = [v.get()[:15] for v in line_vars]
            dlg.destroy()
        btns = tk.Frame(body, bg=C["PANEL"])
        btns.grid(row=5, column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(btns, text=tr("set_cancel"), command=dlg.destroy).pack(side="left", padx=(0, 8))
        ttk.Button(btns, text=tr("set_ok"), style="Accent.TButton", command=save).pack(side="left")

    def add_row(block: str = "stone", count: int = 16):
        fr = tk.Frame(rows_frame, bg=C["PANEL"])
        v_block = tk.StringVar(value=block)
        v_count = tk.IntVar(value=count)
        cb = ttk.Combobox(fr, textvariable=v_block, values=block_choices(), width=26, font=F_UI, height=12)
        cb.pack(side="left")
        attach_autocomplete(cb, block_choices)
        sp = ttk.Spinbox(fr, from_=1, to=1900, textvariable=v_count, width=7, font=F_UI,
                         command=lambda: refresh_summary())
        sp.pack(side="left", padx=(8, 0))
        sp.bind("<KeyRelease>", lambda e: refresh_summary())
        lbl_extra = tk.Label(fr, text="", bg=C["PANEL"], fg=C["DIM"], font=F_SMALL)
        lbl_extra.pack(side="left", padx=(8, 0))
        btn_sign = ttk.Button(fr, text=tr("sign_btn"), command=open_sign_dialog)
        row = {"frame": fr, "block": v_block, "count": v_count, "extra": lbl_extra, "sign_btn": btn_sign}

        def remove():
            if len(layer_rows) <= 1:
                return
            layer_rows.remove(row)
            fr.destroy()
            refresh_summary()
        btn_x = tk.Label(fr, text="✕", bg=C["PANEL"], fg=C["ERR"], font=F_UI, cursor="hand2")
        btn_x.pack(side="left", padx=(10, 0))
        btn_x.bind("<Button-1>", lambda e: remove())
        layer_rows.append(row)
        fr.pack(fill="x", pady=2)  # rows_frame jest nad wierszem bedrocka, kolejność zawsze dobra
        refresh_summary()

    bedrock_row_frame = None  # ustawiane niżej

    def set_profile(profile: List[Tuple[str, int]]):
        for r in list(layer_rows):
            r["frame"].destroy()
        layer_rows.clear()
        for name, h in profile:
            add_row(name, h)

    footer = tk.Frame(i3, bg=C["PANEL"])
    footer.pack(fill="x", pady=(4, 0))
    bedrock_row_frame = tk.Frame(footer, bg=C["PANEL"])
    bedrock_row_frame.pack(fill="x")
    tk.Label(bedrock_row_frame, text="🪨  " + tr("bedrock_row"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(side="left")
    btn_add = ttk.Button(footer, text=tr("add_layer"), command=lambda: add_row("stone", 16))
    btn_add.pack(anchor="w", pady=(6, 0))

    # --- losowe wtręty (rudy) ---
    veins_hdr = tk.Frame(i3, bg=C["PANEL"])
    veins_hdr.pack(fill="x", pady=(12, 0))
    tk.Label(veins_hdr, text=tr("veins"), bg=C["PANEL"], fg=C["TXT"], font=F_H2).pack(anchor="w")
    tk.Label(veins_hdr, text=tr("veins_sub"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(anchor="w")
    veins_frame = tk.Frame(i3, bg=C["PANEL"])
    veins_frame.pack(fill="x")
    vein_rows: List[dict] = []

    def add_vein(block: str = "diamond_ore", y1: int = 0, y2: int = 0, pct: float = 3.0):
        if not (y1 or y2):
            old_min = world_info["old_min"]
            t = max(layer_total(), 16)
            y1, y2 = old_min + max(0, t // 3), old_min + max(1, t * 2 // 3)
        fr = tk.Frame(veins_frame, bg=C["PANEL"])
        v_block = tk.StringVar(value=block)
        v_y1 = tk.IntVar(value=y1)
        v_y2 = tk.IntVar(value=y2)
        v_pct = tk.DoubleVar(value=pct)
        cb = ttk.Combobox(fr, textvariable=v_block, values=block_choices(), width=22, font=F_UI, height=12)
        cb.pack(side="left")
        attach_autocomplete(cb, block_choices)
        for lbl_key, var, w in ((tr("vein_from"), v_y1, 6), (tr("vein_to"), v_y2, 6), (tr("vein_pct"), v_pct, 6)):
            tk.Label(fr, text=lbl_key, bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(side="left", padx=(8, 2))
            spv = ttk.Spinbox(fr, from_=-2032, to=2031, increment=1, textvariable=var, width=w, font=F_UI,
                              command=lambda: refresh_summary())
            spv.pack(side="left")
            spv.bind("<KeyRelease>", lambda e: refresh_summary())
        row = {"frame": fr, "block": v_block, "y1": v_y1, "y2": v_y2, "pct": v_pct}

        def remove():
            vein_rows.remove(row)
            fr.destroy()
            refresh_summary()
        btn_x = tk.Label(fr, text="✕", bg=C["PANEL"], fg=C["ERR"], font=F_UI, cursor="hand2")
        btn_x.pack(side="left", padx=(10, 0))
        btn_x.bind("<Button-1>", lambda e: remove())
        vein_rows.append(row)
        fr.pack(fill="x", pady=2)
        refresh_summary()

    ttk.Button(i3, text=tr("add_vein"), command=lambda: add_vein()).pack(anchor="w", pady=(4, 0))

    def gui_scatter() -> List[Tuple[str, int, int, float]]:
        out = []
        for r in vein_rows:
            try:
                out.append((norm_block(r["block"].get()), int(r["y1"].get()), int(r["y2"].get()),
                            float(r["pct"].get())))
            except Exception:
                pass
        return out

    sumrow = tk.Frame(i3, bg=C["PANEL"])
    sumrow.pack(fill="x", pady=(8, 0))
    lbl_sum = tk.Label(sumrow, text="", bg=C["PANEL"], fg=C["TXT"], font=F_SMALL, justify="left", anchor="w")
    lbl_sum.pack(side="left")
    btn_fix = ttk.Button(sumrow, text=tr("fix16"), command=lambda: fix_sum())
    lbl_plan = tk.Label(i3, text="", bg=C["PANEL"], fg=C["DIM"], font=F_SMALL, justify="left", anchor="w")
    lbl_plan.pack(fill="x", pady=(4, 0))
    lbl_valid = tk.Label(i3, text="", bg=C["PANEL"], fg=C["ERR"], font=F_SMALL, justify="left", anchor="w",
                         wraplength=880)
    lbl_valid.pack(fill="x", pady=(2, 0))

    def gui_below() -> List[Tuple[str, int]]:
        out = [("minecraft:bedrock", 1)]
        for r in reversed(layer_rows):
            try:
                out.append((norm_block(r["block"].get()), int(r["count"].get())))
            except Exception:
                return []
        return out

    def layer_total() -> int:
        try:
            t = sum(layer_height(r["block"].get(), int(r["count"].get())) for r in layer_rows) + 1
            return t if all(int(r["count"].get()) > 0 for r in layer_rows) else -1
        except Exception:
            return -1

    def fix_sum():
        t = layer_total()
        if t > 0 and layer_rows:
            need = (16 - t % 16) % 16
            solid = [r for r in layer_rows if not is_door(r["block"].get())]
            biggest = max(solid or layer_rows, key=lambda r: int(r["count"].get()))
            biggest["count"].set(int(biggest["count"].get()) + need)
            refresh_summary()

    def refresh_summary():
        t = layer_total()
        ok = t > 0 and t % 16 == 0
        if t <= 0:
            lbl_sum.config(text=tr("sum_bad_input"), fg=C["ERR"])
            btn_fix.pack_forget()
        elif ok:
            lbl_sum.config(text=tr("sum_ok", t=t), fg=C["OK"])
            btn_fix.pack_forget()
        else:
            lbl_sum.config(text=tr("sum_bad", t=t), fg=C["ERR"])
            btn_fix.pack(side="left", padx=(8, 0))
        old_min = world_info["old_min"]
        height = world_info["height"]
        if ok:
            stand = old_min + 4  # -60 (nowe światy) albo 4 (stare)
            if v_mode.get() == "raise":
                lbl_plan.config(text=tr("plan_raise", surf=stand + t, bottom=old_min,
                                        head=old_min + height - (stand + t)))
            else:
                lbl_plan.config(text=tr("plan_deepen", bottom=old_min - t))
        else:
            lbl_plan.config(text="")
        # opisy wierszy (drzwi ×2, tabliczka ✎) + walidacja podparcia
        for r in layer_rows:
            name = r["block"].get()
            if is_door(name):
                try:
                    r["extra"].config(text=tr("door_x2", n=2 * int(r["count"].get())))
                except Exception:
                    r["extra"].config(text=tr("door_x2", n="?"))
            else:
                r["extra"].config(text="")
            if is_standing_sign(norm_block(name)) if name.strip() else False:
                r["sign_btn"].pack(side="left", padx=(8, 0))
            else:
                r["sign_btn"].pack_forget()
        set_lang(lang)
        errs = validate_fill(gui_below(), gui_scatter()) if layer_rows else []
        if errs:
            lbl_valid.config(text=tr("valid_bad", msg="  |  ".join(errs[:2])), fg=C["ERR"])
            b_run.configure(state="disabled")
        else:
            lbl_valid.config(text="")
            b_run.configure(state="normal")

    # ---------- 4. akcje + postęp ----------
    p4, i4 = panel(outer)
    p4.pack(fill="x", pady=(10, 0))
    arow = tk.Frame(i4, bg=C["PANEL"])
    arow.pack(fill="x")
    b_dry = ttk.Button(arow, text=tr("preview"))
    b_dry.pack(side="left")
    b_run = ttk.Button(arow, text=tr("execute"), style="Accent.TButton")
    b_run.pack(side="left", padx=(10, 0))
    v_adv = tk.BooleanVar(value=False)

    adv = tk.Frame(i4, bg=C["PANEL"], highlightbackground=C["EDGE"], highlightthickness=1)
    adv_in = tk.Frame(adv, bg=C["PANEL"])
    adv_in.pack(fill="x", padx=10, pady=8)
    v_void = tk.BooleanVar(value=False)
    v_relight = tk.BooleanVar(value=False)
    v_force = tk.BooleanVar(value=False)
    v_repair = tk.BooleanVar(value=False)
    v_floor = tk.StringVar(value=DEFAULT_FLOOR)
    for txt_, var in ((tr("adv_void"), v_void), (tr("adv_relight"), v_relight),
                      (tr("adv_force"), v_force), (tr("adv_repair"), v_repair)):
        ttk.Checkbutton(adv_in, text=txt_, variable=var).pack(side="left", padx=(0, 14))
    tk.Label(adv_in, text=tr("adv_floor"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(side="left")
    ttk.Entry(adv_in, textvariable=v_floor, width=10, font=F_SMALL).pack(side="left", padx=(4, 0))

    def toggle_adv():
        if v_adv.get():
            adv.pack(fill="x", pady=(8, 0))
        else:
            adv.forget()
    ttk.Checkbutton(arow, text=tr("advanced"), variable=v_adv, command=toggle_adv).pack(side="right")

    bar = ttk.Progressbar(i4, style="Bar.Horizontal.TProgressbar", mode="determinate", maximum=100)
    bar.pack(fill="x", pady=(10, 2))
    lbl_prog = tk.Label(i4, text="", bg=C["PANEL"], fg=C["DIM"], font=F_SMALL, anchor="w")
    lbl_prog.pack(fill="x")

    # ---------- log ----------
    p5 = tk.Frame(outer, bg=C["PANEL"], highlightbackground=C["EDGE"], highlightthickness=1)
    p5.pack(fill="both", expand=True, pady=(10, 0))
    txt = tk.Text(p5, wrap="word", bg=C["LOGBG"], fg=C["TXT"], insertbackground=C["TXT"], relief="flat",
                  font=F_MONO, padx=10, pady=8, height=12)
    sb = ttk.Scrollbar(p5, command=txt.yview, style="Slim.Vertical.TScrollbar")
    sb.pack(side="right", fill="y")
    txt.pack(fill="both", expand=True)
    txt.configure(yscrollcommand=sb.set, state="disabled")
    txt.tag_configure("ok", foreground=C["OK"])
    txt.tag_configure("err", foreground=C["ERR"])
    txt.tag_configure("warn", foreground=C["WARN"])
    txt.tag_configure("dim", foreground=C["DIM"])

    logq: "_queue.Queue[Tuple[str, str]]" = _queue.Queue()

    def gui_log(s: str) -> None:
        tag = ""
        ss = s.strip()
        if ss.startswith(("BŁĄD", "✗", "!")) or "BŁĄD" in ss:
            tag = "err"
        elif ss.startswith(("GOTOWE", "✓")) or "GOTOWE" in ss:
            tag = "ok"
        elif ss.startswith(("UWAGA", "  !")):
            tag = "warn"
        elif ss.startswith("  "):
            tag = "dim"
        logq.put((s, tag))

    def drain_log():
        try:
            while True:
                s, tag = logq.get_nowait()
                txt.configure(state="normal")
                txt.insert("end", s + "\n", tag or ())
                txt.see("end")
                txt.configure(state="disabled")
        except _queue.Empty:
            pass
        except tk.TclError:
            return
        try:
            root.after(120, drain_log)
        except tk.TclError:
            pass

    global _log_sink
    _log_sink = gui_log
    drain_log()

    def on_progress(cur: int, total: int, label: str) -> None:
        pct = int(cur * 100 / max(total, 1))
        root.after(0, lambda: (bar.config(value=pct), lbl_prog.config(text=f"{label}…  {cur}/{total}")))

    # ---------- start ----------
    def make_plan(dry: bool) -> Optional[Plan]:
        try:
            path = v_world.get().strip().strip('"')
            if not path:
                raise ToolError(tr("err_no_world"))
            if not os.path.isfile(os.path.join(path, "level.dat")):
                raise ToolError(tr("err_no_leveldat"))
            t = layer_total()
            if t <= 0 or t % 16 != 0:
                raise ToolError(tr("err_sum"))
            mode = v_mode.get()
            if mode == "deepen" and world_info["ok"] and world_info["fam"] != FAM_MODERN:
                raise ToolError(tr("err_deepen_old"))
            fill = not v_void.get()
            below = [(n, h) for n, h in gui_below() if h > 0]
            errs = validate_fill(below, gui_scatter())
            if errs:
                raise ToolError(chr(10).join(errs))
            if not fill:
                below = [("minecraft:air", t)] if mode == "raise" else []
            floor_s = v_floor.get().strip().lower()
            floor = None if floor_s in ("", "keep", "zostaw", "none") else norm_block(floor_s)
            old_min = world_info["old_min"]
            cfg["last_world"] = path
            cfg["geometry"] = root.winfo_geometry()
            save_config(cfg)
            return Plan(world=path, old_min_y=None, old_height=world_info["height"],
                        new_min_y=(old_min if mode == "raise" else old_min - t),
                        below=below, floor=floor if fill else None, fill=fill, mode=mode,
                        dry_run=dry, install_mod=False,
                        use_datapack=True,  # datapack działa na każdym loaderze
                        scatter=gui_scatter(),
                        sign_lines=(sign_state["lines"] if any(sign_state["lines"]) else None),
                        force=v_force.get(), repair=v_repair.get(), relight=v_relight.get(),
                        out_dir=os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "output"),
                        progress_cb=on_progress)
        except (ToolError, ValueError) as e:
            messagebox.showerror(TOOL_NAME, str(e))
            return None

    def start(dry: bool):
        plan = make_plan(dry)
        if plan is None:
            return
        if not dry:
            msg = tr("confirm_raise") if plan.mode == "raise" else tr("confirm_deepen")
            if not messagebox.askyesno(tr("confirm_title"), msg):
                return
        txt.configure(state="normal")
        txt.delete("1.0", "end")
        txt.configure(state="disabled")
        bar.config(value=0)
        for b in (b_dry, b_run):
            b.configure(state="disabled")

        def worker():
            try:
                run(plan)
            except ToolError as e:
                gui_log(f"\nBŁĄD: {e}")
            except Exception:  # pragma: no cover
                import traceback
                gui_log("\nNIEOCZEKIWANY BŁĄD:\n" + traceback.format_exc())
            finally:
                root.after(0, lambda: ([b.configure(state="normal") for b in (b_dry, b_run)],
                                       lbl_prog.config(text="")))

        threading.Thread(target=worker, daemon=True).start()

    b_dry.configure(command=lambda: start(True))
    b_run.configure(command=lambda: start(False))

    set_profile(default_profile_for(FAM_MODERN, SUPPORTED_DATAVERSION))
    refresh_mode()
    refresh_summary()
    if v_world.get().strip():
        validate_world()
    root.mainloop()
    return outcome["value"]



if __name__ == "__main__":
    # pythonw.exe (uruchomienie bez konsoli): stdout/stderr są None — każdy print/traceback
    # zabiłby proces. Podstaw bezpieczne ujścia.
    if sys.stdout is None:
        sys.stdout = open(os.devnull, "w", encoding="utf-8")
    if sys.stderr is None:
        sys.stderr = open(os.devnull, "w", encoding="utf-8")
    if len(sys.argv) > 1:
        # exe jest budowany jako okienkowy (bez konsoli); jeśli uruchomiono z terminala,
        # spróbuj podpiąć się do jego konsoli, żeby było widać wyjście
        if getattr(sys, "frozen", False) and os.name == "nt":
            try:
                import ctypes
                if ctypes.windll.kernel32.AttachConsole(-1):
                    sys.stdout = open("CONOUT$", "w", encoding="utf-8", errors="replace")
                    sys.stderr = sys.stdout
            except Exception:
                pass
        sys.exit(main_cli(sys.argv[1:]))
    sys.exit(main_gui())
