from __future__ import annotations

import argparse
import datetime as _dt
import gzip
import io
import json
import math
import os
import random
import re
import shutil
import struct
import sys
import time
import zipfile
import zlib
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Tuple

TOOL_NAME = "Substrata"
SUPPORTED_DATAVERSION = 3955
MIN_SUPPORTED_DATAVERSION = 2860
MAX_SUPPORTED_DATAVERSION = 3955


FAM_OLD = "old"
FAM_F13 = "f13"
FAM_F16 = "f16"
FAM_MODERN = "modern"

DV_FLATTENING = 1451
DV_NONSPAN = 2529
DV_NEWCHUNK = 2844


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


def _print_safe(s: str) -> None:
    try:
        print(s, flush=True)
    except UnicodeEncodeError:
        enc = (getattr(sys.stdout, "encoding", None) or "ascii")
        print(s.encode(enc, "replace").decode(enc, "replace"), flush=True)
    except Exception:
        pass


_log_sink: Callable[[str], None] = _print_safe
_LANG = "en"


def set_lang(lang: str) -> None:
    global _LANG
    _LANG = "pl" if str(lang).lower().startswith("pl") else "en"


def T(pl: str, en: str) -> str:
    return pl if _LANG == "pl" else en


def log(msg: str = "") -> None:
    _log_sink(msg)


class ToolError(Exception):
    pass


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
    try:
        s = b.decode("utf-8")
        if "\ud800" <= "" or True:
            return s
    except UnicodeDecodeError:
        pass
    b = b.replace(b"\xc0\x80", b"\x00")
    s = b.decode("utf-8", errors="surrogatepass")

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
                etype = TAG_END
            else:
                etype = _tid_of(v[0])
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


SECTOR = 4096
COMPRESSION_GZIP, COMPRESSION_ZLIB, COMPRESSION_NONE, COMPRESSION_LZ4 = 1, 2, 3, 4
EXTERNAL_FLAG = 0x80


@dataclass
class ChunkEntry:
    x: int
    z: int
    timestamp: int
    ctype: int
    data: bytes
    external: bool = False
    raw_sectors: Optional[bytes] = None
    raw_header: Optional[bytes] = None


def _decompress(ctype: int, data: bytes) -> bytes:
    if ctype == COMPRESSION_ZLIB:
        return zlib.decompress(data)
    if ctype == COMPRESSION_GZIP:
        return gzip.decompress(data)
    if ctype == COMPRESSION_NONE:
        return data
    if ctype == COMPRESSION_LZ4:
        raise ToolError(T("Chunk skompresowany LZ4 (region-file-compression=lz4) — nieobsługiwane. Ustaw na serwerze region-file-compression=deflate, wczytaj i zapisz świat, spróbuj ponownie.",
                          "Chunk compressed with LZ4 (region-file-compression=lz4) — unsupported. Set region-file-compression=deflate on the server, load and save the world, then try again."))
    raise ToolError(T(f"Nieznany typ kompresji chunka: {ctype}", f"Unknown chunk compression type: {ctype}"))


_ZLIB_LEVEL = 6


def _compress(ctype: int, data: bytes) -> bytes:
    if ctype == COMPRESSION_ZLIB:
        return zlib.compress(data, _ZLIB_LEVEL)
    if ctype == COMPRESSION_GZIP:
        return gzip.compress(data, _ZLIB_LEVEL)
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
    base = os.path.basename(path)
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

                tmp = ext_path + ".tmp"
                with open(tmp, "wb") as ef:
                    ef.write(e.data)
                os.replace(tmp, ext_path)
                chunk_bytes = struct.pack(">iB", 1, e.ctype | EXTERNAL_FLAG)
            else:
                if os.path.isfile(ext_path):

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


def _ceillog2(n: int) -> int:
    return 0 if n <= 1 else (n - 1).bit_length()


def blockstate_bits(palette_len: int) -> int:
    if palette_len <= 1:
        return 0
    b = _ceillog2(palette_len)
    if b <= 4:
        return 4
    if b <= 8:
        return b
    return -1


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
    name = str(entry.get("Name", ""))
    props = entry.get("Properties")
    if props:
        return name + "[" + ",".join(f"{k}={props[k]}" for k in sorted(props)) + "]"
    return name


def make_state(name: str) -> TCompound:
    return TCompound({"Name": TString(name)})


def state_from_str(spec: str) -> TCompound:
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
    return spec.partition("[")[0]


def is_door(name: str) -> bool:
    return base_block(name).endswith("_door")


def is_standing_sign(name: str) -> bool:
    b = base_block(name)
    return b.endswith("_sign") and "wall" not in b and "hanging" not in b


def layer_height(name: str, count: int) -> int:
    return count * 2 if is_door(name) else count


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
    errs: List[str] = []
    expanded: List[str] = []
    for name, h in below:
        expanded.extend([name] * layer_height(name, h))
    for i, name in enumerate(expanded):
        s = _short(name)
        under = expanded[i - 1] if i > 0 else "minecraft:bedrock"
        _stackable = is_standing_sign(name) or s.endswith("_carpet") or s in ("moss_carpet", "pale_moss_carpet")
        if s in _BLOCKED:
            errs.append(T(f"„{s}” nie utrzyma się jako warstwa (sam się zniszczy/wymaga wody) — wybierz inny blok.",
                          f"“{s}” cannot survive as a layer (it breaks by itself / needs water) — pick another block."))
        elif s in _NEEDS_DIRT and _short(under) not in _DIRT_LIKE:
            errs.append(T(f"„{s}” potrzebuje ziemi (dirt/grass/podzol...) bezpośrednio POD sobą — dodaj warstwę ziemi pod spodem.",
                          f"“{s}” needs dirt (dirt/grass/podzol...) directly BELOW it — add a dirt layer underneath."))
        elif s in _NEEDS_SOUL_SAND and _short(under) != "soul_sand":
            errs.append(T(f"„{s}” potrzebuje soul_sand bezpośrednio pod sobą.",
                          f"“{s}” needs soul_sand directly below it."))
        elif i == 0 and _needs_solid(name):
            errs.append(T(f"„{s}” nie może być NAJNIŻSZĄ warstwą (pod dnem świata nie ma podparcia) — daj pod spód pełny blok.",
                          f"“{s}” cannot be the BOTTOM layer (there is no support below the world floor) — put a solid block underneath."))
        elif _needs_solid(name) and not is_door(name) and not _is_solid(under) \
                and not (i > 0 and expanded[i - 1] == name and _stackable):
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

    seen = set()
    out = []
    for e in errs:
        if e not in seen:
            seen.add(e)
            out.append(e)
    return out


def encode_block_states(states: List[TCompound]) -> TCompound:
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


def norm_block(name: str) -> str:
    name = name.strip().lower()
    if not name:
        raise ToolError(T("Pusta nazwa bloku", "Empty block name"))
    if ":" not in name:
        name = "minecraft:" + name
    return name


def parse_layers(spec: str) -> List[Tuple[str, int]]:
    out: List[Tuple[str, int]] = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if ":" in part and part.count(":") >= 1:

            name, _, h = part.rpartition(":")
        else:
            raise ToolError(T(f"Zła warstwa '{part}' — format blok:wysokość, np. stone:100",
                              f"Bad layer '{part}' — format block:height, e.g. stone:100"))
        try:
            hh = int(h)
        except ValueError:
            raise ToolError(T(f"Zła wysokość w '{part}'", f"Bad height in '{part}'"))
        if hh <= 0:
            raise ToolError(T(f"Wysokość musi być > 0: '{part}'", f"Height must be > 0: '{part}'"))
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
    below: List[Tuple[str, int]]
    floor: Optional[str]
    fill: bool
    mode: str = "deepen"
    family: str = FAM_MODERN
    relight: bool = False
    repair: bool = False
    dry_run: bool = False
    install_mod: bool = True
    use_datapack: bool = False
    force: bool = False
    backup: bool = True
    out_dir: str = ""
    progress_cb: Optional[Callable[[int, int, str], None]] = None
    scatter: List[Tuple[str, int, int, float]] = field(default_factory=list)
    sign_lines: Optional[List[str]] = None
    floor_hint: Optional[str] = None
    jobs: int = 1
    zlib_level: int = 6
    caves: float = 0.0
    cave_lo: int = 0
    cave_hi: int = -1
    all_dims: bool = False

    @property
    def delta(self) -> int:
        if self.mode == "raise":
            return sum(layer_height(n, h) for n, h in self.below)
        if self.mode == "lower":
            return -sum(layer_height(n, h) for n, h in self.below)
        return self.old_min_y - self.new_min_y

    @property
    def new_height(self) -> int:
        if self.mode == "raise":
            return self.old_height
        return self.old_height + self.delta

    @property
    def top_y(self) -> int:
        return self.old_min_y + self.old_height

    def column(self) -> Dict[int, str]:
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


_POS_IA3_KEYS = {"pos", "flower_pos", "FlowerPos", "exit_portal", "ExitPortal", "source_pos", "block_pos"}

_Y_INT_KEYS = {"TileY", "SleepingY", "SpawnY", "CY", "ApproachAngryAtY", "HomePosY", "TravelPosY", "BoundY", "AY",
               "source_ground_y", "PosY", "ground_y"}


def bump_y(tag, delta: int) -> None:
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

        for kx, ky, kz in (("x", "y", "z"), ("X", "Y", "Z")):
            if kx in tag and ky in tag and kz in tag \
                    and _tid_of(tag[ky]) == TAG_INT and _tid_of(tag[kx]) == TAG_INT:
                tag[ky] = TInt(int(tag[ky]) + delta)
    elif tid == TAG_LIST and (tag.etype in (TAG_COMPOUND, TAG_LIST)
                              or (len(tag) > 0 and _tid_of(tag[0]) in (TAG_COMPOUND, TAG_LIST))):
        for v in tag:
            bump_y(v, delta)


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
    sections_removed: int = 0
    warnings: int = 0


def make_sign_be(dv: int, x: int, y: int, z: int, lines: List[str]) -> TCompound:
    lines = (list(lines) + ["", "", "", ""])[:4]
    be = TCompound({"id": TString("minecraft:sign"), "x": TInt(x), "y": TInt(y), "z": TInt(z),
                    "keepPacked": TByte(0)})
    if dv >= 3442:
        if dv >= 4298:
            msgs = [TString(l) for l in lines]
            empty = [TString("") for _ in range(4)]
        else:
            msgs = [TString(json.dumps({"text": l}, ensure_ascii=False)) for l in lines]
            empty = [TString('{"text":""}') for _ in range(4)]
        be["is_waxed"] = TByte(1)
        be["front_text"] = TCompound({"messages": TList(TAG_STRING, msgs),
                                      "color": TString("black"), "has_glowing_text": TByte(0)})
        be["back_text"] = TCompound({"messages": TList(TAG_STRING, empty),
                                     "color": TString("black"), "has_glowing_text": TByte(0)})
    else:
        for i, l in enumerate(lines, 1):
            be[f"Text{i}"] = TString(json.dumps({"text": l}, ensure_ascii=False))
        be["Color"] = TString("black")
        be["GlowingText"] = TByte(0)
    return be


def _sign_rows_of(col: Dict[int, str], lo: int, hi: int) -> List[int]:
    return [y for y in range(lo, hi) if is_standing_sign(col.get(y, ""))]


_DIM_ALIASES = {
    "minecraft:overworld": "overworld", "overworld": "overworld", "0": "overworld",
    "minecraft:the_nether": "nether", "the_nether": "nether", "-1": "nether",
    "minecraft:the_end": "end", "the_end": "end", "1": "end",
}


def _dim_key(val) -> str:
    if val is None:
        return "overworld"
    try:
        return _DIM_ALIASES.get(str(val).strip().lower(), "other")
    except Exception:
        return "other"


def bump_player(root: TCompound, delta: int, shifted_dims) -> bool:
    dim = _dim_key(root.get("Dimension"))
    changed = False
    if dim in shifted_dims:
        pos = root.get("Pos")
        if isinstance(pos, TList) and len(pos) == 3:
            pos[1] = TDouble(float(pos[1]) + delta)
            changed = True
        rv = root.get("RootVehicle")
        if isinstance(rv, TCompound):
            bump_y(rv, delta)
            changed = True
    spawn_dim = _dim_key(root.get("SpawnDimension")) if "SpawnDimension" in root else "overworld"
    if spawn_dim in shifted_dims and isinstance(root.get("SpawnY"), TInt):
        root["SpawnY"] = TInt(int(root["SpawnY"]) + delta)
        changed = True
    return changed


def _scatter_rows(plan: Plan) -> Dict[int, List[Tuple[TCompound, float]]]:
    rows: Dict[int, List[Tuple[TCompound, float]]] = {}
    for name, y1, y2, pct in plan.scatter:
        st = state_from_str(name)
        for y in range(min(y1, y2), max(y1, y2) + 1):
            rows.setdefault(y, []).append((st, pct / 100.0))
    return rows


_VEIN_AVG = 4.6
_VEIN_STEPS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
               (1, 1, 0), (-1, 0, 1), (0, -1, -1), (1, 0, 1))


def _mix32(x: int) -> int:
    x &= 0xFFFFFFFF
    x = ((x ^ (x >> 16)) * 0x7FEB352D) & 0xFFFFFFFF
    x = ((x ^ (x >> 15)) * 0x846CA68B) & 0xFFFFFFFF
    return (x ^ (x >> 16)) & 0xFFFFFFFF


def _seed_for(cx: int, cz: int, y: int, salt: int) -> int:
    h = _mix32(cx * 0x9E3779B1)
    h = _mix32(h ^ _mix32(cz * 0x85EBCA77))
    h = _mix32(h ^ _mix32(y * 0xC2B2AE3D))
    return _mix32(h ^ _mix32((salt + 1) * 0x27D4EB2F))


def vein_cells_for(cx: int, cz: int, sec_base_y: int, y1: int, y2: int, pct: float, salt: int) -> set:
    lo = max(sec_base_y, min(y1, y2))
    hi = min(sec_base_y + 15, max(y1, y2))
    if lo > hi or pct <= 0:
        return set()
    vol = 256 * (hi - lo + 1)
    target = vol * (pct / 100.0)
    rng = random.Random(_seed_for(cx, cz, sec_base_y, salt))
    n = int(target / _VEIN_AVG)
    if rng.random() < (target / _VEIN_AVG - n):
        n += 1
    cells: set = set()
    for _ in range(n):
        x = rng.randrange(16)
        z = rng.randrange(16)
        y = rng.randint(lo, hi)
        for _s in range(rng.randint(3, 8)):
            cells.add((x, y, z))
            dx, dy, dz = _VEIN_STEPS[rng.randrange(len(_VEIN_STEPS))]
            x = min(15, max(0, x + dx))
            z = min(15, max(0, z + dz))
            y = min(hi, max(lo, y + dy))
    return cells


def _cave_corner(seed: int, gx: int, gy: int, gz: int) -> float:
    h = (gx * 374761393 + gy * 668265263 + gz * 1103515245 + seed * 40503) & 0xFFFFFFFF
    h = ((h ^ (h >> 13)) * 1274126177) & 0xFFFFFFFF
    h ^= h >> 16
    return h / 4294967295.0

_CAVE_W: Optional[list] = None


def _cave_weights():
    global _CAVE_W
    if _CAVE_W is None:
        w = []
        for ly in range(16):
            for lz in range(16):
                for lx in range(16):
                    fx, fy, fz = lx / 16.0, ly / 16.0, lz / 16.0
                    w.append(((1 - fx) * (1 - fy) * (1 - fz), fx * (1 - fy) * (1 - fz),
                              (1 - fx) * fy * (1 - fz), fx * fy * (1 - fz),
                              (1 - fx) * (1 - fy) * fz, fx * (1 - fy) * fz,
                              (1 - fx) * fy * fz, fx * fy * fz))
        _CAVE_W = w
    return _CAVE_W


_CAVE_THR = [(0.0, 0.0), (2.0, 0.2641), (5.0, 0.3073), (10.0, 0.3458), (15.0, 0.3721),
             (20.0, 0.3934), (30.0, 0.4294), (40.0, 0.4611), (50.0, 0.4911)]


def _cave_threshold(pct: float) -> float:
    pct = max(0.0, min(50.0, pct))
    for (p1, t1), (p2, t2) in zip(_CAVE_THR, _CAVE_THR[1:]):
        if p1 <= pct <= p2:
            return t1 + (t2 - t1) * ((pct - p1) / (p2 - p1) if p2 > p1 else 0.0)
    return _CAVE_THR[-1][1]


_CAVE_AXIS: Dict[int, list] = {}


def _cave_axis(step: int) -> list:
    t = _CAVE_AXIS.get(step)
    if t is None:
        inv = 1.0 / step
        t = [(l // step, (l % step) * inv) for l in range(16)]
        _CAVE_AXIS[step] = t
    return t


def _cave_octave(seed: int, cx: int, cz: int, sec_base_y: int, step: int) -> list:
    per = 16 // step
    stride = per + 1
    gx0 = cx * per
    gz0 = cz * per
    gy0 = (sec_base_y // 16) * per
    c = [0.0] * (stride * stride * stride)
    for ay in range(stride):
        for az in range(stride):
            base = (ay * stride + az) * stride
            for ax in range(stride):
                c[base + ax] = _cave_corner(seed, gx0 + ax, gy0 + ay, gz0 + az)
    axis = _cave_axis(step)
    plane_n = stride * stride
    vals = [0.0] * 4096
    i = 0
    for ly in range(16):
        ay, fy = axis[ly]
        ify = 1.0 - fy
        b0 = ay * plane_n
        b1 = b0 + plane_n
        plane = [c[b0 + k] * ify + c[b1 + k] * fy for k in range(plane_n)]
        for lz in range(16):
            az, fz = axis[lz]
            ifz = 1.0 - fz
            r0 = az * stride
            r1 = r0 + stride
            line = [plane[r0 + k] * ifz + plane[r1 + k] * fz for k in range(stride)]
            for lx in range(16):
                ax, fx = axis[lx]
                vals[i] = line[ax] * (1.0 - fx) + line[ax + 1] * fx
                i += 1
    return vals


def cave_cells_for(cx: int, cz: int, sec_base_y: int, lo: int, hi: int, pct: float) -> set:
    if pct <= 0:
        return set()
    s_lo = max(sec_base_y, lo)
    s_hi = min(sec_base_y + 15, hi)
    if s_lo > s_hi:
        return set()
    big = _cave_octave(0xCAFE, cx, cz, sec_base_y, 16)
    small = _cave_octave(0x5EED, cx, cz, sec_base_y, 8)
    thr = _cave_threshold(pct)
    out = set()
    i = 0
    for ly in range(16):
        y_abs = sec_base_y + ly
        if not (s_lo <= y_abs <= s_hi):
            i += 256
            continue
        for lz in range(16):
            for lx in range(16):
                val = big[i] * 0.62 + small[i] * 0.38
                i += 1
                if val < thr:
                    out.add((lx, y_abs, lz))
    return out


def fill_overrides(plan: Plan, cx: int, cz: int, sec_base_y: int) -> Dict[Tuple[int, int, int], Optional[int]]:
    m: Dict[Tuple[int, int, int], Optional[int]] = {}
    for i, (name, y1, y2, pct) in enumerate(plan.scatter):
        for cell in vein_cells_for(cx, cz, sec_base_y, y1, y2, pct, i):
            m[cell] = i
    caves = getattr(plan, "caves", 0.0)
    if caves:
        lo = getattr(plan, "cave_lo", 0)
        hi = getattr(plan, "cave_hi", -1)
        for cell in cave_cells_for(cx, cz, sec_base_y, lo, hi, caves):
            m[cell] = None
    return m


def _section_states_for(plan: Plan, sec_y: int, col: Dict[int, str],
                        cx: int = 0, cz: int = 0,
                        scatter_rows: Optional[Dict[int, List[Tuple[TCompound, float]]]] = None) -> List[TCompound]:
    states: List[TCompound] = []
    cache: Dict[str, TCompound] = {}
    ov = fill_overrides(plan, cx, cz, sec_y * 16) if (plan.scatter or getattr(plan, "caves", 0)) else {}
    ore_states = [state_from_str(n) for n, _y1, _y2, _p in plan.scatter]
    air_st = state_from_str("minecraft:air")
    for ly in range(16):
        y = sec_y * 16 + ly
        name = col.get(y, "minecraft:air")
        st = cache.get(name)
        if st is None:
            st = state_from_str(name)
            cache[name] = st
        row = [st] * 256
        if ov and name != "minecraft:air":
            for lz in range(16):
                base_i = lz * 16
                for lx in range(16):
                    oi = ov.get((lx, y, lz), -1)
                    if name == "minecraft:bedrock":
                        continue
                    if oi is None:
                        row[base_i + lx] = air_st
                    elif isinstance(oi, int) and oi >= 0:
                        row[base_i + lx] = ore_states[oi]
        states.extend(row)
    return states


def patch_chunk(root: TCompound, plan: Plan, stats: Stats, col: Dict[int, str]) -> bool:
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
                    root["isLightOn"] = TByte(0)
                stats.chunks_repaired += 1
                return True
            return False
        raise ToolError(T(f"Chunk ma yPos={int(ypos)} zamiast {old_min_sec} — świat ma inną wysokość niż zakładam. Użyj --old-min-y {int(ypos) * 16}.",
                          f"Chunk has yPos={int(ypos)} instead of {old_min_sec} — the world height differs from what I assume. Use --old-min-y {int(ypos) * 16}."))


    if plan.fill and has_terrain:
        cx, cz = int(root.get("xPos", 0)), int(root.get("zPos", 0))
        srows = _scatter_rows(plan)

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

                continue
            sec["block_states"] = bs
            if biome_src is not None and "biomes" not in sec:
                sec["biomes"] = _deepcopy_tag(biome_src)
            elif "biomes" not in sec:
                sec["biomes"] = TCompound({"palette": TList(TAG_STRING, [TString("minecraft:plains")])})
            stats.sections_added += 1
            changed = True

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
                    for i in range(256):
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

        sections.etype = TAG_COMPOUND
        root["sections"] = sections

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
            bes.etype = TAG_COMPOUND
            changed = True


    if "Heightmaps" in root:
        del root["Heightmaps"]
        changed = True


    for key in ("PostProcessing", "Lights"):
        lst = root.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            new = TList(lst.etype)
            for _ in range(delta_secs):
                new.append(TList(TAG_END))
            new.extend(lst)
            root[key] = new
            changed = True


    cm = root.get("CarvingMasks")
    if isinstance(cm, TCompound) and cm:
        shift_bits = plan.delta * 256
        for k, arr in list(cm.items()):
            if isinstance(arr, TLongArray):
                cm[k] = _shift_bitset(arr, shift_bits)
        changed = True


    if ypos is not None:
        root["yPos"] = TInt(new_min_sec)
        changed = True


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


def unpack_spanning(longs: List[int], bits: int, count: int = 4096) -> List[int]:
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
    level = root.get("Level")
    if not isinstance(level, TCompound):
        stats.chunks_old_format += 1
        return False
    dv = int(root.get("DataVersion", 0))
    spanning = dv < DV_NONSPAN
    ds = plan.delta // 16
    base = plan.old_min_y

    sections: TList = level.get("Sections", TList(TAG_COMPOUND))
    has_terrain = any("Palette" in s or "Blocks" in s for s in sections)
    new_sections = TList(TAG_COMPOUND)
    light_only: List[TCompound] = []
    for s in sections:
        y = int(s.get("Y", 0))
        if "Palette" not in s and "BlockStates" not in s:
            continue
        ny = y + ds
        if ny > 15:
            if not legacy_palette_is_air(s):
                raise ToolError(T(f"chunk ({level.get('xPos')},{level.get('zPos')}): bloki w sekcji Y={y} wyszłyby ponad świat (0..255) — zmniejsz wysokość podniesienia",
                                  f"chunk ({level.get('xPos')},{level.get('zPos')}): blocks in section Y={y} would end up above the world (0..255) — lower the raise amount"))
            continue
        s["Y"] = TByte(ny)
        new_sections.append(s)
    by_y = {int(s["Y"]): s for s in new_sections}

    if has_terrain:
        cx, cz = int(level.get("xPos", 0)), int(level.get("zPos", 0))
        ore_keys = [palette_key(state_from_str(n)) for n, _y1, _y2, _p in plan.scatter]
        for sec_y in range(0, ds):

            pal_names: List[str] = []
            pal_index: Dict[str, int] = {}

            def _idx(name: str) -> int:
                i = pal_index.get(name)
                if i is None:
                    i = len(pal_names)
                    pal_index[name] = i
                    pal_names.append(name)
                return i

            ov = fill_overrides(plan, cx, cz, base + sec_y * 16) if plan.fill else {}
            ids: List[int] = []
            for ly in range(16):
                y_abs = base + sec_y * 16 + ly
                name = col.get(y_abs, "minecraft:air") if plan.fill else "minecraft:air"
                idx = _idx(name)
                row = [idx] * 256
                if ov and name != "minecraft:air":
                    for lz in range(16):
                        for lx in range(16):
                            oi = ov.get((lx, y_abs, lz), -1)
                            if name == "minecraft:bedrock":
                                continue
                            if oi is None:
                                row[lz * 16 + lx] = _idx("minecraft:air")
                            elif isinstance(oi, int) and oi >= 0:
                                row[lz * 16 + lx] = _idx(ore_keys[oi])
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
                        tes.append(make_sign_be(dv, cx * 16 + lx, y - plan.delta, cz * 16 + lz, plan.sign_lines or []))
            tes.etype = TAG_COMPOUND
    new_sections.extend(light_only)
    new_sections.sort(key=lambda s: int(s.get("Y", 0)))
    new_sections.etype = TAG_COMPOUND
    level["Sections"] = new_sections
    if "isLightOn" in level:
        level["isLightOn"] = TByte(0)

    hm = level.get("Heightmaps")
    if isinstance(hm, TCompound):
        shift_legacy_heightmaps(hm, plan.delta, spanning)
    if "HeightMap" in level and isinstance(level["HeightMap"], TIntArray):
        level["HeightMap"] = TIntArray([min(v + plan.delta, 255) if v > 0 else 0 for v in level["HeightMap"]])

    biomes = level.get("Biomes")
    if isinstance(biomes, TIntArray) and len(biomes) == 1024:
        d4 = plan.delta // 4
        new_b = [0] * 1024
        for i in range(1024):
            y = i >> 4
            src_y = y - d4
            src = (src_y << 4) | (i & 15) if src_y >= 0 else (i & 15)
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
        del level["CarvingMasks"]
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
                raise ToolError(T(f"chunk ({level.get('xPos')},{level.get('zPos')}): bloki w sekcji Y={y} wyszłyby ponad świat (0..255) — zmniejsz wysokość podniesienia",
                                  f"chunk ({level.get('xPos')},{level.get('zPos')}): blocks in section Y={y} would end up above the world (0..255) — lower the raise amount"))
            continue
        s["Y"] = TByte(ny)
        new_sections.append(s)
    by_y = {int(s["Y"]): s for s in new_sections}

    if has_terrain:
        floor_id = OLD_IDS.get(plan.floor or "", None)
        cx, cz = int(level.get("xPos", 0)), int(level.get("zPos", 0))

        def _old_id(spec: str) -> Tuple[int, int]:
            b = base_block(spec)
            if b.endswith("_door"):
                return 64, (8 if "half=upper" in spec else 0)
            if is_standing_sign(spec):
                return 63, 0
            if b in OLD_IDS:
                return OLD_IDS[b]
            stats.warnings += 1
            return 1, 0

        ore_ids = [_old_id(n) for n, _y1, _y2, _p in plan.scatter]
        for sec_y in range(0, ds):
            blocks = bytearray(4096)
            data = bytearray(2048)
            ov = fill_overrides(plan, cx, cz, base + sec_y * 16) if plan.fill else {}
            for ly in range(16):
                y_abs = base + sec_y * 16 + ly
                name = col.get(y_abs, "minecraft:air") if plan.fill else "minecraft:air"
                bid, meta = _old_id(name) if name != "minecraft:air" else (0, 0)
                row_ids = [(bid, meta)] * 256
                if ov and name != "minecraft:air":
                    for lz in range(16):
                        for lx in range(16):
                            oi = ov.get((lx, y_abs, lz), -1)
                            if name == "minecraft:bedrock":
                                continue
                            if oi is None:
                                row_ids[lz * 16 + lx] = (0, 0)
                            elif isinstance(oi, int) and oi >= 0:
                                row_ids[lz * 16 + lx] = ore_ids[oi]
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
                        tes.append(make_sign_be(dv_c, cx * 16 + lx, y - plan.delta, cz * 16 + lz, plan.sign_lines or []))
            tes.etype = TAG_COMPOUND

    if isinstance(level.get("HeightMap"), TIntArray):
        level["HeightMap"] = TIntArray([min(v + plan.delta, 255) if v > 0 else 0 for v in level["HeightMap"]])

    for key in ("TileEntities", "Entities", "TileTicks"):
        lst = level.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            bump_y(lst, plan.delta)
    return True


def raise_chunk(root: TCompound, plan: Plan, stats: Stats, col: Dict[int, str]) -> bool:
    dv = int(root.get("DataVersion", 0))
    if dv < MIN_SUPPORTED_DATAVERSION or "Level" in root:
        stats.chunks_old_format += 1
        return False
    ds = plan.delta // 16
    min_sec = plan.old_min_y // 16
    max_sec = min_sec + plan.old_height // 16

    sections: TList = root.get("sections", TList(TAG_COMPOUND))
    has_terrain = any("block_states" in s for s in sections)
    if not has_terrain:

        pass


    new_sections = TList(TAG_COMPOUND)
    for s in sections:
        y = int(s.get("Y", 0))
        if "block_states" not in s and "biomes" not in s:
            continue
        s.pop("BlockLight", None)
        s.pop("SkyLight", None)
        ny = y + ds
        if ny >= max_sec:
            if not _section_is_air(s):
                raise ToolError(T(f"chunk ({root.get('xPos')},{root.get('zPos')}): bloki w sekcji Y={y} wyszłyby ponad świat po przesunięciu — zmniejsz wysokość podniesienia",
                                  f"chunk ({root.get('xPos')},{root.get('zPos')}): blocks in section Y={y} would end up above the world after the shift — lower the raise amount"))
            continue
        if ny < min_sec:
            if not _section_is_air(s):
                stats.sections_removed += 1
            continue
        s["Y"] = TByte(ny)
        new_sections.append(s)
    by_y: Dict[int, TCompound] = {int(s["Y"]): s for s in new_sections}


    if has_terrain and ds < 0:
        sec = by_y.get(min_sec)
        if sec is not None and "block_states" in sec:
            sts = decode_block_states(sec["block_states"])
            if sts is not None:
                repl = {"minecraft:air", "minecraft:cave_air", "minecraft:void_air"}
                if plan.floor_hint:
                    repl.add(norm_block(base_block(plan.floor_hint)))
                bed = make_state("minecraft:bedrock")
                n_rep = 0
                for i in range(256):
                    if str(sts[i].get("Name", "")) in repl:
                        sts[i] = bed
                        n_rep += 1
                if n_rep:
                    sec["block_states"] = encode_block_states(sts)
                    stats.floor_replaced += n_rep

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
                states = _section_states_for(plan, sec_y, col, cx, cz, srows)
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

        if plan.fill and plan.floor:
            old_bottom_sec = min_sec + ds
            sec = by_y.get(old_bottom_sec)
            if sec is not None and "block_states" in sec:
                states = decode_block_states(sec["block_states"])
                if states is not None:
                    floor_state = make_state(plan.floor)
                    n = 0
                    for i in range(256):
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
                        bes.append(make_sign_be(dv, cx * 16 + lx, y - plan.delta, cz * 16 + lz, plan.sign_lines or []))
            bes.etype = TAG_COMPOUND


    root.pop("Heightmaps", None)
    if "isLightOn" in root:
        root["isLightOn"] = TByte(0)


    for key in ("PostProcessing", "Lights"):
        lst = root.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            n = len(lst)
            new = TList(lst.etype)
            if ds >= 0:
                for _ in range(min(ds, n)):
                    new.append(TList(TAG_END))
                for i, inner in enumerate(lst):
                    if i + ds < n:
                        new.append(inner)
                    elif isinstance(inner, TList) and len(inner) > 0:
                        log(f"  ! chunk ({root.get('xPos')},{root.get('zPos')}): niepusty {key}[{i}] wypadłby za świat — pomijam wpis")
                        stats.warnings += 1
            else:
                for i, inner in enumerate(lst):
                    if i < -ds:
                        continue
                    new.append(inner)
                while len(new) < n:
                    new.append(TList(TAG_END))
            root[key] = new


    cm = root.get("CarvingMasks")
    if isinstance(cm, TCompound) and cm:
        if plan.delta >= 0:
            for k, arr in list(cm.items()):
                if isinstance(arr, TLongArray):
                    cm[k] = _shift_bitset(arr, plan.delta * 256)
        else:
            root.pop("CarvingMasks", None)
            stats.warnings += 1


    for key in ("block_entities", "block_ticks", "fluid_ticks"):
        lst = root.get(key)
        if isinstance(lst, TList) and len(lst) > 0:
            bump_y(lst, plan.delta)
    if ds < 0:
        for key in ("block_entities", "block_ticks", "fluid_ticks"):
            lst = root.get(key)
            if isinstance(lst, TList) and len(lst) > 0:
                keep = TList(lst.etype)
                for e2 in lst:
                    try:
                        if int(e2.get("y", plan.old_min_y)) >= plan.old_min_y:
                            keep.append(e2)
                    except Exception:
                        keep.append(e2)
                root[key] = keep
    st = root.get("structures")
    if isinstance(st, TCompound):
        starts = st.get("starts")
        if isinstance(starts, TCompound) and starts:
            bump_y(starts, plan.delta)
    ubl = root.get("UpgradeData")
    if isinstance(ubl, TCompound):
        pass
    return True


def dim_paths(world: str, dim: str) -> Dict[str, str]:
    legacy = os.path.join(world, "DIM-1" if dim == "nether" else "DIM1")
    modern = os.path.join(world, "dimensions", "minecraft", "the_nether" if dim == "nether" else "the_end")
    base = modern if os.path.isdir(modern) and not os.path.isdir(os.path.join(legacy, "region")) else legacy
    return {k: os.path.join(base, k) for k in ("region", "entities", "poi")}


def scan_ceiling(world: str, plan: Plan, region_dir: Optional[str] = None) -> List[Tuple[int, int, int]]:
    limit_sec = (plan.old_min_y + plan.old_height) // 16 - plan.delta // 16
    bad: List[Tuple[int, int, int]] = []
    if region_dir is None:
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
            except ToolError:
                raise
            except Exception:
                continue
            level = root.get("Level")
            if isinstance(level, TCompound):
                cx, cz = int(level.get("xPos", 0)), int(level.get("zPos", 0))
                for s in level.get("Sections", []):
                    if int(s.get("Y", 0)) < limit_sec:
                        continue
                    blocks = s.get("Blocks")
                    if blocks is not None:
                        add = s.get("Add")
                        if any(b != 0 for b in blocks) or (add is not None and any(b != 0 for b in add)):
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
    return v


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
        except Exception as ex:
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
        elif plan.mode == "lower":
            if "Level" in root:
                stats.chunks_old_format += 1
                continue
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


def _worker_region(args):
    path, plan, col, lang, zlevel = args
    global _ZLIB_LEVEL, _log_sink
    _ZLIB_LEVEL = zlevel
    set_lang(lang)
    lines = []
    _log_sink = lines.append
    st = Stats()
    try:
        process_region_file(path, plan, st, col)
    except ToolError as e:
        return None, lines + [f"__TOOLERROR__{e}"]
    return st, lines


def _merge_stats(dst: Stats, src: Stats) -> None:
    for f in ("regions", "chunks_total", "chunks_patched", "chunks_raw", "chunks_old_format",
              "chunks_repaired", "floor_replaced", "sections_added", "sections_removed", "warnings"):
        setattr(dst, f, getattr(dst, f) + getattr(src, f))


def default_jobs() -> int:
    try:
        n = os.cpu_count() or 1
    except Exception:
        n = 1
    return max(1, min(8, n - 1)) if n > 2 else 1


def _mp_probe(_x):
    return True


def process_regions(files, region_dir: str, plan: Plan, stats: Stats, col, label: str) -> None:
    jobs = max(1, int(getattr(plan, "jobs", 1) or 1))
    remaining = list(files)
    t0 = time.time()
    if jobs > 1 and len(files) > 1 and not plan.dry_run:
        jobs = min(jobs, len(files))
        pool = None
        try:
            import multiprocessing as mp
            import dataclasses as _dc
            ctx = mp.get_context("spawn")
            wplan = _dc.replace(plan, progress_cb=None)
            pool = ctx.Pool(processes=jobs)
            pool.apply_async(_mp_probe, (1,)).get(timeout=60)
            log(T(f"Przetwarzam {len(files)} plikow region na {jobs} rdzeniach...",
                  f"Processing {len(files)} region files on {jobs} cores..."))
            futs = [(fn, pool.apply_async(
                _worker_region, ((os.path.join(region_dir, fn), wplan, col, _LANG, plan.zlib_level),)))
                for fn in files]
            done = 0
            for fn, fut in futs:
                st, lines = fut.get(timeout=1800)
                for ln in lines:
                    if ln.startswith("__TOOLERROR__"):
                        raise ToolError(ln[len("__TOOLERROR__"):])
                    log(ln)
                if st is not None:
                    _merge_stats(stats, st)
                remaining.remove(fn)
                done += 1
                plan.progress(done, len(files), label)
                if done % 10 == 0 or done == len(files):
                    log(f"  {done}/{len(files)}  chunki: {stats.chunks_total}, zmienione: {stats.chunks_patched}  ({time.time() - t0:.0f}s)")
            pool.close()
            pool.join()
            return
        except ToolError:
            if pool is not None:
                pool.terminate()
            raise
        except Exception as e:
            if pool is not None:
                pool.terminate()
            log(T(f"  (praca rownolegla nie wypalila: {e} — koncze na jednym rdzeniu)",
                  f"  (parallel processing did not work: {e} — finishing on a single core)"))
    if remaining:
        log(T(f"Przetwarzam {len(remaining)} plikow region...", f"Processing {len(remaining)} region files..."))
        for i, fn in enumerate(remaining, 1):
            process_region_file(os.path.join(region_dir, fn), plan, stats, col)
            plan.progress(i, len(remaining), label)
            if i % 10 == 0 or i == len(remaining):
                log(f"  {i}/{len(remaining)}  chunki: {stats.chunks_total}, zmienione: {stats.chunks_patched}  ({time.time() - t0:.0f}s)")


def load_level_dat(path: str) -> TCompound:
    with open(path, "rb") as f:
        raw = f.read()
    try:
        raw = gzip.decompress(raw)
    except OSError:
        pass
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
    return os.path.join(world, "data", "minecraft", "world_gen_settings.dat")


def load_wgs_external(world: str) -> Optional[Tuple[TCompound, TCompound]]:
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


def current_flat_layers_ow(ow: TCompound) -> Optional[List[Tuple[str, int]]]:
    gen = ow.get("generator")
    if not isinstance(gen, TCompound) or str(gen.get("type", "")) != "minecraft:flat":
        return None
    settings = gen.get("settings")
    if not isinstance(settings, TCompound) or not isinstance(settings.get("layers"), TList):
        return None
    return [(str(L.get("block", "minecraft:air")), int(L.get("height", 0))) for L in settings["layers"]]


def current_flat_layers(level: TCompound) -> Optional[List[Tuple[str, int]]]:
    ow = overworld_stem(level)
    if ow is None:
        return None
    return current_flat_layers_ow(ow)


def parse_flat_string(opts: str) -> Tuple[List[Tuple[str, int]], str, str]:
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
    out: List[str] = []
    for n, h in below:
        if is_door(n):
            out.extend(["minecraft:air"] * (2 * h))
        else:
            out.extend([base_block(n)] * h)
    return out


def patch_flat_layers_legacy(level: TCompound, plan: Plan, fam: str) -> Optional[List[Tuple[str, int]]]:
    data = level.get("Data")
    if not isinstance(data, TCompound):
        return None
    if str(data.get("generatorName", "")).lower() != "flat":
        return None
    old_prof = [(n, h) for n, h in plan.below]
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
    ow = overworld_stem(level)
    if ow is None:
        raise ToolError("level.dat: brak Data.WorldGenSettings.dimensions.minecraft:overworld")
    return patch_flat_layers_ow(ow, plan)


def patch_flat_layers_ow(ow: TCompound, plan: Plan) -> Optional[List[Tuple[str, int]]]:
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


DATA_PACK_FORMATS = [
    (2860, 8), (2975, 9), (3105, 10), (3337, 12), (3463, 15), (3578, 18),
    (3698, 26), (3837, 41), (3953, 48), (4080, 57), (4189, 61), (4325, 71),
    (4435, 80), (4438, 81), (4554, 88), (4671, 94), (4786, 101), (4903, 107),
]
MAX_DEEPEN_DATAVERSION = 4903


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
    if dv < 2966:
        d["infiniburn"] = "minecraft:infiniburn_overworld"
    if dv >= 4786:
        d["has_ender_dragon_fight"] = False
    if dv < 3080:
        d.pop("monster_spawn_light_level", None)
        d.pop("monster_spawn_block_light_limit", None)
    elif dv < 3837:
        d["monster_spawn_light_level"] = {
            "type": "minecraft:uniform",
            "value": {"max_inclusive": 7, "min_inclusive": 0},
        }
    return json.dumps(d, indent=2)


def mods_toml(plan: Plan) -> str:
    return f'''# Generated by {TOOL_NAME}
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
    os.makedirs(os.path.dirname(jar_path), exist_ok=True)
    with zipfile.ZipFile(jar_path, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("META-INF/MANIFEST.MF",
                   "Manifest-Version: 1.0\r\nImplementation-Title: Deeper World\r\n"
                   f"Implementation-Version: 1.0.{abs(plan.new_min_y)}\r\n\r\n")
        z.writestr("META-INF/neoforge.mods.toml", mods_toml(plan))
        z.writestr("data/minecraft/dimension_type/overworld.json", dimension_type_json(plan))


def build_datapack(plan: Plan, dp_dir: str, dv: int = SUPPORTED_DATAVERSION) -> None:
    os.makedirs(os.path.join(dp_dir, "data", "minecraft", "dimension_type"), exist_ok=True)
    fmt = data_pack_format_for(dv)
    pack = {"description": f"Deeper World: overworld min_y={plan.new_min_y}", "pack_format": fmt}
    if fmt > 81:
        pack["min_format"] = fmt
        pack["max_format"] = [fmt, 2147483647]
    with open(os.path.join(dp_dir, "pack.mcmeta"), "w", encoding="utf-8") as f:
        f.write(json.dumps({"pack": pack}, indent=2))
    with open(os.path.join(dp_dir, "data", "minecraft", "dimension_type", "overworld.json"), "w", encoding="utf-8") as f:
        f.write(dimension_type_json(plan, dv))


def detect_world(world: str, target_min_y: Optional[int] = None) -> Tuple[int, int, int, str, str]:
    level_path = os.path.join(world, "level.dat")
    if not os.path.isfile(level_path):
        raise ToolError(T(f"Nie znaleziono level.dat w {world} — wskaż folder świata (ten z level.dat).", f"No level.dat found in {world} — pick the world folder (the one containing level.dat)."))
    level = load_level_dat(level_path)
    data = level.get("Data", TCompound())
    dv = int(data.get("DataVersion", 0))
    fam = family_of(dv)
    gen_type = ""
    if fam in (FAM_OLD, FAM_F13):

        gname = str(data.get("generatorName", "")).lower()
        gen_type = "minecraft:flat" if gname == "flat" else (("minecraft:" + gname) if gname else "")
    else:
        ow = overworld_stem(level)
        if ow is None and fam == FAM_MODERN:
            ext = load_wgs_external(world)
            if ext is not None:
                ow = ext[1]
        if ow is not None:
            gen = ow.get("generator")
            if isinstance(gen, TCompound):
                gen_type = str(gen.get("type", ""))
            t = str(ow.get("type", ""))
            if fam == FAM_MODERN and t and t != "minecraft:overworld" and not isinstance(ow.get("type"), TCompound):
                raise ToolError(T(f"Overworld używa dimension type '{t}' zamiast 'minecraft:overworld'. To narzędzie nadpisuje tylko minecraft:overworld — nie ruszam.",
                                  f"The overworld uses dimension type '{t}' instead of 'minecraft:overworld'. This tool only overrides minecraft:overworld — leaving it alone."))
    if fam != FAM_MODERN:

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
                    except ToolError:
                        raise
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
    mixed_old = 0
    if os.path.isdir(region_dir):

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
                except ToolError:
                    raise
                except Exception:
                    continue
                if "Level" in root or int(root.get("DataVersion", 10**9)) < MIN_SUPPORTED_DATAVERSION:
                    mixed_old += 1
                if "yPos" in root:
                    yp = int(root["yPos"])
                    ypos_values[yp] = ypos_values.get(yp, 0) + 1
                    sampled += 1
                    per_file += 1
                if per_file >= 24:
                    break
    if mixed_old:
        raise ToolError(T(f"W świecie jest {mixed_old} chunków w STARYM formacie (świat migrowany ze starszej wersji) obok nowoczesnych — przerobienie ich rozjechałoby wysokości. W Minecrafcie użyj „Optymalizuj świat” (Edytuj świat -> Optymalizuj) i spróbuj ponownie.",
                          f"The world has {mixed_old} chunks in the OLD format (migrated from an older version) next to modern ones — converting them would misalign heights. Use \"Optimize World\" in Minecraft (Edit World -> Optimize) and try again."))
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
    world = os.path.abspath(world.rstrip("\\/"))
    up1 = os.path.dirname(world)
    up2 = os.path.dirname(up1)
    candidates = [c for c in (up1, up2) if c]

    for base in candidates:
        m = os.path.join(base, "mods")
        if os.path.isdir(m):
            return m

    markers = ("server.jar", "server.properties", "user_jvm_args.txt", "run.bat", "run.sh",
               "launcher_profiles.json", "options.txt", "instance.cfg", "minecraftinstance.json")
    for base in candidates:
        if any(os.path.exists(os.path.join(base, mk)) for mk in markers):
            return os.path.join(base, "mods")
    return None


def world_is_open(world: str) -> bool:
    db_lock = os.path.join(world, "db", "LOCK")
    if os.path.isdir(os.path.join(world, "db")):
        if os.path.exists(db_lock):
            try:
                f = open(db_lock, "r+b")
            except (PermissionError, OSError):
                return True
            try:
                if os.name == "nt":
                    import msvcrt
                    try:
                        msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
                        msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)
                    except OSError:
                        return True
            finally:
                f.close()
        return False
    lock = os.path.join(world, "session.lock")
    if not os.path.exists(lock):
        return False
    try:
        f = open(lock, "r+b")
    except (PermissionError, OSError):
        return os.access(lock, os.W_OK)
    try:
        if os.name == "nt":
            import msvcrt
            try:
                msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
                msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)
            except OSError:
                return True
        else:
            try:
                f.read(1)
            except OSError:
                return True
        return False
    finally:
        f.close()


def backups_root() -> str:
    return os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "substrata_backups")


def _dir_size(path: str) -> int:
    total = 0
    for dp, _dn, files in os.walk(path):
        for f in files:
            try:
                total += os.path.getsize(os.path.join(dp, f))
            except OSError:
                pass
    return total


def list_backups(world_name: Optional[str] = None) -> List[Tuple[str, str, str, int]]:
    root = backups_root()
    out: List[Tuple[str, str, str, int]] = []
    if not os.path.isdir(root):
        return out
    for fn in os.listdir(root):
        p = os.path.join(root, fn)
        m = re.match(r"^(.*)_(\d{8}_\d{6})(\.zip)?$", fn)
        if not m:
            continue
        base, stamp = m.group(1), m.group(2)
        if world_name and base != world_name:
            continue
        try:
            date = f"{stamp[:4]}-{stamp[4:6]}-{stamp[6:8]} {stamp[9:11]}:{stamp[11:13]}:{stamp[13:15]}"
        except Exception:
            date = stamp
        size = os.path.getsize(p) if os.path.isfile(p) else _dir_size(p)
        out.append((fn, p, date, size))
    out.sort(key=lambda x: (x[2], x[0]), reverse=True)
    return out


def restore_backup(world: str, backup_path: str) -> None:
    world = os.path.abspath(world)
    if world_is_open(world):
        raise ToolError(T("Świat jest otwarty w grze — zamknij Minecrafta i spróbuj ponownie.",
                          "The world is open in the game — close Minecraft and try again."))
    if not os.path.exists(backup_path):
        raise ToolError(T(f"Kopia nie istnieje: {backup_path}", f"Backup does not exist: {backup_path}"))
    stamp = _dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    tmp = world + ".substrata_restore"
    shutil.rmtree(tmp, ignore_errors=True)
    try:
        if os.path.isdir(backup_path):
            shutil.copytree(backup_path, tmp)
        else:
            with zipfile.ZipFile(backup_path) as z:
                z.extractall(tmp)
    except OSError as e:
        shutil.rmtree(tmp, ignore_errors=True)
        raise ToolError(T(f"Nie mogę rozpakować kopii ({e}) — świat nie został ruszony.",
                          f"Cannot unpack the backup ({e}) — the world was left untouched."))

    aside = os.path.join(backups_root(), f"{os.path.basename(world)}_zastapiony_{stamp}")
    moved_whole = False
    if os.path.isdir(world):
        os.makedirs(backups_root(), exist_ok=True)
        try:
            os.rename(world, aside)
            moved_whole = True
        except OSError:
            os.makedirs(aside, exist_ok=True)
            stuck = []
            for name in os.listdir(world):
                try:
                    shutil.move(os.path.join(world, name), os.path.join(aside, name))
                except OSError:
                    stuck.append(name)
            if stuck:
                log(T(f"  (nie dało się odłożyć: {', '.join(stuck[:5])} — zostają w folderze świata)",
                      f"  (could not move aside: {', '.join(stuck[:5])} — they stay in the world folder)"))
        log(T(f"Obecny stan świata odłożony do: {aside}", f"Current world state moved aside to: {aside}"))

    try:
        if moved_whole:
            try:
                os.rename(tmp, world)
            except OSError:
                shutil.copytree(tmp, world)
                shutil.rmtree(tmp, ignore_errors=True)
        else:
            os.makedirs(world, exist_ok=True)
            for name in os.listdir(tmp):
                src, dst = os.path.join(tmp, name), os.path.join(world, name)
                if os.path.isdir(src):
                    shutil.rmtree(dst, ignore_errors=True)
                    shutil.copytree(src, dst)
                else:
                    shutil.copy2(src, dst)
            shutil.rmtree(tmp, ignore_errors=True)
    except OSError as e:
        raise ToolError(T(f"Nie udało się wstawić kopii ({e}). Twoje dane są bezpieczne w: {aside}",
                          f"Could not put the backup in place ({e}). Your data is safe in: {aside}"))
    log(T(f"Kopia przywrócona: {os.path.basename(backup_path)} -> {world}",
          f"Backup restored: {os.path.basename(backup_path)} -> {world}"))


def make_backup(world: str) -> str:
    world = os.path.abspath(world)
    name = os.path.basename(world.rstrip("\\/"))
    saves = os.path.dirname(world)
    inst = os.path.dirname(saves)
    stamp = _dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    dest_root = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "substrata_backups")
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
    stand = plan.old_min_y + 4
    if plan.caves:
        plan.cave_lo = plan.old_min_y + 2
        plan.cave_hi = plan.old_min_y + delta - 4
    log("")
    log(T(f"TRYB: PODNIESIENIE ŚWIATA o {delta} kratek (bez modów — na stałe).", f"MODE: RAISE THE WORLD by {delta} blocks (no mods — permanent)."))
    if plan.caves:
        log(T(f"Jaskinie: ~{plan.caves:g}% wypełnienia zostanie wydrążone (Y {plan.cave_lo}..{plan.cave_hi}).",
              f"Caves: ~{plan.caves:g}% of the fill will be carved out (Y {plan.cave_lo}..{plan.cave_hi})."))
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
                "tool": TOOL_NAME, "date": _dt.datetime.now().isoformat(timespec="seconds"), "stage": stage,
                "mode": "raise", "raised_by": delta, "old_min_y": plan.old_min_y, "new_min_y": plan.old_min_y,
                "new_height": plan.old_height, "below": plan.below, "floor": plan.floor, "fill": plan.fill,
            }, f, indent=2, ensure_ascii=False)

    if not plan.dry_run:
        write_marker("w_trakcie")


    level_path = os.path.join(world, "level.dat")
    level = load_level_dat(level_path)
    external_wgs_root: Optional[TCompound] = None
    if plan.family in (FAM_OLD, FAM_F13):
        new_layers = patch_flat_layers_legacy(level, plan, plan.family)
    elif overworld_stem(level) is not None:
        new_layers = patch_flat_layers(level, plan)
    else:
        ext = load_wgs_external(world)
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
        sp = data.get("spawn")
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


    process_regions(files, region_dir, plan, stats, col, T("przesuwanie chunków", "shifting chunks"))
    log(T(f"Chunki: {stats.chunks_total} łącznie, {stats.chunks_patched} przesuniętych, {stats.sections_added} sekcji dodanych, {stats.floor_replaced} bedrocka zamienionego, ostrzeżeń: {stats.warnings}",
          f"Chunks: {stats.chunks_total} total, {stats.chunks_patched} shifted, {stats.sections_added} sections added, {stats.floor_replaced} bedrock replaced, warnings: {stats.warnings}"))


    ent_dir = overworld_paths(world)["entities"]
    if os.path.isdir(ent_dir):
        efiles = sorted(f for f in os.listdir(ent_dir) if f.endswith(".mca"))
        n = 0
        for i, fn in enumerate(efiles, 1):
            n += raise_aux_region_file(os.path.join(ent_dir, fn), delta, plan.dry_run)
            plan.progress(i, len(efiles), T("przesuwanie entity", "shifting entities"))
        log(T(f"Entity: {n} chunków entity przesuniętych (itemy, ramki, zwierzęta, wieśniacy...).", f"Entities: {n} entity chunks shifted (items, frames, animals, villagers...)."))


    poi_dir = overworld_paths(world)["poi"]
    if os.path.isdir(poi_dir):
        pfiles = sorted(f for f in os.listdir(poi_dir) if f.endswith(".mca"))
        n = 0
        for i, fn in enumerate(pfiles, 1):
            n += raise_poi_region_file(os.path.join(poi_dir, fn), delta, plan.dry_run)
            plan.progress(i, len(pfiles), T("przesuwanie POI", "shifting POI"))
        log(T(f"POI: {n} chunków POI przesuniętych.", f"POI: {n} POI chunks shifted."))


    shifted_dims = {"overworld"}
    if plan.all_dims:
        import dataclasses as _dc
        for dim_name, dim_label, dim_hint in (
                ("nether", "Nether", T("np. dach Netheru", "e.g. the Nether roof")),
                ("end", "End", T("np. filary obsydianu", "e.g. the obsidian pillars"))):
            dp = dim_paths(world, dim_name)
            if not os.path.isdir(dp["region"]) or not any(f.endswith(".mca") for f in os.listdir(dp["region"])):
                log(T(f"{dim_label}: brak chunków — nic do zrobienia.", f"{dim_label}: no chunks — nothing to do."))
                continue
            dplan = _dc.replace(plan, old_min_y=0, old_height=256, fill=False,
                                below=[("minecraft:air", delta)], floor=None, scatter=[],
                                caves=0.0, sign_lines=None, all_dims=False)
            bad_d = scan_ceiling(world, dplan, dp["region"])
            if bad_d:
                log(T(f"{dim_label}: bloki w {len(bad_d)} chunkach powyżej Y={256 - delta - 1} ({dim_hint}) — POMIJAM ten wymiar, zostaje bez zmian.",
                      f"{dim_label}: blocks in {len(bad_d)} chunks above Y={256 - delta - 1} ({dim_hint}) — SKIPPING this dimension, it stays unchanged."))
                continue
            shifted_dims.add(dim_name)
            dstats = Stats()
            dfiles = sorted(f for f in os.listdir(dp["region"]) if f.endswith(".mca"))
            process_regions(dfiles, dp["region"], dplan, dstats, {}, T(f"przesuwanie: {dim_label}", f"shifting: {dim_label}"))
            if os.path.isdir(dp["entities"]):
                for fn in sorted(f for f in os.listdir(dp["entities"]) if f.endswith(".mca")):
                    raise_aux_region_file(os.path.join(dp["entities"], fn), delta, plan.dry_run)
            if os.path.isdir(dp["poi"]):
                for fn in sorted(f for f in os.listdir(dp["poi"]) if f.endswith(".mca")):
                    raise_poi_region_file(os.path.join(dp["poi"], fn), delta, plan.dry_run)
            log(T(f"{dim_label}: {dstats.chunks_patched} chunków przesuniętych o +{delta} (pominiętych: {dstats.chunks_old_format}).",
                  f"{dim_label}: {dstats.chunks_patched} chunks shifted by +{delta} (skipped: {dstats.chunks_old_format})."))
            log(T(f"  !!! UWAGA: {dim_label} ma zwykły generator, więc NOWE chunki powstaną na starych wysokościach — na granicy zwiedzonego terenu będzie uskok {delta} kratek. Warto ogrodzić/zabudować brzeg.",
                  f"  !!! WARNING: {dim_label} uses the normal generator, so NEW chunks will be created at the old heights — expect a {delta} block cliff at the edge of the explored area."))
            stats.warnings += 1

    pd_dir = overworld_paths(world)["playerdata"]
    if os.path.isdir(pd_dir):
        n = skipped = 0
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
                if not bump_player(root, delta, shifted_dims):
                    skipped += 1
                    continue
                out = nbt_dump("", root)
                if not plan.dry_run:
                    with open(p, "wb") as f:
                        f.write(gzip.compress(out, 6) if was_gz else out)
                n += 1
            except Exception as e:
                log(T(f"  ! {fn}: nie mogę przetworzyć ({e}) — gracz może wpaść pod ziemię, użyj /tp", f"  ! {fn}: cannot process ({e}) — the player may fall underground, use /tp"))
                stats.warnings += 1
        log(T(f"Gracze: {n} plików playerdata przesuniętych" + (f", {skipped} pominiętych (gracz w nieprzesuniętym wymiarze)." if skipped else "."),
              f"Players: {n} playerdata files shifted" + (f", {skipped} skipped (player in an unshifted dimension)." if skipped else ".")))

    data_dir = os.path.join(world, "data")
    if os.path.isdir(data_dir):
        n = 0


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
        verify_after(world, plan)

    log("")
    log(T("GOTOWE.", "DONE.") if not plan.dry_run else T("Podgląd zakończony (nic nie zmieniono).", "Preview finished (nothing changed)."))
    log(T("Świat jest w 100% waniliowy — NIE potrzebuje żadnego moda ani datapacka.", "The world is 100% vanilla — it does NOT need any mod or datapack."))
    log(T(f"Po wejściu do gry staniesz na Y={stand + delta} (F3), a w dół wykopiesz się aż do bedrocka na {plan.old_min_y}.", f"In game you will stand at Y={stand + delta} (F3) and can dig down to bedrock at {plan.old_min_y}."))
    log(T("Jeśli coś nie gra: przywróć kopię zapasową z folderu substrata_backups (obok programu).", "If something is wrong: restore the backup from the substrata_backups folder (next to the program)."))


def scan_floor(world: str, plan: Plan) -> List[Tuple[int, int, int]]:
    ds = -plan.delta // 16
    min_sec = plan.old_min_y // 16
    bad: List[Tuple[int, int, int]] = []
    region_dir = overworld_paths(world)["region"]
    if not os.path.isdir(region_dir):
        return bad
    files = sorted(f for f in os.listdir(region_dir) if f.endswith(".mca"))
    for i, fn in enumerate(files, 1):
        plan.progress(i, len(files), T("skanowanie dna świata", "scanning the world floor"))
        for (lx, lz), e in region_load(os.path.join(region_dir, fn)).items():
            if e.raw_sectors is not None:
                continue
            try:
                _, root = nbt_load(_decompress(e.ctype, e.data))
            except ToolError:
                raise
            except Exception:
                continue
            nsec = 0
            for s in root.get("sections", []):
                y = int(s.get("Y", 0))
                if min_sec <= y < min_sec + ds and "block_states" in s and not _section_is_air(s):
                    nsec += 1
            if nsec:
                bad.append((int(root.get("xPos", 0)), int(root.get("zPos", 0)), nsec))
    return bad


def strip_flat_layers_ow(ow: TCompound, n: int, floor_hint: Optional[str] = None) -> Optional[List[Tuple[str, int]]]:
    cur = current_flat_layers_ow(ow)
    if cur is None:
        return None
    expanded: List[str] = []
    for nm, h in cur:
        expanded.extend([nm] * h)
    if len(expanded) <= n:
        return None
    rest = expanded[n:]
    if rest[0] != "minecraft:bedrock" and (floor_hint is None or rest[0] == norm_block(base_block(floor_hint))):
        rest[0] = "minecraft:bedrock"
    new_runs = rle(rest)
    gen = ow.get("generator")
    settings = gen.get("settings")
    new_list = TList(TAG_COMPOUND)
    for name, h in new_runs:
        new_list.append(TCompound({"block": TString(name), "height": TInt(h)}))
    settings["layers"] = new_list
    return new_runs


def run_lower(plan: Plan, world: str, marker: str, prev_marker: Optional[dict], dv: int) -> None:
    amount = -plan.delta
    if plan.floor_hint is None and prev_marker and prev_marker.get("mode") == "raise":
        plan.floor_hint = prev_marker.get("floor") or None
    if plan.floor_hint:
        log(T(f"Dno świata zostanie odtworzone (bedrock tam, gdzie leży „{_short(plan.floor_hint)}” z podniesienia).",
              f"The world floor will be restored (bedrock where the raise left “{_short(plan.floor_hint)}”)."))
    if amount <= 0 or amount % 16 != 0:
        raise ToolError(T(f"Obniżenie ({amount}) musi być dodatnią wielokrotnością 16 (np. 240).",
                          f"The lowering amount ({amount}) must be a positive multiple of 16 (e.g. 240)."))
    top = plan.old_min_y + plan.old_height
    log("")
    log(T(f"TRYB: OBNIŻENIE ŚWIATA o {amount} kratek (odwrotność podniesienia).",
          f"MODE: LOWER THE WORLD by {amount} blocks (the inverse of raising)."))
    log(T(f"Granice wymiaru bez zmian: {plan.old_min_y}..{top - 1}. Wszystko zjeżdża o -{amount} Y, a DOLNE {amount} kratek świata zostaje USUNIĘTE.",
          f"Dimension bounds unchanged: {plan.old_min_y}..{top - 1}. Everything moves down by -{amount} Y and the BOTTOM {amount} blocks of the world are DELETED."))
    log(T(f"Sprawdzam, co stoi w dolnych {amount} kratkach (Y {plan.old_min_y}..{plan.old_min_y + amount - 1})...",
          f"Checking what stands in the bottom {amount} blocks (Y {plan.old_min_y}..{plan.old_min_y + amount - 1})..."))
    bad = scan_floor(world, plan)
    if bad:
        total_sec = sum(b[2] for b in bad)
        for cx, cz, nsec in bad[:10]:
            log(T(f"  ! chunk ({cx},{cz}): {nsec} niepustych sekcji w usuwanej strefie (okolice x={cx * 16}, z={cz * 16})",
                  f"  ! chunk ({cx},{cz}): {nsec} non-empty sections in the removed zone (near x={cx * 16}, z={cz * 16})"))
        if not plan.force:
            raise ToolError(T(f"W dolnych {amount} kratkach są bloki w {len(bad)} chunkach ({total_sec} sekcji) — obniżenie je USUNIE. Jeśli to tylko dokładane wypełnienie i wiesz co robisz, uruchom ponownie z --force (GUI: zaznacz „wymuś”).",
                              f"The bottom {amount} blocks contain content in {len(bad)} chunks ({total_sec} sections) — lowering will DELETE it. If this is just the added fill and you know what you are doing, re-run with --force (GUI: tick \"force\")."))
        log(T(f"  --force: usuwam zawartość dolnych {amount} kratek ({len(bad)} chunków).",
              f"  --force: deleting the content of the bottom {amount} blocks ({len(bad)} chunks)."))
    else:
        log(T("  OK — dolna strefa jest pusta (czysty void/wypełnienie już zdjęte).",
              "  OK — the bottom zone is empty."))

    if plan.dry_run:
        log(T("=== TRYB PODGLĄDU (dry-run) — nic nie zapisuję ===", "=== PREVIEW MODE (dry-run) — nothing is written ==="))
    elif plan.backup:
        log(T("Robię kopię zapasową świata...", "Creating a world backup..."))
        b = make_backup(world)
        log(T(f"  kopia: {b}", f"  backup: {b}"))

    stats = Stats()

    def write_marker(stage: str) -> None:
        with open(marker, "w", encoding="utf-8") as f:
            json.dump({
                "tool": TOOL_NAME, "date": _dt.datetime.now().isoformat(timespec="seconds"), "stage": stage,
                "mode": "lower", "lowered_by": amount, "old_min_y": plan.old_min_y, "new_min_y": plan.old_min_y,
                "new_height": plan.old_height, "below": [], "floor": None, "fill": False,
            }, f, indent=2, ensure_ascii=False)

    if not plan.dry_run:
        write_marker("w_trakcie")

    level_path = os.path.join(world, "level.dat")
    level = load_level_dat(level_path)
    external_wgs_root: Optional[TCompound] = None
    new_layers = None
    ow = overworld_stem(level)
    if ow is not None:
        new_layers = strip_flat_layers_ow(ow, amount, plan.floor_hint)
    else:
        ext = load_wgs_external(world)
        if ext is not None:
            external_wgs_root, ext_ow2 = ext
            new_layers = strip_flat_layers_ow(ext_ow2, amount, plan.floor_hint)
    if new_layers is None:
        log(T("level.dat: warstwy generatora nie zostały przycięte (brak superflat albo warstwy krótsze niż obniżenie) — nowe chunki mogą nie pasować.",
              "level.dat: generator layers not trimmed (not superflat or layers shorter than the lowering) — new chunks may not match."))
    else:
        log(T("level.dat: warstwy superflat przycięte (od dołu): ", "level.dat: superflat layers trimmed (bottom-up): ")
            + ", ".join(f"{n.split(':', 1)[-1]}x{h}" for n, h in new_layers))
    data = level.get("Data")
    if isinstance(data, TCompound):
        if "SpawnY" in data:
            data["SpawnY"] = TInt(max(int(data["SpawnY"]) - amount, plan.old_min_y + 2))
            log(T(f"level.dat: SpawnY -> {int(data['SpawnY'])}", f"level.dat: SpawnY -> {int(data['SpawnY'])}"))
        sp = data.get("spawn")
        if isinstance(sp, TCompound) and isinstance(sp.get("pos"), TIntArray) and len(sp["pos"]) == 3:
            bump_y(sp, -amount)
        player = data.get("Player")
        if isinstance(player, TCompound):
            bump_y(player, -amount)
    if not plan.dry_run:
        save_level_dat(level_path, level)
        if external_wgs_root is not None:
            save_wgs_external(world, external_wgs_root)

    region_dir = overworld_paths(world)["region"]
    files = sorted(f for f in os.listdir(region_dir) if f.endswith(".mca")) if os.path.isdir(region_dir) else []
    process_regions(files, region_dir, plan, stats, {}, T("obniżanie chunków", "lowering chunks"))
    log(T(f"Chunki: {stats.chunks_total} łącznie, {stats.chunks_patched} obniżonych, {stats.sections_removed} niepustych sekcji usuniętych, {stats.chunks_old_format} pominiętych (stary format), ostrzeżeń: {stats.warnings}",
          f"Chunks: {stats.chunks_total} total, {stats.chunks_patched} lowered, {stats.sections_removed} non-empty sections removed, {stats.chunks_old_format} skipped (old format), warnings: {stats.warnings}"))

    if plan.all_dims:
        import dataclasses as _dc
        for dim_name, dim_label in (("nether", "Nether"), ("end", "End")):
            dp = dim_paths(world, dim_name)
            if not os.path.isdir(dp["region"]) or not any(f.endswith(".mca") for f in os.listdir(dp["region"])):
                log(T(f"{dim_label}: brak chunków — nic do zrobienia.", f"{dim_label}: no chunks — nothing to do."))
                continue
            dplan = _dc.replace(plan, old_min_y=0, old_height=256, all_dims=False)
            nsec = 0
            for fn in sorted(f for f in os.listdir(dp["region"]) if f.endswith(".mca")):
                for e2 in region_load(os.path.join(dp["region"], fn)).values():
                    if e2.raw_sectors is not None:
                        continue
                    try:
                        _, root2 = nbt_load(_decompress(e2.ctype, e2.data))
                    except Exception:
                        continue
                    for s2 in root2.get("sections", []):
                        if 0 <= int(s2.get("Y", 0)) < amount // 16 and "block_states" in s2 and not _section_is_air(s2):
                            nsec += 1
            if nsec and not plan.force:
                log(T(f"{dim_label}: w dolnych {amount} kratkach jest zawartość ({nsec} sekcji) — POMIJAM ten wymiar (użyj „wymuś”, jeśli ma zostać usunięta).",
                      f"{dim_label}: the bottom {amount} blocks contain content ({nsec} sections) — SKIPPING this dimension (use force if it should be deleted)."))
                continue
            dstats = Stats()
            dfiles = sorted(f for f in os.listdir(dp["region"]) if f.endswith(".mca"))
            process_regions(dfiles, dp["region"], dplan, dstats, {}, T(f"obniżanie: {dim_label}", f"lowering: {dim_label}"))
            for key in ("entities", "poi"):
                d2 = dp[key]
                if os.path.isdir(d2):
                    fn_shift = raise_aux_region_file if key == "entities" else raise_poi_region_file
                    for fn in sorted(f for f in os.listdir(d2) if f.endswith(".mca")):
                        fn_shift(os.path.join(d2, fn), -amount, plan.dry_run)
            log(T(f"{dim_label}: {dstats.chunks_patched} chunków obniżonych o {amount}.",
                  f"{dim_label}: {dstats.chunks_patched} chunks lowered by {amount}."))

    ent_dir = overworld_paths(world)["entities"]
    if os.path.isdir(ent_dir):
        n = 0
        efiles = sorted(f for f in os.listdir(ent_dir) if f.endswith(".mca"))
        for i, fn in enumerate(efiles, 1):
            n += raise_aux_region_file(os.path.join(ent_dir, fn), -amount, plan.dry_run)
            plan.progress(i, len(efiles), T("przesuwanie entity", "shifting entities"))
        log(T(f"Entity: {n} chunków entity przesuniętych w dół.", f"Entities: {n} entity chunks shifted down."))
    poi_dir = overworld_paths(world)["poi"]
    if os.path.isdir(poi_dir):
        n = 0
        pfiles = sorted(f for f in os.listdir(poi_dir) if f.endswith(".mca"))
        for i, fn in enumerate(pfiles, 1):
            n += raise_poi_region_file(os.path.join(poi_dir, fn), -amount, plan.dry_run)
            plan.progress(i, len(pfiles), T("przesuwanie POI", "shifting POI"))
        log(T(f"POI: {n} chunków POI przesuniętych w dół.", f"POI: {n} POI chunks shifted down."))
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
                if not bump_player(root, -amount, {"overworld"}):
                    continue
                out = nbt_dump("", root)
                if not plan.dry_run:
                    with open(p, "wb") as f:
                        f.write(gzip.compress(out, 6) if was_gz else out)
                n += 1
            except Exception as e:
                log(T(f"  ! {fn}: nie mogę przetworzyć ({e}) — użyj /tp po wejściu", f"  ! {fn}: cannot process ({e}) — use /tp after joining"))
        log(T(f"Gracze: {n} plików playerdata przesuniętych.", f"Players: {n} playerdata files shifted."))
    data_dir = os.path.join(world, "data")
    if os.path.isdir(data_dir):
        n = 0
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
                bump_y(root, -amount)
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
        verify_after(world, plan)
    log("")
    log(T("GOTOWE.", "DONE.") if not plan.dry_run else T("Podgląd zakończony (nic nie zmieniono).", "Preview finished (nothing changed)."))
    log(T(f"Świat zjechał o {amount} kratek w dół. Jeśli coś nie gra: przywróć kopię z substrata_backups.",
          f"The world moved down by {amount} blocks. If something is wrong: restore the copy from substrata_backups."))


def _bedrock_force_bedrock_floor(v: bytes, floor_hint: Optional[str] = None) -> bytes:
    pos = 2 + (1 if v[0] == 9 else 0)
    st, end = decode_storage(v, pos)
    if st["palette"] is None or st["runtime"] or not st["idx"]:
        return v
    names = [p[1].get("name", ("str", ""))[1] for p in st["palette"]]
    pal = list(st["palette"])
    if "minecraft:bedrock" in names:
        bi = names.index("minecraft:bedrock")
    else:
        bi = len(pal)
        version = 18168865
        for p in pal:
            pv = p[1].get("version")
            if pv:
                version = pv[1]
                break
        pal.append(block_palette_entry("minecraft:bedrock", version))
    repl = {"minecraft:air"}
    fh = norm_block(base_block(floor_hint)) if floor_hint else None
    if fh:
        repl.add(fh)
    idx = list(st["idx"])
    changed = False
    for xx in range(16):
        for zz in range(16):
            i = (xx * 16 + zz) * 16 + 0
            cur = names[idx[i]] if idx[i] < len(names) else ""
            if cur != "minecraft:bedrock" and (not fh or cur in repl):
                idx[i] = bi
                changed = True
    if not changed:
        return v
    return bytes([9, 1]) + v[2:3] + encode_block_storage(pal, idx)


def lower_bedrock_world(world, amount, force=False, floor_hint: Optional[str] = None):
    assert amount % 16 == 0 and amount > 0
    ds = amount // 16
    db = os.path.join(world, "db")
    kv = read_db(db)
    log(f"Bedrock: {len(kv)} kluczy w bazie")
    chunks = {}
    for k in list(kv):
        pk = parse_key(k)
        if not pk:
            continue
        x, z, dim, tag, suby = pk
        if dim != 0:
            continue
        chunks.setdefault((x, z), {}).setdefault(tag, []).append((suby, k))
    bad = 0
    for (x, z), tags in chunks.items():
        for suby, k in tags.get(TAG_SUB, []):
            if suby is not None and suby - ds < MIN_SUB and not subchunk_is_air(kv[k]):
                bad += 1
    if bad and not force:
        raise ToolError(T(f"W dolnych {amount} kratkach jest zawartość ({bad} sekcji) — obniżenie ją USUNIE. Uruchom z --force (GUI: „wymuś”), jeśli to świadoma decyzja.",
                          f"The bottom {amount} blocks contain content ({bad} sections) — lowering will DELETE it. Re-run with --force (GUI: \"force\") if this is intentional."))
    out = dict(kv)
    for (x, z), tags in chunks.items():
        subs = tags.get(TAG_SUB, [])
        if not subs:
            continue
        moved = {}
        for suby, k in subs:
            v = kv[k]
            del out[k]
            ny = suby - ds
            if ny < MIN_SUB:
                continue
            if v[0] == 9:
                v = v[:2] + struct.pack("<b", ny) + v[3:]
            moved[ny] = (make_key(x, z, 0, TAG_SUB, ny), v)
        if MIN_SUB in moved:
            k2, v2 = moved[MIN_SUB]
            try:
                moved[MIN_SUB] = (k2, _bedrock_force_bedrock_floor(v2, floor_hint))
            except Exception as e:
                log(f"  ! chunk ({x},{z}): nie mogę odtworzyć bedrocka na dnie ({e})")
        for ny, (k2, v2) in moved.items():
            out[k2] = v2
        for suby, k in tags.get(TAG_D3D, []):
            v = bytearray(kv[k])
            for i in range(256):
                h = struct.unpack_from("<h", v, i * 2)[0]
                struct.pack_into("<h", v, i * 2, max(h - amount, -64))
            out[k] = bytes(v)
        for tag in (TAG_BE, TAG_PT, TAG_RT, TAG_ENT):
            for suby, k in tags.get(tag, []):
                try:
                    items = concat_compounds(kv[k])
                    for _, val in items:
                        bump_le(val, -amount)
                    out[k] = write_compounds(items)
                except Exception as e:
                    log(f"  ! chunk ({x},{z}) tag {tag}: {e} — zostawiam bez zmian")
        for suby, k in tags.get(TAG_SUMY, []):
            out.pop(k, None)
    ow_actor_ids = set()
    any_digp = False
    for k in list(out):
        if k.startswith(b"digp"):
            any_digp = True
            body = k[4:]
            if len(body) == 8 or (len(body) == 12 and struct.unpack_from("<i", body, 8)[0] == 0):
                v = out[k]
                for i in range(0, len(v) - 7, 8):
                    ow_actor_ids.add(bytes(v[i:i + 8]))
    for k in list(out):
        is_actor = k.startswith(b"actorprefix") and (not any_digp or bytes(k[11:19]) in ow_actor_ids)
        is_player = k == b"~local_player" or k.startswith(b"player_")
        if not (is_actor or is_player):
            continue
        try:
            name, val, _ = nbt_le_read(out[k], 0)
            if is_player and val[0] == "comp":
                dim_t = val[1].get("DimensionId")
                if dim_t and dim_t[1] != 0:
                    continue
            bump_le(val, -amount)
            if is_player and val[0] == "comp":
                spy = val[1].get("SpawnY")
                if spy and spy[0] == "i" and -64 <= spy[1] - 0 <= 320:
                    val[1]["SpawnY"] = ("i", max(spy[1] - amount, -62))
            out[k] = nbt_le_write(name, val)
        except Exception as e:
            log(f"  ! {k[:16]}: {e}")
    write_db(db, out)
    ldp = os.path.join(world, "level.dat")
    ver, name, val = read_level_dat(ldp)
    d = val[1]
    fwl = d.get("FlatWorldLayers")
    if fwl and fwl[0] == "str":
        try:
            cfg = json.loads(fwl[1])
            expanded = []
            for L in cfg.get("block_layers", []):
                expanded.extend([L] * int(L.get("count", 1)))
            if len(expanded) > ds * 16:
                remaining = expanded[amount:] if len(expanded) > amount else expanded[-1:]
                runs = []
                for L in remaining:
                    nm = L.get("block_name")
                    if runs and runs[-1]["block_name"] == nm:
                        runs[-1]["count"] += 1
                    else:
                        runs.append({"block_name": nm, "count": 1})
                _f0 = str(runs[0].get("block_name", "")) if runs else ""
                if runs and (not floor_hint or _f0 == norm_block(base_block(floor_hint)) or _f0.endswith("bedrock")):
                    if _f0.endswith("bedrock"):
                        pass
                    elif int(runs[0].get("count", 1)) > 1:
                        runs[0]["count"] = int(runs[0]["count"]) - 1
                        runs.insert(0, {"block_name": "minecraft:bedrock", "count": 1})
                    else:
                        runs[0] = {"block_name": "minecraft:bedrock", "count": 1}
                cfg["block_layers"] = runs
                d["FlatWorldLayers"] = ("str", json.dumps(cfg, separators=(",", ":")))
                log("level.dat: FlatWorldLayers przycięte (dno = bedrock)")
        except Exception as e:
            log(f"  ! FlatWorldLayers: {e}")
    sp = d.get("SpawnY")
    if sp and sp[0] == "i" and -64 <= sp[1] <= 320:
        d["SpawnY"] = ("i", max(sp[1] - amount, -62))
        log(f"level.dat: SpawnY -> {d['SpawnY'][1]}")
    write_level_dat(ldp, ver, name, val)
    log("Bedrock: gotowe")


def run_bedrock(plan: Plan, world: str) -> None:
    vname, post118, spawn_y, gen = bedrock_world_info(world)
    log(T(f"Wykryto świat BEDROCK (wersja {vname}).", f"BEDROCK world detected (version {vname})."))
    if plan.mode not in ("raise", "lower"):
        raise ToolError(T("Świat Bedrock: dostępne są tryby podniesienia i obniżenia (Bedrock nie obsługuje zmiany wysokości wymiaru).",
                          "Bedrock world: raise and lower modes are available (Bedrock cannot change dimension height)."))
    if not post118:
        raise ToolError(T("Ten świat Bedrock jest w starym formacie (sprzed 1.18). Otwórz go raz w aktualnym Minecrafcie, zapisz i spróbuj ponownie.",
                          "This Bedrock world uses the pre-1.18 format. Open it once in current Minecraft, save, and try again."))
    if gen != 2:
        log(T("  UWAGA: generator nie jest superflat — nowe chunki mogą nie pasować do podniesionych.",
              "  NOTE: the generator is not superflat — new chunks may not match the raised ones."))
    marker = os.path.join(world, "substrata.json")
    if plan.mode == "lower":
        amount = -plan.delta
        if amount <= 0 or amount % 16 != 0:
            raise ToolError(T(f"Obniżenie ({amount}) musi być dodatnią wielokrotnością 16.",
                              f"The lowering amount ({amount}) must be a positive multiple of 16."))
        if os.path.exists(marker) and not plan.force:
            with open(marker, "r", encoding="utf-8") as f:
                prev_l = json.load(f)
            raise ToolError(T(f"Ten świat był już przetworzony ({prev_l.get('date')}). Użyj --force, żeby uruchomić ponownie.",
                              f"This world was already processed ({prev_l.get('date')}). Use --force to run again."))
        log(T(f"TRYB: OBNIŻENIE ŚWIATA BEDROCK o {amount} kratek (dolne {amount} kratek zostanie usunięte).",
              f"MODE: LOWER THE BEDROCK WORLD by {amount} blocks (the bottom {amount} blocks are deleted)."))
        if plan.dry_run:
            log(T("=== TRYB PODGLĄDU — dla Bedrocka podgląd kończy się tutaj ===",
                  "=== PREVIEW MODE — for Bedrock the preview ends here ==="))
            return
        if plan.backup:
            log(T("Robię kopię zapasową świata...", "Creating a world backup..."))
            b = make_backup(world)
            log(T(f"  kopia: {b}", f"  backup: {b}"))
        floor_hint = plan.floor_hint
        if floor_hint is None and os.path.exists(marker):
            try:
                with open(marker, "r", encoding="utf-8") as f:
                    _prevm = json.load(f)
                if str(_prevm.get("mode", "")).startswith("raise"):
                    floor_hint = _prevm.get("floor") or DEFAULT_FLOOR
            except Exception:
                pass
        lower_bedrock_world(world, amount, force=plan.force, floor_hint=floor_hint)
        with open(marker, "w", encoding="utf-8") as f:
            json.dump({"tool": TOOL_NAME, "date": _dt.datetime.now().isoformat(timespec="seconds"),
                       "mode": "lower-bedrock", "lowered_by": amount}, f, indent=2, ensure_ascii=False)
        log("")
        log(T("GOTOWE.", "DONE."))
        return
    delta = plan.delta
    if delta <= 0 or delta % 16 != 0:
        raise ToolError(T(f"Suma warstw ({delta}) musi być dodatnią wielokrotnością 16.",
                          f"Layer total ({delta}) must be a positive multiple of 16."))
    for n, h in plan.below:
        if is_door(n) or is_standing_sign(n):
            raise ToolError(T("Drzwi i tabliczki nie są obsługiwane w światach Bedrock — wybierz inne bloki.",
                              "Doors and signs are not supported for Bedrock worlds — pick other blocks."))
    if plan.fill:
        errs = validate_fill(plan.below, plan.scatter)
        if errs:
            raise ToolError(chr(10).join(errs))
    marker = os.path.join(world, "substrata.json")
    prev = None
    if os.path.exists(marker):
        with open(marker, "r", encoding="utf-8") as f:
            prev = json.load(f)
        if not plan.force:
            raise ToolError(T(f"Ten świat był już przetworzony ({prev.get('date')}). Użyj --force, żeby uruchomić ponownie.",
                              f"This world was already processed ({prev.get('date')}). Use --force to run again."))
    stand = -60
    log(T(f"TRYB: PODNIESIENIE ŚWIATA BEDROCK o {delta} kratek.", f"MODE: RAISE THE BEDROCK WORLD by {delta} blocks."))
    log(T(f"Powierzchnia (typowo Y={stand}) wyląduje na Y={stand + delta}.",
          f"The surface (typically Y={stand}) will land at Y={stand + delta}."))
    if plan.dry_run:
        log(T("=== TRYB PODGLĄDU — dla Bedrocka podgląd kończy się tutaj (pełna walidacja przy wykonaniu) ===",
              "=== PREVIEW MODE — for Bedrock the preview ends here (full validation happens on run) ==="))
        return
    if plan.backup:
        log(T("Robię kopię zapasową świata...", "Creating a world backup..."))
        b = make_backup(world)
        log(T(f"  kopia: {b}", f"  backup: {b}"))
    try:
        bed_v = tuple(int(p) for p in vname.split(".")[:3])
    except ValueError:
        bed_v = (1, 21, 40)
    below = [(bedrock_block_name(base_block(n), bed_v), h) for n, h in plan.below]
    scatter_b = [(bedrock_block_name(base_block(n), bed_v), y1, y2, p) for n, y1, y2, p in plan.scatter]
    floor_b = bedrock_block_name(base_block(plan.floor), bed_v) if plan.floor else None
    raise_bedrock_world(world, delta, below, scatter_b, floor=floor_b,
                        caves=plan.caves, cave_lo=-64 + 2, cave_hi=-64 + delta - 4,
                        jobs=max(1, int(getattr(plan, "jobs", 1) or 1)))
    try:
        kv2 = read_db(os.path.join(world, "db"))
        nb = below[0][0].encode("utf-8")
        pat = struct.pack("<H", len(nb)) + nb
        ok_v = None
        for k2, v2 in kv2.items():
            pk2 = parse_key(k2)
            if pk2 and pk2[3] == TAG_SUB and pk2[2] == 0 and pk2[4] == MIN_SUB:
                ok_v = pat in v2
                break
        if ok_v:
            log(T("✓ Weryfikacja: baza czyta się poprawnie, dolna sekcja zgodna z planem.",
                  "✓ Verification: the database reads back fine and the bottom section matches the plan."))
        elif ok_v is False:
            log(T("! Weryfikacja: dolna sekcja nie zawiera oczekiwanego bloku — sprawdź świat w grze.",
                  "! Verification: the bottom section does not contain the expected block — check the world in game."))
    except Exception as e:
        log(T(f"  (weryfikacja pominięta: {e})", f"  (verification skipped: {e})"))
    with open(marker, "w", encoding="utf-8") as f:
        json.dump({"tool": TOOL_NAME, "date": _dt.datetime.now().isoformat(timespec="seconds"),
                   "mode": "raise-bedrock", "raised_by": delta, "below": plan.below}, f, indent=2, ensure_ascii=False)
    log("")
    log(T("GOTOWE.", "DONE."))
    log(T(f"Po wejściu do gry staniesz na Y={stand + delta}, a w dół wykopiesz się aż do bedrocka na -64.",
          f"In game you will stand at Y={stand + delta} and can dig down to bedrock at -64."))


def run(plan: Plan) -> None:
    global _ZLIB_LEVEL
    _ZLIB_LEVEL = int(getattr(plan, "zlib_level", 6) or 6)
    world = os.path.abspath(plan.world)
    log(TOOL_NAME)
    log(T(f"Świat: {world}", f"World: {world}"))
    if world_is_open(world):
        raise ToolError(T("Świat jest otwarty w grze (session.lock zablokowany). Wyjdź ze świata / zamknij Minecrafta i spróbuj ponownie.", "The world is open in the game (session.lock is locked). Leave the world / close Minecraft and try again."))

    if is_bedrock_world(world):
        run_bedrock(plan, world)
        return

    marker = os.path.join(world, "substrata.json")
    legacy_marker = os.path.join(world, "deeper_world.json")
    if not os.path.exists(marker) and os.path.exists(legacy_marker):
        marker_read = legacy_marker
    else:
        marker_read = marker
    prev_marker = None
    if os.path.exists(marker_read):
        try:
            with open(marker_read, "r", encoding="utf-8") as f:
                prev_marker = json.load(f)
        except (json.JSONDecodeError, OSError):
            raise ToolError(T("Plik substrata.json w świecie jest nieczytelny — wygląda na przerwane uruchomienie. Przywróć kopię z substrata_backups (albo usuń substrata.json, jeśli świat na pewno jest cały).",
                              "The substrata.json marker in the world is unreadable — looks like an interrupted run. Restore the copy from substrata_backups (or delete substrata.json if the world is definitely intact)."))
        if prev_marker.get("stage") == "w_trakcie" and (plan.mode in ("raise", "lower") or prev_marker.get("mode") in ("raise", "lower")):
            raise ToolError(T("Poprzednie PODNIESIENIE zostało przerwane w trakcie zapisu — część świata może być już przesunięta i ponowne uruchomienie (nawet z --force) przesunęłoby ją DRUGI raz. Przywróć kopię z substrata_backups i uruchom od nowa.",
                              "The previous RAISE was interrupted mid-write — part of the world may already be shifted and running again (even with --force) would shift it TWICE. Restore the copy from substrata_backups and start over."))
        if plan.mode == "lower" and prev_marker.get("stage") == "gotowe":
            pass
        elif not plan.force:
            raise ToolError(T(f"Ten świat był już przetworzony ({prev_marker.get('date')}). Jeśli chcesz uruchomić ponownie (np. NAPRAWA po otwarciu świata bez moda), użyj --force.", f"This world was already processed ({prev_marker.get('date')}). To run again (e.g. REPAIR after opening without the mod), use --force."))

    old_min_y, dv, sampled, gen_type, fam = detect_world(world, plan.new_min_y)
    log(T(f"DataVersion świata: {dv}", f"World DataVersion: {dv}"))
    if DV_NEWCHUNK <= dv < MIN_SUPPORTED_DATAVERSION:
        raise ToolError(T(f"Świat jest zapisany w snapshocie 1.18 (DataVersion {dv}) — chunki mają format przejściowy, którego nie ruszam. Otwórz świat w pełnym wydaniu 1.18+ (albo użyj Optimize World) i spróbuj ponownie.",
                          f"This world was saved in a 1.18 snapshot (DataVersion {dv}) — its chunks use a transitional format this tool will not touch. Open the world in a full 1.18+ release (or use Optimize World) and try again."))
    if plan.mode in ("raise", "lower"):
        pass
    elif dv > MAX_DEEPEN_DATAVERSION and not plan.force:
        raise ToolError(T(f"Świat jest w wersji {version_name_of(dv)} — nowszej niż ostatnia przetestowana (26.2). Formaty datapacków zmieniają się między wersjami; użyj trybu podniesienia świata (--raise) albo --force na własne ryzyko.",
                          f"This world is version {version_name_of(dv)} — newer than the last tested one (26.2). Datapack formats change between versions; use raise mode (--raise) or --force at your own risk."))
    if plan.mode == "deepen" and plan.install_mod and not plan.use_datapack and not (3953 <= dv <= MAX_SUPPORTED_DATAVERSION):
        log(T(f"  UWAGA: mod NeoForge jest przygotowany pod 1.21/1.21.1, a świat to {version_name_of(dv)} — przełączam na datapack (bezpieczniejszy dla tej wersji).",
              f"  NOTE: the NeoForge mod targets 1.21/1.21.1 and this world is {version_name_of(dv)} — switching to a datapack (safer for this version)."))
        plan.install_mod = False
        plan.use_datapack = True
    if plan.mode == "deepen" and dv != SUPPORTED_DATAVERSION:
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
        if plan.mode == "lower":
            raise ToolError(T(f"Świat jest w wersji {version_name_of(dv)} — obniżanie obsługuję od Minecrafta 1.18. Dla starszej wersji przywróć kopię zapasową zamiast obniżać.",
                              f"This world is version {version_name_of(dv)} — lowering is supported from Minecraft 1.18. For an older version restore a backup instead."))
        if plan.mode != "raise":
            raise ToolError(T(f"Świat jest w wersji {version_name_of(dv)} — pogłębianie w dół (ujemne Y) istnieje dopiero od Minecrafta 1.18. Dla tej wersji użyj trybu podniesienia świata (--raise).",
                              f"This world is version {version_name_of(dv)} — deepening (negative Y) only exists since Minecraft 1.18. Use raise mode (--raise) for this version."))

    if plan.mode == "raise":
        run_raise(plan, world, marker, prev_marker, dv)
        return
    if plan.mode == "lower":
        run_lower(plan, world, marker, prev_marker, dv)
        return

    if plan.new_min_y % 16 != 0:
        raise ToolError(T("Nowe min_y musi być wielokrotnością 16 (np. -128, -192, -304).", "New min_y must be a multiple of 16 (e.g. -128, -192, -304)."))
    if plan.repair and plan.old_min_y == plan.new_min_y:

        if not prev_marker or prev_marker.get("new_min_y") != plan.new_min_y:
            raise ToolError(T("Tryb naprawy wymaga pliku deeper_world.json z poprzedniego uruchomienia w folderze świata.", "Repair mode requires the deeper_world.json marker from a previous run in the world folder."))
        plan.old_min_y = int(prev_marker["old_min_y"])
        plan.old_height = int(prev_marker["new_height"]) - (plan.old_min_y - plan.new_min_y)
        log(T(f"TRYB NAPRAWY: pierwotne dno {plan.old_min_y}, docelowe {plan.new_min_y} (z deeper_world.json)", f"REPAIR MODE: original bottom {plan.old_min_y}, target {plan.new_min_y} (from deeper_world.json)"))
    elif prev_marker and prev_marker.get("new_height") and int(prev_marker.get("new_min_y", 10**9)) == plan.old_min_y:
        real_h = int(prev_marker["new_height"])
        if real_h != plan.old_height:
            log(T(f"Marker z poprzedniego pogłębienia: wysokość świata = {real_h} (nie {plan.old_height}) — używam wartości z markera.",
                  f"Marker from the previous deepen: world height = {real_h} (not {plan.old_height}) — using the marker value."))
            plan.old_height = real_h
    if plan.new_min_y >= plan.old_min_y:
        raise ToolError(T(f"Nowe min_y ({plan.new_min_y}) musi być niższe niż obecne ({plan.old_min_y}). (Świat już pogłębiony? Jeśli był otwarty bez moda i stracił dół — użyj --force --repair.)",
                          f"New min_y ({plan.new_min_y}) must be lower than the current one ({plan.old_min_y}). (World already deepened? If it was opened without the mod and lost its depth — use --force --repair.)"))
    if plan.new_min_y < -2032:
        raise ToolError(T("min_y nie może być niższe niż -2032.", "min_y cannot be lower than -2032."))
    total_below = sum(layer_height(n, h) for n, h in plan.below)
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
    if plan.caves and plan.fill:
        plan.cave_lo = plan.new_min_y + 2
        plan.cave_hi = plan.old_min_y - 4
        log(T(f"Jaskinie: ~{plan.caves:g}% wypełnienia zostanie wydrążone (Y {plan.cave_lo}..{plan.cave_hi}).",
              f"Caves: ~{plan.caves:g}% of the fill will be carved out (Y {plan.cave_lo}..{plan.cave_hi})."))
    log("")

    col = plan.column() if plan.fill else {}

    if plan.dry_run:
        log(T("=== TRYB PODGLĄDU (dry-run) — nic nie zapisuję ===", "=== PREVIEW MODE (dry-run) — nothing is written ==="))


    if not plan.dry_run and plan.backup:
        log(T("Robię kopię zapasową świata...", "Creating a world backup..."))
        b = make_backup(world)
        log(T(f"  kopia: {b}", f"  backup: {b}"))


    level_path = os.path.join(world, "level.dat")
    level = load_level_dat(level_path)
    external_wgs_root: Optional[TCompound] = None
    ext_ow: Optional[TCompound] = None
    if overworld_stem(level) is None:
        ext = load_wgs_external(world)
        if ext is not None:
            external_wgs_root, ext_ow = ext
            log(T("world_gen_settings.dat: generator w osobnym pliku (26.1+).", "world_gen_settings.dat: generator in the separate file (26.1+)."))
    new_layers: Optional[List[Tuple[str, int]]] = None
    already_padded = False
    cur = current_flat_layers_ow(ext_ow) if ext_ow is not None else current_flat_layers(level)
    if cur is not None:
        if prev_marker and prev_marker.get("layers_after") and [tuple(x) for x in prev_marker["layers_after"]] == cur:
            already_padded = True
        else:


            cur_expanded: List[str] = []
            for n, h in cur:
                cur_expanded.extend([n] * h)
            prof_expanded = expand_profile_for_generator(plan.below) if plan.fill \
                else ["minecraft:air"] * plan.delta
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
                "tool": TOOL_NAME, "date": _dt.datetime.now().isoformat(timespec="seconds"), "stage": stage,
                "mode": "deepen", "old_min_y": plan.old_min_y, "new_min_y": plan.new_min_y, "new_height": plan.new_height,
                "below": plan.below, "floor": plan.floor, "fill": plan.fill, "installed": installed,
                "layers_after": new_layers,
            }, f, indent=2, ensure_ascii=False)

    if not already_padded:
        new_layers = patch_flat_layers_ow(ext_ow, plan) if ext_ow is not None else patch_flat_layers(level, plan)
        if new_layers is None:
            log(T("level.dat: generator NIE jest superflat — pomijam warstwy (nowe chunki generuje inny generator; pod nim będzie pusto).", "level.dat: generator is NOT superflat — skipping layers (new chunks use another generator)."))
        else:
            log("level.dat: nowe warstwy superflat (od dołu): " + ", ".join(f"{n.split(':',1)[-1]}x{h}" for n, h in new_layers))
            if not plan.dry_run:

                write_marker("w_trakcie", None)
                if ext_ow is not None:
                    save_wgs_external(world, external_wgs_root)
                else:
                    save_level_dat(level_path, level)
    if not plan.dry_run:
        write_marker("w_trakcie", None)


    region_dir = overworld_paths(world)["region"]
    stats = Stats()
    if os.path.isdir(region_dir):
        files = sorted(f for f in os.listdir(region_dir) if f.endswith(".mca"))
        process_regions(files, region_dir, plan, stats, col, T("pogłębianie chunków", "deepening chunks"))
    else:
        log(T("Brak folderu region — świat bez chunków?", "No region folder — a world without chunks?"))
    log(T(f"Chunki: {stats.chunks_total} łącznie, {stats.chunks_patched} zmienionych, {stats.sections_added} sekcji dodanych, {stats.floor_replaced} bloków bedrocka na dnie zamienionych, {stats.chunks_raw} przepisanych 1:1, {stats.chunks_old_format} w starym formacie, naprawionych (pusty dół): {stats.chunks_repaired}, ostrzeżeń: {stats.warnings}",
          f"Chunks: {stats.chunks_total} total, {stats.chunks_patched} changed, {stats.sections_added} sections added, {stats.floor_replaced} floor bedrock replaced, {stats.chunks_raw} copied 1:1, {stats.chunks_old_format} old-format, repaired (empty bottom): {stats.chunks_repaired}, warnings: {stats.warnings}"))
    if stats.chunks_old_format > 0:
        log(T(f"  !!! UWAGA: {stats.chunks_old_format} chunków jest w STARYM formacie (świat migrowany ze starszej wersji) i NIE zostało pogłębionych — pod nimi będzie pustka poniżej starego dna. Zalecenie: przywróć kopię, w Minecrafcie użyj „Optymalizuj świat” i uruchom ponownie.",
              f"  !!! WARNING: {stats.chunks_old_format} chunks are in the OLD format (world migrated from an older version) and were NOT deepened — below them there will be void under the old bottom. Recommendation: restore the backup, run \"Optimize World\" in Minecraft, then try again."))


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
        verify_after(world, plan)

    log("")
    log(T("GOTOWE.", "DONE.") if not plan.dry_run else T("Podgląd zakończony (nic nie zmieniono).", "Preview finished (nothing changed)."))
    log(T("Po uruchomieniu gry sprawdź: F3 -> Y, oraz czy da się postawić blok np. na Y=" + str(plan.new_min_y + 5) + ".", "In game, check F3 -> Y and try placing a block at e.g. Y=" + str(plan.new_min_y + 5) + "."))
    log(T("Jeśli coś nie gra: usuń mod z folderu mods i przywróć kopię zapasową.", "If something is wrong: remove the mod from mods and restore the backup."))


DEFAULT_NEW_MIN_Y = -304
DEFAULT_BELOW = "bedrock:1,deepslate:102,stone:100,dirt:37"
DEFAULT_FLOOR = "dirt"


def build_plan_from_args(a) -> Plan:
    if a.raise_by and a.lower_by:
        raise ToolError(T("--raise i --lower naraz nie mają sensu — wybierz jedno.",
                          "--raise and --lower together make no sense — pick one."))
    if a.lower_by:
        return Plan(world=a.world, old_min_y=a.old_min_y, old_height=a.old_height, new_min_y=None,
                    below=[("minecraft:air", a.lower_by)], floor=None, fill=False, mode="lower",
                    relight=a.relight, repair=False, dry_run=a.dry_run, install_mod=False,
                    use_datapack=False, force=a.force, backup=not a.no_backup, out_dir=a.out or "",
                    all_dims=a.all_dims, jobs=(default_jobs() if a.jobs == 0 else max(1, a.jobs)))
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
        try:
            scatter.append((norm_block(parts[0]), int(parts[1]), int(parts[2]), float(parts[3])))
        except ValueError:
            raise ToolError(T(f"--scatter: zły format '{spec}' (blok:y1:y2:procent — y całkowite, procent liczbą)",
                              f"--scatter: bad format '{spec}' (block:y1:y2:percent — integer y, numeric percent)"))
    bad_names = unknown_block_names(below, scatter, floor)
    if bad_names:
        raise ToolError(T("Nieznane bloki (literówka? w grze stałyby się powietrzem): " + ", ".join(bad_names),
                          "Unknown blocks (typo? they would turn into air in game): " + ", ".join(bad_names)))
    sign_lines = [l for l in a.sign_text.split("|")][:4] if a.sign_text else None
    if not (0.0 <= a.caves <= 50.0):
        raise ToolError(T("--caves: podaj procent w zakresie 0-50.", "--caves: give a percentage in the 0-50 range."))
    return Plan(world=a.world, old_min_y=a.old_min_y, old_height=a.old_height, new_min_y=a.new_min_y,
                below=below, floor=floor if fill else None, fill=fill, mode=mode,
                relight=a.relight, repair=a.repair, dry_run=a.dry_run,
                install_mod=not a.no_install_mod, use_datapack=a.datapack, force=a.force,
                backup=not a.no_backup, out_dir=a.out or "", scatter=scatter, sign_lines=sign_lines,
                caves=a.caves, all_dims=a.all_dims,
                jobs=(default_jobs() if a.jobs == 0 else max(1, a.jobs)))


def verify_after(world: str, plan: Plan) -> None:
    try:
        expect_min = plan.new_min_y if plan.mode == "deepen" else plan.old_min_y
        expect_sec = expect_min // 16
        if plan.mode == "lower":
            bottom_block = "minecraft:bedrock"
        else:
            bottom_block = base_block(plan.below[0][0]) if (plan.fill and plan.below) else None
        region_dir = overworld_paths(world)["region"]
        if not os.path.isdir(region_dir):
            return
        checked = good = 0
        for fn in sorted(f for f in os.listdir(region_dir) if f.endswith(".mca"))[:2]:
            for e in region_load(os.path.join(region_dir, fn)).values():
                if e.raw_sectors is not None:
                    continue
                try:
                    _, root = nbt_load(_decompress(e.ctype, e.data))
                except Exception:
                    continue
                if "yPos" not in root:
                    continue
                checked += 1
                ok = int(root["yPos"]) == expect_sec
                if ok and bottom_block:
                    found = False
                    for s in root.get("sections", []):
                        if int(s.get("Y", 0)) == expect_sec and "block_states" in s:
                            pal = s["block_states"].get("palette")
                            if isinstance(pal, TList):
                                names = {str(p2.get("Name", "")) for p2 in pal}
                                found = bottom_block in names
                            break
                    ok = found
                if ok:
                    good += 1
                if checked >= 12:
                    break
            if checked >= 12:
                break
        if checked and good == checked:
            log(T(f"✓ Weryfikacja: {good}/{checked} sprawdzonych chunków zgodnych z planem.",
                  f"✓ Verification: {good}/{checked} sampled chunks match the plan."))
        elif checked:
            log(T(f"! Weryfikacja: tylko {good}/{checked} chunków zgodnych — sprawdź świat w grze; w razie problemu przywróć kopię z substrata_backups.",
                  f"! Verification: only {good}/{checked} chunks match — check the world in game; if something is wrong restore the backup from substrata_backups."))
    except Exception as e:
        log(T(f"  (weryfikacja pominięta: {e})", f"  (verification skipped: {e})"))


def check_world(world: str) -> None:
    world = os.path.abspath(world)
    log(TOOL_NAME)
    log(T(f"SPRAWDZANIE ŚWIATA (tylko odczyt): {world}", f"WORLD CHECK (read-only): {world}"))
    if not os.path.isdir(world) or not os.path.isfile(os.path.join(world, "level.dat")):
        raise ToolError(T("To nie jest folder świata (brak level.dat).", "Not a world folder (no level.dat)."))
    if world_is_open(world):
        log(T("! Świat wygląda na OTWARTY w grze — zamknij Minecrafta przed jakąkolwiek operacją.",
              "! The world looks OPEN in the game — close Minecraft before any operation."))
    for mfile in ("substrata.json", "deeper_world.json"):
        mp = os.path.join(world, mfile)
        if os.path.exists(mp):
            try:
                with open(mp, "r", encoding="utf-8") as f:
                    m = json.load(f)
                stage = m.get("stage", "?")
                log(T(f"Marker {mfile}: tryb={m.get('mode', '?')}, data={m.get('date', '?')}, etap={stage}",
                      f"Marker {mfile}: mode={m.get('mode', '?')}, date={m.get('date', '?')}, stage={stage}"))
                if stage == "w_trakcie":
                    log(T("  !!! Poprzednia operacja została PRZERWANA — świat może być w połowie przerobiony. Zalecane: przywróć kopię z substrata_backups.",
                          "  !!! The previous operation was INTERRUPTED — the world may be half-processed. Recommended: restore the backup from substrata_backups."))
            except Exception:
                log(T(f"! Marker {mfile} jest NIECZYTELNY (przerwany zapis?).", f"! Marker {mfile} is UNREADABLE (interrupted write?)."))
    if is_bedrock_world(world):
        vname, post118, spawn_y, gen = bedrock_world_info(world)
        log(T(f"Edycja: BEDROCK, wersja {vname}, generator {'superflat' if gen == 2 else gen}, format {'1.18+' if post118 else 'PRZED 1.18'}",
              f"Edition: BEDROCK, version {vname}, generator {'superflat' if gen == 2 else gen}, format {'1.18+' if post118 else 'PRE-1.18'}"))
    else:
        try:
            old_min, dv, sampled, gen, fam = detect_world(world)
            log(T(f"Edycja: JAVA, wersja {version_name_of(dv)} (DataVersion {dv}), dno {old_min}, generator {gen or '?'}, {sampled} chunków sprawdzonych",
                  f"Edition: JAVA, version {version_name_of(dv)} (DataVersion {dv}), bottom {old_min}, generator {gen or '?'}, {sampled} chunks sampled"))
        except ToolError as e:
            log(T(f"! Problem ze światem: {e}", f"! World problem: {e}"))
    dp = os.path.join(world, "datapacks", "deeper_world")
    if os.path.isdir(dp):
        log(T("Datapack deeper_world: zainstalowany w świecie (tryb pogłębienia).",
              "deeper_world datapack: installed in the world (deepen mode)."))
    buks = list_backups(os.path.basename(world))
    if buks:
        log(T(f"Kopie zapasowe tego świata: {len(buks)} (najnowsza: {buks[0][2]}, {buks[0][3] // (1024 * 1024)} MB)",
              f"Backups of this world: {len(buks)} (newest: {buks[0][2]}, {buks[0][3] // (1024 * 1024)} MB)"))
    else:
        log(T("Kopie zapasowe tego świata: BRAK w substrata_backups.", "Backups of this world: NONE in substrata_backups."))
    try:
        free = shutil.disk_usage(world).free
        wsize = _dir_size(world)
        log(T(f"Rozmiar świata: {wsize // (1024 * 1024)} MB, wolne miejsce: {free // (1024 * 1024)} MB",
              f"World size: {wsize // (1024 * 1024)} MB, free disk space: {free // (1024 * 1024)} MB"))
        if free < wsize * 2:
            log(T("! Mało miejsca na dysku — kopia zapasowa + operacja mogą się nie zmieścić.",
                  "! Low disk space — the backup plus the operation may not fit."))
    except OSError:
        pass
    log(T("KONIEC RAPORTU — nic nie zostało zmienione.", "END OF REPORT — nothing was changed."))


def main_cli(argv: List[str]) -> int:
    p = argparse.ArgumentParser(
        description="Substrata — expand a flat Minecraft world downward without touching any builds. "
                    "Works with worlds from 1.8/1.12 up to the newest version, on any loader "
                    "(vanilla / Fabric / Forge / NeoForge).")
    p.add_argument("world", nargs="?", default="", help="world folder (the one containing level.dat)")
    p.add_argument("--raise", dest="raise_by", type=int, default=0, metavar="N",
                   help="RAISE MODE: shift the whole world up by N blocks (multiple of 16, e.g. 240) "
                        "and fill the bottom with --below layers. 100%% vanilla — no mod/datapack, any version.")
    p.add_argument("--lower", dest="lower_by", type=int, default=0, metavar="N",
                   help="LOWER MODE: shift the whole world down by N blocks (multiple of 16). "
                        "The bottom N blocks are DELETED (use to undo a raise). MC 1.18+ and Bedrock.")
    p.add_argument("--new-min-y", type=int, default=DEFAULT_NEW_MIN_Y,
                   help=f"deepen mode: new world bottom, multiple of 16 (default {DEFAULT_NEW_MIN_Y}; MC 1.18-26.2)")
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
    p.add_argument("--caves", type=float, default=0.0, metavar="PCT",
                   help="carve caves in the new fill, approx PCT percent of blocks (0-50)")
    p.add_argument("--all-dims", action="store_true",
                   help="raise mode: also shift the Nether and the End by the same amount when they fit "
                        "(a dimension with blocks near its ceiling, like the vanilla Nether roof, is skipped)")
    p.add_argument("--jobs", type=int, default=0, metavar="N",
                   help="how many CPU cores to use (0 = auto, 1 = single core). Big speed-up on large worlds.")
    p.add_argument("--check", action="store_true",
                   help="read-only world report (version, format, marker, backups, disk space) and exit")
    p.add_argument("--list-backups", action="store_true",
                   help="list backups stored in substrata_backups and exit")
    p.add_argument("--restore", default="", metavar="BACKUP_NAME",
                   help="restore the named backup from substrata_backups into the world path")
    p.add_argument("--sign-text", default="", metavar="L1|L2|L3|L4",
                   help="text for sign layers (up to 4 lines separated by |)")
    p.add_argument("--lang", default="en", choices=["en", "pl"], help="log language (default en)")
    a = p.parse_args(argv)
    set_lang(a.lang)

    logf = None
    read_only_mode = a.check or a.list_backups or bool(a.restore)
    try:
        if a.world and not read_only_mode:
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
        if a.list_backups:
            buks = list_backups()
            if not buks:
                log(T("Brak kopii w substrata_backups.", "No backups in substrata_backups."))
            for name, _p2, date, size in buks:
                log(f"  {name}  ({date}, {size // (1024 * 1024)} MB)")
            return 0
        if not a.world:
            log(T("BŁĄD: podaj folder świata.", "ERROR: give a world folder."))
            return 2
        if a.check:
            check_world(a.world)
            return 0
        if a.restore:
            bpath = os.path.join(backups_root(), a.restore)
            restore_backup(a.world, bpath)
            return 0
        run(build_plan_from_args(a))
    except ToolError as e:
        log(f"\n{T('BŁĄD', 'ERROR')}: {e}")
        return 2
    finally:
        _log_sink = prev_sink
        if logf:
            logf.close()
    return 0


GEAR_PNG_B64 = "iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAAQMElEQVR4nO1be4xU13n/zuPemVnAYVnYLakfPGzsbqT8k9hpcaW1I4XKUiulbQb7jzhm1wbUOgFsVLV1Vc2uqqaRWhwgcaOFBHBcqTaTtpFayaotxazU0CTuvyE2Nm9qwsIC9b5m7nlVv+/euzu7wO4stjcu9EhXLPee873O9z5nBM37CGLTps36Wl/27Om3RCLMP0238BDzhahSqci+vj7/B93bVhV09BXnTAghMH4hRFAqEnVrvv/P+3cez+fOB12a5mkcOXKEmdVC3FUsliqJkWCcv4UQKI4K5EbtABEdz+feVALIRxDhznoybm1iHFFQ6VvhQvAK32ieh54vRIOdnam6+7BGSqWJEuh+ij8EwjvhkzWNc+djSJrnEYjMjXz72AigUqlIOC/82+QSUS6XoerYbUEiJNefyd+w+zpbIz4imiZR0hzGdO88k7fOGKBqteoa36/v2fZSFBe+bJI63mc+gFwUF5RJ6v9wcN/Ox5uBcyM0fSABdFUqeqCvz/7hhq+tLRRLf+HGxre88v1vHQOBjcQxAb29gUSa0PT0/MmiMeUeDl48TCGsJREegNe/JjGICkH8jIQ4LGR4o8WpN/bt+9th/ogd7u0VjczluB/9ytdWq5bS7npt/K//6cC3Due0fmgC6MoArt+w5X4ZRa9GUdxmkuSiN+6LB1/c+eP0e68rl9fLXBiPbnx2LXnaQJIe0VLfLqQk7xxZO7OZax2RVIqC92S9PUueXiVJB17Z+/zhSaYP+q5Kr2Kantj2oIzUD6M4XmpMMuSNeeTggd1vNisEMSv3sKu+Ps/M6+jfhRCt1hijtIqEkNY688fVfbv25tMf697+OaHFXxHRF8CIs5acs14IgUeEALUPHPunEMI5gSAhyCFDCiFIpbRUWrPgiOj1YMNfvrx/x0/zNeWerRu1iv4+BK+ddUZHURRCuOyt+R0IIaf9xgVQqcjQ2xse637mt4VW/yKEaHMO8VuoEIKXUgqltTCJeV6JaIcX9jkp5GallE6SegDTmaMV3vsJpqWUpPXUCGytJczJhYE5aWAgD2HEcUE4SDL4fhn0110w26M4etZZG7z3wCWJglMqAm1Dwbrff3n/N/9D9PaKmYQgZuIf6jY42CnaV115rVhqebg2NmaEFNHkDHAkSCktrDUX40JxqUnq+OCEEAoMYfewi6VSC7UsWEALFiykKI4ojgtTcCVJnUxiaHR0hMZGR2l8fIy1B1oEYYQQ2GlGcYGSeu2i1tFS52xIZZSllKDIB1NsaYlq42NvDB5fvK69/Ui4ngOdNRHq7OwM1WqfL9/9zCaT1H8itVrinYMqZ+EmRWyt8UqppSapQTvwTcHW47hIre0dtLh1CQtAysnUd7oJRFFEYqGg1iVLyPvAArhy+RJdvnSJkqQGISMaBJPUGBdwpnRM7iFrpVbaJPUhknLTwECfq1Qq4gP5gEoWVsqPP/1bqlj8MdQNHvmqtQjEUgrvIWxBS5cto/aO5RQXCuzQGk1gtpGbABxnUq/T4PlzdPHCBbYIKdlBIspMp50jD8zS1WoPVl964T+bCYmiGYK6urr0wMCALT+xdWNULOyxJmG9m0407LhYLNKdd62khYtuIwgjt+t8zqR9X01/LqRGQWEumB4Zfp9OnzpBtVqN/cc1hBl0FAtTq2+qvrhrb07zh54HlLu37IiiwtYsnOWJDDnnWH1vv2MFE+icZWZBaMqEZNWGrddrNVbxnAnMg4kUikX2DTAV9h/eT8BQSrOAz545yWah1ARqRo/waUx9V3X/7u0feh6QDdlVqcj2CxeKIim+K4jaodoIbSAMKo+dbyQcA4SD6f+5coWuXB6i8fFxFlYIUzUT5gymSqUSLW5to08sXszCgCAxGgUJTYBJZJoA04MrHAxx7e7BZctqA6naN5UNSmpylMtlAamGMf2NSEcdiD0p84Z3HsynjMEUJ+344sVBeuftX9CZ0ydoZGQkZUQpTngaH05+QuA5mIs1WMu+gE0nFQJwABdwAjfnFt57pmlMf4O1tFxuemNlM5PgTBBKyk9s+YyOos0mqWOLJWy8WCzR7XfcNWHrqQAkOefp5IljdOrEcTLGpEzKTG1TO58yOKKyzafCwRqsBQzAAszcZIALOIGbna4QEjSBNtAIWpstjGSzkmKASuxQXMtzKod95t0AwakAUi/tnafjx47SpaGhNLxldpzGbEIjhEMFogae1BT5Hb5lQhS8FjAACzBTAabOEjiBO13KUSkwbUrsmEtVKGebgGQIoeQXp0Y+o1XUlaS7r2CbsHt4+9zhpTvv6NixozQ6MsIM5LuGGI2d1lGs4kIJnDjv/RU8+Bvv8C1TCFYnrAUMwAJMwAYO4AJO4AYN7CeEUKANNIJWDt1ZJfmBBEDlcsqAsJvgpIQgD+cHB9XRsZxVMHd4+BdeemR4eEqoCsF7rSMZRbHwzr7mnOkJwX06KhRX4cHfeIdvmIO5WJMLAbAAE7AbcQE3aAAtqUMmJElMayPtMw3RxPfQ09OzaJhue0dJ1eG9C85Z0fFrn6Rfv/3OieoOKjl0cZBOnTzOf0/G6eB0VFDeu6PB0rZX9u94dSaEj3Zvf0Ro2imlWmMNegZCTeYZhu5asYralrZPwfvfZ0/T+V++h4gTpFTCeXd+Eb1/z759+4ZzHm5IA8rlMn8fDYu7oijuQC0CgAhtra1LWOoMBBlbUqdfnnsvzdQa1B7MO2vfrNVqa8E87LOrq6IzO2X7b3yHOZiLNVjbaA6ADRzAlRVLTANoAU3cXXXWg1bQ3MjDTDvMA8gb29EoglY8RHrsyBEjFi1/Pi60bEnqNeu90wsWLqK777l3ImvDLlwYPM/hK999Zl5rhKjj7v33H6hWv3epmQRlIuEqP7lE3Xbbz4SUq6y1XO3lWnDHnStpWXtHHgb5efedt2l0ZBhCsnGhqJP62O4wfO7Zls7O6OQhsiiKGmucPEUW1MQod299M4riz1qbeOecRI6PMHQtArATuQCiKEZ4Wlc9sPt17PDAQHPZWT63vGHLF6K48JoxCRc+ufO71gacPXOKawallNc6lsYk/1Xdv+v+2XAJJFLIJcpPfXVlKVq0olavpV+CWyGj+E5vkhIJuY2EKCBWwxOvXHU3V3ggBmoJlTz61pHGDNDBoydJ/Y0f7N/1+fLBg6q6fv11S9JrCj1b86XurT+K48LD1iRcDucZ4Zr7Otn5wRFC6KgcTxx/N02R06ypTsHvlFE87k1ymoQ6CbjFQpHGzfDJ6ne/fQK8682b+aDSkNMbZYv+c4UTG67E4rQORyoLoTQ0M+I4nvArYBi5PQST2yX3+RGugngRUwZ//vM59/mzNQIwpJDoJzJjqRY4xlkoFLPZgWlqxE9EhbjY8qccLdIKkh8ZaaKa/hsieg68T/QDhPB1k0DFrQ0OJ1hQjonDO90YkqI4nlLIpIUNpwfpeymltWZck0cfL2S5+ZxGtiYABmCRlEUwliZVnnF+YnFrxm9gmkAb6pI8VCa1cXRM0nQZmk5kTZJo8Jrj0fkfqSVwMwO2xqK8uuS+9phWmjIk5+w4jdYGJ7Zo7oPXWMBYKMalUiVOmTO/1VRvQQgtpnScA/OWyuJXdDL0cRsy/yPTeC4js3/RnbWEZ5YxTVMYklK6pBcU2/N3N0Bbepq8oNgOWI27fw2c1x4hWOYh5WWCN+5NTxdACLIQxTFa0THCF05qiqUWHRdLenrXxyTJlKNtNDMaqzWEA62jkiW5FsvQR5gr99kaARiAlZebebUJnI1+CDQ12j8GaAcP4AU8MW9xLMFrPkf39/fbPXv2oI251xv7ugMePNcJg6AjSRJqWbBwQgDo5CD8TITBtGDAUfgTRPRi+6c+NWcfkK0JgAFYeeM37Q4pxjnpBwTTBPyNYTCpjV0VBr2x4JX/7u/vt7d8IqSbSoVFOCyV+ixZPt2RY2OjE1Vg3q9rbW3jxmXjQAWslPpOufzkA9Vq39xTYaW+AxhTYQbGhQQsz0RBC2jKTpe8VEoKGw6jHP5AqXA5P3zsfvZ3Vaz/FV2XPETes+Y+tkPn0wQI9oc2Fjo5Df7BR3FBorCpJ/VHfvjSC0MQ9KFDJB96iHxfXx8Thd59wzv/xcefbivEhVeV1vc34sz7A/fc+xsc81nlpeKc4J2jb03Fmdjfe2X/8/82/fB2+hC3ejksms3Jy91b9xYKxaeSpGbThFDTvfd18rFX45kfenh5K2xqQyTmYsZ795qQ4mVrkp9GxQXn8N3URpfrKP5c8OExKdU6rEPhhX5Zzjw0a0lbG61YuXrKGSKOz95+60gWAcjGcVHX67XvVvfv2thMDaJnEwBVqymyoPc4555K0/y0/j9//hyfA+S2CMLxf3hktLHyrhAYwVEWwERxYZ2Ucp2zzpl6jc/+hVCLcKjphSeT1Nn7NzIP5hYuWsSwG3oN7HveO3+GaVHQOu8lt82C3tNI+0xDNN0QxVW3M1d+FEeFLtNQmaEsRXma9gWZGT4QRQ8PbaxGTcgGNz6h2hmPWWMFTVEmZ6KPl+88mF+9ek3WOkfrPT1vQPmNMjyvQCNUoKY+0HnH4s/jRTM3RWQzApgA5sJ25/mkAmUZn8zikAIakB93wSNLJWnV6jWssmAg7/JOMsh2DcvgJ7VRfodvE9qUqz1gAWZ+7pg6XcO406V8GwW2b0HjR3JFppx50y9t2PLtQrH0NO744Ag8PRhp4x4B1C8dabYGRoaGLtL5c+9RvV7jdywolLXT4LOOZIkWslaUuh3LP0ltbUuzxgdbEM9FsoPa//Klodzh8h2jem38hR8c2P3V2Tz/DQmAbtKjMdEs97f04WjXTXw8LpuJAMw8LkjEuj8LZ1cNODMQhh2GZ8ZOQSA6ini38p0Ek3gPDZr6pHeEcoeJNVib7zpgAjYznzrOqwbfVIl1P2gFzc0ckYnZmEe6Wn7ymdVKiJ8EIlyRyS4kNTCPm85K4bA0vyKDjlB6RWbJkqauyOTagXGdKzK8FKKWUik35arOJB1SKUC55EL4zer3vnkMafZMUUHMJIBb/pJUtbMzhIO9/rHuZyomST6to2iGa3LxDmOS56RUU67JKa1ZI3D7a2RkeE7X5JTWfE3Oe49rcth1a0zSr0T8dWunXJPLtAF1RxSZJBmSQVQOHep1fE1uhiHoFr8oKWcVQF+fR1gBQAAOFIZwD49IXHSJfQjM4zvSd5gMCPzHvX+3zpN/0BqzN4hwNo4LEsdV6VW3ydDX+KSDw53CXKzBWsAALMAE7PTIO6DNpoEbNIAW0ATacuaZpiYyQkFNjlv6svTNfF2e5usHE12VCs6xRLlny3Nf/qM/C+u7t5r1PdsCP91bDd7hW9ZFLs7XDybkXBdAuvBlc5ByflcXKhkoiPj6M/kb7MNma8JHRBP9yk6GBFF0I9/+z/9qrP1I2pUNUhz13FMQaWeDh3CoG/Ctce5N+btBEcTpQlzSQkicQPM7XB7DDyetsafnmx49X4jQi8e/NoRTtdp43/SfznrnBb41zv3/MQ9DzAeSqePj9fP5/wVUz9jNoJMwLgAAAABJRU5ErkJggg=="






(LE_TAG_END, LE_TAG_BYTE, LE_TAG_SHORT, LE_TAG_INT, LE_TAG_LONG, LE_TAG_FLOAT, LE_TAG_DOUBLE,
 LE_TAG_BYTE_ARRAY, LE_TAG_STRING, LE_TAG_LIST, LE_TAG_COMPOUND, LE_TAG_INT_ARRAY, LE_TAG_LONG_ARRAY) = range(13)


_CRC_TABLE = []


def _crc_init():
    poly = 0x82F63B78
    for n in range(256):
        c = n
        for _ in range(8):
            c = (c >> 1) ^ poly if (c & 1) else (c >> 1)
        _CRC_TABLE.append(c)


_crc_init()


def crc32c(data: bytes, crc: int = 0) -> int:
    crc ^= 0xFFFFFFFF
    for b in data:
        crc = _CRC_TABLE[(crc ^ b) & 0xFF] ^ (crc >> 8)
    return crc ^ 0xFFFFFFFF


def crc_mask(crc: int) -> int:
    return (((crc >> 15) | (crc << 17)) + 0xA282EAD8) & 0xFFFFFFFF


def crc_unmask(masked: int) -> int:
    rot = (masked - 0xA282EAD8) & 0xFFFFFFFF
    return ((rot >> 17) | (rot << 15)) & 0xFFFFFFFF


def get_varint(buf, pos):
    result = shift = 0
    while True:
        b = buf[pos]
        pos += 1
        result |= (b & 0x7F) << shift
        if not (b & 0x80):
            return result, pos
        shift += 7


def put_varint(n):
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def read_log_records(path):
    data = open(path, "rb").read()
    records = []
    partial = None
    pos = 0
    n = len(data)
    while pos + 7 <= n:
        block_off = pos % 32768
        if 32768 - block_off < 7:
            pos += 32768 - block_off
            continue
        crc, length, rtype = struct.unpack_from("<IHB", data, pos)
        pos += 7
        if rtype == 0 and crc == 0 and length == 0:
            pos = pos - 7 + (32768 - block_off)
            continue
        payload = data[pos:pos + length]
        pos += length
        if rtype == 1:
            records.append(payload)
            partial = None
        elif rtype == 2:
            partial = bytearray(payload)
        elif rtype == 3:
            if partial is not None:
                partial += payload
        elif rtype == 4:
            if partial is not None:
                partial += payload
                records.append(bytes(partial))
                partial = None
        else:
            break
    return records


def parse_write_batch(payload):
    seq, count = struct.unpack_from("<QI", payload, 0)
    pos = 12
    out = []
    for _ in range(count):
        rtype = payload[pos]
        pos += 1
        klen, pos = get_varint(payload, pos)
        key = payload[pos:pos + klen]
        pos += klen
        if rtype == 1:
            vlen, pos = get_varint(payload, pos)
            val = payload[pos:pos + vlen]
            pos += vlen
            out.append((key, val))
        else:
            out.append((key, None))
    return seq, out


def read_manifest(path):
    log_number = 0
    files = []
    deleted = set()
    for rec in read_log_records(path):
        pos = 0
        while pos < len(rec):
            tag, pos = get_varint(rec, pos)
            if tag == 1:
                l, pos = get_varint(rec, pos)
                pos += l
            elif tag == 2:
                log_number, pos = get_varint(rec, pos)
            elif tag == 9:
                _, pos = get_varint(rec, pos)
            elif tag == 3:
                _, pos = get_varint(rec, pos)
            elif tag == 4:
                _, pos = get_varint(rec, pos)
            elif tag == 5:
                _, pos = get_varint(rec, pos)
                l, pos = get_varint(rec, pos)
                pos += l
            elif tag == 6:
                lv, pos = get_varint(rec, pos)
                num, pos = get_varint(rec, pos)
                deleted.add((lv, num))
            elif tag == 7:
                lv, pos = get_varint(rec, pos)
                num, pos = get_varint(rec, pos)
                _, pos = get_varint(rec, pos)
                l, pos = get_varint(rec, pos)
                pos += l
                l, pos = get_varint(rec, pos)
                pos += l
                files.append((lv, num))
            else:
                raise ValueError(f"MANIFEST: nieznany tag {tag}")
    files = [(lv, num) for (lv, num) in files if (lv, num) not in deleted]
    return log_number, files


def _read_block(data, offset, size):
    raw = data[offset:offset + size]
    ctype = data[offset + size]
    if ctype == 0:
        return raw
    if ctype == 2:
        return zlib.decompress(raw)
    if ctype == 4:
        return zlib.decompress(raw, -15)
    if ctype == 1:
        raise ValueError("blok snappy — nieobsługiwany")
    raise ValueError(f"nieznana kompresja bloku: {ctype}")


def _iter_block_entries(block):
    n_restarts = struct.unpack_from("<I", block, len(block) - 4)[0]
    data_end = len(block) - 4 - 4 * n_restarts
    pos = 0
    key = b""
    while pos < data_end:
        shared, pos = get_varint(block, pos)
        unshared, pos = get_varint(block, pos)
        vlen, pos = get_varint(block, pos)
        key = key[:shared] + block[pos:pos + unshared]
        pos += unshared
        val = block[pos:pos + vlen]
        pos += vlen
        yield key, val


def read_sst(path):
    data = open(path, "rb").read()
    footer = data[-48:]
    magic = struct.unpack_from("<Q", footer, 40)[0]
    assert magic == 0xDB4775248B80FB57, "zly magic SST"
    pos = 0
    _, pos = get_varint(footer, pos)
    _, pos = get_varint(footer, pos)
    idx_off, pos = get_varint(footer, pos)
    idx_size, pos = get_varint(footer, pos)
    index = _read_block(data, idx_off, idx_size)
    out = []
    for _, handle in _iter_block_entries(index):
        hpos = 0
        boff, hpos = get_varint(handle, hpos)
        bsize, hpos = get_varint(handle, hpos)
        block = _read_block(data, boff, bsize)
        for ikey, val in _iter_block_entries(block):
            ukey = ikey[:-8]
            trailer = struct.unpack("<Q", ikey[-8:])[0]
            seq = trailer >> 8
            typ = trailer & 0xFF
            out.append((ukey, seq, typ, val))
    return out


def read_db(db_dir):
    cur = open(os.path.join(db_dir, "CURRENT")).read().strip()
    log_number, files = read_manifest(os.path.join(db_dir, cur))
    best = {}

    def feed(key, seq, typ, val):
        old = best.get(key)
        if old is None or seq >= old[0]:
            best[key] = (seq, typ, val)

    for lv, num in files:
        p = os.path.join(db_dir, "%06d.ldb" % num)
        if not os.path.exists(p):
            p = os.path.join(db_dir, "%06d.sst" % num)
        for ukey, seq, typ, val in read_sst(p):
            feed(ukey, seq, typ, val)
    for fn in sorted(os.listdir(db_dir)):
        if not fn.endswith(".log"):
            continue
        num = int(fn.split(".")[0])
        if num < log_number:
            continue
        for payload in read_log_records(os.path.join(db_dir, fn)):
            try:
                seq, ops = parse_write_batch(payload)
            except Exception:
                continue
            for i, (key, val) in enumerate(ops):
                feed(key, seq + i, 1 if val is not None else 0, val)
    return {k: v for k, (s, t, v) in best.items() if t == 1}


def _log_write(f, payload, state):
    pos = state["pos"]
    first = True
    while True:
        block_left = 32768 - (pos % 32768)
        if block_left < 7:
            f.write(b"\x00" * block_left)
            pos += block_left
            continue
        avail = block_left - 7
        frag = payload[:avail]
        payload = payload[avail:]
        end = len(payload) == 0
        rtype = 1 if (first and end) else 2 if first else 4 if end else 3
        crc = crc_mask(crc32c(bytes([rtype]) + frag))
        f.write(struct.pack("<IHB", crc, len(frag), rtype))
        f.write(frag)
        pos += 7 + len(frag)
        first = False
        if end:
            break
    state["pos"] = pos


def write_db(db_dir, kv):
    db_dir = os.path.abspath(db_dir)
    new_dir = db_dir + ".substrata_new"
    old_dir = db_dir + ".substrata_old"
    for d in (new_dir, old_dir):
        if os.path.isdir(d):
            shutil.rmtree(d)
    os.makedirs(new_dir)
    edit = (b"\x01" + put_varint(len(b"leveldb.BytewiseComparator")) + b"leveldb.BytewiseComparator"
            + b"\x02" + put_varint(3) + b"\x03" + put_varint(4) + b"\x04" + put_varint(0))
    with open(os.path.join(new_dir, "MANIFEST-000001"), "wb") as f:
        _log_write(f, edit, {"pos": 0})
    with open(os.path.join(new_dir, "CURRENT"), "wb") as f:
        f.write(b"MANIFEST-000001\n")
    seq = 1
    keys = sorted(kv.keys())
    with open(os.path.join(new_dir, "000003.log"), "wb") as f:
        state = {"pos": 0}
        for i in range(0, len(keys), 200):
            chunk = keys[i:i + 200]
            body = bytearray()
            for k in chunk:
                v = kv[k]
                body += b"\x01" + put_varint(len(k)) + k + put_varint(len(v)) + v
            payload = struct.pack("<QI", seq, len(chunk)) + bytes(body)
            _log_write(f, payload, state)
            seq += len(chunk)
    if os.path.isdir(db_dir):
        os.rename(db_dir, old_dir)
    try:
        os.rename(new_dir, db_dir)
    except OSError:
        os.rename(old_dir, db_dir)
        raise
    shutil.rmtree(old_dir, ignore_errors=True)


LE_TAG_END, LE_TAG_BYTE, LE_TAG_SHORT, LE_TAG_INT, LE_TAG_LONG, LE_TAG_FLOAT, LE_TAG_DOUBLE, LE_LE_TAG_BYTE_ARRAY, \
    LE_TAG_STRING, LE_TAG_LIST, LE_TAG_COMPOUND, LE_LE_TAG_INT_ARRAY, LE_LE_TAG_LONG_ARRAY = range(13)


def nbt_le_read(buf, pos=0):
    tid = buf[pos]
    pos += 1
    nlen = struct.unpack_from("<H", buf, pos)[0]
    pos += 2
    name = buf[pos:pos + nlen].decode("utf-8", "replace")
    pos += nlen
    val, pos = _read_payload(buf, pos, tid)
    return name, val, pos


def _read_payload(buf, pos, tid):
    if tid == LE_TAG_BYTE:
        return ("b", struct.unpack_from("<b", buf, pos)[0]), pos + 1
    if tid == LE_TAG_SHORT:
        return ("s", struct.unpack_from("<h", buf, pos)[0]), pos + 2
    if tid == LE_TAG_INT:
        return ("i", struct.unpack_from("<i", buf, pos)[0]), pos + 4
    if tid == LE_TAG_LONG:
        return ("l", struct.unpack_from("<q", buf, pos)[0]), pos + 8
    if tid == LE_TAG_FLOAT:
        return ("f", struct.unpack_from("<f", buf, pos)[0]), pos + 4
    if tid == LE_TAG_DOUBLE:
        return ("d", struct.unpack_from("<d", buf, pos)[0]), pos + 8
    if tid == LE_LE_TAG_BYTE_ARRAY:
        n = struct.unpack_from("<i", buf, pos)[0]
        pos += 4
        return ("ba", buf[pos:pos + n]), pos + n
    if tid == LE_TAG_STRING:
        n = struct.unpack_from("<H", buf, pos)[0]
        pos += 2
        return ("str", buf[pos:pos + n].decode("utf-8", "replace")), pos + n
    if tid == LE_TAG_LIST:
        etype = buf[pos]
        n = struct.unpack_from("<i", buf, pos + 1)[0]
        pos += 5
        items = []
        for _ in range(n):
            v, pos = _read_payload(buf, pos, etype)
            items.append(v)
        return ("list", etype, items), pos
    if tid == LE_TAG_COMPOUND:
        d = {}
        order = []
        while True:
            t = buf[pos]
            pos += 1
            if t == LE_TAG_END:
                return ("comp", d, order), pos
            nlen = struct.unpack_from("<H", buf, pos)[0]
            pos += 2
            name = buf[pos:pos + nlen].decode("utf-8", "replace")
            pos += nlen
            v, pos = _read_payload(buf, pos, t)
            d[name] = v
            order.append(name)
    if tid == LE_LE_TAG_INT_ARRAY:
        n = struct.unpack_from("<i", buf, pos)[0]
        pos += 4
        vals = list(struct.unpack_from("<%di" % n, buf, pos))
        return ("ia", vals), pos + 4 * n
    if tid == LE_LE_TAG_LONG_ARRAY:
        n = struct.unpack_from("<i", buf, pos)[0]
        pos += 4
        vals = list(struct.unpack_from("<%dq" % n, buf, pos))
        return ("la", vals), pos + 8 * n
    raise ValueError(f"LE-NBT: nieznany tag {tid}")


_TID_OF = {"b": LE_TAG_BYTE, "s": LE_TAG_SHORT, "i": LE_TAG_INT, "l": LE_TAG_LONG, "f": LE_TAG_FLOAT,
           "d": LE_TAG_DOUBLE, "ba": LE_LE_TAG_BYTE_ARRAY, "str": LE_TAG_STRING, "list": LE_TAG_LIST,
           "comp": LE_TAG_COMPOUND, "ia": LE_LE_TAG_INT_ARRAY, "la": LE_LE_TAG_LONG_ARRAY}


def nbt_le_write(name, val):
    out = bytearray()
    tid = _TID_OF[val[0]]
    out.append(tid)
    nb = name.encode("utf-8")
    out += struct.pack("<H", len(nb)) + nb
    _write_payload(out, val)
    return bytes(out)


def _write_payload(out, val):
    kind = val[0]
    if kind == "b":
        out += struct.pack("<b", val[1])
    elif kind == "s":
        out += struct.pack("<h", val[1])
    elif kind == "i":
        out += struct.pack("<i", val[1])
    elif kind == "l":
        out += struct.pack("<q", val[1])
    elif kind == "f":
        out += struct.pack("<f", val[1])
    elif kind == "d":
        out += struct.pack("<d", val[1])
    elif kind == "ba":
        out += struct.pack("<i", len(val[1])) + val[1]
    elif kind == "str":
        b = val[1].encode("utf-8")
        out += struct.pack("<H", len(b)) + b
    elif kind == "list":
        _, etype, items = val
        out.append(etype)
        out += struct.pack("<i", len(items))
        for it in items:
            _write_payload(out, it)
    elif kind == "comp":
        _, d, order = val
        for k in order:
            v = d[k]
            out.append(_TID_OF[v[0]])
            kb = k.encode("utf-8")
            out += struct.pack("<H", len(kb)) + kb
            _write_payload(out, v)
        out.append(LE_TAG_END)
    elif kind == "ia":
        out += struct.pack("<i", len(val[1])) + struct.pack("<%di" % len(val[1]), *val[1])
    elif kind == "la":
        out += struct.pack("<i", len(val[1])) + struct.pack("<%dq" % len(val[1]), *val[1])


def read_level_dat(path):
    data = open(path, "rb").read()
    ver, length = struct.unpack_from("<ii", data, 0)
    name, val, _ = nbt_le_read(data, 8)
    return ver, name, val


def write_level_dat(path, ver, name, val):
    body = nbt_le_write(name, val)
    with open(path, "wb") as f:
        f.write(struct.pack("<ii", ver, len(body)))
        f.write(body)




TAG_D3D, TAG_VER, TAG_D2D, TAG_SUB, TAG_BE, TAG_ENT, TAG_PT = 43, 44, 45, 47, 49, 50, 51
TAG_FIN, TAG_RT, TAG_SUMY = 54, 58, 59
MIN_SUB, MAX_SUB = -4, 20


def parse_key(k):
    if len(k) in (9, 10):
        x, z = struct.unpack_from("<ii", k, 0)
        tag = k[8]
        suby = struct.unpack_from("<b", k, 9)[0] if len(k) == 10 else None
        return x, z, 0, tag, suby
    if len(k) in (13, 14):
        x, z, dim = struct.unpack_from("<iii", k, 0)
        tag = k[12]
        suby = struct.unpack_from("<b", k, 13)[0] if len(k) == 14 else None
        return x, z, dim, tag, suby
    return None


def make_key(x, z, dim, tag, suby=None):
    k = struct.pack("<ii", x, z)
    if dim:
        k += struct.pack("<i", dim)
    k += bytes([tag])
    if suby is not None:
        k += struct.pack("<b", suby)
    return k


def bump_le(val, delta):
    kind = val[0]
    if kind == "comp":
        d = val[1]
        if "x" in d and "y" in d and "z" in d and d["y"][0] == "i":
            d["y"] = ("i", d["y"][1] + delta)
        p = d.get("Pos")
        if p and p[0] == "list" and len(p[2]) == 3:
            y = p[2][1]
            p[2][1] = (y[0], y[1] + delta)
        for v in d.values():
            bump_le(v, delta)
    elif kind == "list":
        for v in val[2]:
            bump_le(v, delta)


def concat_compounds(buf):
    out = []
    pos = 0
    while pos < len(buf):
        name, val, pos = nbt_le_read(buf, pos)
        out.append((name, val))
    return out


def write_compounds(items):
    out = b""
    for name, val in items:
        out += nbt_le_write(name, val)
    return out


def decode_storage(v, pos):
    hdr = v[pos]
    bits = hdr >> 1
    pos += 1
    if bits == 0:
        if hdr & 1:
            val = struct.unpack_from("<i", v, pos)[0]
            return {"bits": 0, "runtime": True, "single": val, "palette": None, "idx": None}, pos + 4
        cnt = struct.unpack_from("<i", v, pos)[0]
        pos += 4
        pal = []
        for _ in range(cnt):
            name, pv, pos = nbt_le_read(v, pos)
            pal.append(pv)
        return {"bits": 0, "runtime": False, "palette": pal, "idx": [0] * 4096}, pos
    bpw = 32 // bits
    words = (4096 + bpw - 1) // bpw
    idx = []
    mask = (1 << bits) - 1
    for w in range(words):
        word = struct.unpack_from("<I", v, pos + 4 * w)[0]
        for j in range(bpw):
            if len(idx) < 4096:
                idx.append((word >> (j * bits)) & mask)
    pos += 4 * words
    if hdr & 1:
        cnt = struct.unpack_from("<i", v, pos)[0]
        pos += 4
        pal = list(struct.unpack_from("<%di" % cnt, v, pos))
        pos += 4 * cnt
        return {"bits": bits, "runtime": True, "palette": pal, "idx": idx}, pos
    cnt = struct.unpack_from("<i", v, pos)[0]
    pos += 4
    pal = []
    for _ in range(cnt):
        name, pv, pos = nbt_le_read(v, pos)
        pal.append(pv)
    return {"bits": bits, "runtime": False, "palette": pal, "idx": idx}, pos


def bits_for(n):
    for b in (1, 2, 3, 4, 5, 6, 8, 16):
        if (1 << b) >= n:
            return b
    raise ValueError("paleta za duża")


def encode_block_storage(palette, idx):
    bits = bits_for(max(2, len(palette)))
    out = bytearray([bits << 1])
    bpw = 32 // bits
    words = (4096 + bpw - 1) // bpw
    for w in range(words):
        word = 0
        for j in range(bpw):
            i = w * bpw + j
            if i < 4096:
                word |= idx[i] << (j * bits)
        out += struct.pack("<I", word)
    out += struct.pack("<i", len(palette))
    for p in palette:
        out += nbt_le_write("", p)
    return bytes(out)


def make_subchunk(y_index, palette, idx):
    return bytes([9, 1]) + struct.pack("<b", y_index) + encode_block_storage(palette, idx)


def block_palette_entry(name, version):
    return ("comp", {"name": ("str", name), "states": ("comp", {}, []), "version": ("i", version)},
            ["name", "states", "version"])


def subchunk_is_air(v):
    pos = 2 + (1 if v[0] == 9 else 0)
    st, _ = decode_storage(v, pos)
    if st["palette"] is None:
        return False
    if st["runtime"]:
        return False
    names = [p[1].get("name", ("str", ""))[1] for p in st["palette"]]
    used = set(st["idx"]) if st["idx"] else {0}
    return all(names[i] == "minecraft:air" for i in used)


def is_bedrock_world(path: str) -> bool:
    if not os.path.isdir(os.path.join(path, "db")) or os.path.isdir(os.path.join(path, "region")):
        return False
    lp = os.path.join(path, "level.dat")
    if not os.path.isfile(lp):
        return False
    with open(lp, "rb") as f:
        head = f.read(4)
    return len(head) == 4 and int.from_bytes(head, "little") < 100


def bedrock_world_info(path: str):
    ver, name, val = read_level_dat(os.path.join(path, "level.dat"))
    d = val[1]
    ver_list = d.get("lastOpenedWithVersion")
    vname = "?"
    if ver_list and ver_list[0] == "list":
        vname = ".".join(str(x[1]) for x in ver_list[2][:3])
    fwl = d.get("FlatWorldLayers")
    post118 = True
    if fwl and fwl[0] == "str" and "post_1_18" not in fwl[1]:
        post118 = False
    spawn = d.get("SpawnY", ("i", 32767))[1]
    gen = d.get("Generator", ("i", 1))[1]
    return vname, post118, spawn, gen


JAVA_TO_BEDROCK = {
    "minecraft:grass_block": "minecraft:grass",
    "minecraft:short_grass": "minecraft:tallgrass",
    "minecraft:snow_block": "minecraft:snow",
    "minecraft:terracotta": "minecraft:hardened_clay",
    "minecraft:dirt_path": "minecraft:grass_path",
    "minecraft:cobweb": "minecraft:web",
    "minecraft:melon": "minecraft:melon_block",
    "minecraft:lily_pad": "minecraft:waterlily",
    "minecraft:nether_quartz_ore": "minecraft:quartz_ore",
    "minecraft:slime_block": "minecraft:slime",
    "minecraft:magma_block": "minecraft:magma",
    "minecraft:stone_bricks": "minecraft:stonebrick",
    "minecraft:oak_log": "minecraft:log",
    "minecraft:shulker_box": "minecraft:undyed_shulker_box",
}


def bedrock_block_name(name: str, vkey_tuple) -> str:
    if vkey_tuple >= (1, 21, 40):
        return name
    return JAVA_TO_BEDROCK.get(name, name)


def _bedrock_replace_in_subchunk(v: bytes, old_name: str, new_name: str) -> bytes:
    ob = old_name.encode("utf-8")
    nb = new_name.encode("utf-8")
    return v.replace(struct.pack("<H", len(ob)) + ob, struct.pack("<H", len(nb)) + nb)


def _bedrock_fill_sections(args):
    x, z, ds, col, ovp, scatter, pal_version = args
    ore_names = [base_block(n) for n, _y1, _y2, _p in (scatter or [])]
    out = []
    for sec in range(MIN_SUB, MIN_SUB + ds):
        pal_names = []
        idx = []
        name_ix = {}

        def ix_of(nm):
            if nm not in name_ix:
                name_ix[nm] = len(pal_names)
                pal_names.append(nm)
            return name_ix[nm]

        ov = fill_overrides(ovp, x, z, sec * 16)
        for xx in range(16):
            for zz in range(16):
                for y in range(16):
                    wy = (sec - MIN_SUB) * 16 + y
                    nm = col[wy] if wy < len(col) else "minecraft:air"
                    if ov and nm != "minecraft:air":
                        oi = ov.get((xx, sec * 16 + y, zz), -1)
                        if nm == "minecraft:bedrock":
                            pass
                        elif oi is None:
                            nm = "minecraft:air"
                        elif isinstance(oi, int) and oi >= 0:
                            nm = ore_names[oi]
                    idx.append(ix_of(nm))
        palette = [block_palette_entry(n, pal_version) for n in pal_names]
        out.append((sec, make_subchunk(sec, palette, idx)))
    return (x, z), out


def _bedrock_prebuild(coords, ds, col, ovp, scatter, pal_version, jobs):
    if jobs <= 1 or len(coords) < 4:
        return {}
    try:
        import multiprocessing as mp
        ctx = mp.get_context("spawn")
        payload = [(x, z, ds, col, ovp, scatter, pal_version) for (x, z) in coords]
        res = {}
        t0 = time.time()
        pool = ctx.Pool(processes=jobs)
        try:
            pool.apply_async(_mp_probe, (1,)).get(timeout=60)
            log(T(f"Licze wypelnienie {len(coords)} chunkow na {jobs} rdzeniach...",
                  f"Computing fill for {len(coords)} chunks on {jobs} cores..."))
            futs = [pool.apply_async(_bedrock_fill_sections, (pl,)) for pl in payload]
            for fut in futs:
                key, secs = fut.get(timeout=1800)
                res[key] = secs
            pool.close()
            pool.join()
        except Exception:
            pool.terminate()
            raise
        log(T(f"  gotowe w {time.time() - t0:.0f}s", f"  done in {time.time() - t0:.0f}s"))
        return res
    except Exception as e:
        log(T(f"  (praca rownolegla niedostepna: {e} — lece na jednym rdzeniu)",
              f"  (parallel processing unavailable: {e} — using a single core)"))
        return {}


def raise_bedrock_world(world, delta, below, scatter=None, floor: Optional[str] = "minecraft:dirt",
                        caves=0.0, cave_lo=0, cave_hi=-1, jobs: int = 1):
    assert delta % 16 == 0 and delta > 0
    ovp = Plan(world=world, old_min_y=-64, old_height=384, new_min_y=-64, below=below,
               floor=None, fill=True, mode="raise", scatter=list(scatter or []),
               caves=caves, cave_lo=cave_lo, cave_hi=cave_hi)
    ds = delta // 16
    db = os.path.join(world, "db")
    kv = read_db(db)
    log(f"Bedrock: {len(kv)} kluczy w bazie")

    pal_version = 18168865
    chunks = {}
    for k in list(kv):
        pk = parse_key(k)
        if not pk:
            continue
        x, z, dim, tag, suby = pk
        if dim != 0:
            continue
        chunks.setdefault((x, z), {}).setdefault(tag, []).append((suby, k))

    for (x, z), tags in chunks.items():
        for suby, k in tags.get(TAG_SUB, []):
            if suby is not None and suby + ds >= MAX_SUB and not subchunk_is_air(kv[k]):
                raise ToolError(T(f"chunk ({x},{z}): bloki w sekcji {suby} wyszłyby ponad świat — zmniejsz wysokość podniesienia.",
                                  f"chunk ({x},{z}): blocks in section {suby} would end up above the world — lower the raise amount."))

    out = dict(kv)
    filled = 0
    col_pre = []
    for name, h in below:
        col_pre += [name] * h
    coords = [xz for xz, tags in chunks.items() if tags.get(TAG_SUB)]
    prebuilt = _bedrock_prebuild(coords, ds, col_pre, ovp, scatter, pal_version, jobs)
    for (x, z), tags in chunks.items():
        subs = tags.get(TAG_SUB, [])
        if not subs:
            continue
        bottom_suby = min(s for s, _ in subs if s is not None) if any(s is not None for s, _ in subs) else None
        moved = {}
        for suby, k in subs:
            v = kv[k]
            del out[k]
            ny = suby + ds
            if ny >= MAX_SUB:
                continue
            if suby == bottom_suby and floor and floor != "minecraft:bedrock":
                v = _bedrock_replace_in_subchunk(v, "minecraft:bedrock", floor)
            if v[0] == 9:
                v = v[:2] + struct.pack("<b", ny) + v[3:]
            moved[ny] = (make_key(x, z, 0, TAG_SUB, ny), v)
            try:
                st, _ = decode_storage(v, 2 + (1 if v[0] == 9 else 0))
                if st["palette"] and not st["runtime"]:
                    pv = st["palette"][0][1].get("version")
                    if pv:
                        pal_version = pv[1]
            except Exception:
                pass
        col = []
        for name, h in below:
            col += [name] * h
        for sec, v2 in (prebuilt.get((x, z)) or _bedrock_fill_sections((x, z, ds, col, ovp, scatter, pal_version))[1]):
            if sec not in moved:
                out[make_key(x, z, 0, TAG_SUB, sec)] = v2
                filled += 1
        for ny, (k2, v2) in moved.items():
            out[k2] = v2

        for suby, k in tags.get(TAG_D3D, []):
            v = bytearray(kv[k])
            for i in range(256):
                h = struct.unpack_from("<h", v, i * 2)[0]
                struct.pack_into("<h", v, i * 2, min(h + delta, 32767))
            out[k] = bytes(v)
        for tag in (TAG_BE, TAG_PT, TAG_RT, TAG_ENT):
            for suby, k in tags.get(tag, []):
                try:
                    items = concat_compounds(kv[k])
                    for _, val in items:
                        bump_le(val, delta)
                    out[k] = write_compounds(items)
                except Exception as e:
                    log(f"  ! chunk ({x},{z}) tag {tag}: {e} — zostawiam bez zmian")
        for suby, k in tags.get(TAG_SUMY, []):
            out.pop(k, None)

    ow_actor_ids = set()
    any_digp = False
    for k in list(out):
        if k.startswith(b"digp"):
            any_digp = True
            body = k[4:]
            if len(body) == 8 or (len(body) == 12 and struct.unpack_from("<i", body, 8)[0] == 0):
                v = out[k]
                for i in range(0, len(v) - 7, 8):
                    ow_actor_ids.add(bytes(v[i:i + 8]))
    n_act = 0
    for k in list(out):
        if k.startswith(b"actorprefix"):
            if any_digp and bytes(k[11:19]) not in ow_actor_ids:
                continue
            try:
                name, val, _ = nbt_le_read(out[k], 0)
                bump_le(val, delta)
                out[k] = nbt_le_write(name, val)
                n_act += 1
            except Exception as e:
                log(f"  ! actor: {e}")
    n_pl = 0
    n_pl_skip = 0
    for k in list(out):
        if k == b"~local_player" or k.startswith(b"player_"):
            try:
                name, val, _ = nbt_le_read(out[k], 0)
                if val[0] == "comp":
                    dim_t = val[1].get("DimensionId")
                    if dim_t and dim_t[1] != 0:
                        n_pl_skip += 1
                        continue
                bump_le(val, delta)
                if val[0] == "comp":
                    d_pl = val[1]
                    spy = d_pl.get("SpawnY")
                    if spy and spy[0] == "i" and -64 <= spy[1] <= 320:
                        d_pl["SpawnY"] = ("i", spy[1] + delta)
                out[k] = nbt_le_write(name, val)
                n_pl += 1
            except Exception as e:
                log(f"  ! player: {e}")
    if n_pl_skip:
        log(T(f"Bedrock: {n_pl_skip} graczy pominiętych (są w Netherze/Endzie — te wymiary nie są ruszane).",
              f"Bedrock: {n_pl_skip} players skipped (they are in the Nether/End — those dimensions are untouched)."))
    log(f"Bedrock: subchunki wypełnione: {filled}, aktorzy: {n_act}, gracze: {n_pl}")

    write_db(db, out)

    ldp = os.path.join(world, "level.dat")
    ver, name, val = read_level_dat(ldp)
    d = val[1]
    fwl = d.get("FlatWorldLayers")
    if fwl and fwl[0] == "str":
        try:
            cfg = json.loads(fwl[1])
            new_layers = [{"block_name": n, "count": h} for n, h in below]
            old_layers = cfg.get("block_layers", [])
            if old_layers and floor and floor != "minecraft:bedrock" \
                    and str(old_layers[0].get("block_name", "")).endswith("bedrock"):
                old_layers[0]["block_name"] = floor
            cfg["block_layers"] = new_layers + old_layers
            d["FlatWorldLayers"] = ("str", json.dumps(cfg, separators=(",", ":")))
            log("level.dat: FlatWorldLayers rozszerzone")
        except Exception as e:
            log(f"  ! FlatWorldLayers: {e}")
    sp = d.get("SpawnY")
    if sp and sp[0] == "i" and -64 <= sp[1] <= 320:
        d["SpawnY"] = ("i", sp[1] + delta)
        log(f"level.dat: SpawnY -> {sp[1] + delta}")
    write_level_dat(ldp, ver, name, val)
    log("Bedrock: gotowe")


def config_path() -> str:
    base = os.path.dirname(os.path.abspath(sys.argv[0]))
    probe = os.path.join(base, ".substrata_wtest")
    try:
        if os.path.exists(probe):
            os.remove(probe)
        fd = os.open(probe, os.O_CREAT | os.O_WRONLY | os.O_EXCL)
        os.close(fd)
        os.remove(probe)
        return os.path.join(base, "substrata_config.json")
    except OSError:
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
        "edition": "Edycja gry:",
        "ed_java": "Java",
        "ed_bedrock": "Bedrock",
        "ed_mismatch_java": "✗ Zaznaczona edycja Java, a to świat BEDROCK — przełącz edycję powyżej.",
        "ed_mismatch_bedrock": "✗ Zaznaczona edycja Bedrock, a to świat JAVA — przełącz edycję powyżej.",
        "err_not_validated": "Świat nie jest jeszcze sprawdzony — poczekaj chwilę, aż walidacja się skończy (status pod polem ścieżki).",
        "err_bad_blocks": "Nieznane bloki (literówka? w grze stałyby się powietrzem): {blocks}",
        "btn_check": "Sprawdź świat",
        "btn_backups": "Kopie zapasowe…",
        "btn_worlds": "Lista światów…",
        "card_lower": "Obniż świat",
        "card_lower_l1": "  Całość zjeżdża w dół o wybraną liczbę kratek.",
        "card_lower_l2": "  DOLNE kratki świata zostają USUNIĘTE — do cofania podniesienia.",
        "card_lower_l3": "  Minecraft 1.18+ i Bedrock.",
        "lower_amt": "Obniż o:",
        "lower_warn": "Uwaga: dolne {n} kratek świata zostanie bezpowrotnie usunięte (najpierw robiona jest kopia).",
        "plan_lower": "Plan: świat zjedzie o {n} kratek w dół, dolne {n} kratek zostanie usunięte.",
        "confirm_lower": "OBNIŻYĆ świat? Dolne kratki zostaną usunięte. Najpierw powstanie kopia zapasowa.",
        "adv_caves": "Jaskinie %:",
        "adv_alldims": "Nether i End też (jeśli się zmieszczą)",
        "backups_title": "Kopie zapasowe",
        "backups_none": "Brak kopii dla tego świata w substrata_backups.",
        "backups_restore": "Przywróć zaznaczoną",
        "backups_confirm": "Przywrócić kopię „{name}”? Obecny stan świata zostanie odłożony do substrata_backups.",
        "backups_done": "Kopia przywrócona. Świat sprawdzony ponownie.",
        "worlds_title": "Wybierz świat",
        "worlds_mark": "  [przetworzony]",
        "worlds_none": "Nie znalazłem światów w standardowym folderze.",
        "preset_ores": "Rudy jak w vanilla",
        "no_world": "Nie wybrano świata — kliknij „Wybierz folder…”.",
        "close_running": "Operacja jest W TRAKCIE. Zamknięcie teraz zostawi świat w połowie przerobiony (ratunek: kopia w substrata_backups). Na pewno zamknąć?",
        "settings_running": "Operacja jest w trakcie — zapisz ustawienia po jej zakończeniu.",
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
        "card_deepen_l4": "  Fabric, Forge i NeoForge. Tylko Minecraft 1.18 - 26.2.",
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
        "set_perf": "Wydajność",
        "set_cores": "Rdzenie procesora:",
        "set_cores_auto": "auto ({n})",
        "set_perf_note": "Więcej rdzeni = szybsza przeróbka dużych światów (chunki liczą się równolegle). "
                         "Ustawianie RAM-u nic tu nie da — program nie jest w Javie i bierze tyle pamięci, ile potrzebuje; "
                         "wąskim gardłem jest procesor i dysk.",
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
        "edition": "Game edition:",
        "ed_java": "Java",
        "ed_bedrock": "Bedrock",
        "ed_mismatch_java": "✗ Java edition is selected but this is a BEDROCK world. Switch the edition above.",
        "ed_mismatch_bedrock": "✗ Bedrock edition is selected but this is a JAVA world. Switch the edition above.",
        "err_not_validated": "The world has not been checked yet — wait a moment for validation to finish (status under the path field).",
        "err_bad_blocks": "Unknown blocks (typo? they would turn into air in game): {blocks}",
        "btn_check": "Check world",
        "btn_backups": "Backups…",
        "btn_worlds": "World list…",
        "card_lower": "Lower the world",
        "card_lower_l1": "  Everything moves down by the chosen number of blocks.",
        "card_lower_l2": "  The BOTTOM blocks of the world get DELETED — use to undo a raise.",
        "card_lower_l3": "  Minecraft 1.18+ and Bedrock.",
        "lower_amt": "Lower by:",
        "lower_warn": "Warning: the bottom {n} blocks of the world will be permanently deleted (a backup is made first).",
        "plan_lower": "Plan: the world moves down by {n} blocks, the bottom {n} blocks are deleted.",
        "confirm_lower": "LOWER the world? The bottom blocks will be deleted. A backup is created first.",
        "adv_caves": "Caves %:",
        "adv_alldims": "Nether and End too (when they fit)",
        "backups_title": "Backups",
        "backups_none": "No backups for this world in substrata_backups.",
        "backups_restore": "Restore selected",
        "backups_confirm": "Restore backup \"{name}\"? The current world state is moved aside into substrata_backups.",
        "backups_done": "Backup restored. The world was re-checked.",
        "worlds_title": "Pick a world",
        "worlds_mark": "  [processed]",
        "worlds_none": "No worlds found in the standard folder.",
        "preset_ores": "Vanilla-style ores",
        "no_world": "No world selected — click \"Browse…\".",
        "close_running": "An operation is IN PROGRESS. Closing now leaves the world half-processed (rescue: the copy in substrata_backups). Close anyway?",
        "settings_running": "An operation is in progress — save the settings after it finishes.",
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
        "card_deepen_l4": "  Fabric, Forge and NeoForge. Minecraft 1.18 - 26.2 only.",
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
        "set_perf": "Performance",
        "set_cores": "CPU cores:",
        "set_cores_auto": "auto ({n})",
        "set_perf_note": "More cores = faster processing of big worlds (chunks are handled in parallel). "
                         "A RAM setting would do nothing here — this is not Java, the program takes as much memory as it needs; "
                         "the bottleneck is the CPU and the disk.",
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


BLOCKS_B64 = "eNp9XNua26wOvc9L+iMJSfyPbbx9mDR9+q0jSEB609Fa2NgIIQmZNNzCbQzD9TyOtFwCo3tKm8qPuNyiA8MzHJl5heU5Ls9hH5/59imG37hnlJ4qrlNYfnLDusV9P7eIdOlwD+sEHWZo+t2ncM3yEcYtd3VsYbUv/Q7T1H01anBESneQj/E3HGkbtjBOF+j5AteN53wJczxen/0YrlO6/RR4m879iHDZchvjcgz3eN1GeJ3lHvcRByOCvHNG8taK8XUA/eJDjyPcXvE+zHFKC1wZ58Kt57z+jMr+DaBh+ZOV/Rc1eZ3OeFyuYb6mJH/kzRXwPAsilYnM82wBz7MwTpnCzWkP480jHnBF8aiFFCNQ5I1AWDUCheahtn/fcTYCwa0R2AYhti1O9GeMeOMeJtBfDDdUUrxvpLoYhyXuyMfX+Bvx77GldMCTI8zfdXwO921cYSYeDvB0Xcft9sqKJ8BvSaKovciidSL8yxMl0y0AlhZLqlQGlU6JzCplVHpkhbIo+iRQ1Emwo83CW4wL6jqF289wDcuCWmUQlb6B+U/RAfjzU5htRSNmkJbbFo9YwWFN73vu+jmFv7BIYD1uMHGwZoTfX+f0E7fhmv4oAwNc4FK4Y9973LCGRR/W9EdDdYOCwU4s7jC70YiiVoNFt4WhxQ8Y3Mnj3JaAdgDrtzwBZdLaGYvSsqw6I0JUhnLRmEFFYUD29AX0qC+QYB5Hea7X4RkbFdaUahD4+gFef0iQ+lAX4qRS+tlfcYJlBI54gbffwmRlvc4wj7A4TA9hMr7JVg9QF6AR55omhUWZDwI8FSgik95Lfk0GOAsk6TQYIPMgDE8EgzwTDuapILYzF8TP5/4CHzNXMCsASTc3zPjJaTmZHWponunmhxmaoPN6xWGm6ZyXgmhqDNBXsxTNgyXK7Jz3O86ORlQg9tcFYvJx7vJneEzpDa9C+r2F6YaBFf6OMN0HDGi/wfCHPS57wovm9TFueAHNkJ0bmJUNvTX8PdIT3NrrMxzhSldtvyW8Ajwn8Pko/MYB0wASfkF/uxHJ2x6X2yvgPS+2vXmGJ4oOIGZv20d9viDypSKz17eA3b4wzs0KJ45fEXh+EcX1K/K+X1h1/gpNv7QkVOY1ISgHAMFtBLANjsAYAPKOShrXFVTMSQ6gPU4Ay0rP1C3BhVvB9xjXXQYh1AK2gvbOCzXTa5rGHdMk44lz4/9OmPW/eWKE3dB+YMKqi0F5MJl1/50L2YPXFx7n4+FRuSRtxqIZiRlN4QP/pB1uiZ8IL7rvsO5vKS8pEhPadgrbHof7uMFtCZeVU1PNyNy2tExz00BukGkZb5FtZy6iWUo7eEe8FF73Ui2MNK9hw0ybxEQ5NDjG+zniiNAA8pUMzumqMtsiy8+NR0yAVUNisdm0Lapt8HI/bpw6KU3DMU6x8JW5CduxtvqSmnwc/BqPA5eOuJ4thh+ErxhwOjd4CXgYoHsGvOKYGecdtgXqUgTyUAWIU7FIvIpS5/JE7yrQL2UlP+srlFuWD22DFKqvUVg5G6E5N1bkumcjUiAGlGEsTyoTKUTH+9gWYT7Ymq77eB8hyNzOI7uVLMo7GCyvAUzlFmqm3Oovqi/4hJxAsAz5AwkanIosEYoJSh5Y1tzBIU0diGwzB6JtUsCEywlailMC4uu+bELABOYD9zCHZ3bpd9zMTiMY5T1sP0MKP2qkGdM8ZsRm6iHbaebcNGdWImDBEAMzEMss2Jtm5jUSFsI9g+avILaMjLNRZqa1St9UURgXCa1QLZjDBrNQY/MKltQ3gfX4fGG94Yg3dKN38A6DzZZrQvxpQ2MS1pA5PeMWm+o1jOu4Tvpatu4asj2SMGmzjyjYPsCwuQ/D+c4hujptFGy7NGznzqrL47y6tyzYdmnYzp22SyQOCibHpUTwKkKJKdSkmEJFU+htQlwhchJhqRw+CwmOc4aAXLFxjjCCmn2mhhohfa6oKazjXnHgVtlhehrjbz1q5upBE1uNmaO3Lg2u5elwZJbs4Ma04Y5C/spjFcjzBPKDMO3Cf8BjHmC9477C3gNc430LTxh1fD5VpJgtcgniUBdCp/uCHb/IP3Fa9dWgaCR5g2AOXKp5Zu08gOMEz2NSiggjQ0f6hoQS5TVtBxhsEYfHBvstIjbwRPiXg1iWrOE1JOukpkk3FUlXgWnxHiD+WSm7rVP9zPcgp34VR8634jgVrMjsqTNfUoGWkvF2eB7yI2zzhFWER9yWC20zjdtqPFblrHp+CrnH9GE/+JjiAbrJ88h5K/kGFmmjzFXfmtCo+NjSc1/De0FpR9eC5RytKz3H6e73R5wNmATgCR0P0wgztpAsl6Vsenmxg8IXXDjyl5WXAWtMIRkHAHiK9LLB6xL10cyCZUiRSJAUycicIglBKRLLmiI5pCkSkW2KRLRNkZhwKVJLiYaQr/uyKRITmCI9IYFfCk2ABohSHmEBOkRmZIwEyiAtLKNEtjdM5P04iakG2nA6Umxo+vNjJYYHO2oyrJkQ7wBeOK806+D+fnGOwHpYfEdMYzAA+jztBb3km1CGbeI1Y1q+Jro3gb2K6b1wjstiXB6R1kh/P1+azVa4kL1NXm4twTxT8BVk/3y5vOrbX4ShFD5NqEQjJJE8W460JGSH9x/WpdOApQV0Vv+Nzz28L/+dPxHN4D/YAoK5SYYuiO9jmbNzCzg3F8alusKJB1IEWbmIkpMr8jMtrObjCk2/5FdUZrciqAyWcZuF2wZHYAaOUZf+kQrMFO64mFRlnK+wukvuMoXtGYfyPfC8C/Xge34D/TPkGiJ9AZrGA/f+E2QkdFn8RYS2z/8OtuJvGfAWBorLaBj2G44m52EZ9SAdTt2IaWp9iWm0DsXSzqt8a2DXYlr7z7BOxtLoaRjb2GGZrDIbRxrGqszGFMt4lXXji2n6prIm1li6o7Jvcce09p/RqqxEIsbf3C21LuyxUXuQH+C/nyE9Bqh9Db/Qc/wwtQa8YjbWOqudzsZC59o2Z2OVs7PHuWeJc98G59r65tbu5i8WN8emL6+yWe0r3cXbT/jpBcscyxH0ugxhzCrLsD3kkReOBp+hjr8mVAXKt1rQFquIzDlddFlWhzZ1+rVKyRzqBcAcxCNCNfe5pd8cQzImh5wRxxEPOZJkzjnszEo0KRjiSQYSUQr25mz4tIbnORmKU5IM/UMp1BTEwSbjHG4y0wYc31RRGHTmeIdKqg8gdNTjYg58YKqgekZRbYcyCJuNNIwMoaVlLE0DZeZNamK76ez92oZ+N3jlL+oGoicZCQ72vLtnFCh9Z4L7VEgt989Qz6R+EWXFfW6RKtW2Zi9G6Ch6tmf48Y6jN/Dlf0F5FyRY9tiC5GOTad/BFM8j3/7GWr+RZbKZwQ2TxZhoXpaUWVNbzWXVUlGtiqlNHdWUULV6agqnnZqpLZfmSmkukpr6qCuN9quiviCaa6FQqY8bpkS5ZJ9uL3gB3M1ylpSgxmI/i0EyvzxzDFIEHllEccgOsT/OFC0pReqNK6zOWOjWF0uDdcVKOU/cI9kRS0vb53FO46rA+mSl0CWnP6CU4R7G/QMy6O5vp8BSGrqYSyw1ybNYkVxkqdky6bmhlFk6nFhOr4EtaeWtFe7RRETPsQaz80Bfw4xxlgXL9BJh1kvG9LoZ8crxkJdP5pwZZ1YWUsGwmjKQJVWwX1eZ18VVCPcMUlZBqiHBWfeZaVedb6ooXH8rfHuEgHDDI4xlza0xLR/499jGB1Ypy8uMcIVUN0Uu1c11XPKRL5ajkLImjcwrUgieMJJ1NTqka5HIdiUSDV2EaWfZrkkm3IpsKV6PxNf98lok0a5EJnAdSoDjP6qIA89BQKEgrRnwThP+/ehHXpGNAtP9L/aYxoUqCVoQvuQvzvl4acPI/LS0WE3+Zs0nHHsnJr5+1676bpvrZ9QXUDT9x2fzbpOs205TvZw6l3x943+8q3/LUsdpqar75mBFp6XqXD491ETdsf8YkXktwNZEdXtVks08nVJxqLqRqc5dOox1BfeQDjjHgT4QVguanD++rSwfo1bEJWsqemeqnFsWSo4vK3KnV5U0xxSV8sfmhJUDZYr8aShlm7M32lDOkCjjT1JULCemQpbv4pmoPkErn7+HCkEFJZXrcr+9sCqhCdvZv0tLZ3skLZ3XqhMvpW2OopzJRYRqY5zwxqkKo9Z0yLGsego3Mj5zB6TU560Z9oHm4GfrjaHlXk2WkG6u3i9cJ+4h75FydPiWgkrC+DPsS3pbuZT6VnwqdopfHM2nffMB33rShpWlVvGOqe9s7+G1KScZ3Q8G1nNbp5wzK8LozKLGZ4skQivFMVpQjtIe5zjNdCdSc4OLz0L5CN0hJUZzS9unC85CUXgG+dQzZQLWcYLKrSJWrMisVHdkUAHPiCDpQhB1oTJ3QZawhffgDrUhYb6oITSl/Y18Hw2BRJigjVwYzU4ReWoY07yQqJNigc7IxlqspsMtNgvM+7R755aVEdc82ePWHKPTA1UXf9aqc86qospjCpmfYW2KsDOohmFr2lp9sA/YyE8UiyKM5pSPLWQNMZzg9PHFnWnIgPxSgdRtzY10A3wFAt7lHhscAwwHvQEKGAf8gUo5sGplO1WGUPUVSpRnTrwygN820WjoczKkknha9YL+klISqF+gU+RARBNZJrGawGbyqonbb+HxgOWAXpwOc/O/YNaQzOOZcHfCW8ALDk7ATAv8Ba1ddvwMLh9vUF5hMLBiQKQvz5cdBgBHpiDyW6wyWjzve6wR7fB9KGJKv/+c+KoKeSfFHFfASffghIF3xT2m8g+D9hkiSvnGv8+JRjGDXl+algtiV+KRaNRTolUm/Xrqka6P7uqStqabfhdfb3e3mtuW8QHJDR2UoWBKUVQUmM5pyIf4CRUpTy4CtjmSEjhZknhBkWgWGBkwKnlNkLPgH0o1OZ+RLEL2GYJoQy0y1wYs4MqAMG6jLZxUBRRBTUBEqQgo8huYKp9RaPpl7YksqmaUqwCC2xqAbXAE7v/3A5bKR6u0Mm/1zq+z12t2d24/53Zw3T2bNQpnQAigLIQub4fyA/90oPyOtOZkEEK6HzwWNv9UrqL8zeaHFTVXXehPSjc8pVyZdadVW9Z3bT6h15y/0H0daVl/cfP09sGujtWy/mJr3hXnL5RUu1aU0KqnE3ZoWyyzJvg3wd5uP59hw7QHbj91L7afO3j4McEvKOQ0kWHYO7zhF5qQQPGPcCBOHeyKNQAQNGKOFAd+0T8uJik4Yv7xL4njgr8nu+n7Hlyr4TTjgAoPex67GTEyl4RwzYp1QYwDrcDxFHVVqCNKB1SAI6kJHlOOnzYnT6tDp73zprTjLz9H4YVnMa8+w9Citj9gKWUCWx0oRQGYswOsBV378QZ3gv6HfzfloRTCfmHrBP/GDbbJtvSI11xw6unXV8aXi9GIUxFEnk93eeSuLWB37TeBapLWQ3ozFSQ/fBAk/luRd2ZuR6nGbTomrWWjJ73ZJSBy9uSCW09uGzyRvyO9KVmkf8vu9B3+dL4NCGu3J57CbwOOkbf7U38VcJQZxh//PaAmVC9/ul8CmP92crRq/U7aYfTOknZb7LC+nSutWuthfjtj+r3VDvvrB526+R+sHXn3E0+/yY796+eeurke/ddPP/9otuN/w17nRRWVvgJM+79oq4KmzQykabNKaBorLZj2Wg29JquHfrso4rsKmsH3h90f8Jehfh9kd3jfB/bPIcW1hAWHJCq8IWpLsv6GTyJAUGFOduECoCzCkhRGLODSiDJUHBGg5REPtUDCbFsiYd7uC4Vx5YUOxwUGqSvW/XGRgWVbZhAGCw1vOLDNOQN0b0qRIle705o1m9QP/A8VuMniJygCHYooSnSItZgpUqMi1WOFVZFCt5qUBqtKpZwueyQrU1raPq0KlUId/oWjw2Pkb2si549t/wdl+MO8"


def all_blocks() -> list:
    import base64
    raw = zlib.decompress(base64.b64decode(BLOCKS_B64)).decode()
    return raw.split("\n")


BLOCK_CHOICES_MODERN = ["dirt", "stone", "deepslate", "cobblestone", "andesite", "diorite", "granite",
                        "tuff", "calcite", "sandstone", "gravel", "sand", "netherrack", "obsidian",
                        "moss_block", "mud", "clay", "terracotta", "basalt", "blackstone"]
BLOCK_CHOICES_LEGACY = ["dirt", "stone", "cobblestone", "sandstone", "gravel", "sand", "netherrack",
                        "obsidian", "clay", "hardened_clay"]

_KNOWN_BLOCKS_CACHE: Optional[set] = None


def unknown_block_names(below, scatter, floor) -> List[str]:
    global _KNOWN_BLOCKS_CACHE
    if _KNOWN_BLOCKS_CACHE is None:
        _KNOWN_BLOCKS_CACHE = set(all_blocks())
        _KNOWN_BLOCKS_CACHE |= {k.split(":", 1)[-1] for k in OLD_IDS}
        _KNOWN_BLOCKS_CACHE |= {n.split(":", 1)[-1] for n in JAVA_TO_BEDROCK.values()}
        _KNOWN_BLOCKS_CACHE |= set(BLOCK_CHOICES_LEGACY)
    bad: List[str] = []

    def chk(n):
        if not n:
            return
        b = base_block(str(n)).strip()
        if ":" in b and not b.startswith("minecraft:"):
            return
        short = b.split(":", 1)[-1]
        if short and short not in _KNOWN_BLOCKS_CACHE and short not in bad:
            bad.append(short)
    for n, _h in below:
        chk(n)
    for n, _y1, _y2, _p in scatter:
        chk(n)
    chk(floor)
    return bad

OLD_BLOCK_IDS = {
    "minecraft:air": (0, 0), "minecraft:stone": (1, 0), "minecraft:grass_block": (2, 0), "minecraft:grass": (2, 0),
    "minecraft:dirt": (3, 0), "minecraft:cobblestone": (4, 0), "minecraft:bedrock": (7, 0),
    "minecraft:sand": (12, 0), "minecraft:gravel": (13, 0), "minecraft:sandstone": (24, 0),
    "minecraft:obsidian": (49, 0), "minecraft:netherrack": (87, 0), "minecraft:clay": (82, 0),
    "minecraft:hardened_clay": (172, 0), "minecraft:terracotta": (172, 0),
    "minecraft:deepslate": (1, 0),
    "minecraft:tuff": (1, 0), "minecraft:andesite": (1, 5), "minecraft:diorite": (1, 3), "minecraft:granite": (1, 1),
}


def default_profile_for(fam: str, dv: int) -> List[Tuple[str, int]]:
    if fam == FAM_MODERN:
        return [("dirt", 37), ("stone", 100), ("deepslate", 102)]
    if fam == FAM_F16 and dv >= 2724:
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
    set_lang(lang)

    def tr(key: str, **fmt) -> str:
        s = L.get(key, TR["pl"].get(key, key))
        return s.format(**fmt) if fmt else s

    try:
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
    style.configure("TRadiobutton", background=C["PANEL"], foreground=C["TXT"])
    style.map("TRadiobutton", background=[("active", C["PANEL"])])
    style.configure("Bar.Horizontal.TProgressbar", background=C["ACC"], troughcolor=C["PANEL2"],
                    bordercolor=C["PANEL"], lightcolor=C["ACC"], darkcolor=C["ACC"])

    style.layout("Slim.Vertical.TScrollbar",
                 [("Vertical.Scrollbar.trough", {"children": [("Vertical.Scrollbar.thumb",
                   {"expand": "1", "sticky": "nswe"})], "sticky": "ns"})])
    style.configure("Slim.Vertical.TScrollbar", background=C["EDGE"], troughcolor=C["BG"],
                    bordercolor=C["BG"], arrowsize=0, width=8, relief="flat")
    style.map("Slim.Vertical.TScrollbar", background=[("active", C["ACC"]), ("pressed", C["ACC"])])
    root.option_add("*TCombobox*Listbox.background", C["PANEL2"])
    root.option_add("*TCombobox*Listbox.foreground", C["TXT"])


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
            return
        canvas.yview_scroll(int(-e.delta / 120), "units")
    canvas.bind_all("<MouseWheel>", _on_wheel)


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

        tk.Label(body, text=tr("set_perf"), bg=C["PANEL"], fg=C["TXT"], font=F_H2).grid(
            row=3, column=0, columnspan=2, sticky="w", pady=(12, 2))
        prow = tk.Frame(body, bg=C["PANEL"])
        prow.grid(row=4, column=0, columnspan=2, sticky="w")
        tk.Label(prow, text=tr("set_cores"), bg=C["PANEL"], fg=C["DIM"], font=F_UI).pack(side="left")
        cpu_auto = default_jobs()
        core_opts = [tr("set_cores_auto", n=cpu_auto)] + [str(i) for i in range(1, (os.cpu_count() or 1) + 1)]
        cur_jobs = cfg.get("jobs", 0)
        cb_cores = ttk.Combobox(prow, values=core_opts, width=14, font=F_UI, state="readonly")
        cb_cores.set(core_opts[0] if not cur_jobs else str(cur_jobs))
        cb_cores.pack(side="left", padx=(8, 0))
        tk.Label(body, text=tr("set_perf_note"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL,
                 wraplength=380, justify="left").grid(row=6, column=0, columnspan=2, sticky="w", pady=(8, 0))

        btns = tk.Frame(body, bg=C["PANEL"])
        btns.grid(row=7, column=0, columnspan=2, sticky="e", pady=(8, 0))

        def do_save():
            if run_state["active"]:
                messagebox.showwarning(TOOL_NAME, tr("settings_running"), parent=dlg)
                return
            cfg["lang"] = v_lang.get()
            cfg["theme"] = v_theme.get()
            sel = cb_cores.get().strip()
            cfg["jobs"] = 0 if not sel.isdigit() else int(sel)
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


    p1, i1 = panel(outer, tr("step1"), tr("step1_sub"))
    p1.pack(fill="x", pady=(10, 0))
    edrow = tk.Frame(i1, bg=C["PANEL"])
    edrow.pack(fill="x", pady=(4, 0))
    tk.Label(edrow, text=tr("edition"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(side="left")
    v_edition = tk.StringVar(value=cfg.get("edition", "java"))

    def on_edition():
        cfg["edition"] = v_edition.get()
        validate_world()
    ttk.Radiobutton(edrow, text=tr("ed_java"), value="java", variable=v_edition,
                    command=on_edition).pack(side="left", padx=(10, 0))
    ttk.Radiobutton(edrow, text=tr("ed_bedrock"), value="bedrock", variable=v_edition,
                    command=on_edition).pack(side="left", padx=(10, 0))
    wrow = tk.Frame(i1, bg=C["PANEL"])
    wrow.pack(fill="x", pady=(4, 2))
    v_world = tk.StringVar(value=cfg.get("last_world", ""))
    e_world = ttk.Entry(wrow, textvariable=v_world, font=F_UI)
    e_world.pack(side="left", fill="x", expand=True, ipady=2)
    lbl_status = tk.Label(i1, text=tr("no_world"), bg=C["PANEL"], fg=C["DIM"],
                          font=F_SMALL, justify="left", anchor="w")
    lbl_status.pack(fill="x", pady=(4, 0))

    world_info = {"ok": False, "path": None, "old_min": -64, "flat": True, "dv": SUPPORTED_DATAVERSION,
                  "fam": FAM_MODERN, "height": 384}

    def fam_label(fam: str) -> str:
        return tr({"old": "ver_family_old", "f13": "ver_family_f13",
                   "f16": "ver_family_f16", "modern": "ver_family_modern"}[fam])

    val_state = {"gen": 0}

    def validate_world(*_):
        path = v_world.get().strip().strip('"')
        val_state["gen"] += 1
        my_gen = val_state["gen"]
        world_info["ok"] = False
        world_info["path"] = None
        if not path:
            lbl_status.config(text=tr("no_world"), fg=C["DIM"])
            return
        if not os.path.isdir(path):
            lbl_status.config(text=tr("not_dir"), fg=C["ERR"])
            return
        if is_bedrock_world(path):
            if v_edition.get() != "bedrock":
                lbl_status.config(text=tr("ed_mismatch_java"), fg=C["ERR"])
                refresh_mode()
                return
            try:
                vname, post118, spawn_y, gen = bedrock_world_info(path)
            except Exception:
                vname, post118, gen = "?", True, 2
            world_info.update(ok=True, old_min=-64, flat=(gen == 2), dv=SUPPORTED_DATAVERSION,
                              fam="bedrock", height=384, path=path)
            msg = ("✓ Bedrock %s  ·  " % vname) + (tr("gen_flat") if gen == 2 else tr("gen_other", g="?"))
            if not post118:
                msg += "  (pre-1.18!)"
            lbl_status.config(text=msg, fg=C["OK"] if (gen == 2 and post118) else C["WARN"])
            if world_info.get("fam") != "bedrock" or not layer_rows:
                set_profile(default_profile_for(FAM_MODERN, SUPPORTED_DATAVERSION))
            refresh_mode()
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

                def apply():
                    if val_state["gen"] != my_gen or v_world.get().strip().strip('"') != path:
                        return
                    if v_edition.get() != "java":
                        world_info["ok"] = False
                        lbl_status.config(text=tr("ed_mismatch_bedrock"), fg=C["ERR"])
                        refresh_mode()
                        return
                    prev_fam = world_info.get("fam")
                    world_info.update(ok=True, old_min=old_min, flat=flat, dv=dv, fam=fam,
                                      height=384 if fam == FAM_MODERN else 256, path=path)
                    lbl_status.config(text=msg, fg=C["OK"] if flat else C["WARN"])
                    if prev_fam != fam or not layer_rows:
                        set_profile(default_profile_for(fam, dv))
                    refresh_mode()
                root.after(0, apply)
            except (ToolError, Exception) as e:
                def show_err(e=e):
                    if val_state["gen"] != my_gen:
                        return
                    lbl_status.config(text=f"✗ {e}", fg=C["ERR"])
                root.after(0, show_err)
        threading.Thread(target=bg, daemon=True).start()

    def browse():
        if v_edition.get() == "bedrock":
            start_dir = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Packages",
                                     "Microsoft.MinecraftUWP_8wekyb3d8bbwe", "LocalState",
                                     "games", "com.mojang", "minecraftWorlds")
        else:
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

    def _world_name_of(p: str):
        try:
            mark = os.path.exists(os.path.join(p, "substrata.json")) or os.path.exists(os.path.join(p, "deeper_world.json"))
            ln = os.path.join(p, "levelname.txt")
            if os.path.isfile(ln):
                return open(ln, encoding="utf-8", errors="replace").read().strip()[:40], mark
            lvl = load_level_dat(os.path.join(p, "level.dat"))
            d0 = lvl.get("Data")
            if isinstance(d0, TCompound) and "LevelName" in d0:
                return str(d0["LevelName"])[:40], mark
        except Exception:
            pass
        return os.path.basename(p), False

    def open_worlds():
        if v_edition.get() == "bedrock":
            root_dir = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Packages",
                                    "Microsoft.MinecraftUWP_8wekyb3d8bbwe", "LocalState",
                                    "games", "com.mojang", "minecraftWorlds")
        else:
            root_dir = os.path.join(os.environ.get("APPDATA", ""), ".minecraft", "saves")
        entries = []
        if os.path.isdir(root_dir):
            for fn in sorted(os.listdir(root_dir)):
                p = os.path.join(root_dir, fn)
                if os.path.isdir(p) and os.path.isfile(os.path.join(p, "level.dat")):
                    nm, mark = _world_name_of(p)
                    entries.append((nm, fn, p, mark))
        dlg = tk.Toplevel(root)
        dlg.title(tr("worlds_title"))
        dlg.configure(bg=C["PANEL"])
        dlg.transient(root)
        dlg.grab_set()
        body = tk.Frame(dlg, bg=C["PANEL"])
        body.pack(fill="both", expand=True, padx=12, pady=12)
        lb = tk.Listbox(body, width=64, height=14, bg=C["PANEL2"], fg=C["TXT"],
                        selectbackground=C["ACC"], font=F_UI, highlightthickness=0)
        lb.pack(fill="both", expand=True)
        if not entries:
            lb.insert("end", tr("worlds_none"))
        for nm, fn, p, mark in entries:
            lb.insert("end", f"{nm}   ({fn})" + (tr("worlds_mark") if mark else ""))

        def pick(_=None):
            sel = lb.curselection()
            if sel and entries:
                v_world.set(os.path.normpath(entries[sel[0]][2]))
                dlg.destroy()
                validate_world()
        lb.bind("<Double-Button-1>", pick)
        ttk.Button(body, text="OK", command=pick).pack(anchor="e", pady=(8, 0))

    def open_backups():
        wname = os.path.basename(v_world.get().strip().strip('"').rstrip("\\/")) if v_world.get().strip() else None
        try:
            buks = list_backups(wname) if wname else list_backups()
        except Exception as e:
            messagebox.showerror(TOOL_NAME, f"{e}")
            return
        dlg = tk.Toplevel(root)
        dlg.title(tr("backups_title"))
        dlg.configure(bg=C["PANEL"])
        dlg.transient(root)
        dlg.grab_set()
        body = tk.Frame(dlg, bg=C["PANEL"])
        body.pack(fill="both", expand=True, padx=12, pady=12)
        lb = tk.Listbox(body, width=64, height=12, bg=C["PANEL2"], fg=C["TXT"],
                        selectbackground=C["ACC"], font=F_UI, highlightthickness=0)
        lb.pack(fill="both", expand=True)
        if not buks:
            lb.insert("end", tr("backups_none"))
        for name, _p2, date, size in buks:
            lb.insert("end", f"{name}   {date}   {size // (1024 * 1024)} MB")

        def do_restore():
            sel = lb.curselection()
            if not sel or not buks or run_state["active"]:
                return
            name, bpath, _d, _s = buks[sel[0]]
            wpath = v_world.get().strip().strip('"')
            if not wpath:
                messagebox.showwarning(TOOL_NAME, tr("err_no_world"), parent=dlg)
                return
            if not messagebox.askyesno(tr("backups_title"), tr("backups_confirm", name=name), parent=dlg):
                return
            dlg.destroy()

            def worker_r():
                try:
                    restore_backup(wpath, bpath)
                    log(tr("backups_done"))
                except ToolError as e:
                    gui_log(f"\n{T('BŁĄD', 'ERROR')}: {e}")
                except Exception:
                    import traceback
                    gui_log("\n" + T("NIEOCZEKIWANY BŁĄD", "UNEXPECTED ERROR") + ":\n" + traceback.format_exc())
                finally:
                    root.after(0, validate_world)
            threading.Thread(target=worker_r, daemon=True).start()
        ttk.Button(body, text=tr("backups_restore"), style="Accent.TButton",
                   command=do_restore).pack(anchor="e", pady=(8, 0))

    def do_check():
        path = v_world.get().strip().strip('"')
        if not path or run_state["active"]:
            return

        def worker_c():
            try:
                check_world(path)
            except ToolError as e:
                gui_log(f"\n{T('BŁĄD', 'ERROR')}: {e}")
            except Exception:
                import traceback
                gui_log("\n" + T("NIEOCZEKIWANY BŁĄD", "UNEXPECTED ERROR") + ":\n" + traceback.format_exc())
        threading.Thread(target=worker_c, daemon=True).start()

    utilrow = tk.Frame(i1, bg=C["PANEL"])
    utilrow.pack(fill="x", pady=(6, 0))
    ttk.Button(utilrow, text=tr("btn_worlds"), command=open_worlds).pack(side="left")
    ttk.Button(utilrow, text=tr("btn_check"), command=do_check).pack(side="left", padx=(8, 0))
    ttk.Button(utilrow, text=tr("btn_backups"), command=open_backups).pack(side="left", padx=(8, 0))


    p2, i2 = panel(outer, tr("step2"))
    p2.pack(fill="x", pady=(10, 0))
    v_mode = tk.StringVar(value="raise")
    cards = tk.Frame(i2, bg=C["PANEL"])
    cards.pack(fill="x", pady=(6, 2))
    cards.columnconfigure(0, weight=1, uniform="c")
    cards.columnconfigure(1, weight=1, uniform="c")
    cards.columnconfigure(2, weight=1, uniform="c")

    def make_card(col, value, title, lines, badge=None):
        card = tk.Frame(cards, bg=C["PANEL2"], highlightbackground=C["EDGE"], highlightthickness=2, cursor="hand2")
        card.grid(row=0, column=col, sticky="nsew", padx=(0 if col == 0 else 8, 0 if col == 2 else 8))
        inner = tk.Frame(card, bg=C["PANEL2"])
        inner.pack(fill="both", expand=True, padx=12, pady=10)
        trow = tk.Frame(inner, bg=C["PANEL2"])
        trow.pack(fill="x")
        tk.Label(trow, text=title, bg=C["PANEL2"], fg=C["TXT"], font=F_H2).pack(side="left")
        if badge:
            tk.Label(trow, text=" " + badge + " ", bg=C["OK"], fg="#10131a", font=("Segoe UI Semibold", 8)).pack(side="right")
        for ln in lines:
            tk.Label(inner, text=ln, bg=C["PANEL2"], fg=C["DIM"], font=F_SMALL, justify="left", anchor="w",
                     wraplength=280).pack(fill="x", pady=(2, 0))

        def select(_=None):
            if value == "deepen" and world_info["ok"] and world_info["fam"] != FAM_MODERN:
                return
            if value == "lower" and world_info["ok"] and world_info["fam"] not in (FAM_MODERN, "bedrock"):
                return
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
    card_lower = make_card(2, "lower", tr("card_lower"),
                           [tr("card_lower_l1"), tr("card_lower_l2"), tr("card_lower_l3")])
    lbl_deepen_block = tk.Label(i2, text=tr("deepen_old"), bg=C["PANEL"], fg=C["WARN"],
                                font=F_SMALL, justify="left", anchor="w")
    lower_row = tk.Frame(i2, bg=C["PANEL"])
    tk.Label(lower_row, text=tr("lower_amt"), bg=C["PANEL"], fg=C["TXT"], font=F_UI).pack(side="left")
    v_lower_amt = tk.IntVar(value=240)
    sp_lower = ttk.Spinbox(lower_row, from_=16, to=2016, increment=16, textvariable=v_lower_amt,
                           width=7, font=F_UI, command=lambda: refresh_summary())
    sp_lower.pack(side="left", padx=(6, 0))
    sp_lower.bind("<KeyRelease>", lambda e: refresh_summary())
    lbl_lower_warn = tk.Label(lower_row, text="", bg=C["PANEL"], fg=C["WARN"], font=F_SMALL)
    lbl_lower_warn.pack(side="left", padx=(12, 0))

    def refresh_mode():
        legacy = world_info["ok"] and world_info["fam"] != FAM_MODERN
        if legacy and v_mode.get() == "deepen":
            v_mode.set("raise")
        if v_mode.get() == "lower" and world_info["ok"] and world_info["fam"] not in (FAM_MODERN, "bedrock"):
            v_mode.set("raise")
        card_raise.config(highlightbackground=C["ACC"] if v_mode.get() == "raise" else C["EDGE"])
        card_deepen.config(highlightbackground=C["ACC"] if v_mode.get() == "deepen" else C["EDGE"])
        card_lower.config(highlightbackground=C["ACC"] if v_mode.get() == "lower" else C["EDGE"])
        if legacy:
            lbl_deepen_block.pack(fill="x", pady=(6, 0))
        else:
            lbl_deepen_block.forget()
        if v_mode.get() == "lower":
            lower_row.pack(fill="x", pady=(8, 0))
        else:
            lower_row.forget()
        refresh_summary()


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
                cb.tk.call("ttk::combobox::Post", cb)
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
                cb.icursor("end")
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
        fr.pack(fill="x", pady=2)
        refresh_summary()

    bedrock_row_frame = None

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

    def preset_vanilla_ores():
        for r in list(vein_rows):
            r["frame"].destroy()
        vein_rows.clear()
        old_min = world_info["old_min"]
        t = max(layer_total(), 64)
        lo = old_min if v_mode.get() == "raise" else old_min - t

        def seg(f1, f2):
            return lo + int(t * f1), lo + int(t * f2)
        for b, (y1, y2), p in (
            ("coal_ore", seg(0.55, 0.98), 1.2),
            ("copper_ore", seg(0.45, 0.85), 0.8),
            ("iron_ore", seg(0.25, 0.80), 0.9),
            ("gold_ore", seg(0.10, 0.40), 0.25),
            ("redstone_ore", seg(0.02, 0.25), 0.6),
            ("lapis_ore", seg(0.15, 0.55), 0.2),
            ("diamond_ore", seg(0.02, 0.30), 0.35),
        ):
            add_vein(b, y1, y2, p)

    vbtns = tk.Frame(i3, bg=C["PANEL"])
    vbtns.pack(anchor="w", pady=(4, 0))
    ttk.Button(vbtns, text=tr("add_vein"), command=lambda: add_vein()).pack(side="left")
    ttk.Button(vbtns, text=tr("preset_ores"), command=preset_vanilla_ores).pack(side="left", padx=(8, 0))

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

    _BLOCK_COLORS = {
        "bedrock": "#3a3a3a", "deepslate": "#4b4b52", "stone": "#8a8a8a", "dirt": "#9b6b43",
        "grass_block": "#5c9c34", "grass": "#5c9c34", "sand": "#e7dfa8", "sandstone": "#d9cf94",
        "gravel": "#7f7a76", "cobblestone": "#7a7a7a", "netherrack": "#7a3b3b", "obsidian": "#1d1029",
        "clay": "#a0a6b3", "andesite": "#888c8d", "diorite": "#cfcfcf", "granite": "#9a6b59",
        "tuff": "#6e7069", "calcite": "#e0e0da", "moss_block": "#5f7b34", "mud": "#5b4a41",
        "terracotta": "#985e43", "hardened_clay": "#985e43", "basalt": "#4f4f56", "blackstone": "#241f26",
        "coal_ore": "#343434", "iron_ore": "#c8a58a", "copper_ore": "#bf7050", "gold_ore": "#e8c353",
        "redstone_ore": "#c33", "diamond_ore": "#4fd8d3", "lapis_ore": "#2b55c8", "emerald_ore": "#2bc86a",
        "air": "#0e1116",
    }

    def _color_of(name: str) -> str:
        s = base_block(name).split(":", 1)[-1]
        if s in _BLOCK_COLORS:
            return _BLOCK_COLORS[s]
        h = (hash(s) & 0xFFFFFF) | 0x404040
        return f"#{h:06x}"

    cv_col = tk.Canvas(i3, height=56, bg=C["PANEL2"], highlightthickness=1,
                       highlightbackground=C["EDGE"])
    cv_col.pack(fill="x", pady=(8, 0))

    def draw_column_preview():
        try:
            cv_col.delete("all")
            W = max(int(cv_col.winfo_width()), 400)
            H = 56
            mode = v_mode.get()
            old_min = world_info["old_min"]
            if mode == "lower":
                try:
                    n_low = int(v_lower_amt.get())
                except Exception:
                    n_low = 0
                if n_low <= 0:
                    return
                cv_col.create_rectangle(0, 14, W, 42, fill="#552222", outline="")
                cv_col.create_text(W // 2, 28, text=T(f"usunięte dolne {n_low} kratek, świat zjeżdża o -{n_low} Y",
                                                       f"bottom {n_low} blocks deleted, world moves down by -{n_low} Y"),
                                   fill=C["TXT"], font=F_SMALL)
                return
            below = [(n, h) for n, h in gui_below() if h > 0]
            total = sum(layer_height(n, h) for n, h in below)
            if not below or total <= 0:
                return
            lo = old_min if mode == "raise" else old_min - total
            x0 = 36
            x1 = W - 36
            span = x1 - x0
            x = x0
            for n, h in below:
                hh = layer_height(n, h)
                w = span * hh / total
                cv_col.create_rectangle(x, 14, x + w, 42, fill=_color_of(n), outline="")
                if w > 46:
                    cv_col.create_text(x + w / 2, 28, text=base_block(n).split(":", 1)[-1][:14],
                                       fill="#ffffff", font=("Segoe UI", 7))
                x += w
            for n, y1, y2, pct in gui_scatter():
                a = max(lo, min(y1, y2))
                b = min(lo + total - 1, max(y1, y2))
                if a > b:
                    continue
                xa = x0 + span * (a - lo) / total
                xb = x0 + span * (b - lo + 1) / total
                col = _color_of(n)
                nd = max(2, int((xb - xa) / 14))
                for i in range(nd):
                    cx_ = xa + (xb - xa) * (i + 0.5) / nd
                    cv_col.create_oval(cx_ - 2, 24, cx_ + 2, 32, fill=col, outline="#000")
            cv_col.create_text(x0 - 4, 28, text=str(lo), fill=C["DIM"], font=("Segoe UI", 7), anchor="e")
            cv_col.create_text(x1 + 4, 28, text=str(lo + total - 1), fill=C["DIM"], font=("Segoe UI", 7), anchor="w")
            lab = T("dno ⟵ nowy dół ⟶ góra", "floor ⟵ new bottom ⟶ top")
            cv_col.create_text(W // 2, 6, text=lab, fill=C["DIM"], font=("Segoe UI", 7))
        except Exception:
            pass
    cv_col.bind("<Configure>", lambda e: draw_column_preview())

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

    run_state = {"active": False}

    def refresh_summary():
        if v_mode.get() == "lower":
            try:
                n_low = int(v_lower_amt.get())
            except Exception:
                n_low = 0
            ok_l = n_low > 0 and n_low % 16 == 0
            lbl_lower_warn.config(text=tr("lower_warn", n=n_low) if ok_l else tr("sum_bad", t=n_low))
            lbl_plan.config(text=tr("plan_lower", n=n_low) if ok_l else "")
            lbl_valid.config(text="")
            draw_column_preview()
            b_run.configure(state="disabled" if (run_state["active"] or not ok_l) else "normal")
            return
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
            stand = old_min + 4
            if v_mode.get() == "raise":
                lbl_plan.config(text=tr("plan_raise", surf=stand + t, bottom=old_min,
                                        head=old_min + height - (stand + t)))
            else:
                lbl_plan.config(text=tr("plan_deepen", bottom=old_min - t))
        else:
            lbl_plan.config(text="")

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
            b_run.configure(state="disabled" if run_state["active"] else "normal")
        draw_column_preview()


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
    adv_r1 = tk.Frame(adv_in, bg=C["PANEL"])
    adv_r1.pack(fill="x")
    adv_r2 = tk.Frame(adv_in, bg=C["PANEL"])
    adv_r2.pack(fill="x", pady=(6, 0))
    for txt_, var in ((tr("adv_void"), v_void), (tr("adv_relight"), v_relight),
                      (tr("adv_force"), v_force), (tr("adv_repair"), v_repair)):
        ttk.Checkbutton(adv_r1, text=txt_, variable=var).pack(side="left", padx=(0, 14))
    tk.Label(adv_r2, text=tr("adv_floor"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(side="left")
    ttk.Entry(adv_r2, textvariable=v_floor, width=10, font=F_SMALL).pack(side="left", padx=(4, 0))
    v_caves = tk.DoubleVar(value=0.0)
    tk.Label(adv_r2, text=tr("adv_caves"), bg=C["PANEL"], fg=C["DIM"], font=F_SMALL).pack(side="left", padx=(14, 0))
    ttk.Spinbox(adv_r2, from_=0, to=50, increment=5, textvariable=v_caves, width=5, font=F_SMALL).pack(side="left", padx=(4, 0))
    v_alldims = tk.BooleanVar(value=False)
    ttk.Checkbutton(adv_r2, text=tr("adv_alldims"), variable=v_alldims).pack(side="left", padx=(14, 0))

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


    def make_plan(dry: bool) -> Optional[Plan]:
        try:
            path = v_world.get().strip().strip('"')
            if not path:
                raise ToolError(tr("err_no_world"))
            if not os.path.isfile(os.path.join(path, "level.dat")):
                raise ToolError(tr("err_no_leveldat"))
            if is_bedrock_world(path) != (v_edition.get() == "bedrock"):
                raise ToolError(tr("ed_mismatch_java" if is_bedrock_world(path) else "ed_mismatch_bedrock"))
            if not world_info["ok"] or world_info.get("path") != path:
                raise ToolError(tr("err_not_validated"))
            mode = v_mode.get()
            if mode == "lower":
                n_low = int(v_lower_amt.get())
                if n_low <= 0 or n_low % 16 != 0:
                    raise ToolError(tr("err_sum"))
                cfg["last_world"] = path
                cfg["geometry"] = root.winfo_geometry()
                save_config(cfg)
                return Plan(world=path, old_min_y=None, old_height=world_info["height"], new_min_y=None,
                            below=[("minecraft:air", n_low)], floor=None, fill=False, mode="lower",
                            dry_run=dry, install_mod=False, use_datapack=False,
                            force=v_force.get(), relight=v_relight.get(), all_dims=bool(v_alldims.get()),
                            jobs=(cfg.get("jobs") or default_jobs()),
                            out_dir=os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "output"),
                            progress_cb=on_progress)
            t = layer_total()
            if t <= 0 or t % 16 != 0:
                raise ToolError(tr("err_sum"))
            if mode == "deepen" and world_info["fam"] != FAM_MODERN:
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
            bad_names = unknown_block_names(below if fill else [], gui_scatter(), floor if fill else None)
            if bad_names:
                raise ToolError(tr("err_bad_blocks", blocks=", ".join(bad_names)))
            old_min = world_info["old_min"]
            cfg["last_world"] = path
            cfg["geometry"] = root.winfo_geometry()
            save_config(cfg)
            return Plan(world=path, old_min_y=None, old_height=world_info["height"],
                        new_min_y=(old_min if mode == "raise" else old_min - t),
                        below=below, floor=floor if fill else None, fill=fill, mode=mode,
                        dry_run=dry, install_mod=False,
                        use_datapack=True,
                        scatter=gui_scatter(),
                        sign_lines=(sign_state["lines"] if any(sign_state["lines"]) else None),
                        force=v_force.get(), repair=v_repair.get(), relight=v_relight.get(),
                        caves=min(50.0, max(0.0, float(v_caves.get() or 0.0))), all_dims=bool(v_alldims.get()),
                        jobs=(cfg.get("jobs") or default_jobs()),
                        out_dir=os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "output"),
                        progress_cb=on_progress)
        except (ToolError, ValueError) as e:
            messagebox.showerror(TOOL_NAME, str(e))
            return None

    def start(dry: bool):
        if run_state["active"]:
            return
        plan = make_plan(dry)
        if plan is None:
            return
        if not dry:
            msg = {"raise": tr("confirm_raise"), "lower": tr("confirm_lower")}.get(plan.mode, tr("confirm_deepen"))
            if not messagebox.askyesno(tr("confirm_title"), msg):
                return
        run_state["active"] = True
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
            except Exception:
                import traceback
                gui_log("\nNIEOCZEKIWANY BŁĄD:\n" + traceback.format_exc())
            finally:
                def _done():
                    run_state["active"] = False
                    for b in (b_dry, b_run):
                        b.configure(state="normal")
                    lbl_prog.config(text="")
                root.after(0, _done)

        threading.Thread(target=worker, daemon=True).start()

    b_dry.configure(command=lambda: start(True))
    b_run.configure(command=lambda: start(False))

    def on_close():
        if run_state["active"]:
            if not messagebox.askyesno(tr("confirm_title"), tr("close_running")):
                return
        root.destroy()
    root.protocol("WM_DELETE_WINDOW", on_close)

    set_profile(default_profile_for(FAM_MODERN, SUPPORTED_DATAVERSION))
    refresh_mode()
    refresh_summary()
    if v_world.get().strip():
        validate_world()
    root.mainloop()
    return outcome["value"]


if __name__ == "__main__":
    import multiprocessing
    multiprocessing.freeze_support()


    if sys.stdout is None:
        sys.stdout = open(os.devnull, "w", encoding="utf-8")
    if sys.stderr is None:
        sys.stderr = open(os.devnull, "w", encoding="utf-8")
    if len(sys.argv) > 1:


        if getattr(sys, "frozen", False) and os.name == "nt":
            try:
                import ctypes
                if ctypes.windll.kernel32.AttachConsole(-1):
                    sys.stdout = open("CONOUT$", "w", encoding="utf-8", errors="replace")
                    sys.stderr = sys.stdout
            except Exception:
                pass
        for _stream in (sys.stdout, sys.stderr):
            try:
                _stream.reconfigure(encoding="utf-8", errors="replace")
            except Exception:
                pass
        sys.exit(main_cli(sys.argv[1:]))
    sys.exit(main_gui())

