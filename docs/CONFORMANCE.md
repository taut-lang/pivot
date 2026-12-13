# Spindle Python 3.14t Conformance Matrix (`docs/CONFORMANCE.md`)

**Baseline**: Python **3.13t / 3.14t+ Free-Threaded (`Py_GIL_DISABLED = 1`) ONLY** — zero legacy `< 3.13` Python compatibility baggage.
**Verification Standard**: Every suite in `tools/run_py_conformance/main.taut` (18 `Lib/test`-aligned suites) and `tools/run_tests/main.taut` (43 E2E + C-extension + `.taut` extension tests) is verified **bit-for-bit** across:
1. `./spindle` (Automatic Kova Tier-2 Native JIT enabled)
2. `./spindle --no-jit` (Adaptive-specializing bytecode interpreter)
3. Host `python3` (CPython 3.14 differential oracle)

---

## 1. `Lib/test`-Aligned Differential Conformance Suites (`18/18 PASS`)

Run via:
```bash
taut build tools/run_py_conformance/main.taut --backend kova --opt O2 -o build/run_py_conformance
./build/run_py_conformance
```

| # | Suite | CPython `Lib/test` Alignment | Coverage | Status |
| :-: | :--- | :--- | :--- | :---: |
| 1 | `test_grammar_pep634_match_seq` | `test_patma` | PEP 634 literal, wildcard `_`, capture, starred sequence `[a, *mid, z]`, `as`, OR `\|`, `if` guards | **PASS** |
| 2 | `test_grammar_pep634_match_map_class` | `test_patma` | Mapping `{"k": v, **rest}`, class positional (`__match_args__`), keyword (`Point(x=px)`), dotted values (`Color.RED`) | **PASS** |
| 3 | `test_coroutines_async_await` | `test_coroutines`, `test_asyncio` | `async def`, nested `await`, `asyncio.run`, `asyncio.gather`, `asyncio.sleep`, `asyncio.create_task`, `Task.done()`/`result()` | **PASS** |
| 4 | `test_async_for_and_async_with` | `test_coroutines` | Custom `__aiter__`/`__anext__` (`StopAsyncIteration`), `async with` (`__aenter__`/`__aexit__` incl. exception suppression) | **PASS** |
| 5 | `test_generators_yield_from` | `test_generators` | Generators, nested `yield from`, `next(g, default)`, `list(g)`, `sum(g)` | **PASS** |
| 6 | `test_with_multi_and_suppress` | `test_with`, `test_contextlib` | Multi-item `with a as x, b as y:`, `__exit__` suppression, `@contextlib.contextmanager`, `contextlib.suppress` | **PASS** |
| 7 | `test_descriptors_and_slots` | `test_descr` | Data/non-data descriptors (`__get__`/`__set__`/`__set_name__`), `__slots__` enforcement, `__init_subclass__(cls, **kw)`, `__annotations__` | **PASS** |
| 8 | `test_dataclasses` | `test_dataclasses` | `@dataclass`, `frozen=True`, `order=True`, `field(default_factory=...)`, `__post_init__`, `asdict`, `astuple`, `__match_args__` | **PASS** |
| 9 | `test_enum` | `test_enum` | `Enum`, `IntEnum`, `auto()`, value lookup `Color(2)`, name lookup `Color["BLUE"]`, iteration, `repr`/`str`, `IntEnum` int arithmetic | **PASS** |
| 10 | `test_json` | `test_json` | `json.loads`, `json.dumps(sort_keys=True, indent=2)`, nested structures, strings/escapes/floats/booleans/`null` | **PASS** |
| 11 | `test_io_stringio_bytesio` | `test_io`, `test_memoryio` | `StringIO` (`write`/`read`/`readline`/`seek`/`tell`/`truncate`/`getvalue`), `BytesIO` + zero-copy `getbuffer()` mutation | **PASS** |
| 12 | `test_random` | `test_random` | `seed`, `random`, `randint`, `randrange`, `uniform`, `choice`, `shuffle`, `sample` | **PASS** |
| 13 | `test_math_extended` | `test_math` | `pi`/`e`/`tau`/`inf`/`nan`, trig/log/exp, `gcd`/`lcm`/`factorial`/`comb`/`perm`/`prod`/`hypot`/`copysign`/`isclose`/`isnan`/`isinf`/`isfinite` | **PASS** |
| 14 | `test_collections_and_itertools` | `test_collections`, `test_itertools` | `deque(maxlen=...)`, `defaultdict`, `Counter`, `chain`, `islice`, `accumulate`, `product`, `combinations`, `permutations`, `repeat`, `zip_longest` | **PASS** |
| 15 | `test_functools_and_oop` | `test_functools`, `test_super` | `partial`, `reduce`, `lru_cache`, C3 MRO diamond inheritance, `super()`, `@property`/`@classmethod`/`@staticmethod` | **PASS** |
| 16 | `test_re_and_pathlib` | `test_re`, `test_pathlib` | `re.compile`/`search`/`match`/`findall`/`sub`/`split` + `Path` (`/` join, `name`, `stem`, `suffix`, `parent`, `as_posix`, Windows `WindowsPath` parity) | **PASS** |
| 17 | `test_struct_hashlib_memview` | `test_struct`, `test_hashlib`, `test_memoryview` | `struct.pack`/`unpack`/`calcsize`, `hashlib.sha256`/`md5`, zero-copy contiguous `memoryview` slicing (`mv[2:6]`) | **PASS** |
| 18 | `test_threading_and_futures` | `test_threading`, `test_concurrent_futures` | Real OS threads (zero-GIL), `Lock`, `RLock` (reentrant), `Event`, `Barrier`, `ThreadPoolExecutor` (`submit`/`result`/`map`) | **PASS** |

---

## 2. CPython 3.14t C-API, PEP 3118 Zero-Copy Buffers & Ecosystem Integration

| Integration Surface | Details | Verified Tests |
| :--- | :--- | :--- |
| **PEP 3149 ABI Tag Isolation** | `.spindle-314t-<os>-<arch>.so` (Unix) / `.spindle-314t-win-amd64.pyd` (Windows), `sys.implementation.cache_tag`, `importlib.machinery.EXTENSION_SUFFIXES`, `_spindle_api == NULL` non-crash guard | `36_pep3149_abi_tag_and_importlib`, `40_cext_non_spindle_guard_e2e` |
| **Unmodified CPython 3.14t C-Extensions (Anvil + `cc` + CPython)** | `METH_VARARGS`/`METH_KEYWORDS`/`METH_NOARGS`/`METH_O`, `PyArg_ParseTuple{AndKeywords}`, `PyType_Ready` custom C types, `PyMem_*`, `PySequence_*`, `PyObject_GetAttrString`/`SetAttrString`, `PyObject_GetBuffer`/`PyBuffer_Release`, `PyObject_CheckBuffer`, `PyMemoryView_FromMemory` | `38_cext_spam_ext_e2e`, `39_cext_vecmath_ext_e2e`, `41_cext_buf_zerocopy_e2e` |
| **Zero-Glue `import <mod>.taut`** | Importing `<mod>.taut` on `sys.path` compiles via `taut build --lib shared --backend kova --opt O3` into content-addressed `__spindlecache__/<mod>.<hash16>.spindle-314t-<os>-<arch>.{so,pyd}` with warm cache hit via `dlopen`/`LoadLibraryA` and zero-copy PEP 3118 buffers | `42_taut_import_zerocopy_e2e` (`tests/taut_ext/fast_buf.taut`) |
| **`taut-python` Bidirectional C-API** | Exports `Py_IsInitialized`, `Py_InitializeEx`, `Py_GetVersion`, `PyGILState_Ensure`/`Release`, `PyModule_New`, `PyModule_AddFunctions`, `PyModule_GetDict`, `PyImport_AddModule`, dual-layout `PyModule_Create2` (both 40B PEP 703 and 16B `taut-python` `PyModuleDef`), `PyUnicode_FromStringAndSize`/`AsUTF8AndSize`, `PyObject_Length`/`IsTrue`/`Str`/`Repr`/`GetItem`/`SetItem` | `capi/capi.taut`, `capi/capi_ext.taut` |
| **Automatic Tier-2 Kova JIT + `@spindle.struct` / `@spindle.kernel`** | 0-annotation Tier-2 JIT (`list[float]`/`list[int]`/`array('d'|'q')`/`bytearray`/`memoryview`, `min`/`max`/`abs`/`math.sqrt`/`fabs`/`floor`/`ceil`, `** 2`/`** 0.5`, negative-step `range`, multi-fn intra-module JIT-to-JIT calls with Kova `-O3` inlining) + `@spindle.struct` / `StructArray` / `@spindle.kernel` | `25_jit_mandelbrot_nbody_parity`, `26_jit_deopt_mixed_types_and_oob`, `43_spindle_kernel_struct_and_jit_e2e` |

---

## 3. Honest M2 Boundaries (Tracked for M3)

To stay 100% transparent about current scope vs full CPython 3.14t `Lib/test`:
- **Arbitrary-precision `int` (> 64-bit)**: currently 48-bit unboxed SmallInt + 64-bit boxed `Int64` (arbitrary-precision BigInt planned for M3).
- **Cyclic garbage collection**: biased refcounting + QSBR reclaims acyclic graphs deterministically (`live=0`); a stop-the-world cycle collector on top of QSBR for reference cycles is planned for M3.
- **Async OS I/O**: `asyncio` provides a complete cooperative event loop (`run`, `gather`, `sleep`, `create_task`, `async for`, `async with`), while non-blocking OS socket/selector I/O (`asyncio.start_server`, `open_connection`) is planned for M3.
- **Additional CPython C-API slots & stdlib**: `tp_as_number`/`tp_as_mapping`/`PyCapsule`, broader stdlib (`urllib`, `http`, `sqlite3`, `ctypes`, `typing` runtime checks, `multiprocessing`), and Windows `libkova.dll` Tier-2 JIT are planned for M3.
