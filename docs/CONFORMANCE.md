# Spindle Python 3.14t Conformance Matrix (`docs/CONFORMANCE.md`)

**Baseline**: Python **3.13t / 3.14t+ Free-Threaded (`Py_GIL_DISABLED = 1`) ONLY** — zero legacy `< 3.13` Python compatibility baggage.
**Verification Standard**: Every suite in `tools/run_py_conformance/main.taut` (**42 `Lib/test`-aligned suites**) and `tools/run_tests/main.taut` (**51 E2E + C-extension + `.taut` + DLPack tests**) is verified **bit-for-bit** across:
1. `./spindle` (Automatic Kova Tier-2 Native JIT + Mid-Loop OSR enabled)
2. `./spindle --no-jit` (Adaptive-specializing bytecode interpreter)
3. Host `python3` (CPython 3.14 differential oracle)

---

## 1. `Lib/test`-Aligned Differential Conformance Suites (`42/42 PASS`)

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
| 19 | `test_pep695_type_params_and_aliases` | `test_type_params`, `test_type_aliases` | PEP 695 `type Alias[T] = ...`, `def f[T, *Ts, **P](...)`, `class Box[T]:`, `__type_params__`, `TypeAliasType.__value__` | **PASS** |
| 20 | `test_generators_send_throw_close` | `test_generators` | Full generator protocol: `g.send(val)`, `g.throw(exc)`, `g.close()` (`GeneratorExit` cleanup), `StopIteration.value` | **PASS** |
| 21 | `test_generators_yield_from_return` | `test_generators` | `val = yield from subgen()` returning subgenerator `StopIteration.value`, forwarding `.send()`/`.throw()` | **PASS** |
| 22 | `test_metaclasses_new_call_type3` | `test_metaclass` | Custom `class Meta(type)` (`__new__`, `__init__`, `__call__`), `metaclass=Meta`, dynamic 3-arg `type(name, bases, namespace)` | **PASS** |
| 23 | `test_attr_protocol_getattribute_getattr_delattr` | `test_descr` | Full attribute protocol: `__getattribute__`, `__getattr__`, `__setattr__`, `__delattr__`, `object.__getattribute__`/`__setattr__` | **PASS** |
| 24 | `test_property_deleter_and_index` | `test_property`, `test_index` | `@p.deleter` (`del obj.p`), `__index__` for slicing/indexing/`int()`/`hex()`/`bin()`, `hasattr`/`delattr` | **PASS** |
| 25 | `test_abc_abstract_methods` | `test_abc` | `abc.ABC`, `abc.ABCMeta`, `@abc.abstractmethod`, unimplemented abstract class instantiation raises `TypeError` | **PASS** |
| 26 | `test_dataclasses_post_init_and_inheritance` | `test_dataclasses` | `@dataclass` subclass field inheritance, `__post_init__` execution order, default overrides | **PASS** |
| 27 | `test_enum_flag_and_intflag` | `test_enum` | `enum.Flag` and `enum.IntFlag` bitwise combinations (`\|`, `&`, `^`, `~`), membership (`in`), int interoperability | **PASS** |
| 28 | `test_asyncio_queue_and_lock` | `test_asyncio` | Stackless `asyncio.Queue` (`put`/`get`/`qsize`/`empty`), `asyncio.Lock`, `asyncio.Event`, `asyncio.Semaphore`, `asyncio.wait_for` | **PASS** |
| 29 | `test_asyncio_stackless_fanout` | `test_asyncio` | High-fanout stackless coroutine scheduling (`10,000` concurrent coroutines via `asyncio.gather`) | **PASS** |
| 30 | `test_contextlib_exitstack` | `test_contextlib` | `contextlib.ExitStack` (`enter_context`, `callback`, LIFO unwind order, exception suppression propagation) | **PASS** |
| 31 | `test_functools_singledispatch_wraps` | `test_functools` | `@functools.singledispatch` (`.register(type)` dispatch) + `@functools.wraps` (`__name__`/`__doc__`/`__wrapped__` preservation) | **PASS** |
| 32 | `test_itertools_groupby_and_products` | `test_itertools` | `itertools.groupby(data, key=...)`, `starmap`, `filterfalse`, `takewhile`, `dropwhile`, `batched`, `pairwise` | **PASS** |
| 33 | `test_collections_ordereddict` | `test_ordered_dict` | `collections.OrderedDict` (`move_to_end(last=...)`, `popitem(last=...)`, insertion-order equality) | **PASS** |
| 34 | `test_collections_namedtuple` | `test_namedtuple` | `collections.namedtuple` (positional + kw construction, indexing, unpacking, `_fields`, `_asdict`, `_replace`, tuple equality) | **PASS** |
| 35 | `test_heapq` | `test_heapq` | `heapq.heapify`, `heappush`, `heappop`, `heappushpop`, `heapreplace`, `nsmallest`, `nlargest` | **PASS** |
| 36 | `test_bisect` | `test_bisect` | `bisect.bisect_left`, `bisect_right`, `insort_left`, `insort_right` | **PASS** |
| 37 | `test_copy_shallow_and_deep` | `test_copy` | `copy.copy` (shallow) and `copy.deepcopy` (recursive with memo cycle safety) across nested containers | **PASS** |
| 38 | `test_base64_standard_and_urlsafe` | `test_base64` | `base64.b64encode`, `b64decode`, `urlsafe_b64encode`, `urlsafe_b64decode` | **PASS** |
| 39 | `test_csv_reader_writer_dict` | `test_csv` | `csv.reader`, `csv.writer`, `csv.DictReader`, `csv.DictWriter` (`writeheader`/`writerow`/`writerows`, RFC 4180 quoting) | **PASS** |
| 40 | `test_datetime_calendar_and_timedelta` | `test_datetime` | `datetime.date`, `time`, `datetime`, `timedelta` (leap-year Hinnant civil calendar, `isoformat`, `strftime`, `weekday`, `total_seconds`) | **PASS** |
| 41 | `test_fractions_and_decimal` | `test_fractions`, `test_decimal` | `fractions.Fraction` (exact reduced rational arithmetic) + `decimal.Decimal` (exact base-10 arithmetic, division preferred exponent, `quantize` round-half-even) | **PASS** |
| 42 | `test_unittest_testcase` | `test_unittest` | `unittest.TestCase` (`setUp`/`tearDown`, `assertEqual`, `assertNotEqual`, `assertTrue`/`False`, `assertIn`, `assertAlmostEqual`, `assertRaises`) | **PASS** |

---

## 2. CPython 3.14t C-API, DLPack v1.0, Auto-Wrapper `import .taut` & Zero-Annotation JIT

| Integration Surface | Details | Verified Tests |
| :--- | :--- | :--- |
| **PEP 3149 ABI Tag Isolation** | `.spindle-314t-<os>-<arch>.so` (Unix) / `.spindle-314t-win-amd64.pyd` (Windows), `sys.implementation.cache_tag`, `importlib.machinery.EXTENSION_SUFFIXES`, `_spindle_api == NULL` non-crash guard | `36_pep3149_abi_tag_and_importlib`, `40_cext_non_spindle_guard_e2e` |
| **PEP 489 / PEP 703 Multi-Phase C-API & `PyCapsule`** | `PyModuleDef_Init`, `PyModuleDef_Slot` (`Py_mod_exec`, `Py_mod_gil = Py_MOD_GIL_NOT_USED`), `PyUnstable_Module_SetGIL`, `PyCapsule_New`/`GetPointer`/`SetName` (`60` cross-platform table slots in `include/Python.h`) | `50_m3_pep703_multiphase_cext_e2e` (`tests/cext/pep703_mod_ext.c`) |
| **DLPack v1.0 Zero-Copy Tensor Interop** | `__dlpack__()` / `__dlpack_device__()` / `spindle.from_dlpack()` (`1D` contiguous `DLManagedTensor` capsule with single-use `"dltensor"` → `"used_dltensor"` guard) — **3-way zero-copy pointer identity Python ↔ Taut ↔ C**! | `48_m3_dlpack_zerocopy_capsule`, `50_m3_pep703_multiphase_cext_e2e` |
| **Zero-Boilerplate Auto-Wrapper `import <mod>.taut`** | Plain `.taut` files with `pub fn` (`Int`, `Float64`, `Bool`, `Text`, `Buffer`) require **zero** `@ffi.export` / `SpindleInit_` glue; Spindle auto-generates the bridge + zero-copy PEP 3118 `Buffer` view into isolated `__spindlecache__/<mod>.<hash16>.src/` | `42_taut_import_zerocopy_e2e`, `49_m3_auto_taut_import_e2e` (`tests/taut_auto/auto_vec.taut`) |
| **0-Annotation Ordinary-Class & Mid-Loop OSR Kova Tier-2 JIT** | Ordinary `class` instances (`shape_id` guarded unboxed slot reads/writes with clean dynamic-attr deopt) + mid-loop OSR promotion at backedge 64 (incl. `<module>` top-level loops and hot `dict`/`list` loops via `K_OP_CALL_INDIRECT`) | `46_m3_oop_0annot_jit_and_deopt`, `47_m3_osr_single_call_module_loop` |

---

## 3. Honest M3 Boundaries (Tracked for M4)

To stay 100% transparent about current scope vs full CPython 3.14t `Lib/test`:
- **Arbitrary-precision `int` (> 64-bit)**: currently 48-bit unboxed SmallInt + 64-bit boxed `Int64` (arbitrary-precision BigInt planned for M4).
- **Cyclic garbage collection**: biased refcounting + QSBR reclaims acyclic graphs deterministically (`live=0`); a stop-the-world cycle collector on top of QSBR for reference cycles is planned for M4.
- **Async OS I/O**: `asyncio` provides a complete stackless cooperative event loop (`run`, `gather`, `sleep`, `create_task`, `Queue`, `Lock`, `Event`, `Semaphore`, `wait_for`, `async for`, `async with`), while non-blocking OS socket/selector I/O (`asyncio.start_server`, `open_connection`) is planned for M4.
- **Additional stdlib & Windows JIT**: broader stdlib (`urllib`, `http`, `sqlite3`, `ctypes`, `multiprocessing`), `tp_as_number`/`tp_as_mapping` C-API slots, and Windows `libkova.dll` Tier-2 JIT are planned for M4.
