# Pivot Python 3.14t Conformance Matrix (`docs/CONFORMANCE.md`)

**Baseline**: Python **3.13t / 3.14t+ Free-Threaded (`Py_GIL_DISABLED = 1`) ONLY** — zero legacy `< 3.13` Python compatibility baggage.
**Verification Standard**: Every suite in `tools/run_py_conformance/main.taut` (**52 `Lib/test`-aligned suites**) and `tools/run_tests/main.taut` (**56 E2E + C-extension + `.taut` + DLPack + 2D strided `ndarray_ext.c` + JIT negative-control tests**) is verified **bit-for-bit** across:
1. `./pivot` (Automatic Kova Wave 16 Tier-2 Native `v128` SIMD/FMA JIT + Mid-Loop OSR enabled)
2. `./pivot --no-jit` (Adaptive-specializing bytecode interpreter)
3. Host `python3` (CPython 3.14 differential oracle; for Python 3.14-only PEPs 750/649 on older CI runners, verified against locked CPython 3.14.8 golden stdout)

In addition, `tools/run_libtest/main.taut` mounts **unmodified official CPython 3.14 `Lib/*.py`** directly (`--stdlib-strict`, zero shadowing) and executes upstream `Lib/test` modules and packages in an isolated temporary scratch directory.

---

## 1. `Lib/test`-Aligned Differential Conformance Suites (`52/52 PASS`)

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
| 43 | `test_pep750_tstrings` | `test_tstring` *(Python 3.14)* | PEP 750 `t"..."`/`rt"..."` literals, `string.templatelib.{Template, Interpolation, convert}`, `.strings`/`.interpolations`/`.values`, concatenation (`+` & adjacent), iteration | **PASS** |
| 44 | `test_pep649_annotationlib` | `test_annotations`, `test_annotationlib` *(Python 3.14)* | PEP 649/749 lazy `__annotate__`, `annotationlib.{Format, ForwardRef, get_annotations, call_annotate_function}`, `VALUE`/`FORWARDREF`/`STRING`, late-bound types, class annotations, PEP 604 `Union` unification | **PASS** |
| 45 | `test_pep654_exception_group_except_star` | `test_exception_group`, `test_except_star` | PEP 654 `ExceptionGroup`/`BaseExceptionGroup`, `.split()`, `.subgroup()`, `.derive()`, multi-handler `except*`, partial remainder re-raise, solo exception wrapping | **PASS** |
| 46 | `test_asyncio_taskgroup` | `test_asyncio/test_taskgroups` | `asyncio.TaskGroup` (`async with`, `create_task`, awaited results, child exception aggregation into `ExceptionGroup` caught by `except*`) | **PASS** |
| 47 | `test_urllib_parse` | `test_urlparse` | `urlparse`, `urlunparse`, `urljoin`, `quote`/`unquote`, `quote_plus`/`unquote_plus`, `urlencode`, `parse_qs`, `parse_qsl`, `ParseResult.{username,password,hostname,port,geturl}` | **PASS** |
| 48 | `test_typing_runtime` | `test_typing` | PEP 585 (`list[int]`, `dict[str, int]`), PEP 604 (`int \| str`), `Optional`, `Union`, `Callable`, `Annotated`, `Literal`, `NewType`, `cast`, `TypeVar`, `Generic[T]`, `get_origin`, `get_args` | **PASS** |
| 49 | `test_inspect` | `test_inspect` | `signature`, `Parameter.empty`, defaults, PEP 649 annotations, `return_annotation`, `isfunction`/`ismethod`/`isclass`/`ismodule`/`isbuiltin`/`isgeneratorfunction`/`iscoroutinefunction`, `getdoc`, `getmro`, `getmembers` | **PASS** |
| 50 | `test_logging` | `test_logging` | `getLogger`, `setLevel`, `StreamHandler(StringIO)`, `Formatter`, `debug`/`info`/`warning`/`error`/`critical`, `isEnabledFor`, `getLevelName`, `basicConfig`, `removeHandler` | **PASS** |
| 51 | `test_tempfile_shutil` | `test_tempfile`, `test_shutil` | `TemporaryDirectory` context manager cleanup, `NamedTemporaryFile(delete=True/False)`, `gettempdir`, `mkdtemp`, `copyfile`, `copy`, `copy2`, `move`, `rmtree`, `which` | **PASS** |
| 52 | `test_zlib` | `test_zlib` | Pure-Taut IEEE 802.3 `crc32`, RFC 1950 `adler32`, LZ77+Fixed Huffman `compress` & Stored fallback, complete RFC 1951 `decompress` (BTYPE=0 stored, BTYPE=1 fixed, AND BTYPE=2 dynamic Huffman — cross-compatible with CPython `zlib.compress`) | **PASS** |

---

## 2. CPython 3.14t C-API, DLPack v1.0, Auto-Wrapper `import .taut` & Zero-Annotation SIMD/OSR JIT

| Integration Surface | Details | Verified Tests |
| :--- | :--- | :--- |
| **PEP 3149 ABI Tag Isolation** | `.pivot-314t-<os>-<arch>.so` (Unix) / `.pivot-314t-win-amd64.pyd` (Windows), `sys.implementation.cache_tag`, `importlib.machinery.EXTENSION_SUFFIXES`, `_pivot_api == NULL` non-crash guard | `36_pep3149_abi_tag_and_importlib`, `40_cext_non_pivot_guard_e2e` |
| **PEP 489 / PEP 703 Multi-Phase C-API & `PyCapsule`** | `PyModuleDef_Init`, `PyModuleDef_Slot` (`Py_mod_exec`, `Py_mod_gil = Py_MOD_GIL_NOT_USED`), `PyUnstable_Module_SetGIL`, `PyCapsule_New`/`GetPointer`/`SetName` (`60` cross-platform table slots in `include/Python.h`) | `50_m3_pep703_multiphase_cext_e2e` (`tests/cext/pep703_mod_ext.c`) |
| **DLPack v1.0 Zero-Copy Tensor Interop** | `__dlpack__()` / `__dlpack_device__()` / `pivot.from_dlpack()` (`1D` contiguous `DLManagedTensor` capsule with single-use `"dltensor"` → `"used_dltensor"` guard) — **3-way zero-copy pointer identity Python ↔ Taut ↔ C**! | `48_m3_dlpack_zerocopy_capsule`, `50_m3_pep703_multiphase_cext_e2e` |
| **Zero-Boilerplate Auto-Wrapper `import <mod>.taut`** | Plain `.taut` files with `pub fn` (`Int`, `Float64`, `Bool`, `Text`, `Buffer`) require **zero** `@ffi.export` / `PivotInit_` glue; Pivot auto-generates the bridge + zero-copy PEP 3118 `Buffer` view into isolated `__pivotcache__/<mod>.<hash16>.src/` | `42_taut_import_zerocopy_e2e`, `49_m3_auto_taut_import_e2e` (`tests/taut_auto/auto_vec.taut`) |
| **Kova Wave 16 0-Annotation `v128` SIMD/FMA, Hoisted BCE, SMULH, OOP & OSR JIT** | Loop-versioned 4×`v128` FMA SIMD SAXPY + hoisted BCE + alias guards, Granlund-Montgomery `SMULH` exact Python `%`/`//`, entry-proven unboxed `list[float]`/`list[Instance]` OOP loops, and mid-loop OSR promotion with fused single-probe dict increment — all with explicit negative-control deopt verification | `46_m3_oop_0annot_jit_and_deopt`, `47_m3_osr_single_call_module_loop`, `52_m9_jit_simd_bce_deopt_negative_controls` |

---

## 3. Official Unmodified CPython 3.14 `Lib/` & `Lib/test` Conformance (`101/288` Applicable Suites Strict PASS)

Run via:
```bash
taut build tools/run_libtest/main.taut --backend kova --opt O2 -o build/run_libtest
./build/run_libtest --optional-stdlib
```

- **Phase 1 — Strict Unmodified `Lib/*.py` Mount**: **48/48** target official CPython 3.14 `Lib/*.py` modules load cleanly with `--stdlib-strict` (verified ZERO shadowing) and **24/24** functional differential probes match CPython 3.14.8 with 0-byte diff.
- **Phase 2 — Upstream `Lib/test` (`434` suites discovered: `398` `test_*.py` + `36` `test_*/` packages; parallelized 4-worker `TaskScope` harness, ~50s wall clock)**:
  - **Strict `PASS`**: **`101 / 288`** applicable suites (**`2,117 / 2,386`** executed/run unittest methods, `0` FAIL, `0` ERROR, `0` XPASS, `0` skipped-only passes — expanded from `64` suites / `1,174` methods in Phase 4 and `13` suites / `101` methods in M10!).
  - **`NotApplicable`**: **`146`** (`tests/conformance/notapplicable.yaml` — CPython internals, C-API harnesses, GUI/Tkinter/curses, external C libraries such as sqlite3/ctypes/bz2/lzma).
  - **`XFAIL`**: **`187`** (`tests/conformance/xfail.yaml` — honest remaining applicable gaps, automatically flagged as `XPASS` as soon as a suite passes).
- **Strictly Passing Official `Lib/test` Suites (`101`)**:
  `test__colorize` (7, 1 skip), `test__locale` (6, 4 skip), `test__opcode` (7), `test_abstract_numbers` (7), **`test_atexit` (8, 4 skip)**, `test_augassign` (7), `test_baseexception` (11), **`test_binascii` (93, 17 skip)**, **`test_binop` (12)**, `test_bisect` (46), **`test_bool` (31)**, `test_bufio` (4), `test_calendar` (79), `test_call` (189, 182 skip), **`test_charmapcodec` (4)**, `test_cmd` (3, 2 skip), `test_colorsys` (8), **`test_compare` (16)**, `test_contains` (4), **`test_contextlib` (91)**, `test_copyreg` (6), `test_decorators` (16), **`test_defaultdict` (13)**, **`test_descrtut` (8)**, **`test_dictcomps` (10)**, `test_difflib` (57), **`test_dynamic` (11)**, `test_dynamicclassattribute` (12, 1 skip), `test_eof` (6), `test_errno` (3), **`test_exception_hierarchy` (16, 1 skip)**, `test_exception_variations` (30), **`test_extcall` (1 — 125+ doctests)**, **`test_filecmp` (16)**, **`test_fileinput` (57)**, `test_flufl` (4), `test_fnmatch` (24), `test_generator_stop` (2), **`test_genericclass` (22, 1 skip)**, `test_genericpath` (25, 2 skip), `test_getopt` (10, 1 skip), `test_getpass` (24, 8 skip), **`test_glob` (24, 3 skip)**, `test_global` (20), `test_graphlib` (17), `test_html` (2), `test_int_literal` (6), **`test_iterlen` (22)**, **`test_json` (225, 1 skip — official package)**, `test_keyword` (11), `test_keywordonlyarg` (11), `test_linecache` (29), `test_longexp` (1), **`test_metaclass` (1 — full doctests)**, `test_mimetypes` (44, 3 skip), `test_netrc` (24, 1 skip), `test_nturl2path` (6), `test_numeric_tower` (9), `test_opcodes` (8), **`test_optparse` (154, 3 skip)**, **`test_pep646_syntax` (1)**, **`test_picklebuffer` (9, 3 skip)**, **`test_pkg` (8)**, `test_popen` (5), `test_pow` (7), `test_print` (9), `test_quopri` (11), **`test_raise` (37)**, **`test_richcmp` (11)**, `test_sched` (11), `test_scope` (41, 3 skip), `test_script_helper` (10), `test_secrets` (11), `test_select` (6, 1 skip), **`test_setcomps` (2)**, `test_shlex` (45, 1 skip), **`test_slice` (11)**, `test_sort` (21), `test_stat` (22, 6 skip), `test_strftime` (4), **`test_stringprep` (1)**, **`test_strtod` (9, 1 skip)**, `test_subclassinit` (17), `test_sundry` (1), `test_textwrap` (68), **`test_timeit` (41)**, **`test_tomllib` (18 — official package)**, `test_typechecks` (6), `test_unary` (6), `test_unicode_file` (2), **`test_unicode_file_functions` (30, 10 skip)**, **`test_unicode_identifiers` (3)**, `test_unpack_ex` (1 — full doctests), `test_urllib_response` (4), **`test_urlparse` (77, 5 skip)**, **`test_userdict` (28)**, `test_utf8source` (3), **`test_weakset` (46)**, `test_webbrowser` (58, 4 skip), **`test_with` (54)**, **`test_xml_dom_minicompat` (11)**.
- **Pure-Taut Native `_json` Accelerator (`runtime/stdlib_json_{codec,encoder,scanner}.taut`)**:
  - Implements full CPython 3.14 `_json` surface (`scanstring`, `encode_basestring`, `encode_basestring_ascii`, `make_scanner`, `make_encoder`) with `@verify.checkfree` bounds-safe string codec helpers, single-pass O(N) byte-cursor scanning, zero-alloc `strtod` float parsing, and PEP 678 error notes.
  - Passes **225/225** (`224` executed, `1` skipped) official unmodified `Lib/test/test_json` (both `TestC*` and `TestPy*`) and runs a 62 KB nested Unicode JSON roundtrip (`500` records × `20` iters, 5-run median) in **`0.883 ms` `dumps` / `2.838 ms` `loads` (`3.721 ms` total)** vs **`51.247 ms` / `21,609.820 ms`** for pure-Python `Lib/json` on Pivot (**`58×` `dumps` / `7,614×` `loads` / `5,821×` end-to-end speedup**; CPython 3.14.8 C `_json`: `0.292 ms` / `0.286 ms`).

---

## 4. Honest Remaining Boundaries (Tracked for Next Milestones)

To stay 100% transparent about current scope vs full CPython 3.14t `Lib/test`:
- **Remaining `187` applicable `xfail.yaml` suites**: full CPython bytecode `dis`/code-object introspection, full Unicode `unicodedata` character properties/CJK codecs, C99 Annex G special-value matrices (`cmath`), `re` backreferences/lookbehind assertions, and `_datetime`/`_pickle` full C-accelerators.
- **Async OS I/O**: `asyncio` provides a complete stackless cooperative event loop (`run`, `gather`, `TaskGroup`, `sleep`, `create_task`, `Queue`, `Lock`, `Event`, `Semaphore`, `wait_for`, `async for`, `async with`), while non-blocking OS socket/selector I/O (`asyncio.start_server`, `open_connection`) is planned next.
- **Additional stdlib & Windows JIT**: `socket`/`ssl`/`http`, `sqlite3`, `ctypes`, `multiprocessing`, `tp_as_number`/`tp_as_mapping` C-API slots, and Windows `libkova.dll` Tier-2 JIT are tracked for future milestones.
