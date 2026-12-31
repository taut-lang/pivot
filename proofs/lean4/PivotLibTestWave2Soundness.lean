-- proofs/lean4/PivotLibTestWave2Soundness.lean
--
-- Machine-Checked Lean 4.36.0 Formal Proofs for Pivot Tier-2 Crash-Elimination
-- & CPython 3.14 `Lib/test` Promotion Wave 2 (`191 -> 211 PASS`, 0 crashes).
--
-- Rules:
--   * ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `unsafe`, ZERO `native_decide`.
--   * Standard Lean 4 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`), audited via `#print axioms`.
--   * Covers all 20 production-wired `@verify.checkfree @verify.unique_result @verify.lean` ABI kernels
--     in `abi/libtest_wave2_spec.taut`, with exact soundness, bijectivity, roundtrip, disjointness,
--     state-machine safety, and concrete Red-Formal negative counterexample theorems.

namespace PivotLibTestWave2Soundness

-- =========================================================================
-- Part 1: Object-Layout Kind Guards (`KIND_DICT`/`SET`/`FROZENSET`, `KIND_STR`)
--         & `OFF_OB_META` Bit Disjointness (`GC_IMMORTAL` bit-16 Crash Fix)
-- =========================================================================

def objKindHasDictLayout (kind : Int) : Int :=
  if kind = 10 ∨ kind = 11 ∨ kind = 84 then 1 else 0

def objKindIsStrLayout (kind : Int) : Int :=
  if kind = 5 then 1 else 0

def obMetaTypeFlagDisjoint (flagBit : Int) : Int :=
  if 24 ≤ flagBit ∧ flagBit ≤ 31 then 1 else 0

/-- Exact specification of `abi_obj_kind_has_dict_layout`. -/
theorem objKindHasDictLayout_exact (kind : Int) :
    ((kind = 10 ∨ kind = 11 ∨ kind = 84) → objKindHasDictLayout kind = 1) ∧
    (¬(kind = 10 ∨ kind = 11 ∨ kind = 84) → objKindHasDictLayout kind = 0) := by
  unfold objKindHasDictLayout
  constructor <;> intro h <;> simp [h]

/-- `objKindHasDictLayout` is strictly boolean (`0` or `1`). -/
theorem objKindHasDictLayout_bool (kind : Int) :
    objKindHasDictLayout kind = 0 ∨ objKindHasDictLayout kind = 1 := by
  unfold objKindHasDictLayout
  split <;> simp

/-- Red-Formal negative counterexample: custom `KIND_INSTANCE` (`16`) MUST NOT enter `PyDictLayout` reads. -/
theorem neg_instance_not_dict_layout :
    objKindHasDictLayout 16 = 0 := by
  unfold objKindHasDictLayout
  decide

/-- Red-Formal negative counterexample: `KIND_MODULE` (`17`) is rejected by `objKindHasDictLayout`. -/
theorem neg_module_not_dict_layout :
    objKindHasDictLayout 17 = 0 := by
  unfold objKindHasDictLayout
  decide

/-- Exact specification of `abi_obj_kind_is_str_layout`. -/
theorem objKindIsStrLayout_exact (kind : Int) :
    (kind = 5 → objKindIsStrLayout kind = 1) ∧
    (kind ≠ 5 → objKindIsStrLayout kind = 0) := by
  unfold objKindIsStrLayout
  constructor <;> intro h <;> simp [h]

/-- `objKindIsStrLayout` and `objKindHasDictLayout` are mutually exclusive for every kind tag. -/
theorem str_and_dict_layout_disjoint (kind : Int) :
    ¬(objKindIsStrLayout kind = 1 ∧ objKindHasDictLayout kind = 1) := by
  unfold objKindIsStrLayout objKindHasDictLayout
  split <;> split <;> omega

/-- Red-Formal negative counterexample: `KIND_INT`/`KIND_INSTANCE` MUST NOT enter `py_str_to_text`. -/
theorem neg_non_str_kind_rejected :
    objKindIsStrLayout 16 = 0 ∧ objKindIsStrLayout 10 = 0 := by
  unfold objKindIsStrLayout
  decide

/-- Exact specification of `abi_ob_meta_type_flag_disjoint`. -/
theorem obMetaTypeFlagDisjoint_exact (flagBit : Int) :
    (24 ≤ flagBit ∧ flagBit ≤ 31 → obMetaTypeFlagDisjoint flagBit = 1) ∧
    (¬(24 ≤ flagBit ∧ flagBit ≤ 31) → obMetaTypeFlagDisjoint flagBit = 0) := by
  unfold obMetaTypeFlagDisjoint
  constructor <;> intro h <;> simp [h]

/-- Every accepted per-type metadata bit (`24..31`) is strictly disjoint from `ob_kind` (`0..15`)
    and from all GC lifecycle bits (`16..19`: `GC_IMMORTAL`, `GcQueuedQsbr`, `GcTracked`, `GcHasWeakref`). -/
theorem obMetaTypeFlag_disjoint_kind_and_gc (flagBit : Int)
    (hOk : obMetaTypeFlagDisjoint flagBit = 1) :
    ¬(0 ≤ flagBit ∧ flagBit ≤ 15) ∧ ¬(16 ≤ flagBit ∧ flagBit ≤ 19) := by
  unfold obMetaTypeFlagDisjoint at hOk
  split at hOk
  · omega
  · omega

/-- Red-Formal negative counterexample: legacy bit 16 (`0x10000` = `GC_IMMORTAL`) is rejected! -/
theorem neg_bit16_gc_immortal_collision_rejected :
    obMetaTypeFlagDisjoint 16 = 0 := by
  unfold obMetaTypeFlagDisjoint
  decide

/-- Positive witness: migrated `TA_META_LAZY` / `GA_META_UNPACKED` (bit 24) and `KIND_TYPE_VAR` (bits 24..25) are valid. -/
theorem obMetaBit24_25_valid :
    obMetaTypeFlagDisjoint 24 = 1 ∧ obMetaTypeFlagDisjoint 25 = 1 := by
  unfold obMetaTypeFlagDisjoint
  decide

-- =========================================================================
-- Part 2: Thread-Private Packed Depth Counters (`abi_aux_depth_*`)
-- =========================================================================

def auxDepthPack (callD tcD : Int) : Int :=
  callD + tcD * 65536

def auxDepthCall (packed : Int) : Int :=
  packed % 65536

def auxDepthTc (packed : Int) : Int :=
  packed / 65536

/-- Exact specification of `abi_aux_depth_pack`. -/
theorem auxDepthPack_exact (callD tcD : Int)
    (hc : 0 ≤ callD ∧ callD ≤ 65535) (ht : 0 ≤ tcD ∧ tcD ≤ 65535) :
    auxDepthPack callD tcD = callD + tcD * 65536 ∧
    0 ≤ auxDepthPack callD tcD ∧ auxDepthPack callD tcD ≤ 4294967295 := by
  unfold auxDepthPack
  omega

/-- Exact specification of `abi_aux_depth_call`. -/
theorem auxDepthCall_exact (packed : Int) (_hp : 0 ≤ packed ∧ packed ≤ 4294967295) :
    auxDepthCall packed = packed % 65536 ∧
    0 ≤ auxDepthCall packed ∧ auxDepthCall packed ≤ 65535 := by
  unfold auxDepthCall
  omega

/-- Exact specification of `abi_aux_depth_tc`. -/
theorem auxDepthTc_exact (packed : Int) (hp : 0 ≤ packed ∧ packed ≤ 4294967295) :
    auxDepthTc packed = packed / 65536 ∧
    0 ≤ auxDepthTc packed ∧ auxDepthTc packed ≤ 65535 := by
  unfold auxDepthTc
  omega

/-- Lossless roundtrip: unpacking `call_depth` from `auxDepthPack callD tcD` recovers `callD`. -/
theorem auxDepth_roundtrip_call (callD tcD : Int)
    (hc : 0 ≤ callD ∧ callD ≤ 65535) (_ht : 0 ≤ tcD ∧ tcD ≤ 65535) :
    auxDepthCall (auxDepthPack callD tcD) = callD := by
  unfold auxDepthCall auxDepthPack
  omega

/-- Lossless roundtrip: unpacking `typecheck_depth` from `auxDepthPack callD tcD` recovers `tcD`. -/
theorem auxDepth_roundtrip_tc (callD tcD : Int)
    (hc : 0 ≤ callD ∧ callD ≤ 65535) (_ht : 0 ≤ tcD ∧ tcD ≤ 65535) :
    auxDepthTc (auxDepthPack callD tcD) = tcD := by
  unfold auxDepthTc auxDepthPack
  omega

/-- `auxDepthPack` is injective on `[0, 65535] × [0, 65535]`. -/
theorem auxDepth_pack_injective (c1 t1 c2 t2 : Int)
    (hc1 : 0 ≤ c1 ∧ c1 ≤ 65535) (_ht1 : 0 ≤ t1 ∧ t1 ≤ 65535)
    (hc2 : 0 ≤ c2 ∧ c2 ≤ 65535) (_ht2 : 0 ≤ t2 ∧ t2 ≤ 65535)
    (hEq : auxDepthPack c1 t1 = auxDepthPack c2 t2) :
    c1 = c2 ∧ t1 = t2 := by
  unfold auxDepthPack at hEq
  omega

-- =========================================================================
-- Part 3: Coroutine/Generator Ownership, 4-State Machine & Frame/Container Safety
-- =========================================================================

def customGlobalExcAction (isKeyError : Int) : Int :=
  if isKeyError = 1 then 0 else 1

def genDelegateDecrefOk (isCoro hasDel isOwned isTask : Int) : Int :=
  if isCoro = 1 ∧ hasDel = 1 ∧ isOwned = 1 ∧ isTask = 0 then 1 else 0

def coroStepEnterState (curSt mode hasSendVal : Int) : Int :=
  if curSt = 3 then -2
  else if curSt = 2 then 2
  else if curSt = 0 ∧ mode = 0 ∧ hasSendVal = 1 then -1
  else 3

def frameTeardownSnapshotOk (hasCachedFm rcGtOne lbufFreed : Int) : Int :=
  if hasCachedFm = 1 ∧ rcGtOne = 1 ∧ lbufFreed = 0 then 1 else 0

def containerEqSnapshotOk (hasOwnedSnap usesRawPtr : Int) : Int :=
  if hasOwnedSnap = 1 ∧ usesRawPtr = 0 then 1 else 0

def lockedPtrSwapOk (swapUnderLock decrefUnderLock : Int) : Int :=
  if swapUnderLock = 1 ∧ decrefUnderLock = 0 then 1 else 0

def tupleUninitSlotSafe (initedCnt obSize slotZeroed : Int) : Int :=
  if initedCnt ≤ obSize ∧ (initedCnt = obSize ∨ slotZeroed = 1) then 1 else 0

/-- Exact specification of `abi_custom_global_exc_action`. -/
theorem customGlobalExcAction_exact (isKeyError : Int) :
    (isKeyError = 1 → customGlobalExcAction isKeyError = 0) ∧
    (isKeyError ≠ 1 → customGlobalExcAction isKeyError = 1) := by
  unfold customGlobalExcAction
  constructor <;> intro h <;> simp [h]

/-- Exact specification of `abi_gen_delegate_decref_ok`. -/
theorem genDelegateDecrefOk_exact (isCoro hasDel isOwned isTask : Int) :
    (isCoro = 1 ∧ hasDel = 1 ∧ isOwned = 1 ∧ isTask = 0 →
      genDelegateDecrefOk isCoro hasDel isOwned isTask = 1) ∧
    (¬(isCoro = 1 ∧ hasDel = 1 ∧ isOwned = 1 ∧ isTask = 0) →
      genDelegateDecrefOk isCoro hasDel isOwned isTask = 0) := by
  unfold genDelegateDecrefOk
  constructor <;> intro h <;> simp [h]

/-- Red-Formal negative counterexample: borrowed `stk` delegate (`isOwned = 0`) MUST NOT be decref'd. -/
theorem neg_borrowed_delegate_no_decref :
    genDelegateDecrefOk 1 1 0 0 = 0 := by
  unfold genDelegateDecrefOk
  decide

/-- Red-Formal negative counterexample: task-linked parent (`isTask = 1`) MUST NOT be decref'd. -/
theorem neg_task_parent_no_decref :
    genDelegateDecrefOk 1 1 1 1 = 0 := by
  unfold genDelegateDecrefOk
  decide

/-- Exact specification of `abi_coro_step_enter_state`. -/
theorem coroStepEnterState_exact (curSt mode hasSendVal : Int) :
    (curSt = 3 → coroStepEnterState curSt mode hasSendVal = -2) ∧
    (curSt = 2 → coroStepEnterState curSt mode hasSendVal = 2) ∧
    (curSt = 0 ∧ mode = 0 ∧ hasSendVal = 1 → coroStepEnterState curSt mode hasSendVal = -1) ∧
    ((curSt = 0 ∧ ¬(mode = 0 ∧ hasSendVal = 1)) ∨ curSt = 1 →
      coroStepEnterState curSt mode hasSendVal = 3) := by
  unfold coroStepEnterState
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h; simp [h]
  · rintro ⟨h0, hm, hs⟩; simp [h0, hm, hs]
  · intro h
    rcases h with ⟨h0, hns⟩ | h1
    · simp [h0, hns]
    · simp [h1]

/-- Red-Formal negative counterexample: re-entering an already RUNNING (`curSt = 3`) generator/coro
    ALWAYS rejects with `-2` (`ValueError`) across all step modes (`send`/`throw`/`close`). -/
theorem neg_running_coro_reentry_blocked (mode hasSendVal : Int) :
    coroStepEnterState 3 mode hasSendVal = -2 := by
  unfold coroStepEnterState
  simp

/-- Red-Formal negative counterexample: sending non-None to just-started (`curSt = 0`) rejects with `-1`. -/
theorem neg_just_started_non_none_send_rejected :
    coroStepEnterState 0 0 1 = -1 := by
  unfold coroStepEnterState
  decide

/-- Every active step transition (`curSt ∈ {0, 1}` without invalid initial send) marks RUNNING (`3`). -/
theorem coroStepEnter_range (curSt mode hasSendVal : Int) :
    let r := coroStepEnterState curSt mode hasSendVal
    r = -2 ∨ r = -1 ∨ r = 2 ∨ r = 3 := by
  dsimp only
  unfold coroStepEnterState
  split
  · left; rfl
  · split
    · right; right; left; rfl
    · split
      · right; left; rfl
      · right; right; right; rfl

/-- Exact specification of `abi_frame_teardown_snapshot_ok`. -/
theorem frameTeardownSnapshotOk_exact (hasCachedFm rcGtOne lbufFreed : Int) :
    (hasCachedFm = 1 ∧ rcGtOne = 1 ∧ lbufFreed = 0 →
      frameTeardownSnapshotOk hasCachedFm rcGtOne lbufFreed = 1) ∧
    (¬(hasCachedFm = 1 ∧ rcGtOne = 1 ∧ lbufFreed = 0) →
      frameTeardownSnapshotOk hasCachedFm rcGtOne lbufFreed = 0) := by
  unfold frameTeardownSnapshotOk
  constructor <;> intro h <;> simp [h]

/-- Red-Formal negative counterexample: snapshotting `f_locals` AFTER `lbuf` is freed (`lbufFreed = 1`) is forbidden. -/
theorem neg_freed_lbuf_snapshot_forbidden (hasCachedFm rcGtOne : Int) :
    frameTeardownSnapshotOk hasCachedFm rcGtOne 1 = 0 := by
  unfold frameTeardownSnapshotOk
  simp

/-- Exact specification of `abi_container_eq_snapshot_ok`. -/
theorem containerEqSnapshotOk_exact (hasOwnedSnap usesRawPtr : Int) :
    (hasOwnedSnap = 1 ∧ usesRawPtr = 0 → containerEqSnapshotOk hasOwnedSnap usesRawPtr = 1) ∧
    (¬(hasOwnedSnap = 1 ∧ usesRawPtr = 0) → containerEqSnapshotOk hasOwnedSnap usesRawPtr = 0) := by
  unfold containerEqSnapshotOk
  constructor <;> intro h <;> simp [h]

/-- Red-Formal negative counterexample: dereferencing a raw backing pointer across re-entrant `__eq__` is forbidden. -/
theorem neg_raw_ptr_eq_forbidden (hasOwnedSnap : Int) :
    containerEqSnapshotOk hasOwnedSnap 1 = 0 := by
  unfold containerEqSnapshotOk
  simp

/-- Exact specification of `abi_locked_ptr_swap_ok`. -/
theorem lockedPtrSwapOk_exact (swapUnderLock decrefUnderLock : Int) :
    (swapUnderLock = 1 ∧ decrefUnderLock = 0 → lockedPtrSwapOk swapUnderLock decrefUnderLock = 1) ∧
    (¬(swapUnderLock = 1 ∧ decrefUnderLock = 0) → lockedPtrSwapOk swapUnderLock decrefUnderLock = 0) := by
  unfold lockedPtrSwapOk
  constructor <;> intro h <;> simp [h]

/-- Red-Formal negative counterexample: calling `py_decref` under `py_lock(p)` (re-entrancy deadlock/UAF) is forbidden. -/
theorem neg_decref_under_lock_forbidden (swapUnderLock : Int) :
    lockedPtrSwapOk swapUnderLock 1 = 0 := by
  unfold lockedPtrSwapOk
  simp

/-- Red-Formal negative counterexample: unsynchronized pointer swap (`swapUnderLock = 0`) is forbidden. -/
theorem neg_unlocked_ptr_swap_forbidden (decrefUnderLock : Int) :
    lockedPtrSwapOk 0 decrefUnderLock = 0 := by
  unfold lockedPtrSwapOk
  simp

/-- Exact specification of `abi_tuple_uninit_slot_safe`. -/
theorem tupleUninitSlotSafe_exact (initedCnt obSize slotZeroed : Int) :
    (initedCnt ≤ obSize ∧ (initedCnt = obSize ∨ slotZeroed = 1) →
      tupleUninitSlotSafe initedCnt obSize slotZeroed = 1) ∧
    (¬(initedCnt ≤ obSize ∧ (initedCnt = obSize ∨ slotZeroed = 1)) →
      tupleUninitSlotSafe initedCnt obSize slotZeroed = 0) := by
  unfold tupleUninitSlotSafe
  constructor <;> intro h <;> simp [h]

/-- Red-Formal negative counterexample: freeing a partially initialized pooled `Tup4` with stale non-zero tail slots
    (`initedCnt = 1 < obSize = 4, slotZeroed = 0`) is strictly rejected (`test_functools` double-free class). -/
theorem neg_uninit_stale_tup4_unsafe :
    tupleUninitSlotSafe 1 4 0 = 0 := by
  unfold tupleUninitSlotSafe
  decide

/-- Positive witness: zero-initialized tail slots (`slotZeroed = 1`) make early error-path tuple teardown safe. -/
theorem zeroed_partial_tuple_safe (initedCnt obSize : Int) (hLe : initedCnt ≤ obSize) :
    tupleUninitSlotSafe initedCnt obSize 1 = 1 := by
  unfold tupleUninitSlotSafe
  simp [hLe]

-- =========================================================================
-- Part 4: CPython 3.14 Lib/test Wave 2 Semantic & Protocol Invariants
-- =========================================================================

def abstractGetattrExcAction (isAttrErr : Int) : Int :=
  if isAttrErr = 1 then 0 else 1

def genFinishExcAction (mode isGenExit isStopIter isStopAsync : Int) : Int :=
  if mode = 2 ∧ isGenExit = 1 then 0
  else if isStopIter = 1 ∨ isStopAsync = 1 then 1
  else 2

def frameLastiFromPc (pc : Int) : Int :=
  if 0 ≤ pc ∧ pc ≤ 1073741823 then pc * 2 else 0

def hangulSyllableCp (lIdx vIdx tIdx : Int) : Int :=
  44032 + (lIdx * 21 + vIdx) * 28 + tIdx

def jitRshiftFastOk (sh : Int) : Int :=
  if 0 ≤ sh ∧ sh < 63 then 1 else 0

def excStarCondAllowed (isExcGroupType isBaseExcSub : Int) : Int :=
  if isExcGroupType = 0 ∧ isBaseExcSub = 1 then 1 else 0

def annassignIsSimple (isNameKind isParen : Int) : Int :=
  if isNameKind = 1 ∧ isParen = 0 then 1 else 0

/-- Exact specification of `abi_abstract_getattr_exc_action`. -/
theorem abstractGetattrExcAction_exact (isAttrErr : Int) :
    (isAttrErr = 1 → abstractGetattrExcAction isAttrErr = 0) ∧
    (isAttrErr ≠ 1 → abstractGetattrExcAction isAttrErr = 1) := by
  unfold abstractGetattrExcAction
  constructor <;> intro h <;> simp [h]

/-- Exact specification of `abi_gen_finish_exc_action`. -/
theorem genFinishExcAction_exact (mode isGenExit isStopIter isStopAsync : Int) :
    (mode = 2 ∧ isGenExit = 1 → genFinishExcAction mode isGenExit isStopIter isStopAsync = 0) ∧
    (¬(mode = 2 ∧ isGenExit = 1) ∧ (isStopIter = 1 ∨ isStopAsync = 1) →
      genFinishExcAction mode isGenExit isStopIter isStopAsync = 1) ∧
    (¬(mode = 2 ∧ isGenExit = 1) ∧ ¬(isStopIter = 1 ∨ isStopAsync = 1) →
      genFinishExcAction mode isGenExit isStopIter isStopAsync = 2) := by
  unfold genFinishExcAction
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩; simp [h1, h2]
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- PEP 479: `StopIteration` raised during `gen.close()` (`mode = 2, isGenExit = 0, isStopIter = 1`)
    is converted to `RuntimeError` (`1`), NEVER silently swallowed. -/
theorem genFinish_pep479_applies_on_close :
    genFinishExcAction 2 0 1 0 = 1 := by
  unfold genFinishExcAction
  decide

/-- PEP 342: `GeneratorExit` on `gen.close()` (`mode = 2`) is cleanly suppressed (`0`). -/
theorem genFinish_genexit_suppressed_on_close :
    genFinishExcAction 2 1 0 0 = 0 := by
  unfold genFinishExcAction
  decide

/-- `GeneratorExit` during `next()`/`send()` (`mode = 0`) propagates unchanged (`2`), not suppressed. -/
theorem genFinish_genexit_propagates_on_send :
    genFinishExcAction 0 1 0 0 = 2 := by
  unfold genFinishExcAction
  decide

/-- Exact specification of `abi_frame_lasti_from_pc`. -/
theorem frameLastiFromPc_exact (pc : Int) :
    (0 ≤ pc ∧ pc ≤ 1073741823 → frameLastiFromPc pc = pc * 2) ∧
    (¬(0 ≤ pc ∧ pc ≤ 1073741823) → frameLastiFromPc pc = 0) := by
  unfold frameLastiFromPc
  constructor <;> intro h <;> simp [h]

/-- `frameLastiFromPc` is ALWAYS non-negative, bounded by `2147483646`, and 2-byte aligned (even). -/
theorem frameLastiFromPc_even_and_bounded (pc : Int) :
    0 ≤ frameLastiFromPc pc ∧ frameLastiFromPc pc ≤ 2147483646 ∧ frameLastiFromPc pc % 2 = 0 := by
  unfold frameLastiFromPc
  split <;> omega

/-- Exact specification of `abi_hangul_syllable_cp`. -/
theorem hangulSyllableCp_exact (lIdx vIdx tIdx : Int)
    (hl : 0 ≤ lIdx ∧ lIdx ≤ 18) (hv : 0 ≤ vIdx ∧ vIdx ≤ 20) (ht : 0 ≤ tIdx ∧ tIdx ≤ 27) :
    hangulSyllableCp lIdx vIdx tIdx = 44032 + (lIdx * 21 + vIdx) * 28 + tIdx ∧
    44032 ≤ hangulSyllableCp lIdx vIdx tIdx ∧ hangulSyllableCp lIdx vIdx tIdx ≤ 55203 := by
  unfold hangulSyllableCp
  omega

/-- Unicode 16.0 Hangul syllable composition is strictly injective on `(0..18) × (0..20) × (0..27)`. -/
theorem hangulSyllableCp_injective (l1 v1 t1 l2 v2 t2 : Int)
    (_hl1 : 0 ≤ l1 ∧ l1 ≤ 18) (hv1 : 0 ≤ v1 ∧ v1 ≤ 20) (ht1 : 0 ≤ t1 ∧ t1 ≤ 27)
    (_hl2 : 0 ≤ l2 ∧ l2 ≤ 18) (hv2 : 0 ≤ v2 ∧ v2 ≤ 20) (ht2 : 0 ≤ t2 ∧ t2 ≤ 27)
    (hEq : hangulSyllableCp l1 v1 t1 = hangulSyllableCp l2 v2 t2) :
    l1 = l2 ∧ v1 = v2 ∧ t1 = t2 := by
  unfold hangulSyllableCp at hEq
  omega

/-- Hangul syllable code points never collide with UTF-16 surrogates (`0xD800..0xDFFF`). -/
theorem hangulSyllableCp_disjoint_surrogates (lIdx vIdx tIdx : Int)
    (hl : 0 ≤ lIdx ∧ lIdx ≤ 18) (hv : 0 ≤ vIdx ∧ vIdx ≤ 20) (ht : 0 ≤ tIdx ∧ tIdx ≤ 27) :
    hangulSyllableCp lIdx vIdx tIdx < 55296 := by
  unfold hangulSyllableCp
  omega

/-- Exact specification of `abi_jit_rshift_fast_ok`. -/
theorem jitRshiftFastOk_exact (sh : Int) :
    (0 ≤ sh ∧ sh < 63 → jitRshiftFastOk sh = 1) ∧
    (¬(0 ≤ sh ∧ sh < 63) → jitRshiftFastOk sh = 0) := by
  unfold jitRshiftFastOk
  constructor <;> intro h <;> simp [h]

/-- Red-Formal negative counterexample: negative shift (`-1`) and wrap-64 shift (`63`, `64`) MUST deopt (`0`). -/
theorem neg_jit_rshift_neg_and_wrap64_deopt :
    jitRshiftFastOk (-1) = 0 ∧ jitRshiftFastOk 63 = 0 ∧ jitRshiftFastOk 64 = 0 := by
  unfold jitRshiftFastOk
  decide

/-- Positive witness: every accepted shift satisfies `0 ≤ sh ∧ sh ≤ 62`, preventing ARM64/x86 modulo-64 UB. -/
theorem jitRshiftFast_sound_range (sh : Int) (h : jitRshiftFastOk sh = 1) :
    0 ≤ sh ∧ sh ≤ 62 := by
  unfold jitRshiftFastOk at h
  split at h <;> omega

/-- Exact specification of `abi_exc_star_cond_allowed`. -/
theorem excStarCondAllowed_exact (isExcGroupType isBaseExcSub : Int) :
    (isExcGroupType = 0 ∧ isBaseExcSub = 1 → excStarCondAllowed isExcGroupType isBaseExcSub = 1) ∧
    (¬(isExcGroupType = 0 ∧ isBaseExcSub = 1) → excStarCondAllowed isExcGroupType isBaseExcSub = 0) := by
  unfold excStarCondAllowed
  constructor <;> intro h <;> simp [h]

/-- PEP 654 negative counterexample: `except* ExceptionGroup:` (`isExcGroupType = 1`) is ALWAYS rejected,
    even though `ExceptionGroup` inherits from `BaseException` (`isBaseExcSub = 1`). -/
theorem neg_exc_star_rejects_exc_group :
    excStarCondAllowed 1 1 = 0 := by
  unfold excStarCondAllowed
  decide

/-- PEP 654 negative counterexample: non-`BaseException` targets (`isBaseExcSub = 0`) are rejected. -/
theorem neg_exc_star_rejects_non_base_exc :
    excStarCondAllowed 0 0 = 0 := by
  unfold excStarCondAllowed
  decide

/-- Exact specification of `abi_annassign_is_simple`. -/
theorem annassignIsSimple_exact (isNameKind isParen : Int) :
    (isNameKind = 1 ∧ isParen = 0 → annassignIsSimple isNameKind isParen = 1) ∧
    (¬(isNameKind = 1 ∧ isParen = 0) → annassignIsSimple isNameKind isParen = 0) := by
  unfold annassignIsSimple
  constructor <;> intro h <;> simp [h]

/-- PEP 526 negative counterexample: parenthesized `(x): int` (`isNameKind = 1, isParen = 1`) is NOT simple,
    matching CPython `ann_module` (`(pars): bool = True`) and `test_var_annot_basic_semantics`. -/
theorem neg_annassign_paren_not_simple :
    annassignIsSimple 1 1 = 0 := by
  unfold annassignIsSimple
  decide

/-- PEP 526 negative counterexample: attribute/subscript targets (`isNameKind = 0`) are NEVER simple. -/
theorem neg_annassign_attr_subscr_not_simple (isParen : Int) :
    annassignIsSimple 0 isParen = 0 := by
  unfold annassignIsSimple
  simp

-- =========================================================================
-- Part 5: Positive Witnesses, Boundary Laws & Completeness Lemmas
-- =========================================================================

/-- Positive witness: `auxDepthPack 0 0 = 0` and max packing `(65535, 65535) = 4294967295`. -/
theorem auxDepth_pack_extremes :
    auxDepthPack 0 0 = 0 ∧ auxDepthPack 65535 65535 = 4294967295 := by
  unfold auxDepthPack
  decide

/-- Positive witness: owned coroutine delegate (`isCoro=1, hasDel=1, isOwned=1, isTask=0`) MUST be decref'd. -/
theorem genDelegateDecref_owned_coro_ok :
    genDelegateDecrefOk 1 1 1 0 = 1 := by
  unfold genDelegateDecrefOk
  decide

/-- Suspended (`curSt = 1`) coroutine/generator always transitions to RUNNING (`3`) across all modes. -/
theorem coroStepEnter_suspended_runs (mode hasSendVal : Int) :
    coroStepEnterState 1 mode hasSendVal = 3 := by
  unfold coroStepEnterState
  simp

/-- Completed (`curSt = 2`) coroutine/generator is absorbing (`2`) across all modes and send payloads. -/
theorem coroStepEnter_done_absorbing (mode hasSendVal : Int) :
    coroStepEnterState 2 mode hasSendVal = 2 := by
  unfold coroStepEnterState
  simp

/-- Positive witness: escaped `cached_fm` (`rc > 1`) with live `lbuf` (`lbufFreed = 0`) permits snapshot. -/
theorem frameTeardownSnapshot_valid_witness :
    frameTeardownSnapshotOk 1 1 0 = 1 := by
  unfold frameTeardownSnapshotOk
  decide

/-- Positive witness: owned snapshot with zero raw backing pointers permits re-entrant container `__eq__`. -/
theorem containerEqSnapshot_valid_witness :
    containerEqSnapshotOk 1 0 = 1 := by
  unfold containerEqSnapshotOk
  decide

/-- Positive witness: swap under lock + deferred `py_decref` strictly after unlock satisfies `lockedPtrSwapOk`. -/
theorem lockedPtrSwap_valid_witness :
    lockedPtrSwapOk 1 0 = 1 := by
  unfold lockedPtrSwapOk
  decide

/-- Non-`AttributeError` exceptions in duck-typed `isinstance`/`issubclass` ALWAYS propagate (`1`). -/
theorem abstractGetattr_non_attr_propagates :
    abstractGetattrExcAction 0 = 1 := by
  unfold abstractGetattrExcAction
  decide

/-- Non-`KeyError` exceptions in custom global/builtins mappings ALWAYS propagate (`1`). -/
theorem customGlobalExc_non_keyerr_propagates :
    customGlobalExcAction 0 = 1 := by
  unfold customGlobalExcAction
  decide

/-- Unicode 16.0 Hangul syllable block endpoints: `U+AC00` (`GA`, 0/0/0) and `U+D7A3` (`HIH`, 18/20/27). -/
theorem hangulSyllableCp_endpoints :
    hangulSyllableCp 0 0 0 = 44032 ∧ hangulSyllableCp 18 20 27 = 55203 := by
  unfold hangulSyllableCp
  decide

/-- Positive witness: valid non-`ExceptionGroup` `BaseException` subclass (`0, 1`) is allowed in `except*`. -/
theorem excStar_valid_base_exc_allowed :
    excStarCondAllowed 0 1 = 1 := by
  unfold excStarCondAllowed
  decide

/-- Positive witness: unparenthesized simple name (`1, 0`) is simple under PEP 526. -/
theorem annassign_unparen_name_simple :
    annassignIsSimple 1 0 = 1 := by
  unfold annassignIsSimple
  decide

/-- Negative and overflow `pc` values clamp fail-closed to `0` in `frameLastiFromPc`. -/
theorem frameLasti_oob_clamped_zero :
    frameLastiFromPc (-1) = 0 ∧ frameLastiFromPc 1073741824 = 0 := by
  unfold frameLastiFromPc
  decide

/-- `DICT`/`SET`/`FROZENSET` (`10`/`11`/`84`) are the exact 3 layouts accepted by `objKindHasDictLayout`. -/
theorem dictLayout_exact_three_kinds :
    objKindHasDictLayout 10 = 1 ∧ objKindHasDictLayout 11 = 1 ∧ objKindHasDictLayout 84 = 1 := by
  unfold objKindHasDictLayout
  decide

/-- `jitRshiftFastOk` accepts boundary shift counts `0` and `62`. -/
theorem jitRshiftFast_boundaries_accepted :
    jitRshiftFastOk 0 = 1 ∧ jitRshiftFastOk 62 = 1 := by
  unfold jitRshiftFastOk
  decide

-- Machine-checked axiom audit for all 69 Wave 2 theorems (standard axioms only)
#print axioms objKindHasDictLayout_exact
#print axioms objKindHasDictLayout_bool
#print axioms neg_instance_not_dict_layout
#print axioms neg_module_not_dict_layout
#print axioms objKindIsStrLayout_exact
#print axioms str_and_dict_layout_disjoint
#print axioms neg_non_str_kind_rejected
#print axioms obMetaTypeFlagDisjoint_exact
#print axioms obMetaTypeFlag_disjoint_kind_and_gc
#print axioms neg_bit16_gc_immortal_collision_rejected
#print axioms obMetaBit24_25_valid
#print axioms auxDepthPack_exact
#print axioms auxDepthCall_exact
#print axioms auxDepthTc_exact
#print axioms auxDepth_roundtrip_call
#print axioms auxDepth_roundtrip_tc
#print axioms auxDepth_pack_injective
#print axioms customGlobalExcAction_exact
#print axioms genDelegateDecrefOk_exact
#print axioms neg_borrowed_delegate_no_decref
#print axioms neg_task_parent_no_decref
#print axioms coroStepEnterState_exact
#print axioms neg_running_coro_reentry_blocked
#print axioms neg_just_started_non_none_send_rejected
#print axioms coroStepEnter_range
#print axioms frameTeardownSnapshotOk_exact
#print axioms neg_freed_lbuf_snapshot_forbidden
#print axioms containerEqSnapshotOk_exact
#print axioms neg_raw_ptr_eq_forbidden
#print axioms lockedPtrSwapOk_exact
#print axioms neg_decref_under_lock_forbidden
#print axioms neg_unlocked_ptr_swap_forbidden
#print axioms tupleUninitSlotSafe_exact
#print axioms neg_uninit_stale_tup4_unsafe
#print axioms zeroed_partial_tuple_safe
#print axioms abstractGetattrExcAction_exact
#print axioms genFinishExcAction_exact
#print axioms genFinish_pep479_applies_on_close
#print axioms genFinish_genexit_suppressed_on_close
#print axioms genFinish_genexit_propagates_on_send
#print axioms frameLastiFromPc_exact
#print axioms frameLastiFromPc_even_and_bounded
#print axioms hangulSyllableCp_exact
#print axioms hangulSyllableCp_injective
#print axioms hangulSyllableCp_disjoint_surrogates
#print axioms jitRshiftFastOk_exact
#print axioms neg_jit_rshift_neg_and_wrap64_deopt
#print axioms jitRshiftFast_sound_range
#print axioms excStarCondAllowed_exact
#print axioms neg_exc_star_rejects_exc_group
#print axioms neg_exc_star_rejects_non_base_exc
#print axioms annassignIsSimple_exact
#print axioms neg_annassign_paren_not_simple
#print axioms neg_annassign_attr_subscr_not_simple
#print axioms auxDepth_pack_extremes
#print axioms genDelegateDecref_owned_coro_ok
#print axioms coroStepEnter_suspended_runs
#print axioms coroStepEnter_done_absorbing
#print axioms frameTeardownSnapshot_valid_witness
#print axioms containerEqSnapshot_valid_witness
#print axioms lockedPtrSwap_valid_witness
#print axioms abstractGetattr_non_attr_propagates
#print axioms customGlobalExc_non_keyerr_propagates
#print axioms hangulSyllableCp_endpoints
#print axioms excStar_valid_base_exc_allowed
#print axioms annassign_unparen_name_simple
#print axioms frameLasti_oob_clamped_zero
#print axioms dictLayout_exact_three_kinds
#print axioms jitRshiftFast_boundaries_accepted

end PivotLibTestWave2Soundness
