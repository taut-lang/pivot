-- proofs/lean4/PivotMetatheory.lean
--
-- Machine-Checked Lean 4 Metatheory for Pivot (Zero-GIL Python Runtime, NaN-Boxing,
-- PEP 703 Biased Refcounting, Dual-Lock Ordering, QSBR, PEP 3118 Buffers, Bytecode, & PEP 659 / JIT).
--
-- Rules:
--   * ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `unsafe`, ZERO `native_decide`.
--   * Every audited theorem prints its axiom set via `#print axioms` (must be subset of
--     `{propext, Classical.choice, Quot.sound}`).
--   * Checked standalone via `lean proofs/lean4/PivotMetatheory.lean` and `tools/verify_lean4`.

namespace PivotMetatheory

-- =========================================================================
-- 1. NaN-Boxed 64-bit PyVal Tag Disjointness & 48-Bit SmallInt Exactness
-- =========================================================================

def TAG_SPECIAL_HI : Nat := 65528  -- 0xFFF8
def TAG_INT_HI     : Nat := 65529  -- 0xFFF9
def TAG_PTR_HI     : Nat := 65530  -- 0xFFFA

def SMALL_INT_MIN  : Int := -140737488355328  -- -2^47
def SMALL_INT_MAX  : Int :=  140737488355327  --  2^47 - 1
def PAYLOAD_48_MOD : Int :=  281474976710656  --  2^48
def PAYLOAD_48_HI  : Int :=  140737488355328  --  2^47

def tagClass (hi : Nat) : Nat :=
  if hi < TAG_SPECIAL_HI then 0
  else if hi == TAG_SPECIAL_HI then 1
  else if hi == TAG_INT_HI then 2
  else if hi == TAG_PTR_HI then 3
  else 4

theorem tag_class_bounded (hi : Nat) : tagClass hi ≤ 4 := by
  unfold tagClass TAG_SPECIAL_HI TAG_INT_HI TAG_PTR_HI
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem tag_float_iff (hi : Nat) : tagClass hi = 0 ↔ hi < TAG_SPECIAL_HI := by
  unfold tagClass TAG_SPECIAL_HI TAG_INT_HI TAG_PTR_HI
  by_cases h0 : hi < 65528
  · simp [h0]
  · by_cases h1 : hi = 65528
    · subst h1; simp
    · by_cases h2 : hi = 65529
      · subst h2; simp
      · by_cases h3 : hi = 65530
        · subst h3; simp
        · simp [h0, h1, h2, h3]

theorem tag_special_iff (hi : Nat) : tagClass hi = 1 ↔ hi = TAG_SPECIAL_HI := by
  unfold tagClass TAG_SPECIAL_HI TAG_INT_HI TAG_PTR_HI
  by_cases h0 : hi < 65528
  · constructor <;> intro h <;> simp [h0] at h ⊢ <;> omega
  · by_cases h1 : hi = 65528
    · subst h1; simp
    · by_cases h2 : hi = 65529
      · subst h2; simp
      · by_cases h3 : hi = 65530
        · subst h3; simp
        · simp [h0, h1, h2, h3]

theorem tag_int_iff (hi : Nat) : tagClass hi = 2 ↔ hi = TAG_INT_HI := by
  unfold tagClass TAG_SPECIAL_HI TAG_INT_HI TAG_PTR_HI
  by_cases h0 : hi < 65528
  · constructor <;> intro h <;> simp [h0] at h ⊢ <;> omega
  · by_cases h1 : hi = 65528
    · subst h1; simp
    · by_cases h2 : hi = 65529
      · subst h2; simp
      · by_cases h3 : hi = 65530
        · subst h3; simp
        · simp [h0, h1, h2, h3]

theorem tag_ptr_iff (hi : Nat) : tagClass hi = 3 ↔ hi = TAG_PTR_HI := by
  unfold tagClass TAG_SPECIAL_HI TAG_INT_HI TAG_PTR_HI
  by_cases h0 : hi < 65528
  · constructor <;> intro h <;> simp [h0] at h ⊢ <;> omega
  · by_cases h1 : hi = 65528
    · subst h1; simp
    · by_cases h2 : hi = 65529
      · subst h2; simp
      · by_cases h3 : hi = 65530
        · subst h3; simp
        · simp [h0, h1, h2, h3]

theorem tag_disjoint_int_ptr : tagClass TAG_INT_HI ≠ tagClass TAG_PTR_HI := by
  decide

theorem tag_disjoint_special_int : tagClass TAG_SPECIAL_HI ≠ tagClass TAG_INT_HI := by
  decide

theorem tag_disjoint_special_ptr : tagClass TAG_SPECIAL_HI ≠ tagClass TAG_PTR_HI := by
  decide

theorem tag_canon_qnan_is_float : tagClass 0x7FF8 = 0 := by
  decide

def encodeSmallIntLo (n : Int) : Int :=
  if n < 0 then n + PAYLOAD_48_MOD else n

def decodeSmallIntLo (lo : Int) : Int :=
  if lo ≥ PAYLOAD_48_HI then lo - PAYLOAD_48_MOD else lo

theorem encodeSmallIntLo_bounds (n : Int)
    (hlo : SMALL_INT_MIN ≤ n) (hhi : n ≤ SMALL_INT_MAX) :
    0 ≤ encodeSmallIntLo n ∧ encodeSmallIntLo n < PAYLOAD_48_MOD := by
  unfold encodeSmallIntLo SMALL_INT_MIN SMALL_INT_MAX PAYLOAD_48_MOD at *
  split <;> omega

theorem encodeSmallIntLo_neg_high (n : Int)
    (hlo : SMALL_INT_MIN ≤ n) (hneg : n < 0) :
    PAYLOAD_48_HI ≤ encodeSmallIntLo n := by
  unfold encodeSmallIntLo SMALL_INT_MIN PAYLOAD_48_MOD PAYLOAD_48_HI at *
  simp [hneg]
  omega

theorem encodeSmallIntLo_nonneg_low (n : Int)
    (hnn : 0 ≤ n) (hhi : n ≤ SMALL_INT_MAX) :
    encodeSmallIntLo n < PAYLOAD_48_HI := by
  unfold encodeSmallIntLo SMALL_INT_MAX PAYLOAD_48_HI at *
  have hnot : ¬ (n < 0) := by omega
  simp [hnot]
  omega

theorem smallInt_roundtrip (n : Int)
    (hlo : SMALL_INT_MIN ≤ n) (hhi : n ≤ SMALL_INT_MAX) :
    decodeSmallIntLo (encodeSmallIntLo n) = n := by
  unfold decodeSmallIntLo encodeSmallIntLo SMALL_INT_MIN SMALL_INT_MAX PAYLOAD_48_MOD PAYLOAD_48_HI at *
  split <;> split <;> omega

theorem smallInt_decode_bounds (lo : Int)
    (h0 : 0 ≤ lo) (h1 : lo < PAYLOAD_48_MOD) :
    SMALL_INT_MIN ≤ decodeSmallIntLo lo ∧ decodeSmallIntLo lo ≤ SMALL_INT_MAX := by
  unfold decodeSmallIntLo SMALL_INT_MIN SMALL_INT_MAX PAYLOAD_48_MOD PAYLOAD_48_HI at *
  split <;> omega

theorem smallInt_encode_injective (a b : Int)
    (ha0 : SMALL_INT_MIN ≤ a) (ha1 : a ≤ SMALL_INT_MAX)
    (hb0 : SMALL_INT_MIN ≤ b) (hb1 : b ≤ SMALL_INT_MAX)
    (heq : encodeSmallIntLo a = encodeSmallIntLo b) : a = b := by
  have h1 := smallInt_roundtrip a ha0 ha1
  have h2 := smallInt_roundtrip b hb0 hb1
  rw [← h1, ← h2, heq]

def packNaNBox (hi : Nat) (lo : Nat) : Nat :=
  hi * (2 ^ 48) + lo

def unpackHi16 (w : Nat) : Nat := w / (2 ^ 48)
def unpackLo48 (w : Nat) : Nat := w % (2 ^ 48)

theorem nanbox_unpack_hi (hi lo : Nat) (hlo : lo < 2 ^ 48) :
    unpackHi16 (packNaNBox hi lo) = hi := by
  unfold unpackHi16 packNaNBox
  have hpos : 0 < 2 ^ 48 := by decide
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo, Nat.add_zero]

theorem nanbox_unpack_lo (hi lo : Nat) (hlo : lo < 2 ^ 48) :
    unpackLo48 (packNaNBox hi lo) = lo := by
  unfold unpackLo48 packNaNBox
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]

theorem nanbox_distinct_tags_distinct_words (hi1 hi2 lo1 lo2 : Nat)
    (hlo1 : lo1 < 2 ^ 48) (hlo2 : lo2 < 2 ^ 48) (hne : hi1 ≠ hi2) :
    packNaNBox hi1 lo1 ≠ packNaNBox hi2 lo2 := by
  intro heq
  have h := congrArg unpackHi16 heq
  rw [nanbox_unpack_hi hi1 lo1 hlo1, nanbox_unpack_hi hi2 lo2 hlo2] at h
  exact hne h

-- =========================================================================
-- 2. PEP 703 Zero-GIL Biased Reference Counting Conservation & UAF-Freedom
-- =========================================================================

structure BiasedRC where
  local_rc   : Int
  shared_rc  : Int
  merged     : Bool
  freed      : Bool
  owner_live : Int
  other_live : Int

def rcInvariant (s : BiasedRC) : Prop :=
  0 ≤ s.local_rc ∧
  0 ≤ s.owner_live ∧
  0 ≤ s.other_live ∧
  s.local_rc = s.owner_live ∧
  (s.merged = true ↔ s.owner_live = 0) ∧
  (s.freed = true ↔ s.owner_live + s.other_live = 0) ∧
  (s.freed = false → s.local_rc + s.shared_rc = s.owner_live + s.other_live)

def rcInit : BiasedRC :=
  { local_rc := 1, shared_rc := 0, merged := false, freed := false, owner_live := 1, other_live := 0 }

theorem rcInit_valid : rcInvariant rcInit := by
  unfold rcInvariant rcInit
  simp

def rcOwnerInc (s : BiasedRC) : BiasedRC :=
  { s with local_rc := s.local_rc + 1, owner_live := s.owner_live + 1 }

def rcOwnerDec (s : BiasedRC) : BiasedRC :=
  if s.local_rc - 1 = 0 then
    { s with local_rc := 0, merged := true, freed := decide (s.shared_rc ≤ 0), owner_live := s.owner_live - 1 }
  else
    { s with local_rc := s.local_rc - 1, owner_live := s.owner_live - 1 }

def rcOtherInc (s : BiasedRC) : BiasedRC :=
  { s with shared_rc := s.shared_rc + 1, other_live := s.other_live + 1 }

def rcOtherDec (s : BiasedRC) : BiasedRC :=
  let ns := s.shared_rc - 1
  let nother := s.other_live - 1
  let do_free := s.merged && decide (ns ≤ 0)
  { s with shared_rc := ns, freed := do_free, other_live := nother }

theorem rcOwnerInc_preserves (s : BiasedRC) (hinv : rcInvariant s)
    (hlive : s.freed = false) (hunm : s.merged = false) :
    rcInvariant (rcOwnerInc s) := by
  unfold rcInvariant rcOwnerInc at *
  dsimp only
  rcases hinv with ⟨h1, h2, h3, heq, hmg, hfr, hsum⟩
  have hs := hsum hlive
  refine ⟨by omega, by omega, h3, by omega, ?_, ?_, ?_⟩
  · constructor <;> intro h
    · rw [hunm] at h; contradiction
    · omega
  · constructor <;> intro h
    · rw [hlive] at h; contradiction
    · omega
  · intro _; omega

theorem rcOwnerDec_preserves (s : BiasedRC) (hinv : rcInvariant s)
    (hlive : s.freed = false) (hunm : s.merged = false) :
    rcInvariant (rcOwnerDec s) := by
  unfold rcInvariant rcOwnerDec at *
  rcases hinv with ⟨h1, h2, h3, heq, hmg, hfr, hsum⟩
  have hs := hsum hlive
  have hpos_o : s.owner_live > 0 := by
    have hne : s.owner_live ≠ 0 := by
      intro h0
      have hm := hmg.mpr h0
      rw [hunm] at hm
      contradiction
    omega
  by_cases hzero : s.local_rc - 1 = 0
  · simp only [hzero, ↓reduceIte]
    refine ⟨by omega, by omega, h3, by omega, ?_, ?_, ?_⟩
    · exact ⟨fun _ => by omega, fun _ => trivial⟩
    · constructor <;> intro h
      · have hle : s.shared_rc ≤ 0 := of_decide_eq_true h
        omega
      · exact decide_eq_true (by omega)
    · intro _; omega
  · simp only [hzero, ↓reduceIte]
    refine ⟨by omega, by omega, h3, by omega, ?_, ?_, ?_⟩
    · constructor <;> intro h
      · rw [hunm] at h; contradiction
      · omega
    · constructor <;> intro h
      · rw [hlive] at h; contradiction
      · omega
    · intro _; omega

theorem rcOtherInc_preserves (s : BiasedRC) (hinv : rcInvariant s)
    (hlive : s.freed = false) :
    rcInvariant (rcOtherInc s) := by
  unfold rcInvariant rcOtherInc at *
  dsimp only
  rcases hinv with ⟨h1, h2, h3, heq, hmg, hfr, hsum⟩
  have hs := hsum hlive
  refine ⟨h1, h2, by omega, heq, hmg, ?_, ?_⟩
  · constructor <;> intro h
    · rw [hlive] at h; contradiction
    · omega
  · intro _; omega

theorem rcOtherDec_preserves (s : BiasedRC) (hinv : rcInvariant s)
    (hlive : s.freed = false) (hpos : s.other_live > 0) :
    rcInvariant (rcOtherDec s) := by
  unfold rcInvariant rcOtherDec at *
  dsimp only
  rcases hinv with ⟨h1, h2, h3, heq, hmg, hfr, hsum⟩
  have hs := hsum hlive
  refine ⟨h1, h2, by omega, heq, hmg, ?_, ?_⟩
  · constructor <;> intro h
    · cases hm : s.merged
      · simp [hm] at h
      · simp [hm] at h
        have ho0 : s.owner_live = 0 := hmg.mp hm
        omega
    · have ho0 : s.owner_live = 0 := by omega
      have hm : s.merged = true := hmg.mpr ho0
      simp [hm]
      omega
  · intro _; omega

theorem rc_never_frees_with_live_refs (s : BiasedRC) (hinv : rcInvariant s)
    (hhas : s.owner_live + s.other_live > 0) : s.freed = false := by
  rcases hinv with ⟨_, _, _, _, _, hfr, _⟩
  cases hf : s.freed
  · rfl
  · have hz := hfr.mp hf
    omega

theorem rc_frees_when_last_ref_dropped (s : BiasedRC) (hinv : rcInvariant s)
    (hzero : s.owner_live + s.other_live = 0) : s.freed = true := by
  rcases hinv with ⟨_, _, _, _, _, hfr, _⟩
  exact hfr.mpr hzero

inductive RcOp where
  | ownerInc
  | ownerDec
  | otherInc
  | otherDec

def rcStep (s : BiasedRC) (op : RcOp) : BiasedRC :=
  if s.freed then s
  else match op with
    | .ownerInc => if !s.merged then rcOwnerInc s else s
    | .ownerDec => if !s.merged then rcOwnerDec s else s
    | .otherInc => rcOtherInc s
    | .otherDec => if s.other_live > 0 then rcOtherDec s else s

theorem rcStep_preserves (s : BiasedRC) (op : RcOp) (hinv : rcInvariant s) :
    rcInvariant (rcStep s op) := by
  unfold rcStep
  cases hf : s.freed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases op with
    | ownerInc =>
      cases hm : s.merged
      · simp only [Bool.not_false, ↓reduceIte]
        exact rcOwnerInc_preserves s hinv hf hm
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hinv
    | ownerDec =>
      cases hm : s.merged
      · simp only [Bool.not_false, ↓reduceIte]
        exact rcOwnerDec_preserves s hinv hf hm
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hinv
    | otherInc => exact rcOtherInc_preserves s hinv hf
    | otherDec =>
      by_cases hpos : s.other_live > 0
      · simp only [hpos, ↓reduceIte]
        exact rcOtherDec_preserves s hinv hf hpos
      · simp only [hpos, ↓reduceIte]
        exact hinv
  · simp only [↓reduceIte]
    exact hinv

def rcRun (s : BiasedRC) : List RcOp → BiasedRC
  | [] => s
  | op :: rest => rcRun (rcStep s op) rest

theorem rcRun_preserves (ops : List RcOp) (s : BiasedRC) (hinv : rcInvariant s) :
    rcInvariant (rcRun s ops) := by
  induction ops generalizing s with
  | nil => exact hinv
  | cons op rest ih =>
    exact ih (rcStep s op) (rcStep_preserves s op hinv)

-- =========================================================================
-- 3. Canonical Dual-Object Lock Ordering (Deadlock-Freedom)
-- =========================================================================

def orderLockAddrs (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

theorem orderLockAddrs_sorted (a b : Nat) :
    (orderLockAddrs a b).1 ≤ (orderLockAddrs a b).2 := by
  unfold orderLockAddrs
  split <;> omega

theorem orderLockAddrs_symmetric (a b : Nat) :
    orderLockAddrs a b = orderLockAddrs b a := by
  unfold orderLockAddrs
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have heq : a = b := Nat.le_antisymm h1 h2
      subst heq; simp
    · simp [h1, h2]
  · have h2 : b ≤ a := by omega
    simp [h1, h2]

theorem orderLockAddrs_preserves_set (a b : Nat) :
    ((orderLockAddrs a b).1 = a ∧ (orderLockAddrs a b).2 = b) ∨
    ((orderLockAddrs a b).1 = b ∧ (orderLockAddrs a b).2 = a) := by
  unfold orderLockAddrs
  split
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

theorem orderLockAddrs_no_inversion (a b : Nat) (hne : a ≠ b) :
    (orderLockAddrs a b).1 < (orderLockAddrs a b).2 := by
  unfold orderLockAddrs
  split <;> omega

theorem orderLockAddrs_idempotent (a b : Nat) :
    orderLockAddrs (orderLockAddrs a b).1 (orderLockAddrs a b).2 = orderLockAddrs a b := by
  unfold orderLockAddrs
  by_cases h : a ≤ b
  · simp [h]
  · have hba : b ≤ a := by omega
    simp [h, hba]

-- =========================================================================
-- 4. QSBR Epoch Reclamation Soundness
-- =========================================================================

def qsbrSafeToReclaim (readerActive : Bool) (readerEp retireEp : Nat) : Bool :=
  !readerActive || decide (readerEp > retireEp)

theorem qsbr_inactive_always_safe (readerEp retireEp : Nat) :
    qsbrSafeToReclaim false readerEp retireEp = true := by
  rfl

theorem qsbr_active_old_reader_blocked (readerEp retireEp : Nat) (hle : readerEp ≤ retireEp) :
    qsbrSafeToReclaim true readerEp retireEp = false := by
  unfold qsbrSafeToReclaim
  simp only [Bool.not_true, Bool.false_or]
  exact decide_eq_false (by omega)

theorem qsbr_active_new_reader_allowed (readerEp retireEp : Nat) (hgt : readerEp > retireEp) :
    qsbrSafeToReclaim true readerEp retireEp = true := by
  unfold qsbrSafeToReclaim
  simp only [Bool.not_true, Bool.false_or]
  exact decide_eq_true hgt

theorem qsbr_monotone_in_reader_ep (ep1 ep2 retireEp : Nat) (hle : ep1 ≤ ep2)
    (hsafe : qsbrSafeToReclaim true ep1 retireEp = true) :
    qsbrSafeToReclaim true ep2 retireEp = true := by
  unfold qsbrSafeToReclaim at *
  simp only [Bool.not_true, Bool.false_or] at *
  have h1 : ep1 > retireEp := of_decide_eq_true hsafe
  exact decide_eq_true (by omega)

-- =========================================================================
-- 5. PEP 3118 Buffer Slice Bounds Overflow-Freedom & Subslice Soundness
-- =========================================================================

def checkBufSlice (bufLen offset sliceLen : Int) : Bool :=
  decide (0 ≤ offset) && decide (0 ≤ sliceLen) &&
  decide (offset ≤ bufLen) && decide (sliceLen ≤ bufLen - offset)

theorem bufSlice_sound (bufLen offset sliceLen : Int)
    (hok : checkBufSlice bufLen offset sliceLen = true) :
    0 ≤ offset ∧ 0 ≤ sliceLen ∧ offset + sliceLen ≤ bufLen := by
  unfold checkBufSlice at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  omega

theorem bufSlice_complete (bufLen offset sliceLen : Int)
    (h0 : 0 ≤ offset) (h1 : 0 ≤ sliceLen) (h2 : offset + sliceLen ≤ bufLen) :
    checkBufSlice bufLen offset sliceLen = true := by
  unfold checkBufSlice
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem bufSlice_neg_offset_rejected (bufLen offset sliceLen : Int) (hneg : offset < 0) :
    checkBufSlice bufLen offset sliceLen = false := by
  unfold checkBufSlice
  have h : decide (0 ≤ offset) = false := decide_eq_false (by omega)
  simp [h]

theorem bufSlice_neg_len_rejected (bufLen offset sliceLen : Int) (hneg : sliceLen < 0) :
    checkBufSlice bufLen offset sliceLen = false := by
  unfold checkBufSlice
  have h : decide (0 ≤ sliceLen) = false := decide_eq_false (by omega)
  simp [h]

theorem bufSlice_nested_subslice_valid (bufLen off1 len1 off2 len2 : Int)
    (h1 : checkBufSlice bufLen off1 len1 = true)
    (h2 : checkBufSlice len1 off2 len2 = true) :
    checkBufSlice bufLen (off1 + off2) len2 = true := by
  have ⟨ha, hb, hc⟩ := bufSlice_sound bufLen off1 len1 h1
  have ⟨hd, he, hf⟩ := bufSlice_sound len1 off2 len2 h2
  exact bufSlice_complete bufLen (off1 + off2) len2 (by omega) he (by omega)

-- =========================================================================
-- 6. Bytecode Instruction Pack/Unpack Invertibility & Jump Target Safety
-- =========================================================================

def ARG32_MIN : Int := -2147483648
def ARG32_MAX : Int :=  2147483647
def ARG32_MOD : Int :=  4294967296
def ARG32_HI  : Int :=  2147483648

def encodeArg32 (arg : Int) : Int :=
  if arg < 0 then arg + ARG32_MOD else arg

def decodeArg32 (raw : Int) : Int :=
  if raw ≥ ARG32_HI then raw - ARG32_MOD else raw

theorem arg32_roundtrip (arg : Int) (hlo : ARG32_MIN ≤ arg) (hhi : arg ≤ ARG32_MAX) :
    decodeArg32 (encodeArg32 arg) = arg := by
  unfold decodeArg32 encodeArg32 ARG32_MIN ARG32_MAX ARG32_MOD ARG32_HI at *
  split <;> split <;> omega

theorem arg32_encode_bounds (arg : Int) (hlo : ARG32_MIN ≤ arg) (hhi : arg ≤ ARG32_MAX) :
    0 ≤ encodeArg32 arg ∧ encodeArg32 arg < ARG32_MOD := by
  unfold encodeArg32 ARG32_MIN ARG32_MAX ARG32_MOD at *
  split <;> omega

def packInstr (op aux argU : Nat) : Nat :=
  op + aux * 256 + argU * 65536

def unpackOp (ins : Nat) : Nat := ins % 256
def unpackAux (ins : Nat) : Nat := (ins / 256) % 256
def unpackArgU (ins : Nat) : Nat := ins / 65536

theorem instr_unpack_op (op aux argU : Nat) (hop : op < 256) :
    unpackOp (packInstr op aux argU) = op := by
  unfold unpackOp packInstr
  omega

theorem instr_unpack_aux (op aux argU : Nat) (hop : op < 256) (haux : aux < 256) :
    unpackAux (packInstr op aux argU) = aux := by
  unfold unpackAux packInstr
  omega

theorem instr_unpack_argU (op aux argU : Nat) (hop : op < 256) (haux : aux < 256) :
    unpackArgU (packInstr op aux argU) = argU := by
  unfold unpackArgU packInstr
  omega

-- =========================================================================
-- 7. PEP 659 Inline-Cache Specialization & Kova Tier-2 JIT Guard Soundness
-- =========================================================================

def pep659AddIntFast (lhsTag rhsTag : Nat) (a b : Int) : Option Int :=
  if lhsTag == 2 && rhsTag == 2 &&
     decide (SMALL_INT_MIN ≤ a + b) && decide (a + b ≤ SMALL_INT_MAX)
  then some (a + b)
  else none

theorem pep659_add_int_exact (lhsTag rhsTag : Nat) (a b res : Int)
    (h : pep659AddIntFast lhsTag rhsTag a b = some res) :
    lhsTag = 2 ∧ rhsTag = 2 ∧ res = a + b ∧
    SMALL_INT_MIN ≤ res ∧ res ≤ SMALL_INT_MAX := by
  unfold pep659AddIntFast at h
  split at h
  · rename_i hc
    injection h with hres
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    omega
  · contradiction

theorem pep659_add_int_deopts_on_float (rhsTag : Nat) (a b : Int) :
    pep659AddIntFast 0 rhsTag a b = none := by
  unfold pep659AddIntFast
  simp

theorem pep659_add_int_deopts_on_overflow (a b : Int) (hov : a + b > SMALL_INT_MAX) :
    pep659AddIntFast 2 2 a b = none := by
  unfold pep659AddIntFast
  have h : decide (a + b ≤ SMALL_INT_MAX) = false := decide_eq_false (by omega)
  simp [h]

def jitListGuard (idx listLen : Int) : Bool :=
  decide (0 ≤ idx) && decide (idx < listLen)

theorem jitListGuard_in_bounds (idx listLen : Int)
    (hok : jitListGuard idx listLen = true) :
    0 ≤ idx ∧ idx < listLen := by
  unfold jitListGuard at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok

theorem jitListGuard_rejects_oob (idx listLen : Int)
    (hoob : idx < 0 ∨ idx ≥ listLen) :
    jitListGuard idx listLen = false := by
  unfold jitListGuard
  cases hoob with
  | inl h =>
    have hf : decide (0 ≤ idx) = false := decide_eq_false (by omega)
    simp [hf]
  | inr h =>
    have hf : decide (idx < listLen) = false := decide_eq_false (by omega)
    simp [hf]

-- =========================================================================
-- 8. C3 MRO Linearization: Good-Head Selection, Tail Preservation & Monotonicity
-- =========================================================================

def inTail (c : Nat) (seq : List Nat) : Bool :=
  match seq with
  | [] => false
  | _ :: tl => tl.contains c

def isGoodHead (c : Nat) (seqs : List (List Nat)) : Bool :=
  seqs.all (fun s => !inTail c s)

def stripHead (c : Nat) (seq : List Nat) : List Nat :=
  match seq with
  | [] => []
  | h :: tl => if h == c then tl else h :: tl

def stripHeadAll (c : Nat) (seqs : List (List Nat)) : List (List Nat) :=
  (seqs.map (stripHead c)).filter (fun s => !s.isEmpty)

def totalLen : List (List Nat) → Nat
  | [] => 0
  | s :: rest => s.length + totalLen rest

theorem stripHead_length_le (c : Nat) (seq : List Nat) :
    (stripHead c seq).length ≤ seq.length := by
  cases seq with
  | nil => simp [stripHead]
  | cons h tl =>
    unfold stripHead
    by_cases heq : h == c
    · simp [heq]
    · simp [heq]

theorem stripHead_head_strictly_shorter (c : Nat) (tl : List Nat) :
    (stripHead c (c :: tl)).length < (c :: tl).length := by
  simp [stripHead]

theorem totalLen_filter_le (p : List Nat → Bool) (seqs : List (List Nat)) :
    totalLen (seqs.filter p) ≤ totalLen seqs := by
  induction seqs with
  | nil => simp [totalLen]
  | cons s rest ih =>
    simp only [List.filter, totalLen]
    cases p s <;> simp [totalLen] <;> omega

theorem totalLen_map_stripHead_le (c : Nat) (seqs : List (List Nat)) :
    totalLen (seqs.map (stripHead c)) ≤ totalLen seqs := by
  induction seqs with
  | nil => simp [totalLen]
  | cons s rest ih =>
    simp only [List.map, totalLen]
    have hle := stripHead_length_le c s
    omega

theorem totalLen_map_stripHead_lt (c : Nat) (seqs : List (List Nat))
    (hmem : ∃ tl, (c :: tl) ∈ seqs) :
    totalLen (seqs.map (stripHead c)) < totalLen seqs := by
  induction seqs with
  | nil =>
    rcases hmem with ⟨_, h⟩
    cases h
  | cons s rest ih =>
    rcases hmem with ⟨tl, h⟩
    simp only [List.map, totalLen]
    rcases List.mem_cons.mp h with heq | htail
    · rw [← heq]
      have hlt := stripHead_head_strictly_shorter c tl
      have hrest := totalLen_map_stripHead_le c rest
      omega
    · have hle := stripHead_length_le c s
      have hlt := ih ⟨tl, htail⟩
      omega

theorem stripHeadAll_totalLen_lt (c : Nat) (seqs : List (List Nat))
    (hmem : ∃ tl, (c :: tl) ∈ seqs) :
    totalLen (stripHeadAll c seqs) < totalLen seqs := by
  unfold stripHeadAll
  have hfilt := totalLen_filter_le (fun s => !s.isEmpty) (seqs.map (stripHead c))
  have hmap := totalLen_map_stripHead_lt c seqs hmem
  omega

theorem goodHead_not_in_any_tail (c : Nat) (seqs : List (List Nat))
    (hgood : isGoodHead c seqs = true) :
    ∀ s ∈ seqs, inTail c s = false := by
  intro s hs
  unfold isGoodHead at hgood
  rw [List.all_eq_true] at hgood
  have h1 := hgood s hs
  cases ht : inTail c s
  · rfl
  · simp [ht] at h1

theorem goodHead_preserves_nonhead_order (c : Nat) (h : Nat) (tl : List Nat)
    (hne : h ≠ c) :
    stripHead c (h :: tl) = h :: tl := by
  unfold stripHead
  have hbf : (h == c) = false := beq_false_of_ne hne
  simp [hbf]

-- =========================================================================
-- 9. PEP 3149 ABI Tag Disjointness & Python 3.13t/3.14t+ Version Gate
-- =========================================================================

def pivotAbiTagId (osId archId : Nat) : Nat :=
  osId * 2 + archId + 1

def isSupportedPyAbi (major minor nogil : Nat) : Bool :=
  (major == 3) && decide (minor ≥ 13) && (nogil == 1)

theorem pivotAbiTagId_range (osId archId : Nat) (hos : osId ≤ 2) (harch : archId ≤ 1) :
    1 ≤ pivotAbiTagId osId archId ∧ pivotAbiTagId osId archId ≤ 6 := by
  unfold pivotAbiTagId
  omega

theorem pivotAbiTagId_injective (os1 arch1 os2 arch2 : Nat)
    (ha1 : arch1 ≤ 1) (ha2 : arch2 ≤ 1)
    (heq : pivotAbiTagId os1 arch1 = pivotAbiTagId os2 arch2) :
    os1 = os2 ∧ arch1 = arch2 := by
  unfold pivotAbiTagId at heq
  omega

theorem pivotAbiTagId_disjoint_from_cpython (osId archId : Nat) :
    pivotAbiTagId osId archId ≠ 0 := by
  unfold pivotAbiTagId
  omega

theorem legacy_py312_rejected (minor nogil : Nat) (hleg : minor < 13) :
    isSupportedPyAbi 3 minor nogil = false := by
  unfold isSupportedPyAbi
  have hf : decide (minor ≥ 13) = false := decide_eq_false (by omega)
  simp [hf]

theorem gil_enabled_rejected (major minor : Nat) :
    isSupportedPyAbi major minor 0 = false := by
  unfold isSupportedPyAbi
  simp

theorem py314t_accepted : isSupportedPyAbi 3 14 1 = true := by
  decide

-- =========================================================================
-- 10. Tier-2 Speculative JIT Deopt Guard Soundness (`abi_t2_deopt_guard_sound`)
-- =========================================================================

def t2DeoptGuard (elemTag expectedTag : Nat) (idx : Int) (bufLen : Nat) : Bool :=
  decide (0 ≤ idx) && decide (idx < (bufLen : Int)) && decide (elemTag = expectedTag)

theorem t2DeoptGuard_sound (elemTag expectedTag : Nat) (idx : Int) (bufLen : Nat)
    (hok : t2DeoptGuard elemTag expectedTag idx bufLen = true) :
    elemTag = expectedTag ∧ 0 ≤ idx ∧ idx < (bufLen : Int) := by
  unfold t2DeoptGuard at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.2, hok.1.1, hok.1.2⟩

theorem t2DeoptGuard_rejects_tag_mismatch (elemTag expectedTag : Nat) (idx : Int) (bufLen : Nat)
    (hne : elemTag ≠ expectedTag) :
    t2DeoptGuard elemTag expectedTag idx bufLen = false := by
  unfold t2DeoptGuard
  have hf : decide (elemTag = expectedTag) = false := decide_eq_false hne
  simp [hf]

theorem t2DeoptGuard_rejects_oob (elemTag expectedTag : Nat) (idx : Int) (bufLen : Nat)
    (hoob : idx < 0 ∨ idx ≥ (bufLen : Int)) :
    t2DeoptGuard elemTag expectedTag idx bufLen = false := by
  unfold t2DeoptGuard
  rcases hoob with hneg | hhi
  · have hf : decide (0 ≤ idx) = false := decide_eq_false (by omega)
    simp [hf]
  · have hf : decide (idx < (bufLen : Int)) = false := decide_eq_false (by omega)
    simp [hf]

-- =========================================================================
-- 11. Unboxed `@pivot.struct` Field Offset Alignment & Disjointness
-- =========================================================================

def structFieldOffset (fieldIdx : Nat) : Nat :=
  fieldIdx * 8

theorem structFieldOffset_aligned (fieldIdx : Nat) :
    structFieldOffset fieldIdx % 8 = 0 := by
  unfold structFieldOffset
  omega

theorem structFieldOffset_in_bounds (fieldIdx numFields : Nat) (hlt : fieldIdx < numFields) :
    structFieldOffset fieldIdx + 8 ≤ numFields * 8 := by
  unfold structFieldOffset
  omega

theorem structFieldOffset_disjoint (i j : Nat) (hlt : i < j) :
    structFieldOffset i + 8 ≤ structFieldOffset j := by
  unfold structFieldOffset
  omega

-- =========================================================================
-- 12. PEP 3118 Zero-Copy Typed Buffer Element Bounds Safety
-- =========================================================================

def bufElemInBounds (idx : Int) (elemSize byteLen : Nat) : Bool :=
  decide (0 ≤ idx) && decide (idx * (elemSize : Int) + (elemSize : Int) ≤ (byteLen : Int))

theorem bufElemInBounds_sound (idx : Int) (elemSize byteLen : Nat)
    (_hsz : elemSize > 0)
    (hok : bufElemInBounds idx elemSize byteLen = true) :
    0 ≤ idx ∧ idx * (elemSize : Int) + (elemSize : Int) ≤ (byteLen : Int) := by
  unfold bufElemInBounds at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1, hok.2⟩

theorem bufElemInBounds_rejects_neg (idx : Int) (elemSize byteLen : Nat) (hneg : idx < 0) :
    bufElemInBounds idx elemSize byteLen = false := by
  unfold bufElemInBounds
  have hf : decide (0 ≤ idx) = false := decide_eq_false (by omega)
  simp [hf]

theorem bufElemInBounds_monotone_len (idx : Int) (elemSize len1 len2 : Nat)
    (hle : len1 ≤ len2)
    (hok : bufElemInBounds idx elemSize len1 = true) :
    bufElemInBounds idx elemSize len2 = true := by
  unfold bufElemInBounds at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  exact ⟨hok.1, by omega⟩

-- =========================================================================
-- 13. M3 OSR Tier Transition Monotonicity (Interp -> Tier1Spec -> Tier2OSR)
-- =========================================================================

def osrTierNext (curTier backedges thresh : Nat) : Nat :=
  if curTier == 2 then 2
  else if backedges ≥ thresh then 2
  else if curTier == 0 && backedges ≥ 4 then 1
  else curTier

theorem osrTierNext_monotone (curTier backedges thresh : Nat) (hcur : curTier ≤ 2) :
    curTier ≤ osrTierNext curTier backedges thresh := by
  unfold osrTierNext
  by_cases h2 : curTier == 2
  · simp [h2]; omega
  · by_cases hge : backedges ≥ thresh
    · simp [h2, hge]; omega
    · by_cases h0 : (curTier == 0 && decide (backedges ≥ 4)) = true
      · simp [h2, hge, h0]
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        omega
      · simp [h2, hge, h0]

theorem osrTierNext_bounded (curTier backedges thresh : Nat) (hcur : curTier ≤ 2) :
    osrTierNext curTier backedges thresh ≤ 2 := by
  unfold osrTierNext
  by_cases h2 : curTier == 2
  · simp [h2]
  · by_cases hge : backedges ≥ thresh
    · simp [h2, hge]
    · by_cases h0 : (curTier == 0 && decide (backedges ≥ 4)) = true
      · simp [h2, hge, h0]
      · simp [h2, hge, h0]; omega

theorem osrTierNext_promotes_at_thresh (curTier backedges thresh : Nat)
    (hge : backedges ≥ thresh) :
    osrTierNext curTier backedges thresh = 2 := by
  unfold osrTierNext
  by_cases h2 : curTier == 2
  · simp [h2]
  · simp [h2, hge]

theorem osrTierNext_tier2_absorbing (backedges thresh : Nat) :
    osrTierNext 2 backedges thresh = 2 := by
  rfl

-- =========================================================================
-- 14. M3 Fixed-Slot Ordinary-Class Attribute Offset Soundness
-- =========================================================================

def slotAttrOffset (slotIdx : Nat) : Nat :=
  slotIdx * 24 + 16

theorem slotAttrOffset_aligned (slotIdx : Nat) :
    slotAttrOffset slotIdx % 8 = 0 := by
  unfold slotAttrOffset
  omega

theorem slotAttrOffset_in_bounds (slotIdx used : Nat) (hlt : slotIdx < used) :
    slotAttrOffset slotIdx + 8 ≤ used * 24 := by
  unfold slotAttrOffset
  omega

theorem slotAttrOffset_disjoint (i j : Nat) (hlt : i < j) :
    slotAttrOffset i + 8 ≤ slotAttrOffset j := by
  unfold slotAttrOffset
  omega

-- =========================================================================
-- 15. M3 DLPack v1.0 Tensor Byte-Size & Stride Bounds Safety
-- =========================================================================

def dlpackByteSizeSafe (nelems itemsize maxBytes : Nat) : Option Nat :=
  let total := nelems * itemsize
  if total ≤ maxBytes then some total else none

theorem dlpackByteSizeSafe_sound (nelems itemsize maxBytes total : Nat)
    (hok : dlpackByteSizeSafe nelems itemsize maxBytes = some total) :
    total = nelems * itemsize ∧ total ≤ maxBytes := by
  unfold dlpackByteSizeSafe at hok
  dsimp only at hok
  by_cases hle : nelems * itemsize ≤ maxBytes
  · simp [hle] at hok
    exact ⟨hok.symm, by omega⟩
  · simp [hle] at hok

theorem dlpackByteSizeSafe_rejects_overflow (nelems itemsize maxBytes : Nat)
    (hgt : nelems * itemsize > maxBytes) :
    dlpackByteSizeSafe nelems itemsize maxBytes = none := by
  unfold dlpackByteSizeSafe
  have hnot : ¬ (nelems * itemsize ≤ maxBytes) := by omega
  simp [hnot]

def dlpackStrideInBounds (idx : Int) (shape0 stride0 elemBytes bufBytes : Nat) : Bool :=
  decide (0 ≤ idx) && decide (idx < (shape0 : Int)) &&
  decide (idx * (stride0 : Int) * (elemBytes : Int) + (elemBytes : Int) ≤ (bufBytes : Int))

theorem dlpackStrideInBounds_sound (idx : Int) (shape0 stride0 elemBytes bufBytes : Nat)
    (hok : dlpackStrideInBounds idx shape0 stride0 elemBytes bufBytes = true) :
    0 ≤ idx ∧ idx < (shape0 : Int) ∧
    idx * (stride0 : Int) * (elemBytes : Int) + (elemBytes : Int) ≤ (bufBytes : Int) := by
  unfold dlpackStrideInBounds at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1, hok.1.2, hok.2⟩

-- =========================================================================
-- 16. M3 Stackless Coroutine State-Machine Safety (`0=Created, 1=Suspended, 2=Done`)
-- =========================================================================

def coroStepValid (cur next : Nat) : Bool :=
  if cur == 2 then decide (next == 2)
  else if cur == 1 then decide (next == 1 ∨ next == 2)
  else decide (next ≤ 2)

theorem coroStepValid_monotone (cur next : Nat) (hcur : cur ≤ 2)
    (hok : coroStepValid cur next = true) :
    cur ≤ next ∧ next ≤ 2 := by
  unfold coroStepValid at hok
  by_cases h2 : cur = 2
  · subst h2; simp at hok; omega
  · by_cases h1 : cur = 1
    · subst h1; simp at hok; rcases hok with rfl | rfl <;> omega
    · have h0 : cur = 0 := by omega
      subst h0; simp at hok; omega

theorem coroStepValid_done_absorbing (next : Nat) (hne : next ≠ 2) :
    coroStepValid 2 next = false := by
  unfold coroStepValid
  simp [hne]

theorem coroStepValid_no_resurrect_from_suspended :
    coroStepValid 1 0 = false := by
  rfl

-- =========================================================================
-- 17. M9 JIT Loop BCE, 8-Wide SIMD Conservation, Floor-Mod & Py 3.14t Proofs
-- =========================================================================

def jitLoopBoundsHoist (base start stop bufLen : Int) : Bool :=
  decide (start ≥ stop) || (decide (0 ≤ base + start) && decide (base + stop ≤ bufLen))

theorem jitLoopBoundsHoist_elem_safe (base start stop bufLen j : Int)
    (hok : jitLoopBoundsHoist base start stop bufLen = true)
    (hlo : start ≤ j) (hhi : j < stop) :
    0 ≤ base + j ∧ base + j < bufLen := by
  unfold jitLoopBoundsHoist at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with hemp | ⟨h0, h1⟩
  · omega
  · omega

theorem jitLoopBoundsHoist_empty_always_safe (base start stop bufLen : Int)
    (hemp : start ≥ stop) :
    jitLoopBoundsHoist base start stop bufLen = true := by
  unfold jitLoopBoundsHoist
  have h : decide (start ≥ stop) = true := decide_eq_true hemp
  simp [h]

theorem jitLoopBoundsHoist_rejects_neg_start (base start stop bufLen : Int)
    (hne : start < stop) (hneg : base + start < 0) :
    jitLoopBoundsHoist base start stop bufLen = false := by
  unfold jitLoopBoundsHoist
  have h1 : decide (start ≥ stop) = false := decide_eq_false (by omega)
  have h2 : decide (0 ≤ base + start) = false := decide_eq_false (by omega)
  simp [h1, h2]

theorem jitLoopBoundsHoist_rejects_overflow_stop (base start stop bufLen : Int)
    (hne : start < stop) (hov : base + stop > bufLen) :
    jitLoopBoundsHoist base start stop bufLen = false := by
  unfold jitLoopBoundsHoist
  have h1 : decide (start ≥ stop) = false := decide_eq_false (by omega)
  have h2 : decide (base + stop ≤ bufLen) = false := decide_eq_false (by omega)
  simp [h1, h2]

def simdMainCount (n width : Nat) : Nat :=
  n - n % width

theorem simd8_main_partition (n : Nat) :
    simdMainCount n 8 ≤ n ∧ simdMainCount n 8 % 8 = 0 ∧ n - simdMainCount n 8 < 8 := by
  unfold simdMainCount
  omega

theorem simd2_main_partition (n : Nat) :
    simdMainCount n 2 ≤ n ∧ simdMainCount n 2 % 2 = 0 ∧ n - simdMainCount n 2 < 2 := by
  unfold simdMainCount
  omega

theorem simd8_vector_lanes_in_bounds (n k : Nat)
    (hk : k < simdMainCount n 8) (halign : k % 8 = 0) :
    k + 8 ≤ n := by
  unfold simdMainCount at hk
  omega

def pyModPosFixup (rem d : Int) : Int :=
  if rem < 0 then rem + d else rem

theorem pyModPosFixup_range (rem d : Int) (_hd : 0 < d) (hlo : -d < rem) (hhi : rem < d) :
    0 ≤ pyModPosFixup rem d ∧ pyModPosFixup rem d < d := by
  unfold pyModPosFixup
  split <;> omega

theorem pyModPosFixup_congruent (rem d : Int) :
    (pyModPosFixup rem d - rem) % d = 0 := by
  unfold pyModPosFixup
  split
  · have h : rem + d - rem = d := by omega
    rw [h]
    exact Int.emod_self
  · have h : rem - rem = 0 := by omega
    rw [h]
    exact Int.zero_emod d

def tstrTemplateValid (nStrings nInterps : Nat) : Bool :=
  decide (nStrings = nInterps + 1)

theorem tstrTemplate_concat_preserves (s1 i1 s2 i2 : Nat)
    (h1 : tstrTemplateValid s1 i1 = true)
    (h2 : tstrTemplateValid s2 i2 = true) :
    tstrTemplateValid (s1 + s2 - 1) (i1 + i2) = true := by
  unfold tstrTemplateValid at *
  simp only [decide_eq_true_eq] at *
  omega

def excGroupSplitConserved (matched unmatched total : Nat) : Bool :=
  decide (matched + unmatched = total)

theorem excGroupSplit_bounds (matched unmatched total : Nat)
    (hok : excGroupSplitConserved matched unmatched total = true) :
    matched ≤ total ∧ unmatched ≤ total ∧ matched + unmatched = total := by
  unfold excGroupSplitConserved at hok
  simp only [decide_eq_true_eq] at hok
  omega

def annotationFormatValid (fmt : Int) : Bool :=
  decide (1 ≤ fmt) && decide (fmt ≤ 4)

theorem annotationFormat_bounds (fmt : Int)
    (hok : annotationFormatValid fmt = true) :
    1 ≤ fmt ∧ fmt ≤ 4 := by
  unfold annotationFormatValid at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok

-- =========================================================================
-- 18. M10 CPython Lib/test Anti-Inflation Conformance & Enum Tag Injectivity
-- =========================================================================

inductive VerdictTag where
  | Pass
  | Fail
  | XFail
  | NotApplicable
  | XPass
  deriving DecidableEq

def verdictTagId (v : VerdictTag) : Nat :=
  match v with
  | VerdictTag.Pass          => 0
  | VerdictTag.Fail          => 1
  | VerdictTag.XFail         => 2
  | VerdictTag.NotApplicable => 3
  | VerdictTag.XPass         => 4

inductive MountModeTag where
  | Auto
  | Mounted
  | Strict
  | EmbeddedOnly
  deriving DecidableEq

def mountModeTagId (m : MountModeTag) : Nat :=
  match m with
  | MountModeTag.Auto         => 0
  | MountModeTag.Mounted      => 1
  | MountModeTag.Strict       => 2
  | MountModeTag.EmbeddedOnly => 3

def classifyLibtestSuite (exitOk okFlag : Bool) (ran failed errored skipped : Int) : VerdictTag :=
  if exitOk && okFlag && decide (0 < ran) && decide (skipped < ran)
      && decide (failed = 0) && decide (errored = 0) then
    VerdictTag.Pass
  else
    VerdictTag.Fail

theorem confVerdict_allSkipped_not_pass (exitOk okFlag : Bool) (ran failed errored skipped : Int)
    (hskip : ran ≤ skipped) :
    classifyLibtestSuite exitOk okFlag ran failed errored skipped ≠ VerdictTag.Pass := by
  unfold classifyLibtestSuite
  have hlt : decide (skipped < ran) = false := decide_eq_false (by omega)
  simp [hlt]

theorem confVerdict_pass_requires_executed_nonzero (exitOk okFlag : Bool)
    (ran failed errored skipped : Int)
    (hp : classifyLibtestSuite exitOk okFlag ran failed errored skipped = VerdictTag.Pass) :
    0 < ran ∧ skipped < ran ∧ failed = 0 ∧ errored = 0 := by
  unfold classifyLibtestSuite at hp
  split at hp
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  · cases hp

theorem confVerdict_tag_injective (a b : VerdictTag)
    (h : verdictTagId a = verdictTagId b) : a = b := by
  cases a <;> cases b <;> simp [verdictTagId] at h <;> rfl

theorem stdlibMountMode_tag_injective (a b : MountModeTag)
    (h : mountModeTagId a = mountModeTagId b) : a = b := by
  cases a <;> cases b <;> simp [mountModeTagId] at h <;> rfl

-- =========================================================================
-- 19. DEF-127 QSBR Full 256-Slot Scan Completeness & Lock-Free Teardown Safety
-- =========================================================================

def qsbrSlots : Nat := 256

def qsbrSlotIdx (base step : Nat) : Nat :=
  let s := base + step
  if s ≥ qsbrSlots then s - qsbrSlots else s

theorem qsbrSlotIdx_in_bounds (base step : Nat) (hb : base < qsbrSlots) (hs : step < qsbrSlots) :
    qsbrSlotIdx base step < qsbrSlots := by
  unfold qsbrSlotIdx qsbrSlots at *
  dsimp only
  split <;> omega

theorem qsbrSlotIdx_eq_mod (base step : Nat) (hb : base < qsbrSlots) (hs : step < qsbrSlots) :
    qsbrSlotIdx base step = (base + step) % qsbrSlots := by
  unfold qsbrSlotIdx qsbrSlots at *
  dsimp only
  split <;> omega

theorem qsbrSlotIdx_bijective_probe (base k : Nat) (hb : base < qsbrSlots) (hk : k < qsbrSlots) :
    ∃ step, step < qsbrSlots ∧ qsbrSlotIdx base step = k := by
  by_cases hle : base ≤ k
  · refine ⟨k - base, ?_, ?_⟩
    · unfold qsbrSlots at *; omega
    · unfold qsbrSlotIdx qsbrSlots at *; dsimp only; split <;> omega
  · refine ⟨qsbrSlots + k - base, ?_, ?_⟩
    · unfold qsbrSlots at *; omega
    · unfold qsbrSlotIdx qsbrSlots at *; dsimp only; split <;> omega

def qsbrScanComplete (scanned : Nat) : Bool :=
  decide (scanned = qsbrSlots)

theorem qsbrScanComplete_covers_all (scanned : Nat) (hdone : qsbrScanComplete scanned = true) :
    ∀ k, k < qsbrSlots → k < scanned := by
  unfold qsbrScanComplete qsbrSlots at *
  simp only [decide_eq_true_eq] at hdone
  intro k hk
  omega

theorem qsbrPartialScan64_misses_high_slot :
    qsbrScanComplete 64 = false ∧ ∃ k, k < qsbrSlots ∧ ¬ (k < 64) := by
  refine ⟨by decide, ⟨64, by decide, by omega⟩⟩

def qsbrMinEpochStep (curMin slotEp : Nat) : Nat :=
  if 0 < slotEp ∧ slotEp < curMin then slotEp else curMin

theorem qsbrMinEpochStep_le (curMin slotEp : Nat) :
    qsbrMinEpochStep curMin slotEp ≤ curMin ∧
    (0 < slotEp → qsbrMinEpochStep curMin slotEp ≤ slotEp) := by
  unfold qsbrMinEpochStep
  split <;> constructor <;> omega

def qsbrMinScan (epochs : Nat → Nat) : Nat → Nat → Nat
  | 0, globalEp => globalEp
  | n + 1, globalEp => qsbrMinEpochStep (qsbrMinScan epochs n globalEp) (epochs n)

theorem qsbrMinScan_le_global (epochs : Nat → Nat) (n globalEp : Nat) :
    qsbrMinScan epochs n globalEp ≤ globalEp := by
  induction n with
  | zero => simp [qsbrMinScan]
  | succ m ih =>
    simp only [qsbrMinScan]
    have hstep := (qsbrMinEpochStep_le (qsbrMinScan epochs m globalEp) (epochs m)).1
    omega

theorem qsbrMinScan_le_prefix (epochs : Nat → Nat) (n globalEp : Nat) :
    ∀ k, k < n → 0 < epochs k → qsbrMinScan epochs n globalEp ≤ epochs k := by
  induction n with
  | zero =>
    intro k hk
    omega
  | succ m ih =>
    intro k hk hpos
    simp only [qsbrMinScan]
    have hstep := qsbrMinEpochStep_le (qsbrMinScan epochs m globalEp) (epochs m)
    by_cases hkm : k = m
    · subst hkm
      exact hstep.2 hpos
    · have hlt : k < m := by omega
      have hprev := ih k hlt hpos
      omega

theorem qsbrMinScan_covers_all_slots (epochs : Nat → Nat) (globalEp : Nat) :
    ∀ k, k < qsbrSlots → 0 < epochs k → qsbrMinScan epochs qsbrSlots globalEp ≤ epochs k :=
  qsbrMinScan_le_prefix epochs qsbrSlots globalEp

theorem qsbrMinScan_reclaim_safe (epochs : Nat → Nat) (globalEp retireEp : Nat)
    (hsafe : retireEp < qsbrMinScan epochs qsbrSlots globalEp) :
    ∀ k, k < qsbrSlots → 0 < epochs k → retireEp < epochs k := by
  intro k hk hpos
  have hle := qsbrMinScan_covers_all_slots epochs globalEp k hk hpos
  omega

def qsbrTeardownAllowed (lockHeld : Nat) : Bool :=
  decide (lockHeld = 0)

theorem qsbrTeardownOutsideLock_safe (lockHeld : Nat) :
    qsbrTeardownAllowed lockHeld = true ↔ lockHeld = 0 := by
  unfold qsbrTeardownAllowed
  simp only [decide_eq_true_eq]

theorem qsbrTeardownOutsideLock_rejects_held :
    qsbrTeardownAllowed 1 = false := by
  decide

-- =========================================================================
-- 20. M11 Verifier-First Soundness: Interprocedural Deopt-After-Mutation,
--     SmallInt48 Store, Segmented Thread Table, Handler Balance, Dict Probe
--     Sentinel/Capacity, & Mersenne-61 Integer/Float Dyadic Hash Agreement
-- =========================================================================

/-- Instruction-level IR matching `jit/verify_ir.taut`:
    - `pureOp`            : side-effect-free arithmetic/stack op
    - `mutExt`            : observable external heap/container store (`PTR_EXTERNAL`)
    - `storeEnv off val`  : store to `PTR_ENV + off` (`off = 0 ∧ val ≠ 0` is a deopt bail;
                            `off < 8 ∧ off ≠ 0` overlaps the 8-byte deopt flag `[0, 8)`!)
    - `callHelper`        : direct intra-module `K_OP_CALL` to sibling helper function
                            (sets `deoptFlag := deoptFlag || hDeopt` WITHOUT magically aborting!)
    - `checkDeopt`        : explicit post-call `emit_propagate_call_deopt` branch (`env[0] == 0`). -/
inductive IrOp where
  | pureOp
  | mutExt
  | storeEnv (off : Int) (val : Nat)
  | callHelper
  | checkDeopt
deriving DecidableEq

def isOverlapEnvOff (off : Int) : Bool :=
  decide (off < 8) && (off != 0)

def isDirectDeopt (off : Int) (val : Nat) : Bool :=
  (off == 0) && (val != 0)

def opIsDeopt (helperDeopt : Bool) : IrOp → Bool
  | .storeEnv off val => isOverlapEnvOff off || isDirectDeopt off val
  | .callHelper       => helperDeopt
  | _                 => false

def opIsMut (helperMut : Bool) : IrOp → Bool
  | .mutExt     => true
  | .callHelper => helperMut
  | _           => false

/-- Static direct-effect summary matching `summarize_fn_direct_effects`. -/
def fnSummary : List IrOp → Bool × Bool
  | [] => (false, false)
  | op :: rest =>
    let (rd, rm) := fnSummary rest
    (opIsDeopt false op || rd, opIsMut false op || rm)

/-- Static forward verifier matching `verify_kbc_fn_with_summaries`:
    - rejects overlapping/negative `PTR_ENV` stores (`off < 8 ∧ off ≠ 0`) fail-closed,
    - rejects clearing `env[0] := 0` (`storeEnv 0 0`) fail-closed (blocks caller-erased deopt flags!),
    - rejects any deopt bail or deopting helper call reachable after `mutSeen = true`,
    - tracks `pendingDeopt` after `callHelper` and rejects any observable mutation until
      an explicit `checkDeopt` (`emit_propagate_call_deopt`) clears `pendingDeopt`! -/
def verifyIrSeq (helperDeopt helperMut mutSeen pendingDeopt : Bool) : List IrOp → Bool
  | [] => true
  | .pureOp :: rest =>
    verifyIrSeq helperDeopt helperMut mutSeen pendingDeopt rest
  | .mutExt :: rest =>
    if pendingDeopt then false
    else verifyIrSeq helperDeopt helperMut true false rest
  | .storeEnv off val :: rest =>
    if isOverlapEnvOff off then false
    else if off == 0 && val == 0 then false
    else if isDirectDeopt off val then
      if mutSeen then false
      else verifyIrSeq helperDeopt helperMut mutSeen true rest
    else
      verifyIrSeq helperDeopt helperMut mutSeen pendingDeopt rest
  | .callHelper :: rest =>
    if (mutSeen && helperDeopt) || (pendingDeopt && helperMut) then false
    else verifyIrSeq helperDeopt helperMut (mutSeen || helperMut) (pendingDeopt || helperDeopt) rest
  | .checkDeopt :: rest =>
    verifyIrSeq helperDeopt helperMut mutSeen false rest

def verifyIrModule (caller helper : List IrOp) : Bool :=
  let (hd, hm) := fnSummary helper
  verifyIrSeq false false false false helper && verifyIrSeq hd hm false false caller

/-- Operational invariant enforced by `verifyIrSeq`: no instruction overwrites `env[0]` with `0`. -/
def noClearZero : List IrOp → Bool
  | [] => true
  | .storeEnv off val :: rest => !(off == 0 && val == 0) && noClearZero rest
  | _ :: rest => noClearZero rest

/-- Independent operational interpreter returning `(committedMutations, deoptFlag)`.
    Critically:
    - `callHelper` merges `deoptFlag || hDeopt` and CONTINUES executing subsequent
      instructions unless an explicit `checkDeopt` branches out,
    - `storeEnv 0 0` GENUINELY ERASES `deoptFlag := false`,
    - an overlapping `storeEnv` at `off ∈ (-∞, 8) \ {0}` corrupts `deoptFlag := true` while continuing! -/
def execIrSeq (helperRes : Nat × Bool) (muts : Nat) (deoptFlag : Bool) : List IrOp → Nat × Bool
  | [] => (muts, deoptFlag)
  | .pureOp :: rest => execIrSeq helperRes muts deoptFlag rest
  | .mutExt :: rest => execIrSeq helperRes (muts + 1) deoptFlag rest
  | .storeEnv off val :: rest =>
    if isDirectDeopt off val then (muts, true)
    else if off == 0 && val == 0 then execIrSeq helperRes muts false rest
    else if isOverlapEnvOff off then execIrSeq helperRes muts true rest
    else execIrSeq helperRes muts deoptFlag rest
  | .callHelper :: rest =>
    let (hMuts, hDeopt) := helperRes
    execIrSeq helperRes (muts + hMuts) (deoptFlag || hDeopt) rest
  | .checkDeopt :: rest =>
    if deoptFlag then (muts, true) else execIrSeq helperRes muts false rest

/-- Pure VM mutation count (no JIT deopt replay). -/
def execVmSeq (helperMuts : Nat) : List IrOp → Nat
  | [] => 0
  | .pureOp :: rest => execVmSeq helperMuts rest
  | .mutExt :: rest => 1 + execVmSeq helperMuts rest
  | .storeEnv _ _ :: rest => execVmSeq helperMuts rest
  | .callHelper :: rest => helperMuts + execVmSeq helperMuts rest
  | .checkDeopt :: rest => execVmSeq helperMuts rest

def execVmOnly (caller helper : List IrOp) : Nat :=
  execVmSeq (execVmSeq 0 helper) caller

/-- Full JIT execution with deopt-to-entry VM replay:
    if JIT returns with `deoptFlag = true` after committing `jitMuts`, VM replays `caller` from entry! -/
def execModuleWithReplay (caller helper : List IrOp) : Nat :=
  let hRes := execIrSeq (0, false) 0 false helper
  let (jitMuts, deopted) := execIrSeq hRes 0 false caller
  if deopted then jitMuts + execVmOnly caller helper else jitMuts

theorem verifyIrSeq_implies_noClearZero (hd hm mutSeen pd : Bool) (ops : List IrOp)
    (hver : verifyIrSeq hd hm mutSeen pd ops = true) :
    noClearZero ops = true := by
  induction ops generalizing mutSeen pd with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | pureOp => exact ih mutSeen pd hver
    | mutExt =>
      cases pd with
      | true => simp [verifyIrSeq] at hver
      | false =>
        simp only [verifyIrSeq, Bool.false_eq_true, ↓reduceIte] at hver
        exact ih true false hver
    | storeEnv off val =>
      unfold verifyIrSeq at hver
      by_cases hov : isOverlapEnvOff off = true
      · simp [hov] at hver
      · have hovf : isOverlapEnvOff off = false := Bool.eq_false_iff.mpr hov
        by_cases hz : (off == 0 && val == 0) = true
        · simp [hovf, hz] at hver
        · have hzf : (off == 0 && val == 0) = false := Bool.eq_false_iff.mpr hz
          simp only [hovf, hzf, Bool.false_eq_true, ↓reduceIte] at hver
          simp only [noClearZero, hzf, Bool.not_false, Bool.true_and]
          by_cases hdir : isDirectDeopt off val = true
          · simp only [hdir, ↓reduceIte] at hver
            cases mutSeen with
            | true => simp at hver
            | false => exact ih false true hver
          · have hdirf : isDirectDeopt off val = false := Bool.eq_false_iff.mpr hdir
            simp only [hdirf, Bool.false_eq_true, ↓reduceIte] at hver
            exact ih mutSeen pd hver
    | callHelper =>
      unfold verifyIrSeq at hver
      split at hver
      · simp at hver
      · exact ih (mutSeen || hm) (pd || hd) hver
    | checkDeopt =>
      exact ih mutSeen false hver

theorem execIrSeq_deopt_monotone (hRes : Nat × Bool) (ops : List IrOp) (m : Nat)
    (hnc : noClearZero ops = true) :
    (execIrSeq hRes m true ops).2 = true := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | pureOp => exact ih m hnc
    | mutExt => exact ih (m + 1) hnc
    | storeEnv off val =>
      simp only [noClearZero, Bool.and_eq_true, Bool.not_eq_true'] at hnc
      rcases hnc with ⟨hzf, hnc_r⟩
      unfold execIrSeq
      split
      · rfl
      · simp only [hzf, Bool.false_eq_true, ↓reduceIte]
        split
        · exact ih m hnc_r
        · exact ih m hnc_r
    | callHelper =>
      simp only [execIrSeq, Bool.true_or]
      exact ih (m + hRes.1) hnc
    | checkDeopt =>
      simp [execIrSeq]

theorem execIrSeq_helper_summary (ops : List IrOp) (m : Nat) (df : Bool) :
    (df = false → (execIrSeq (0, false) m df ops).2 = true → (fnSummary ops).1 = true) ∧
    ((execIrSeq (0, false) m df ops).1 > m → (fnSummary ops).2 = true) := by
  induction ops generalizing m df with
  | nil =>
    constructor
    · intro hdf h2; simp [execIrSeq, hdf] at h2
    · intro hlt; simp [execIrSeq] at hlt
  | cons op rest ih =>
    cases op with
    | pureOp =>
      simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, Bool.false_or]
      exact ih m df
    | mutExt =>
      simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, Bool.false_or, Bool.true_or]
      exact ⟨(ih (m + 1) df).1, fun _ => trivial⟩
    | storeEnv off val =>
      by_cases hdir : isDirectDeopt off val = true
      · simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, hdir, ↓reduceIte, Bool.or_true, Bool.true_or, Bool.false_or]
        exact ⟨fun _ _ => trivial, fun hlt => by omega⟩
      · have hdirf : isDirectDeopt off val = false := Bool.eq_false_iff.mpr hdir
        by_cases hz : (off == 0 && val == 0) = true
        · simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, hdirf, hz, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          have hrest := ih m false
          exact ⟨fun _ h2 => Bool.or_eq_true _ _ |>.mpr (Or.inr (hrest.1 rfl h2)), hrest.2⟩
        · have hzf : (off == 0 && val == 0) = false := Bool.eq_false_iff.mpr hz
          by_cases hov : isOverlapEnvOff off = true
          · simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, hdirf, hzf, hov, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or]
            exact ⟨fun _ _ => trivial, (ih m true).2⟩
          · have hovf : isOverlapEnvOff off = false := Bool.eq_false_iff.mpr hov
            simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, hdirf, hzf, hovf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
            exact ih m df
    | callHelper =>
      simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, Nat.add_zero, Bool.or_false, Bool.false_or]
      exact ih m df
    | checkDeopt =>
      cases df with
      | true =>
        simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, ↓reduceIte, Bool.false_or]
        exact ⟨fun h _ => by contradiction, fun hlt => by omega⟩
      | false =>
        simp only [execIrSeq, fnSummary, opIsDeopt, opIsMut, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact ⟨fun _ h2 => (ih m false).1 rfl h2, (ih m false).2⟩

theorem execIrSeq_verified_deopt_zero_muts (hd hm : Bool) (hRes : Nat × Bool)
    (hhd : hRes.2 = true → hd = true)
    (hhm : hRes.1 > 0 → hm = true)
    (hhz : hRes.2 = true → hRes.1 = 0)
    (ops : List IrOp) (mutSeen pendingDeopt df : Bool) (m : Nat)
    (hinv_m : mutSeen = false → m = 0)
    (hinv_d : df = true → pendingDeopt = true ∧ m = 0)
    (hver : verifyIrSeq hd hm mutSeen pendingDeopt ops = true)
    (hdeopt : (execIrSeq hRes m df ops).2 = true) :
    (execIrSeq hRes m df ops).1 = 0 := by
  induction ops generalizing mutSeen pendingDeopt df m with
  | nil =>
    simp only [execIrSeq] at hdeopt ⊢
    exact (hinv_d hdeopt).2
  | cons op rest ih =>
    cases op with
    | pureOp =>
      simp only [verifyIrSeq] at hver
      simp only [execIrSeq] at hdeopt ⊢
      exact ih mutSeen pendingDeopt df m hinv_m hinv_d hver hdeopt
    | mutExt =>
      cases pendingDeopt with
      | true => simp [verifyIrSeq] at hver
      | false =>
        have hdf : df = false := by
          cases df with
          | false => rfl
          | true => exact absurd (hinv_d rfl).1 (by decide)
        simp only [verifyIrSeq, Bool.false_eq_true, ↓reduceIte] at hver
        simp only [execIrSeq, hdf] at hdeopt ⊢
        exact ih true false false (m + 1) (by intro h; contradiction) (by intro h; contradiction) hver hdeopt
    | storeEnv off val =>
      by_cases hov : isOverlapEnvOff off = true
      · simp [verifyIrSeq, hov] at hver
      · have hovf : isOverlapEnvOff off = false := Bool.eq_false_iff.mpr hov
        by_cases hz : (off == 0 && val == 0) = true
        · simp [verifyIrSeq, hovf, hz] at hver
        · have hzf : (off == 0 && val == 0) = false := Bool.eq_false_iff.mpr hz
          by_cases hdir : isDirectDeopt off val = true
          · simp only [execIrSeq, hdir, ↓reduceIte] at hdeopt ⊢
            simp only [verifyIrSeq, hovf, hzf, hdir, Bool.false_eq_true, ↓reduceIte] at hver
            cases mutSeen with
            | true => simp at hver
            | false => exact hinv_m rfl
          · have hdirf : isDirectDeopt off val = false := Bool.eq_false_iff.mpr hdir
            simp only [verifyIrSeq, hovf, hzf, hdirf, Bool.false_eq_true, ↓reduceIte] at hver
            simp only [execIrSeq, hovf, hzf, hdirf, Bool.false_eq_true, ↓reduceIte] at hdeopt ⊢
            exact ih mutSeen pendingDeopt df m hinv_m hinv_d hver hdeopt
    | callHelper =>
      rcases hRes with ⟨hmN, hdB⟩
      simp only [verifyIrSeq] at hver
      by_cases hrej : ((mutSeen && hd) || (pendingDeopt && hm)) = true
      · simp [hrej] at hver
      · have hrejf : ((mutSeen && hd) || (pendingDeopt && hm)) = false := Bool.eq_false_iff.mpr hrej
        simp only [hrejf, Bool.false_eq_true, ↓reduceIte] at hver
        have hmhd : (mutSeen && hd) = false := by
          cases h1 : (mutSeen && hd) with
          | false => rfl
          | true => simp [h1] at hrejf
        have hphm : (pendingDeopt && hm) = false := by
          cases h2 : (pendingDeopt && hm) with
          | false => rfl
          | true => simp [h2] at hrejf
        simp only [execIrSeq] at hdeopt ⊢
        cases hdB with
        | true =>
          have hhd_t : hd = true := hhd rfl
          have hhn0 : hmN = 0 := hhz rfl
          subst hhn0
          have hmsf : mutSeen = false := by cases mutSeen <;> simp [hhd_t] at hmhd ⊢
          have hm0 : m = 0 := hinv_m hmsf
          have hver' : verifyIrSeq hd hm (false || hm) true rest = true := by
            have htmp := hver
            rw [hmsf] at htmp
            have hpd_t : (pendingDeopt || hd) = true := by rw [hhd_t]; simp
            rw [hpd_t] at htmp
            exact htmp
          simp only [hm0, Nat.add_zero, Bool.or_true] at hdeopt ⊢
          exact ih (false || hm) true true 0 (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) hver' hdeopt
        | false =>
          simp only [Bool.or_false] at hdeopt ⊢
          apply ih (mutSeen || hm) (pendingDeopt || hd) df (m + hmN)
          · intro hfalse
            have hms : mutSeen = false := by cases mutSeen <;> simp at hfalse ⊢
            have hhmf : hm = false := by cases hm <;> simp at hfalse ⊢
            have hm0 : m = 0 := hinv_m hms
            have hhn0 : hmN = 0 := by
              cases hmN with
              | zero => rfl
              | succ k =>
                have := hhm (Nat.succ_pos k)
                simp [hhmf] at this
            omega
          · intro hdft
            have hpd := hinv_d hdft
            have hhmf : hm = false := by cases hm <;> simp [hpd.1] at hphm ⊢
            have hhn0 : hmN = 0 := by
              cases hmN with
              | zero => rfl
              | succ k =>
                have := hhm (Nat.succ_pos k)
                simp [hhmf] at this
            exact ⟨by simp [hpd.1], by omega⟩
          · exact hver
          · exact hdeopt
    | checkDeopt =>
      cases df with
      | true =>
        simp only [execIrSeq, ↓reduceIte]
        exact (hinv_d rfl).2
      | false =>
        simp only [verifyIrSeq] at hver
        simp only [execIrSeq, Bool.false_eq_true, ↓reduceIte] at hdeopt ⊢
        exact ih mutSeen false false m hinv_m (by intro h; contradiction) hver hdeopt

theorem execIrSeq_no_deopt_eq_vm (hRes : Nat × Bool) (hMuts : Nat)
    (heq_h : hRes.2 = false → hRes.1 = hMuts)
    (ops : List IrOp) (m : Nat)
    (hnc : noClearZero ops = true)
    (hnd : (execIrSeq hRes m false ops).2 = false) :
    (execIrSeq hRes m false ops).1 = m + execVmSeq hMuts ops := by
  induction ops generalizing m with
  | nil => simp [execIrSeq, execVmSeq]
  | cons op rest ih =>
    cases op with
    | pureOp =>
      simp only [execIrSeq, execVmSeq] at hnd ⊢
      exact ih m hnc hnd
    | mutExt =>
      simp only [execIrSeq, execVmSeq] at hnd ⊢
      have := ih (m + 1) hnc hnd
      omega
    | storeEnv off val =>
      simp only [noClearZero, Bool.and_eq_true, Bool.not_eq_true'] at hnc
      rcases hnc with ⟨hzf, hnc_r⟩
      by_cases hdir : isDirectDeopt off val = true
      · simp [execIrSeq, hdir] at hnd
      · have hdirf : isDirectDeopt off val = false := Bool.eq_false_iff.mpr hdir
        by_cases hov : isOverlapEnvOff off = true
        · simp only [execIrSeq, hdirf, hzf, hov, Bool.false_eq_true, ↓reduceIte] at hnd
          have := execIrSeq_deopt_monotone hRes rest m hnc_r
          rw [this] at hnd
          contradiction
        · have hovf : isOverlapEnvOff off = false := Bool.eq_false_iff.mpr hov
          simp only [execIrSeq, execVmSeq, hdirf, hzf, hovf, Bool.false_eq_true, ↓reduceIte] at hnd ⊢
          exact ih m hnc_r hnd
    | callHelper =>
      rcases hRes with ⟨hmN, hdB⟩
      cases hdB with
      | true =>
        simp only [execIrSeq, Bool.false_or] at hnd
        have := execIrSeq_deopt_monotone (hmN, true) rest (m + hmN) hnc
        rw [this] at hnd
        contradiction
      | false =>
        have hhm : hmN = hMuts := heq_h rfl
        simp only [execIrSeq, execVmSeq, Bool.false_or] at hnd ⊢
        have := ih (m + hmN) hnc hnd
        omega
    | checkDeopt =>
      simp only [execIrSeq, execVmSeq, Bool.false_eq_true, ↓reduceIte] at hnd ⊢
      exact ih m hnc hnd

/-- Non-tautological interprocedural JIT soundness theorem over arbitrary instruction lists:
    for ANY verified `(caller, helper)` module (including explicit `checkDeopt` propagation,
    byte-range disjointness from `[0, 8)`, and no-erase of `env[0]`), JIT execution + deopt-to-entry
    VM replay commits the EXACT same number of observable external mutations as pure VM execution! -/
theorem jitDeoptBeforeMut_forbids_repeat (caller helper : List IrOp)
    (hok : verifyIrModule caller helper = true) :
    execModuleWithReplay caller helper = execVmOnly caller helper := by
  unfold verifyIrModule at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨hver_h, hver_c⟩
  have hnc_h := verifyIrSeq_implies_noClearZero false false false false helper hver_h
  have hnc_c := verifyIrSeq_implies_noClearZero (fnSummary helper).1 (fnSummary helper).2 false false caller hver_c
  have hsum := execIrSeq_helper_summary helper 0 false
  have hhz : (execIrSeq (0, false) 0 false helper).2 = true → (execIrSeq (0, false) 0 false helper).1 = 0 := fun hhd =>
    execIrSeq_verified_deopt_zero_muts false false (0, false)
      (fun h => by simp at h) (fun h => by omega) (fun h => by simp at h)
      helper false false false 0 (fun _ => rfl) (by intro h; contradiction) hver_h hhd
  have hheq : (execIrSeq (0, false) 0 false helper).2 = false → (execIrSeq (0, false) 0 false helper).1 = execVmSeq 0 helper := fun hnd => by
    have := execIrSeq_no_deopt_eq_vm (0, false) 0 (fun _ => rfl) helper 0 hnc_h hnd
    omega
  unfold execModuleWithReplay execVmOnly
  generalize hres_eq : execIrSeq (0, false) 0 false helper = hRes at hsum hhz hheq ⊢
  generalize hc_eq : execIrSeq hRes 0 false caller = cRes
  rcases cRes with ⟨jitMuts, deopted⟩
  cases deopted with
  | true =>
    have hjm0 : jitMuts = 0 := by
      have h0 := execIrSeq_verified_deopt_zero_muts (fnSummary helper).1 (fnSummary helper).2 hRes
        (hsum.1 rfl) hsum.2 hhz caller false false false 0 (fun _ => rfl) (by intro h; contradiction) hver_c (by rw [hc_eq])
      rw [hc_eq] at h0
      exact h0
    dsimp only
    rw [hc_eq]
    simp [hjm0]
  | false =>
    have hjm := execIrSeq_no_deopt_eq_vm hRes (execVmSeq 0 helper) hheq caller 0 hnc_c (by rw [hc_eq])
    rw [hc_eq] at hjm
    dsimp only
    rw [hc_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simpa using hjm

theorem jitDeoptBeforeMut_clean_prefix_ok :
    verifyIrModule [.pureOp, .callHelper, .checkDeopt, .mutExt] [.storeEnv 0 1] = true ∧
    execModuleWithReplay [.pureOp, .callHelper, .checkDeopt, .mutExt] [.storeEnv 0 1] =
      execVmOnly [.pureOp, .callHelper, .checkDeopt, .mutExt] [.storeEnv 0 1] := by
  decide

/-- Concrete P0-05 counterexample witness #1: caller commits `mutExt` then calls deopting helper ->
    verifier rejects (`false`), and unverified replay commits `2` mutations vs VM-only `1`! -/
theorem jitInterproc_rejects_p0_05_witness :
    verifyIrModule [.mutExt, .callHelper] [.storeEnv 0 1] = false ∧
    execModuleWithReplay [.mutExt, .callHelper] [.storeEnv 0 1] = 2 ∧
    execVmOnly [.mutExt, .callHelper] [.storeEnv 0 1] = 1 := by
  decide

/-- Concrete P0-05 counterexample witness #2 (R3 Finding #4): caller calls deopting helper then
    executes `mutExt` WITHOUT `checkDeopt` -> verifier rejects (`false`), and unverified replay
    commits `2` mutations vs VM-only `1`! -/
theorem jitUncheckedCallDeopt_counterexample :
    verifyIrModule [.callHelper, .mutExt] [.storeEnv 0 1] = false ∧
    execModuleWithReplay [.callHelper, .mutExt] [.storeEnv 0 1] = 2 ∧
    execVmOnly [.callHelper, .mutExt] [.storeEnv 0 1] = 1 := by
  decide

/-- Concrete P0-05 counterexample witness #3 (R3 Finding #1): overlapping store at `env + 1`
    after `mutExt` corrupts the 8-byte deopt flag `[0, 8)` -> verifier rejects (`false`), and
    unverified replay commits `2` mutations vs VM-only `1`! -/
theorem jitOverlapEnvStore_counterexample :
    verifyIrModule [.mutExt, .storeEnv 1 1] [] = false ∧
    execModuleWithReplay [.mutExt, .storeEnv 1 1] [] = 2 ∧
    execVmOnly [.mutExt, .storeEnv 1 1] [] = 1 := by
  decide

/-- Concrete P0-05 counterexample witness #4 (R4 Finding #4): caller calls deopting helper,
    erases `env[0] := 0`, checks `checkDeopt` (passes!), then commits `mutExt` and returns
    normally (`deoptFlag = false`) silently dropping the helper's deopt -> verifier rejects (`false`)! -/
theorem jitEraseDeoptFlag_counterexample :
    verifyIrModule [.callHelper, .storeEnv 0 0, .checkDeopt, .mutExt] [.storeEnv 0 1] = false ∧
    execIrSeq (execIrSeq (0, false) 0 false [.storeEnv 0 1]) 0 false
      [.callHelper, .storeEnv 0 0, .checkDeopt, .mutExt] = (1, false) := by
  decide

def smallInt48StoreGuarded (v : Int) : Bool :=
  decide (SMALL_INT_MIN ≤ v) && decide (v ≤ SMALL_INT_MAX)

theorem smallInt48StoreGuarded_no_trunc (v : Int)
    (hok : smallInt48StoreGuarded v = true) :
    decodeSmallIntLo (encodeSmallIntLo v) = v := by
  unfold smallInt48StoreGuarded at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact smallInt_roundtrip v hok.1 hok.2

theorem qsbrSegmentedTable_injective (segA slotA segB slotB : Nat)
    (ha : slotA < qsbrSlots) (hb : slotB < qsbrSlots)
    (heq : segA * qsbrSlots + slotA = segB * qsbrSlots + slotB) :
    segA = segB ∧ slotA = slotB := by
  unfold qsbrSlots at *
  constructor <;> omega

def bcHandlerBalanceAtReturn (tryDepth withDepth : Nat) : Bool :=
  decide (tryDepth = 0) && decide (withDepth = 0)

theorem bcHandlerBalance_return_clean (tryDepth withDepth : Nat)
    (hok : bcHandlerBalanceAtReturn tryDepth withDepth = true) :
    tryDepth = 0 ∧ withDepth = 0 := by
  unfold bcHandlerBalanceAtReturn at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok

/-- Concrete dictionary memory state modeling bucket 0 preservation & entry array capacity bounds
    (`runtime/containers.taut:py_dict_set` & `py_dict_set_move_st_tid`). -/
structure DictMemState where
  b0Live : Bool
  bucket0 : Int
  used : Nat
  ecap : Nat
  bcap : Nat
  entriesOob : Bool

inductive DictProbeRes where
  | found (entryIdx : Nat)
  | emptySlot (slot : Nat)
  | errSentinel

/-- Concrete entry-array memory write: attempting to store into `entries[idx]`
    sets `entriesOob := true` whenever `idx ≥ st.ecap`! -/
def writeEntryMem (st : DictMemState) (idx : Nat) (slot : Nat) : DictMemState :=
  let oob := decide (idx ≥ st.ecap)
  { st with
    used := if oob then st.used else idx + 1,
    bucket0 := if !oob && slot == 0 && !st.b0Live then (idx : Int) else st.bucket0,
    b0Live := if oob then st.b0Live else (st.b0Live || (slot == 0)),
    entriesOob := st.entriesOob || oob }

/-- Safe guarded insert matching `runtime/containers.taut:py_dict_set` & `py_dict_set_move_st_tid`:
    re-checks `slot < st.bcap && st.used < st.ecap` BEFORE writing `entries[st.used]`! -/
def applyDictInsert (st : DictMemState) (pr : DictProbeRes) : DictMemState :=
  match pr with
  | .errSentinel => st
  | .found _ => st
  | .emptySlot slot =>
    if slot < st.bcap && st.used < st.ecap then
      writeEntryMem st st.used slot
    else
      st

/-- Unchecked insert (without post-probe `used < ecap` revalidation) — drives `entriesOob = true`! -/
def applyDictInsertUnchecked (st : DictMemState) (pr : DictProbeRes) : DictMemState :=
  match pr with
  | .errSentinel => st
  | .found _ => st
  | .emptySlot slot =>
    writeEntryMem st st.used slot

theorem dictProbeWrite_safe (st : DictMemState) (pr : DictProbeRes)
    (hcap : st.used ≤ st.ecap) (hoob : st.entriesOob = false) :
    let st' := applyDictInsert st pr
    st'.used ≤ st'.ecap ∧
    st'.entriesOob = false ∧
    (st.b0Live = true → st'.bucket0 = st.bucket0) ∧
    (pr = .errSentinel → st' = st) := by
  cases pr with
  | errSentinel =>
    simp [applyDictInsert, hcap, hoob]
  | found idx =>
    simp [applyDictInsert, hcap, hoob]
  | emptySlot slot =>
    unfold applyDictInsert
    by_cases hok : (slot < st.bcap && st.used < st.ecap) = true
    · simp only [hok, ↓reduceIte, writeEntryMem]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hnoob : decide (st.used ≥ st.ecap) = false := decide_eq_false (by omega)
      simp only [hnoob, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hoob]
      refine ⟨by omega, trivial, ?_, fun h => by cases h⟩
      intro hb0
      simp [hb0]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hcap, hoob, fun _ => trivial, fun h => by cases h⟩

/-- Concrete OOB witness: writing at `used = ecap` without post-probe capacity revalidation sets
    `entriesOob = true`, whereas guarded `applyDictInsert` keeps `entriesOob = false`! -/
theorem dictProbeWrite_unchecked_oob_witness :
    let st : DictMemState := { b0Live := true, bucket0 := 7, used := 4, ecap := 4, bcap := 8, entriesOob := false }
    (applyDictInsertUnchecked st (.emptySlot 1)).entriesOob = true ∧
    (applyDictInsert st (.emptySlot 1)).entriesOob = false := by
  decide

def pyHashModulus : Int := 2 ^ 61 - 1

def pyHashNormalize (s : Int) : Int :=
  if s == -1 then -2 else s

/-- Exact CPython 3.14 signed integer hash matching `runtime/num_ops.taut:py_hash_i64`! -/
def pyHashIntSigned (n : Int) : Int :=
  let r : Int := (n.natAbs : Int) % pyHashModulus
  let signed : Int := if n < 0 then -r else r
  pyHashNormalize signed

/-- Exact CPython 3.14 signed dyadic float hash matching `runtime/num_ops.taut:py_hash_f64`
    for `±(m * 2^e)` (including negative values and `-1.0 → -2` sentinel normalization!). -/
def pyHashFloatSigned (neg : Bool) (m e : Nat) : Int :=
  let r : Int := (((m : Int) % pyHashModulus) * ((2 : Int) ^ (e % 61))) % pyHashModulus
  let signed : Int := if neg then -r else r
  pyHashNormalize signed

theorem mersenne61_pow2_mod : ((2 : Int) ^ 61) % pyHashModulus = 1 := by
  decide

theorem mersenne61_pow2_mul61 (q : Nat) :
    ((2 : Int) ^ (61 * q)) % pyHashModulus = 1 := by
  induction q with
  | zero => decide
  | succ k ih =>
    have h1 : 61 * (k + 1) = 61 * k + 61 := by omega
    rw [h1, Int.pow_add, Int.mul_emod, ih, mersenne61_pow2_mod]
    decide

theorem mersenne61_pow2_period (e : Nat) :
    ((2 : Int) ^ e) % pyHashModulus = ((2 : Int) ^ (e % 61)) % pyHashModulus := by
  have he : e = 61 * (e / 61) + e % 61 := (Nat.div_add_mod e 61).symm
  conv => lhs; rw [he]
  rw [Int.pow_add, Int.mul_emod, mersenne61_pow2_mul61, Int.one_mul, Int.emod_emod]

theorem pyHashNormalize_never_neg_one (s : Int) : pyHashNormalize s ≠ -1 := by
  unfold pyHashNormalize
  by_cases h : (s == -1) = true
  · simp [h]
  · have hne : s ≠ -1 := by
      intro heq
      apply h
      simp [heq]
    have hf : (s == -1) = false := Bool.eq_false_iff.mpr h
    simp [hf, hne]

theorem pyHashIntSigned_never_neg_one (n : Int) : pyHashIntSigned n ≠ -1 :=
  pyHashNormalize_never_neg_one _

theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 : Int) ^ e := by
  induction e with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

/-- Signed integer-vs-float hash agreement over `M61 = 2^61 - 1` for BOTH positive and negative
    dyadic values `±(m * 2^e)`, including `-0.0 == 0` and `-1 == -1.0 → -2`! -/
theorem pyHashIntFloat_signed_agree (neg : Bool) (m e : Nat) :
    let val : Int := if neg then -((m : Int) * (2 : Int) ^ e) else (m : Int) * (2 : Int) ^ e
    pyHashFloatSigned neg m e = pyHashIntSigned val ∧
    pyHashFloatSigned neg m e ≠ -1 := by
  have hmod : ((m : Int) * (2 : Int) ^ e) % pyHashModulus =
      (((m : Int) % pyHashModulus) * (2 : Int) ^ (e % 61)) % pyHashModulus := by
    calc ((m : Int) * (2 : Int) ^ e) % pyHashModulus
        = (((m : Int) % pyHashModulus) * (((2 : Int) ^ e) % pyHashModulus)) % pyHashModulus := Int.mul_emod ..
      _ = (((m : Int) % pyHashModulus) * (((2 : Int) ^ (e % 61)) % pyHashModulus)) % pyHashModulus := by
          rw [mersenne61_pow2_period e]
      _ = ((((m : Int) % pyHashModulus) % pyHashModulus) * (((2 : Int) ^ (e % 61)) % pyHashModulus)) % pyHashModulus := by
          rw [Int.emod_emod]
      _ = (((m : Int) % pyHashModulus) * (2 : Int) ^ (e % 61)) % pyHashModulus := (Int.mul_emod ..).symm
  have hpow_pos : (0 : Int) < (2 : Int) ^ e := pow2_pos_int e
  have hprod_nonneg : (0 : Int) ≤ (m : Int) * (2 : Int) ^ e :=
    Int.mul_nonneg (Int.natCast_nonneg m) (Int.le_of_lt hpow_pos)
  refine ⟨?_, pyHashNormalize_never_neg_one _⟩
  unfold pyHashFloatSigned pyHashIntSigned
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnotlt : ¬ ((m : Int) * (2 : Int) ^ e < 0) := by omega
    have habs : (((m : Int) * (2 : Int) ^ e).natAbs : Int) = (m : Int) * (2 : Int) ^ e :=
      Int.natAbs_of_nonneg hprod_nonneg
    simp only [hnotlt, ↓reduceIte, habs, hmod]
  | true =>
    simp only [↓reduceIte]
    by_cases hm0 : m = 0
    · subst hm0
      simp [pyHashNormalize]
    · have hm_pos : (0 : Int) < (m : Int) := by omega
      have hprod_pos : (0 : Int) < (m : Int) * (2 : Int) ^ e := Int.mul_pos hm_pos hpow_pos
      have hlt : -((m : Int) * (2 : Int) ^ e) < 0 := by omega
      have habs : ((-((m : Int) * (2 : Int) ^ e)).natAbs : Int) = (m : Int) * (2 : Int) ^ e := by
        rw [Int.natAbs_neg]
        exact Int.natAbs_of_nonneg hprod_nonneg
      simp only [hlt, ↓reduceIte, habs, hmod]

theorem pyHash_neg_one_normalized :
    pyHashIntSigned (-1) = -2 ∧ pyHashFloatSigned true 1 0 = -2 := by
  decide

theorem pyHashIntFloat_agree (m e : Nat) :
    pyHashFloatSigned false m e = pyHashIntSigned ((m : Int) * (2 : Int) ^ e) ∧
    pyHashFloatSigned false m e ≠ -1 :=
  pyHashIntFloat_signed_agree false m e

-- =========================================================================
-- 20b. Phase 5 Verified Python 3.14 Runtime, Numeric & Codec Invariants
-- =========================================================================

def recursionDepthAllowed (depth limit : Nat) : Bool :=
  decide (depth < limit)

theorem recursionDepthAllowed_bounded (depth limit : Nat)
    (hok : recursionDepthAllowed depth limit = true) :
    depth < limit := by
  unfold recursionDepthAllowed at hok
  exact of_decide_eq_true hok

theorem recursionDepthAllowed_rejects_at_limit (depth limit : Nat)
    (hge : depth ≥ limit) :
    recursionDepthAllowed depth limit = false := by
  unfold recursionDepthAllowed
  exact decide_eq_false (by omega)

def richcmpReflect (op : Nat) : Nat :=
  if op = 0 then 4
  else if op = 1 then 5
  else if op = 2 then 2
  else if op = 3 then 3
  else if op = 4 then 0
  else 1

theorem richcmpReflect_involutive (op : Nat) (h : op ≤ 5) :
    richcmpReflect (richcmpReflect op) = op := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem richcmpReflect_in_bounds (op : Nat) (h : op ≤ 5) :
    richcmpReflect op ≤ 5 := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def ieee754HexExp (expBits : Nat) : Int :=
  if expBits = 0 then -1022 else (expBits : Int) - 1023

theorem ieee754HexExp_bounds (expBits : Nat) (h : expBits ≤ 2046) :
    -1022 ≤ ieee754HexExp expBits ∧ ieee754HexExp expBits ≤ 1023 := by
  unfold ieee754HexExp
  split <;> omega

theorem ieee754HexExp_normal_injective (e1 e2 : Nat)
    (h1 : 1 ≤ e1) (h2 : 1 ≤ e2)
    (heq : ieee754HexExp e1 = ieee754HexExp e2) :
    e1 = e2 := by
  unfold ieee754HexExp at heq
  have hn1 : e1 ≠ 0 := by omega
  have hn2 : e2 ≠ 0 := by omega
  simp [hn1, hn2] at heq
  omega

def iterRemainingLen (total pos : Nat) : Nat :=
  if pos ≥ total then 0 else total - pos

theorem iterRemainingLen_monotone (total pos : Nat) (hlt : pos < total) :
    iterRemainingLen total (pos + 1) < iterRemainingLen total pos ∧
    iterRemainingLen total pos ≤ total := by
  unfold iterRemainingLen
  split <;> split <;> omega

theorem iterRemainingLen_exhausted_zero (total pos : Nat) (hge : pos ≥ total) :
    iterRemainingLen total pos = 0 := by
  unfold iterRemainingLen
  simp [hge]

def structOffsetInBounds (bufLen : Nat) (offset : Int) (itemSize : Nat) : Bool :=
  if offset < 0 || offset > (bufLen : Int) then false
  else decide ((itemSize : Int) ≤ (bufLen : Int) - offset)

theorem structOffsetInBounds_no_overflow (bufLen itemSize : Nat) (offset : Int)
    (hok : structOffsetInBounds bufLen offset itemSize = true) :
    0 ≤ offset ∧ offset ≤ (bufLen : Int) ∧ offset + (itemSize : Int) ≤ (bufLen : Int) := by
  unfold structOffsetInBounds at hok
  split at hok
  · contradiction
  · rename_i hcond
    have h1 : ¬ (offset < 0) ∧ ¬ (offset > (bufLen : Int)) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
      exact hcond
    have h2 : (itemSize : Int) ≤ (bufLen : Int) - offset := of_decide_eq_true hok
    omega

theorem structOffsetInBounds_rejects_huge_offset (bufLen itemSize : Nat) (offset : Int)
    (hbig : offset > (bufLen : Int)) :
    structOffsetInBounds bufLen offset itemSize = false := by
  unfold structOffsetInBounds
  have hcond : (offset < 0 || offset > (bufLen : Int)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hbig
  simp [hcond]

def b64EncodedLen (n : Nat) : Nat :=
  ((n + 2) / 3) * 4

theorem b64EncodedLen_exact (n : Nat) :
    b64EncodedLen n = ((n + 2) / 3) * 4 ∧
    b64EncodedLen n % 4 = 0 ∧
    n ≤ b64EncodedLen n ∧
    3 * (b64EncodedLen n / 4) < n + 3 := by
  unfold b64EncodedLen
  omega

theorem b64EncodedLen_rejects_plus4_bug (n : Nat) :
    b64EncodedLen n ≠ ((n + 2) / 3) * 4 + 4 := by
  unfold b64EncodedLen
  omega

theorem b64EncodedLen_monotone (a b : Nat) (h : a ≤ b) :
    b64EncodedLen a ≤ b64EncodedLen b := by
  unfold b64EncodedLen
  have hdiv : (a + 2) / 3 ≤ (b + 2) / 3 := Nat.div_le_div_right (by omega)
  omega

def mangleEligible (nameLen : Nat) (startsDunder endsDunder : Bool) : Bool :=
  decide (nameLen ≥ 3) && startsDunder && !endsDunder

theorem mangleEligible_excludes_dunder (nameLen : Nat) (startsDunder : Bool) :
    mangleEligible nameLen startsDunder true = false := by
  unfold mangleEligible
  simp

theorem mangleEligible_requires_prefix (nameLen : Nat) (startsDunder endsDunder : Bool)
    (hok : mangleEligible nameLen startsDunder endsDunder = true) :
    nameLen ≥ 3 ∧ startsDunder = true ∧ endsDunder = false := by
  unfold mangleEligible at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  exact ⟨hok.1.1, hok.1.2, hok.2⟩

/-- Lossless full-width 64-bit version projection matching `runtime/iter_ops.taut` & `runtime/builtins.taut` (DEF-232). -/
def iterVersionProj (v : Int) : Int := v

/-- Legacy buggy 30-bit mask projection (`v & 0x3FFFFFFF`) retained strictly as a negative-control witness. -/
def iterVersionProjTrunc30 (v : Int) : Int := v % 1073741824

def iterVersionValid (expectedVer currentVer : Int) : Bool :=
  decide (expectedVer = currentVer)

theorem iterVersionProj_injective (v1 v2 : Int)
    (heq : iterVersionProj v1 = iterVersionProj v2) :
    v1 = v2 := by
  unfold iterVersionProj at heq
  exact heq

theorem iterVersionValid_exact (expectedVer currentVer : Int) :
    iterVersionValid expectedVer currentVer = true ↔ expectedVer = currentVer := by
  unfold iterVersionValid
  simp

theorem iterVersionValid_rejects_mutated (expectedVer currentVer : Int)
    (hmut : expectedVer ≠ currentVer) :
    iterVersionValid expectedVer currentVer = false := by
  unfold iterVersionValid
  exact decide_eq_false hmut

theorem iterVersionValid_full64_sound (v1 v2 : Int) :
    iterVersionValid (iterVersionProj v1) (iterVersionProj v2) = true ↔ v1 = v2 := by
  unfold iterVersionProj iterVersionValid
  simp

/-- Negative-control collision witness (DEF-232): full-width `iterVersionValid` rejects `0` vs `2^30`,
    whereas the retired 30-bit `& 0x3FFFFFFF` truncation aliased `0` and `1073741824` to the same value `0`. -/
theorem iterVersionValid_no_2pow30_collision :
    iterVersionValid 0 1073741824 = false ∧
    (0 : Int) ≠ 1073741824 ∧
    iterVersionProjTrunc30 0 = iterVersionProjTrunc30 1073741824 := by
  decide

def errnoOserrorSubclass (errNo : Int) : Nat :=
  if errNo = 2 then 1
  else if errNo = 17 then 2
  else if errNo = 21 then 3
  else if errNo = 20 then 4
  else if errNo = 1 || errNo = 13 then 5
  else if errNo = 11 || errNo = 35 || errNo = 36 || errNo = 37 || errNo = 114 || errNo = 115 then 6
  else if errNo = 60 || errNo = 110 then 7
  else if errNo = 32 || errNo = 58 || errNo = 108 then 8
  else if errNo = 61 || errNo = 111 then 9
  else if errNo = 54 || errNo = 104 then 10
  else if errNo = 53 || errNo = 103 then 11
  else if errNo = 10 then 12
  else if errNo = 4 then 13
  else if errNo = 3 then 14
  else 0

private theorem ite_le_14 {p : Prop} [Decidable p] {a b : Nat} (ha : a ≤ 14) (hb : b ≤ 14) :
    (if p then a else b) ≤ 14 := by
  split <;> assumption

theorem errnoOserrorSubclass_bounded (errNo : Int) :
    errnoOserrorSubclass errNo ≤ 14 := by
  unfold errnoOserrorSubclass
  repeat (apply ite_le_14; decide)
  decide

theorem errnoOserrorSubclass_enoent_canonical :
    errnoOserrorSubclass 2 = 1 ∧ errnoOserrorSubclass 17 = 2 ∧ errnoOserrorSubclass 21 = 3 ∧
    errnoOserrorSubclass 37 = 6 ∧ errnoOserrorSubclass 114 = 6 := by
  decide

def weakrefDerefState (targetPtr : Int) (targetRc : Int) : Nat :=
  if targetPtr ≠ 0 && targetRc > 0 then 1 else 0

theorem weakrefDerefState_sound (targetPtr targetRc : Int) :
    (weakrefDerefState targetPtr targetRc = 0 ∨ weakrefDerefState targetPtr targetRc = 1) ∧
    (weakrefDerefState targetPtr targetRc = 1 ↔ targetPtr ≠ 0 ∧ targetRc > 0) := by
  unfold weakrefDerefState
  by_cases h : (targetPtr ≠ 0 && targetRc > 0) = true
  · simp only [h, ↓reduceIte, or_true, true_and]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ => h, fun _ => trivial⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte, true_or, true_and]
    constructor
    · intro h01; cases h01
    · intro ⟨hptr, hrc⟩
      exfalso
      apply h
      simp [hptr, hrc]

theorem weakrefDerefState_dead_fails_closed (targetPtr targetRc : Int)
    (hdead : targetPtr = 0 ∨ targetRc ≤ 0) :
    weakrefDerefState targetPtr targetRc = 0 := by
  unfold weakrefDerefState
  cases hdead with
  | inl hp => simp [hp]
  | inr hr =>
    have hgt : decide (targetRc > 0) = false := decide_eq_false (by omega)
    simp [hgt]

def byteInRange (v : Int) : Nat :=
  if v ≥ 0 && v ≤ 255 then 1 else 0

theorem byteInRange_exact (v : Int) :
    (byteInRange v = 0 ∨ byteInRange v = 1) ∧
    (byteInRange v = 1 ↔ 0 ≤ v ∧ v ≤ 255) := by
  unfold byteInRange
  by_cases h : (v ≥ 0 && v ≤ 255) = true
  · simp only [h, ↓reduceIte, or_true, true_and]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ => h, fun _ => trivial⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte, true_or, true_and]
    constructor
    · intro h01; cases h01
    · intro ⟨hlo, hhi⟩
      exfalso
      apply h
      simp [hlo, hhi]

theorem byteInRange_rejects_oob (v : Int) (hoob : v < 0 ∨ v > 255) :
    byteInRange v = 0 := by
  unfold byteInRange
  cases hoob with
  | inl hlo =>
    have hge : decide (v ≥ 0) = false := decide_eq_false (by omega)
    simp [hge]
  | inr hhi =>
    have hle : decide (v ≤ 255) = false := decide_eq_false (by omega)
    simp [hle]

def packPos (line col1 endCol1 : Nat) : Nat :=
  line + col1 * 16777216 + endCol1 * 8796093022208

theorem packPos_roundtrip (line col1 endCol1 : Nat)
    (hl : line < 16777216) (hc : col1 < 524288) (_he : endCol1 < 524288) :
    packPos line col1 endCol1 % 16777216 = line ∧
    (packPos line col1 endCol1 / 16777216) % 524288 = col1 ∧
    packPos line col1 endCol1 / 8796093022208 = endCol1 := by
  unfold packPos
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem packPos_bounded_62bit (line col1 endCol1 : Nat)
    (hl : line < 16777216) (hc : col1 < 524288) (he : endCol1 < 524288) :
    packPos line col1 endCol1 < 4611686018427387904 := by
  unfold packPos
  omega

def genReentryAllowed (state : Nat) : Int :=
  if state = 2 then 0 else if state = 3 then -1 else 1

theorem genReentryAllowed_sound (state : Nat) (hs : state ≤ 3) :
    (genReentryAllowed state = -1 ∨ genReentryAllowed state = 0 ∨ genReentryAllowed state = 1) ∧
    (state = 2 → genReentryAllowed state = 0) ∧
    (state = 3 → genReentryAllowed state = -1) ∧
    ((state = 0 ∨ state = 1) → genReentryAllowed state = 1) := by
  unfold genReentryAllowed
  refine ⟨?_, ?_, ?_, ?_⟩
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · intro h; subst h; decide
  · intro h; subst h; decide
  · intro h; rcases h with rfl | rfl <;> decide

theorem genReentryAllowed_rejects_running :
    genReentryAllowed 2 = 0 := by
  decide

def memviewIsCContiguous (itemsize : Nat) (stride : Int) (n : Nat) : Nat :=
  if n ≤ 1 ∨ stride = (itemsize : Int) then 1 else 0

theorem memviewIsCContiguous_exact (itemsize : Nat) (stride : Int) (n : Nat) :
    (memviewIsCContiguous itemsize stride n = 0 ∨ memviewIsCContiguous itemsize stride n = 1) ∧
    (memviewIsCContiguous itemsize stride n = 1 ↔ n ≤ 1 ∨ stride = (itemsize : Int)) := by
  unfold memviewIsCContiguous
  by_cases h : n ≤ 1 ∨ stride = (itemsize : Int)
  · simp [h]
  · simp [h]

theorem memviewIsCContiguous_rejects_strided (itemsize : Nat) (stride : Int) (n : Nat)
    (hn : n > 1) (hs : stride ≠ (itemsize : Int)) :
    memviewIsCContiguous itemsize stride n = 0 := by
  unfold memviewIsCContiguous
  have h : ¬ (n ≤ 1 ∨ stride = (itemsize : Int)) := by
    intro hc
    rcases hc with hle | heq
    · omega
    · exact hs heq
  simp [h]

def lenSsizeClassify (isNeg exceedsSsize : Nat) : Int :=
  if isNeg ≠ 0 then -1 else if exceedsSsize ≠ 0 then -2 else 1

theorem lenSsizeClassify_exact (isNeg exceedsSsize : Nat)
    (hn : isNeg ≤ 1) (he : exceedsSsize ≤ 1) :
    (lenSsizeClassify isNeg exceedsSsize = -1 ∨
     lenSsizeClassify isNeg exceedsSsize = -2 ∨
     lenSsizeClassify isNeg exceedsSsize = 1) ∧
    (isNeg = 1 → lenSsizeClassify isNeg exceedsSsize = -1) ∧
    (isNeg = 0 ∧ exceedsSsize = 1 → lenSsizeClassify isNeg exceedsSsize = -2) ∧
    (isNeg = 0 ∧ exceedsSsize = 0 → lenSsizeClassify isNeg exceedsSsize = 1) ∧
    (lenSsizeClassify isNeg exceedsSsize = 1 → isNeg = 0 ∧ exceedsSsize = 0) := by
  unfold lenSsizeClassify
  have hn' : isNeg = 0 ∨ isNeg = 1 := by omega
  have he' : exceedsSsize = 0 ∨ exceedsSsize = 1 := by omega
  rcases hn' with rfl | rfl <;> rcases he' with rfl | rfl <;> decide

theorem lenSsizeClassify_neg_priority (exceedsSsize : Nat) :
    lenSsizeClassify 1 exceedsSsize = -1 := by
  unfold lenSsizeClassify
  simp

-- =========================================================================
-- 20b. Phase 4.2b Single-Authority Comparison, Coercion & JIT Lowering Proofs
-- =========================================================================

def F64_EXACT_INT_MAX : Int := 9007199254740992  -- 2^53

def cmpToRichcmp (cop : Nat) : Int :=
  if cop == 3 then 0
  else if cop == 4 then 1
  else if cop == 1 then 2
  else if cop == 2 then 3
  else if cop == 5 then 4
  else if cop == 6 then 5
  else -1

theorem cmpToRichcmp_bijective (cop : Nat) (h1 : 1 ≤ cop) (h2 : cop ≤ 10) :
    (cop ≤ 6 → 0 ≤ cmpToRichcmp cop ∧ cmpToRichcmp cop ≤ 5) ∧
    (cop > 6 → cmpToRichcmp cop = -1) ∧
    (∀ cop2 : Nat, 1 ≤ cop2 → cop2 ≤ 6 → cop ≤ 6 →
      cmpToRichcmp cop = cmpToRichcmp cop2 → cop = cop2) := by
  have hc : cop = 1 ∨ cop = 2 ∨ cop = 3 ∨ cop = 4 ∨ cop = 5 ∨
            cop = 6 ∨ cop = 7 ∨ cop = 8 ∨ cop = 9 ∨ cop = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, ?_⟩
    intro cop2 h2a h2b _ heq
    have hc2 : cop2 = 1 ∨ cop2 = 2 ∨ cop2 = 3 ∨ cop2 = 4 ∨ cop2 = 5 ∨ cop2 = 6 := by omega
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp [cmpToRichcmp] at heq)

def intExactInF64 (n : Int) : Nat :=
  if n ≥ -F64_EXACT_INT_MAX && n ≤ F64_EXACT_INT_MAX then 1 else 0

theorem intExactInF64_exact (n : Int) :
    intExactInF64 n = 1 ↔ (-9007199254740992 ≤ n ∧ n ≤ 9007199254740992) := by
  unfold intExactInF64 F64_EXACT_INT_MAX
  by_cases h : -9007199254740992 ≤ n ∧ n ≤ 9007199254740992
  · simp [h]
  · simp [h]

theorem intExactInF64_rejects_2pow53_plus_1 :
    intExactInF64 9007199254740993 = 0 ∧ intExactInF64 (-9007199254740993) = 0 := by
  decide

/-- Exact two's-complement 64-bit unsigned range-check identity used by `emit_guard_int_exact_f64`:
    for all signed 64-bit `n ∈ [-2^63, 2^63)`, `(n + 2^53) mod 2^64 < 2^54 + 1 ↔ |n| ≤ 2^53`. -/
theorem intExactInF64_unsigned_trick (n : Int)
    (hlo : -9223372036854775808 ≤ n) (hhi : n < 9223372036854775808) :
    ((n + 9007199254740992) % 18446744073709551616 < 18014398509481985) ↔
    (-9007199254740992 ≤ n ∧ n ≤ 9007199254740992) := by
  omega

/-- IEEE-754 binary64 integer rounding projection on the `[0, 2^54]` boundary:
    exact identity on `|n| ≤ 2^53`; rounds to even multiple of 2 on `2^53 < |n| ≤ 2^54`. -/
def f64RoundInt (n : Int) : Int :=
  if -9007199254740992 ≤ n ∧ n ≤ 9007199254740992 then n
  else if n > 9007199254740992 then
    if n % 2 == 0 then n
    else if ((n - 1) / 2) % 2 == 0 then n - 1 else n + 1
  else
    if n % 2 == 0 then n
    else if ((n + 1) / 2) % 2 == 0 then n + 1 else n - 1

theorem f64RoundInt_injective_on_exact (a b : Int)
    (ha : intExactInF64 a = 1) (hb : intExactInF64 b = 1)
    (heq : f64RoundInt a = f64RoundInt b) : a = b := by
  rw [intExactInF64_exact] at ha hb
  unfold f64RoundInt at heq
  simp [ha, hb] at heq
  exact heq

theorem f64RoundInt_collides_above_2pow53 :
    f64RoundInt 9007199254740992 = f64RoundInt 9007199254740993 := by
  decide

def jitJtyIsNumeric (jty : Nat) : Nat :=
  if jty == 1 || jty == 2 || jty == 17 then 1 else 0

theorem jitJtyIsNumeric_exact (jty : Nat) :
    jitJtyIsNumeric jty = 1 ↔ (jty = 1 ∨ jty = 2 ∨ jty = 17) := by
  unfold jitJtyIsNumeric
  by_cases h1 : jty = 1
  · subst h1; decide
  · by_cases h2 : jty = 2
    · subst h2; decide
    · by_cases h17 : jty = 17
      · subst h17; decide
      · simp [h1, h2, h17]

theorem jitJtyIsNumeric_rejects_none_pyval_containers (jty : Nat)
    (h : jty = 0 ∨ (3 ≤ jty ∧ jty ≤ 16)) :
    jitJtyIsNumeric jty = 0 := by
  unfold jitJtyIsNumeric
  have hne : jty ≠ 1 ∧ jty ≠ 2 ∧ jty ≠ 17 := by omega
  simp [hne.1, hne.2.1, hne.2.2]

def jitCmpPlan (cop lhsJty rhsJty : Nat) : Nat :=
  if cop < 1 || cop > 6 then 0
  else if jitJtyIsNumeric lhsJty == 0 || jitJtyIsNumeric rhsJty == 0 then 0
  else if lhsJty == 2 && rhsJty == 2 then 2
  else if lhsJty != 2 && rhsJty == 2 then 3
  else if lhsJty == 2 && rhsJty != 2 then 4
  else 1

theorem jitCmpPlan_sound (cop lhsJty rhsJty : Nat) :
    jitCmpPlan cop lhsJty rhsJty ≤ 4 ∧
    (jitCmpPlan cop lhsJty rhsJty ≠ 0 →
      1 ≤ cop ∧ cop ≤ 6 ∧ jitJtyIsNumeric lhsJty = 1 ∧ jitJtyIsNumeric rhsJty = 1) ∧
    ((lhsJty = 16 ∨ rhsJty = 16 ∨ lhsJty = 15 ∨ rhsJty = 15 ∨
      lhsJty = 0 ∨ rhsJty = 0 ∨ (3 ≤ lhsJty ∧ lhsJty ≤ 14) ∨ (3 ≤ rhsJty ∧ rhsJty ≤ 14)) →
      jitCmpPlan cop lhsJty rhsJty = 0) := by
  unfold jitCmpPlan jitJtyIsNumeric
  refine ⟨?_, ?_, ?_⟩
  · repeat (split <;> try omega)
  · intro hne
    by_cases hcop : 1 ≤ cop ∧ cop ≤ 6
    · by_cases hl : lhsJty = 1 ∨ lhsJty = 2 ∨ lhsJty = 17
      · by_cases hr : rhsJty = 1 ∨ rhsJty = 2 ∨ rhsJty = 17
        · refine ⟨hcop.1, hcop.2, ?_, ?_⟩
          · rcases hl with rfl | rfl | rfl <;> decide
          · rcases hr with rfl | rfl | rfl <;> decide
        · have hne_r : rhsJty ≠ 1 ∧ rhsJty ≠ 2 ∧ rhsJty ≠ 17 := by omega
          simp [hne_r.1, hne_r.2.1, hne_r.2.2] at hne
      · have hne_l : lhsJty ≠ 1 ∧ lhsJty ≠ 2 ∧ lhsJty ≠ 17 := by omega
        simp [hne_l.1, hne_l.2.1, hne_l.2.2] at hne
    · have hbad : cop < 1 ∨ cop > 6 := by omega
      rcases hbad with hlt | hgt
      · have h0 : cop = 0 := by omega
        subst h0; simp at hne
      · simp [hgt] at hne
  · intro hdisj
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h3, h14⟩ | ⟨h3, h14⟩
    all_goals
      try (simp; done)
    · have hne : lhsJty ≠ 1 ∧ lhsJty ≠ 2 ∧ lhsJty ≠ 17 := by omega
      simp [hne.1, hne.2.1, hne.2.2]
    · have hne : rhsJty ≠ 1 ∧ rhsJty ≠ 2 ∧ rhsJty ≠ 17 := by omega
      simp [hne.1, hne.2.1, hne.2.2]

def jitFcmpPred (cop : Nat) : Nat :=
  if cop == 1 || cop == 2 then 0
  else if cop == 3 then 2
  else if cop == 4 then 3
  else if cop == 5 then 4
  else 5

def jitFcmpInvert (cop : Nat) : Nat :=
  if cop == 2 then 1 else 0

theorem jitFcmpPred_never_one (cop : Nat) (h1 : 1 ≤ cop) (h2 : cop ≤ 6) :
    jitFcmpPred cop ≤ 5 ∧ jitFcmpPred cop ≠ 1 := by
  have hc : cop = 1 ∨ cop = 2 ∨ cop = 3 ∨ cop = 4 ∨ cop = 5 ∨ cop = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact IEEE-754 ordered/unordered float model (`nan` vs ordered exact values). -/
inductive F64Val where
  | nan : F64Val
  | fin : Int → F64Val
  deriving DecidableEq

/-- Kova hardware ordered `FCMP` semantics (`0=OEQ, 1=ONE, 2=OLT, 3=OLE, 4=OGT, 5=OGE`).
    Every ordered predicate evaluates to `false` if either operand is `nan`. -/
def evalOrderedFcmp (pred : Nat) (a b : F64Val) : Bool :=
  match a, b with
  | .nan, _ => false
  | _, .nan => false
  | .fin x, .fin y =>
    if pred == 0 then decide (x = y)
    else if pred == 1 then decide (x ≠ y)
    else if pred == 2 then decide (x < y)
    else if pred == 3 then decide (x ≤ y)
    else if pred == 4 then decide (x > y)
    else decide (x ≥ y)

/-- Canonical Python 3.14 / VM float comparison semantics (`1=EQ..6=GE`):
    `NaN != x` and `NaN != NaN` are `true`; all other comparisons with `NaN` are `false`. -/
def evalPyFloatCmp (cop : Nat) (a b : F64Val) : Bool :=
  match a, b with
  | .nan, _ => cop == 2
  | _, .nan => cop == 2
  | .fin x, .fin y =>
    if cop == 1 then decide (x = y)
    else if cop == 2 then decide (x ≠ y)
    else if cop == 3 then decide (x < y)
    else if cop == 4 then decide (x ≤ y)
    else if cop == 5 then decide (x > y)
    else decide (x ≥ y)

def evalJitLoweredFcmp (cop : Nat) (a b : F64Val) : Bool :=
  let raw := evalOrderedFcmp (jitFcmpPred cop) a b
  if jitFcmpInvert cop == 1 then !raw else raw

theorem jitFcmp_matches_python_ieee754 (cop : Nat) (h1 : 1 ≤ cop) (h2 : cop ≤ 6) (a b : F64Val) :
    evalJitLoweredFcmp cop a b = evalPyFloatCmp cop a b := by
  have hc : cop = 1 ∨ cop = 2 ∨ cop = 3 ∨ cop = 4 ∨ cop = 5 ∨ cop = 6 := by omega
  cases a with
  | nan =>
    cases b with
    | nan => rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    | fin y => rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | fin x =>
    cases b with
    | nan => rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    | fin y =>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        unfold evalJitLoweredFcmp jitFcmpPred jitFcmpInvert evalOrderedFcmp evalPyFloatCmp
        simp

theorem jitFcmp_nan_eq_false_ne_true :
    evalJitLoweredFcmp 1 .nan .nan = false ∧
    evalJitLoweredFcmp 2 .nan .nan = true ∧
    evalJitLoweredFcmp 2 (.fin 0) .nan = true ∧
    evalJitLoweredFcmp 3 .nan (.fin 0) = false := by
  decide

/-- Negative control: raw Kova `FCMP_ONE (1)` silently violates Python `NaN != NaN == True`! -/
theorem fcmpOne_violates_python_nan_ne :
    evalOrderedFcmp 1 .nan .nan = false ∧ evalPyFloatCmp 2 .nan .nan = true := by
  decide

def jitIcmpPred (cop : Nat) : Nat := cop - 1

def evalSignedIcmp (pred : Nat) (x y : Int) : Bool :=
  if pred == 0 then decide (x = y)
  else if pred == 1 then decide (x ≠ y)
  else if pred == 2 then decide (x < y)
  else if pred == 3 then decide (x ≤ y)
  else if pred == 4 then decide (x > y)
  else decide (x ≥ y)

theorem jitIcmpPred_exact (cop : Nat) (h1 : 1 ≤ cop) (h2 : cop ≤ 6) (x y : Int) :
    jitIcmpPred cop ≤ 5 ∧
    evalSignedIcmp (jitIcmpPred cop) x y = evalPyFloatCmp cop (.fin x) (.fin y) := by
  have hc : cop = 1 ∨ cop = 2 ∨ cop = 3 ∨ cop = 4 ∨ cop = 5 ∨ cop = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold jitIcmpPred evalSignedIcmp evalPyFloatCmp
    simp

def jitTruthyPlan (jty : Nat) : Nat :=
  if jty == 1 || jty == 17 then 1
  else if jty == 2 then 2
  else if jty == 16 then 3
  else 0

theorem jitTruthyPlan_sound (jty : Nat) :
    jitTruthyPlan jty ≤ 3 ∧
    (jitTruthyPlan jty = 1 ↔ (jty = 1 ∨ jty = 17)) ∧
    (jitTruthyPlan jty = 2 ↔ jty = 2) ∧
    (jitTruthyPlan jty = 3 ↔ jty = 16) ∧
    ((jty = 0 ∨ (3 ≤ jty ∧ jty ≤ 15)) → jitTruthyPlan jty = 0) := by
  unfold jitTruthyPlan
  by_cases h1 : jty = 1
  · subst h1; decide
  · by_cases h17 : jty = 17
    · subst h17; decide
    · by_cases h2 : jty = 2
      · subst h2; decide
      · by_cases h16 : jty = 16
        · subst h16; decide
        · refine ⟨by simp [h1, h17, h2, h16], ?_, ?_, ?_, ?_⟩
          · simp [h1, h17, h2, h16]
          · simp [h1, h17, h2, h16]
          · simp [h1, h17, h2, h16]
          · intro _; simp [h1, h17, h2, h16]

def pyFloatTruthy (a : F64Val) : Bool :=
  match a with
  | .nan => true
  | .fin x => decide (x ≠ 0)

theorem jitTruthyFloat_matches_python_ieee754 (a : F64Val) :
    !(evalOrderedFcmp 0 a (.fin 0)) = pyFloatTruthy a := by
  cases a with
  | nan => decide
  | fin x =>
    unfold evalOrderedFcmp pyFloatTruthy
    simp

/-- Negative control: raw Kova `FCMP_ONE(NaN, 0.0)` silently violates Python `bool(NaN) == True`! -/
theorem fcmpOne_violates_python_nan_truthy :
    evalOrderedFcmp 1 .nan (.fin 0) = false ∧ pyFloatTruthy .nan = true := by
  decide

-- =========================================================================
-- 20b. Phase 4.3 Pre-Mutation 2D Affine Index Bounds & No-Overflow Soundness
-- =========================================================================

def jitAffine2dBoundsSafe (nRows nCols stride bufLen : Nat) : Bool :=
  decide (nRows = 0 ∨ nCols = 0) || (decide (nCols ≤ stride) && decide (nRows * stride ≤ bufLen))

theorem jitAffine2dBoundsSafe_elem_safe (nRows nCols stride bufLen i j : Nat)
    (hok : jitAffine2dBoundsSafe nRows nCols stride bufLen = true)
    (hi : i < nRows) (hj : j < nCols) :
    i * stride + j < bufLen := by
  unfold jitAffine2dBoundsSafe at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with hemp | ⟨hcs, hprod⟩
  · omega
  · have hstep : (i + 1) * stride ≤ nRows * stride := Nat.mul_le_mul_right stride hi
    have hmul : i * stride + stride = (i + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem jitAffine2dBoundsSafe_no_i64_overflow (nRows stride : Nat)
    (hr : nRows ≤ 1073741824) (hs : stride ≤ 1073741824) :
    nRows * stride ≤ 1152921504606846976 := by
  have h1 : nRows * stride ≤ 1073741824 * stride := Nat.mul_le_mul_right stride hr
  have h2 : 1073741824 * stride ≤ 1073741824 * 1073741824 := Nat.mul_le_mul_left 1073741824 hs
  omega

theorem jitAffine2dBoundsSafe_rejects_short_buf (nRows nCols stride bufLen : Nat)
    (hr : 0 < nRows) (hc : 0 < nCols) (hshort : nRows * stride > bufLen) :
    jitAffine2dBoundsSafe nRows nCols stride bufLen = false := by
  unfold jitAffine2dBoundsSafe
  have h1 : decide (nRows = 0 ∨ nCols = 0) = false := decide_eq_false (by omega)
  have h2 : decide (nRows * stride ≤ bufLen) = false := decide_eq_false (by omega)
  simp [h1, h2]

theorem jitAffine2dBoundsSafe_rejects_col_gt_stride (nRows nCols stride bufLen : Nat)
    (hr : 0 < nRows) (hc : 0 < nCols) (hgt : nCols > stride) :
    jitAffine2dBoundsSafe nRows nCols stride bufLen = false := by
  unfold jitAffine2dBoundsSafe
  have h1 : decide (nRows = 0 ∨ nCols = 0) = false := decide_eq_false (by omega)
  have h2 : decide (nCols ≤ stride) = false := decide_eq_false (by omega)
  simp [h1, h2]

theorem jitAffine2dBoundsSafe_last_elem_safe (nRows stride bufLen : Nat)
    (hr : 0 < nRows) (hs : 0 < stride)
    (hok : jitAffine2dBoundsSafe nRows stride stride bufLen = true) :
    nRows * stride - 1 < bufLen := by
  unfold jitAffine2dBoundsSafe at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with hemp | ⟨_, hprod⟩
  · omega
  · have hpos : 0 < nRows * stride := Nat.mul_pos hr hs
    omega

-- =========================================================================
-- 20d. Register-Blocked 2D SIMD GEMM & Contiguous Memoryview Soundness
-- =========================================================================

def jitGemmTileBoundsSafe (nRows nK nCols sa sb sc lenA lenB lenC : Nat)
    (aliasCA aliasCB : Bool) : Bool :=
  jitAffine2dBoundsSafe nRows nK sa lenA &&
  jitAffine2dBoundsSafe nK nCols sb lenB &&
  jitAffine2dBoundsSafe nRows nCols sc lenC &&
  (!aliasCA) && (!aliasCB)

theorem jitGemmTileBoundsSafe_elem_safe
    (nRows nK nCols sa sb sc lenA lenB lenC i k j : Nat)
    (aliasCA aliasCB : Bool)
    (hok : jitGemmTileBoundsSafe nRows nK nCols sa sb sc lenA lenB lenC aliasCA aliasCB = true)
    (hi : i < nRows) (hk : k < nK) (hj : j < nCols) :
    i * sa + k < lenA ∧ k * sb + j < lenB ∧ i * sc + j < lenC ∧
    aliasCA = false ∧ aliasCB = false := by
  unfold jitGemmTileBoundsSafe at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hna⟩, hnb⟩
  refine ⟨?_, ?_, ?_, hna, hnb⟩
  · exact jitAffine2dBoundsSafe_elem_safe nRows nK sa lenA i k ha hi hk
  · exact jitAffine2dBoundsSafe_elem_safe nK nCols sb lenB k j hb hk hj
  · exact jitAffine2dBoundsSafe_elem_safe nRows nCols sc lenC i j hc hi hj

theorem jitGemmTileBoundsSafe_rejects_alias
    (nRows nK nCols sa sb sc lenA lenB lenC : Nat)
    (aliasCA aliasCB : Bool)
    (halias : aliasCA = true ∨ aliasCB = true) :
    jitGemmTileBoundsSafe nRows nK nCols sa sb sc lenA lenB lenC aliasCA aliasCB = false := by
  unfold jitGemmTileBoundsSafe
  rcases halias with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Bit-exact IEEE-754 order-preservation for non-aliasing `(i, j)`-tiled GEMM:
    for any non-associative, non-commutative step function `step` (such as IEEE-754 two-step
    `fadd acc (fmul a b)`), updating disjoint cells `(i, j)` in tiled `(i, j)` order with
    ascending `k = 0..nK-1` yields the exact same final value at `(i, j)` as running the
    outer `k` loop over the entire matrix when `A` and `B` are read-only (disjoint from `C`). -/
def gemmCellFold {α : Type} (step : α → Nat → α) (init : α) : Nat → α
  | 0 => init
  | k + 1 => step (gemmCellFold step init k) k

def gemmRowSweep {α : Type} (step : Nat → α → Nat → α) (row : Nat → α) : Nat → Nat → α
  | 0, j => row j
  | k + 1, j => step j (gemmRowSweep step row k j) k

theorem jitGemmTile_order_exact {α : Type} (step : Nat → α → Nat → α)
    (row : Nat → α) (nK j : Nat) :
    gemmRowSweep step row nK j = gemmCellFold (step j) (row j) nK := by
  induction nK with
  | zero => rfl
  | succ k ih =>
    simp only [gemmRowSweep, gemmCellFold, ih]

theorem jitGemmTile2_partition (m : Nat) :
    let main2 := m - m % 2
    main2 % 2 = 0 ∧ main2 ≤ m ∧ m - main2 < 2 := by
  omega

def jitMemviewContigU8Safe (released strided itemsize : Nat) : Bool :=
  decide (released = 0 ∧ strided = 0 ∧ itemsize = 1)

theorem jitMemviewContigU8Safe_exact (released strided itemsize : Nat) :
    jitMemviewContigU8Safe released strided itemsize = true ↔
      (released = 0 ∧ strided = 0 ∧ itemsize = 1) := by
  unfold jitMemviewContigU8Safe
  simp

theorem jitMemviewContigU8Safe_rejects_released_or_strided (released strided itemsize : Nat)
    (hbad : released ≠ 0 ∨ strided ≠ 0 ∨ itemsize ≠ 1) :
    jitMemviewContigU8Safe released strided itemsize = false := by
  unfold jitMemviewContigU8Safe
  exact decide_eq_false (by omega)

-- =========================================================================
-- 20e. General Counted-Loop Affine Interval BCE, Bounded Accum & Non-Replaying Exc Exit
-- =========================================================================

def jitIntervalBoundsSafe (loConst hiDim hiOff bufLen : Int) : Bool :=
  let hi := hiDim + hiOff
  decide (loConst ≥ hi) || (decide (0 ≤ loConst) && decide (hi ≤ bufLen))

theorem jitIntervalBoundsSafe_elem_safe (loConst hiDim hiOff bufLen idx : Int)
    (hok : jitIntervalBoundsSafe loConst hiDim hiOff bufLen = true)
    (hlo : loConst ≤ idx) (hhi : idx < hiDim + hiOff) :
    0 ≤ idx ∧ idx < bufLen := by
  unfold jitIntervalBoundsSafe at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with hemp | ⟨h0, hle⟩
  · omega
  · omega

theorem jitIntervalBoundsSafe_rejects_neg_lo (loConst hiDim hiOff bufLen : Int)
    (hne : loConst < hiDim + hiOff) (hneg : loConst < 0) :
    jitIntervalBoundsSafe loConst hiDim hiOff bufLen = false := by
  unfold jitIntervalBoundsSafe
  have h1 : decide (loConst ≥ hiDim + hiOff) = false := decide_eq_false (by omega)
  have h2 : decide (0 ≤ loConst) = false := decide_eq_false (by omega)
  simp [h1, h2]

theorem jitIntervalBoundsSafe_rejects_oob_hi (loConst hiDim hiOff bufLen : Int)
    (hne : loConst < hiDim + hiOff) (hoob : hiDim + hiOff > bufLen) :
    jitIntervalBoundsSafe loConst hiDim hiOff bufLen = false := by
  unfold jitIntervalBoundsSafe
  have h1 : decide (loConst ≥ hiDim + hiOff) = false := decide_eq_false (by omega)
  have h2 : decide (hiDim + hiOff ≤ bufLen) = false := decide_eq_false (by omega)
  simp [h1, h2]

def jitAffine2dIntervalSafe (rLo rHi cLo cHi stride spanElems bufLen : Int) : Bool :=
  decide (rLo ≥ rHi ∨ cLo ≥ cHi) ||
    (decide (0 ≤ rLo) && decide (0 ≤ cLo) && decide (cHi ≤ stride) && decide (spanElems ≤ bufLen))

theorem jitAffine2dIntervalSafe_elem_safe (rLo rHi cLo cHi stride bufLen r c : Int)
    (hstride : 0 ≤ stride)
    (hok : jitAffine2dIntervalSafe rLo rHi cLo cHi stride (rHi * stride) bufLen = true)
    (hr0 : rLo ≤ r) (hr1 : r < rHi) (hc0 : cLo ≤ c) (hc1 : c < cHi) :
    0 ≤ r * stride + c ∧ r * stride + c < bufLen := by
  unfold jitAffine2dIntervalSafe at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with hemp | ⟨⟨⟨hrnn, hcnn⟩, hcs⟩, hspan⟩
  · omega
  · have hr_nonneg : 0 ≤ r := by omega
    have hmul_nn : 0 ≤ r * stride := Int.mul_nonneg hr_nonneg hstride
    have hstep : (r + 1) * stride ≤ rHi * stride :=
      Int.mul_le_mul_of_nonneg_right (by omega) hstride
    have hexpand : (r + 1) * stride = r * stride + stride := by
      rw [Int.add_mul, Int.one_mul]
    omega

theorem jitAffine2dIntervalSafe_rejects_oob (rLo rHi cLo cHi stride spanElems bufLen : Int)
    (hr : rLo < rHi) (hc : cLo < cHi)
    (hbad : rLo < 0 ∨ cLo < 0 ∨ cHi > stride ∨ spanElems > bufLen) :
    jitAffine2dIntervalSafe rLo rHi cLo cHi stride spanElems bufLen = false := by
  unfold jitAffine2dIntervalSafe
  have hemp : decide (rLo ≥ rHi ∨ cLo ≥ cHi) = false := decide_eq_false (by omega)
  rcases hbad with h1 | h2 | h3 | h4
  · have hf : decide (0 ≤ rLo) = false := decide_eq_false (by omega)
    simp [hemp, hf]
  · have hf : decide (0 ≤ cLo) = false := decide_eq_false (by omega)
    simp [hemp, hf]
  · have hf : decide (cHi ≤ stride) = false := decide_eq_false (by omega)
    simp [hemp, hf]
  · have hf : decide (spanElems ≤ bufLen) = false := decide_eq_false (by omega)
    simp [hemp, hf]

def jitBoundedAccumSafe (initAbs totalDelta : Nat) : Bool :=
  decide (initAbs + totalDelta ≤ 4611686018427387903)

theorem jitBoundedAccumSafe_no_i64_overflow (initAbs elemMax tripMax k : Nat) (initVal : Int)
    (hok : jitBoundedAccumSafe initAbs (elemMax * tripMax) = true)
    (hinit : -(initAbs : Int) ≤ initVal ∧ initVal ≤ (initAbs : Int))
    (hk : k ≤ tripMax) (accDelta : Int)
    (hdelta : -((elemMax * k : Nat) : Int) ≤ accDelta ∧ accDelta ≤ ((elemMax * k : Nat) : Int)) :
    -4611686018427387903 ≤ initVal + accDelta ∧ initVal + accDelta ≤ 4611686018427387903 := by
  unfold jitBoundedAccumSafe at hok
  have hle : initAbs + elemMax * tripMax ≤ 4611686018427387903 := of_decide_eq_true hok
  have hkm : elemMax * k ≤ elemMax * tripMax := Nat.mul_le_mul_left elemMax hk
  omega

theorem jitBoundedAccumSafe_u8_1gib :
    jitBoundedAccumSafe 1099511627776 (255 * 1073741824) = true := by
  decide

def jitExitStatusClassify (deoptFlag excCode : Nat) : Nat :=
  if deoptFlag != 0 then 1
  else if excCode == 1 then 2
  else 0

theorem jitExitStatusClassify_exact (deoptFlag excCode : Nat)
    (hd : deoptFlag ≤ 1) (he : excCode ≤ 1) :
    jitExitStatusClassify deoptFlag excCode ≤ 2 ∧
    (jitExitStatusClassify deoptFlag excCode = 1 ↔ deoptFlag = 1) ∧
    (jitExitStatusClassify deoptFlag excCode = 2 ↔ (deoptFlag = 0 ∧ excCode = 1)) ∧
    (jitExitStatusClassify deoptFlag excCode = 0 ↔ (deoptFlag = 0 ∧ excCode = 0)) := by
  have hd2 : deoptFlag = 0 ∨ deoptFlag = 1 := by omega
  have he2 : excCode = 0 ∨ excCode = 1 := by omega
  rcases hd2 with rfl | rfl <;> rcases he2 with rfl | rfl <;> decide

/-- Concrete operational semantics for non-replaying arithmetic exception aborts (`excAbort`)
    alongside speculative replay deopt (`deoptReplay`) and external mutations (`mutExt`). -/
inductive JitExcOp where
  | pureOp
  | mutExt
  | deoptReplay
  | excAbort
  deriving DecidableEq

/-- Verifier enforces:
    1. `deoptReplay` is forbidden after any `mutExt` (P0-05 unweakened).
    2. After `excAbort`, execution terminates immediately (no further `mutExt` reachable). -/
def verifyExcSeq (seenMut seenExc : Bool) : List JitExcOp → Bool
  | [] => true
  | .pureOp :: rest => verifyExcSeq seenMut seenExc rest
  | .mutExt :: rest => if seenExc then false else verifyExcSeq true false rest
  | .deoptReplay :: rest => if seenMut then false else verifyExcSeq false seenExc rest
  | .excAbort :: rest => verifyExcSeq seenMut true rest

/-- Returns `(committedMuts, status)` where `status = 0` (ok), `1` (deoptReplay), `2` (excAbort). -/
def execExcJit (muts : Nat) : List JitExcOp → Nat × Nat
  | [] => (muts, 0)
  | .pureOp :: rest => execExcJit muts rest
  | .mutExt :: rest => execExcJit (muts + 1) rest
  | .deoptReplay :: _ => (muts, 1)
  | .excAbort :: _ => (muts, 2)

/-- Pure VM reference execution: `deoptReplay` is a no-op (guard checked in VM); `excAbort` raises immediately! -/
def execExcVm (muts : Nat) : List JitExcOp → Nat × Bool
  | [] => (muts, false)
  | .pureOp :: rest => execExcVm muts rest
  | .mutExt :: rest => execExcVm (muts + 1) rest
  | .deoptReplay :: rest => execExcVm muts rest
  | .excAbort :: _ => (muts, true)

/-- Runtime dispatch using `jitExitStatusClassify`: status `1` replays VM from PC 0; status `2`
    terminates immediately raising `ZeroDivisionError` WITHOUT replaying (preserving prefix `muts`)! -/
def execExcWithDispatch (ops : List JitExcOp) : Nat × Bool :=
  let (jm, st) := execExcJit 0 ops
  let cls := jitExitStatusClassify (if st == 1 then 1 else 0) (if st == 2 then 1 else 0)
  if cls == 1 then
    let (vm, vr) := execExcVm 0 ops
    (jm + vm, vr)
  else if cls == 2 then
    (jm, true)
  else
    (jm, false)

theorem execExcJit_verified_prefix_sound (ops : List JitExcOp) (m : Nat)
    (hseen : m = 0 ∨ verifyExcSeq true false ops = true)
    (hver : verifyExcSeq (decide (m > 0)) false ops = true) :
    let (jm, st) := execExcJit m ops
    let (vm, vr) := execExcVm m ops
    (st = 1 → jm = 0) ∧
    (st = 2 → jm = vm ∧ vr = true) ∧
    (st = 0 → jm = vm ∧ vr = false) := by
  induction ops generalizing m with
  | nil =>
    simp [execExcJit, execExcVm]
  | cons op rest ih =>
    cases op with
    | pureOp =>
      simp only [verifyExcSeq, execExcJit, execExcVm] at hver hseen ⊢
      exact ih m hseen hver
    | mutExt =>
      simp only [verifyExcSeq, Bool.false_eq_true, ↓reduceIte, execExcJit, execExcVm] at hver hseen ⊢
      have hpos : decide (m + 1 > 0) = true := decide_eq_true (by omega)
      have hver' : verifyExcSeq (decide (m + 1 > 0)) false rest = true := by
        rw [hpos]; exact hver
      exact ih (m + 1) (Or.inr hver) hver'
    | deoptReplay =>
      simp only [verifyExcSeq, execExcJit, execExcVm] at hver hseen ⊢
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hpos : decide (m > 0) = true := decide_eq_true (by omega)
        simp [hpos] at hver
    | excAbort =>
      simp [execExcJit, execExcVm]

/-- Main theorem: for ANY verified instruction sequence containing both `deoptReplay` (pre-mutation)
    and `excAbort` (post-mutation `ZeroDivisionError`), JIT + `jitExitStatusClassify` dispatch commits
    the EXACT same number of external mutations and exception outcome as pure VM execution! -/
theorem jitExcAbort_exact_prefix_no_replay (ops : List JitExcOp)
    (hver : verifyExcSeq false false ops = true) :
    execExcWithDispatch ops = execExcVm 0 ops := by
  have h := execExcJit_verified_prefix_sound ops 0 (Or.inl rfl) hver
  unfold execExcWithDispatch
  generalize hjeq : execExcJit 0 ops = jr at h ⊢
  generalize hveq : execExcVm 0 ops = vr at h ⊢
  rcases jr with ⟨jm, st⟩
  rcases vr with ⟨vm, vex⟩
  rcases h with ⟨h1, h2, h0⟩
  by_cases hs1 : st = 1
  · subst hs1
    have hjm0 : jm = 0 := h1 rfl
    simp [jitExitStatusClassify, hjm0]
  · by_cases hs2 : st = 2
    · subst hs2
      have ⟨heq, hvx⟩ := h2 rfl
      simp [jitExitStatusClassify, heq, hvx]
    · have hs0 : st = 0 := by
        have hst_bound : ∀ ops' m', (execExcJit m' ops').2 = 0 ∨ (execExcJit m' ops').2 = 1 ∨ (execExcJit m' ops').2 = 2 := by
          intro ops'
          induction ops' with
          | nil => intro m'; left; rfl
          | cons op' rest' ih' =>
            intro m'
            cases op' with
            | pureOp => exact ih' m'
            | mutExt => exact ih' (m' + 1)
            | deoptReplay => right; left; rfl
            | excAbort => right; right; rfl
        have hb := hst_bound ops 0
        rw [hjeq] at hb
        rcases hb with hb0 | hb1 | hb2
        · exact hb0
        · contradiction
        · contradiction
      subst hs0
      have ⟨heq, hvx⟩ := h0 rfl
      simp [jitExitStatusClassify, heq, hvx]

/-- Negative control: `mutExt` followed by `deoptReplay` is still strictly rejected, AND `mutExt`
    after `excAbort` (unchecked post-exception mutation) is strictly rejected! -/
theorem jitExcAbort_unchecked_postmut_rejected :
    verifyExcSeq false false [.mutExt, .deoptReplay] = false ∧
    verifyExcSeq false false [.excAbort, .mutExt] = false ∧
    verifyExcSeq false false [.mutExt, .excAbort] = true ∧
    execExcWithDispatch [.mutExt, .excAbort] = (1, true) := by
  decide

/-- Canonical 2-block counted-loop observable post-loop IV value equivalence (`step == 1`):
    running `for iv in range(init, stop):` iteratively leaves `iv = stop - 1` iff `init < stop`,
    and leaves `iv = oldIv` unchanged iff `init ≥ stop`. -/
def countedLoopIterIv (cur stop oldIv : Int) : Nat → Int
  | 0 => oldIv
  | fuel + 1 => if cur < stop then countedLoopIterIv (cur + 1) stop cur fuel else oldIv

theorem jitCountedLoopExitVal_exact (init stop oldIv : Int) (fuel : Nat)
    (hfuel : stop - init ≤ (fuel : Int)) :
    countedLoopIterIv init stop oldIv fuel = (if init < stop then stop - 1 else oldIv) := by
  induction fuel generalizing init oldIv with
  | zero =>
    have hge : ¬ (init < stop) := by omega
    simp [countedLoopIterIv, hge]
  | succ k ih =>
    unfold countedLoopIterIv
    by_cases hlt : init < stop
    · simp only [hlt, ↓reduceIte]
      have hih := ih (init + 1) init (by omega)
      rw [hih]
      by_cases hlt2 : init + 1 < stop
      · simp [hlt2]
      · simp only [hlt2, ↓reduceIte]
        omega
    · simp [hlt]

/-- Concurrent NoGIL global-dict model for `mt_safe_deps` pure-scalar Tier-2 dispatch (`jit/py_tier2.taut`):
    models arbitrary interleaved writes to unrelated globals (`writeUnrelated`) vs shadowing a
    specialized builtin (`shadowDep`), separating safety from zero-spurious-deopt liveness! -/
structure MtDictState where
  gver : Nat
  depShadowed : Bool
  deriving DecidableEq

inductive MtDictOp where
  | writeUnrelated
  | shadowDep
  deriving DecidableEq

def applyMtDictOps (st : MtDictState) : List MtDictOp → MtDictState
  | [] => st
  | .writeUnrelated :: rest => applyMtDictOps { st with gver := st.gver + 1 } rest
  | .shadowDep :: rest => applyMtDictOps { gver := st.gver + 1, depShadowed := true } rest

def allUnrelated : List MtDictOp → Bool
  | [] => true
  | .writeUnrelated :: rest => allUnrelated rest
  | .shadowDep :: _ => false

/-- Monotonicity: once `shadowDep` occurs, `depShadowed` stays `true` and `gver` strictly increases. -/
theorem applyMtDictOps_gver_monotone (st : MtDictState) (ops : List MtDictOp) :
    st.gver ≤ (applyMtDictOps st ops).gver ∧
    (st.depShadowed = true → (applyMtDictOps st ops).depShadowed = true) ∧
    (allUnrelated ops = true →
      (applyMtDictOps st ops).depShadowed = st.depShadowed) := by
  induction ops generalizing st with
  | nil =>
    exact ⟨Nat.le_refl _, fun h => h, fun _ => rfl⟩
  | cons op rest ih =>
    cases op with
    | writeUnrelated =>
      simp only [applyMtDictOps, allUnrelated]
      have ⟨hg, hs, hu⟩ := ih { st with gver := st.gver + 1 }
      dsimp only at hg
      exact ⟨by omega, hs, hu⟩
    | shadowDep =>
      simp only [applyMtDictOps, allUnrelated]
      have ⟨hg, hs, _⟩ := ih { gver := st.gver + 1, depShadowed := true }
      dsimp only at hg
      exact ⟨by omega, fun _ => hs rfl, fun h => by cases h⟩

theorem applyMtDictOps_shadow_bumps_gver (st : MtDictState) (ops : List MtDictOp)
    (hmem : .shadowDep ∈ ops) :
    st.gver < (applyMtDictOps st ops).gver ∧ (applyMtDictOps st ops).depShadowed = true := by
  induction ops generalizing st with
  | nil => cases hmem
  | cons op rest ih =>
    cases hmem with
    | head =>
      simp only [applyMtDictOps]
      have ⟨hg, hs, _⟩ := applyMtDictOps_gver_monotone { gver := st.gver + 1, depShadowed := true } rest
      dsimp only at hg
      exact ⟨by omega, hs rfl⟩
    | tail _ htail =>
      cases op with
      | writeUnrelated =>
        simp only [applyMtDictOps]
        have ⟨hg, hs⟩ := ih { st with gver := st.gver + 1 } htail
        dsimp only at hg
        exact ⟨by omega, hs⟩
      | shadowDep =>
        simp only [applyMtDictOps]
        have ⟨hg, hs, _⟩ := applyMtDictOps_gver_monotone { gver := st.gver + 1, depShadowed := true } rest
        dsimp only at hg
        exact ⟨by omega, hs rfl⟩

/-- Old buggy entry protocol: rejected ANY `gver_after_reval ≠ gver_pre`, spuriously deopting on
    concurrent `writeUnrelated`! -/
def mtEntryOld (stPre : MtDictState) (duringEntry : List MtDictOp) : Bool :=
  let stPost := applyMtDictOps stPre duringEntry
  (!stPre.depShadowed) && (stPost.gver == stPre.gver)

/-- New unified `mode == 1 && mt_safe_deps` protocol: snapshots `gver_pre` BEFORE entry check, checks
    entry `!depShadowed`, runs pure native call (0 side effects), and on exit re-checks `!depShadowed`
    whenever `gver_exit ≠ gver_pre`! Returns `true` iff native result commits, `false` iff deopt replay. -/
def mtDispatchNew (stPre : MtDictState) (duringEntry duringCall : List MtDictOp) : Bool :=
  let stAfterEntry := applyMtDictOps stPre duringEntry
  let stExit := applyMtDictOps stAfterEntry duringCall
  if stPre.depShadowed then
    false
  else if stExit.gver == stPre.gver then
    true
  else
    !stExit.depShadowed

/-- Safety: if a specialized builtin is shadowed at entry OR shadowed by ANY concurrent thread during
    entry revalidation or native execution, `mtDispatchNew` NEVER commits (always returns `false` -> replay)! -/
theorem jitMtPureDepsProtocol_safety (stPre : MtDictState) (duringEntry duringCall : List MtDictOp)
    (hbad : stPre.depShadowed = true ∨ .shadowDep ∈ duringEntry ∨ .shadowDep ∈ duringCall) :
    mtDispatchNew stPre duringEntry duringCall = false := by
  unfold mtDispatchNew
  rcases hbad with h0 | h1 | h2
  · simp [h0]
  · by_cases hpre : stPre.depShadowed = true
    · simp [hpre]
    · have ⟨hg1, hs1⟩ := applyMtDictOps_shadow_bumps_gver stPre duringEntry h1
      have ⟨hg2, hs2, _⟩ := applyMtDictOps_gver_monotone (applyMtDictOps stPre duringEntry) duringCall
      have hne : ((applyMtDictOps (applyMtDictOps stPre duringEntry) duringCall).gver == stPre.gver) = false :=
        beq_false_of_ne (by omega)
      have hsh : (applyMtDictOps (applyMtDictOps stPre duringEntry) duringCall).depShadowed = true := hs2 hs1
      simp [hpre, hne, hsh]
  · by_cases hpre : stPre.depShadowed = true
    · simp [hpre]
    · have ⟨hg1, _, _⟩ := applyMtDictOps_gver_monotone stPre duringEntry
      have ⟨hg2, hs2⟩ := applyMtDictOps_shadow_bumps_gver (applyMtDictOps stPre duringEntry) duringCall h2
      have hne : ((applyMtDictOps (applyMtDictOps stPre duringEntry) duringCall).gver == stPre.gver) = false :=
        beq_false_of_ne (by omega)
      simp [hpre, hne, hs2]

/-- Zero-spurious-deopt liveness: arbitrary concurrent writes to unrelated globals during entry
    revalidation AND/OR during native execution NEVER cause `mtDispatchNew` to deopt! -/
theorem jitMtPureDepsProtocol_no_spurious_deopt (stPre : MtDictState)
    (duringEntry duringCall : List MtDictOp)
    (hclean : stPre.depShadowed = false)
    (hu1 : allUnrelated duringEntry = true)
    (hu2 : allUnrelated duringCall = true) :
    mtDispatchNew stPre duringEntry duringCall = true := by
  unfold mtDispatchNew
  have ⟨_, _, hs1⟩ := applyMtDictOps_gver_monotone stPre duringEntry
  have ⟨_, _, hs2⟩ := applyMtDictOps_gver_monotone (applyMtDictOps stPre duringEntry) duringCall
  have hsh1 : (applyMtDictOps stPre duringEntry).depShadowed = false := by rw [hs1 hu1, hclean]
  have hsh2 : (applyMtDictOps (applyMtDictOps stPre duringEntry) duringCall).depShadowed = false := by
    rw [hs2 hu2, hsh1]
  simp [hclean, hsh2]

/-- Red-Formal negative control: the old `gver_post == gver_pre` entry check spuriously deopted on a
    single interleaved `writeUnrelated`, whereas `mtDispatchNew` commits cleanly AND still rejects `shadowDep`! -/
theorem jitMtPureDepsOldProtocol_spurious_deopt_witness :
    let st0 : MtDictState := { gver := 5, depShadowed := false }
    mtEntryOld st0 [.writeUnrelated] = false ∧
    mtDispatchNew st0 [.writeUnrelated] [.writeUnrelated] = true ∧
    mtDispatchNew st0 [.writeUnrelated] [.shadowDep] = false := by
  decide

-- =========================================================================
-- 21. NoGIL Parallel `pivot.prange` Chunk Partitioning, Race-Freedom,
--     Deterministic Reduction Equivalence & GPU Grid Soundness
-- =========================================================================

/-- Balanced block partition start offset `parChunkStart t T N` over `[0, N)` for `T ≥ 1`. -/
def parChunkStart (t T N : Nat) : Nat :=
  t * (N / T) + (if t ≤ N % T then t else N % T)

/-- Balanced block partition exclusive end offset `parChunkEnd t T N = parChunkStart (t + 1) T N`. -/
def parChunkEnd (t T N : Nat) : Nat :=
  parChunkStart (t + 1) T N

theorem parChunkStart_zero (T N : Nat) :
    parChunkStart 0 T N = 0 := by
  unfold parChunkStart
  simp

theorem parChunkStart_end (T N : Nat) (hT : 0 < T) :
    parChunkStart T T N = N := by
  unfold parChunkStart
  have hmod : N % T < T := Nat.mod_lt N hT
  have hnotle : ¬ (T ≤ N % T) := by omega
  simp only [hnotle, ↓reduceIte]
  exact Nat.div_add_mod N T

theorem parChunkStart_monotone (t1 t2 T N : Nat) (hle : t1 ≤ t2) :
    parChunkStart t1 T N ≤ parChunkStart t2 T N := by
  unfold parChunkStart
  have h1 : t1 * (N / T) ≤ t2 * (N / T) := Nat.mul_le_mul_right (N / T) hle
  split <;> split <;> omega

theorem parChunk_bounds (t T N : Nat) (hT : 0 < T) (ht : t < T) :
    parChunkStart t T N ≤ parChunkEnd t T N ∧ parChunkEnd t T N ≤ N := by
  unfold parChunkEnd
  have h1 := parChunkStart_monotone t (t + 1) T N (by omega)
  have h2 := parChunkStart_monotone (t + 1) T T N (by omega)
  rw [parChunkStart_end T N hT] at h2
  exact ⟨h1, h2⟩

/-- Zero overlap between ANY two distinct workers `t1 < t2 < T`. -/
theorem parChunk_disjoint (t1 t2 T N : Nat) (hlt : t1 < t2) :
    parChunkEnd t1 T N ≤ parChunkStart t2 T N := by
  unfold parChunkEnd
  exact parChunkStart_monotone (t1 + 1) t2 T N (by omega)

/-- Balanced chunk size: every worker receives either `N / T` or `N / T + 1` iterations. -/
theorem parChunk_balanced (t T N : Nat) :
    parChunkEnd t T N - parChunkStart t T N = N / T ∨
    parChunkEnd t T N - parChunkStart t T N = N / T + 1 := by
  unfold parChunkEnd parChunkStart
  generalize N / T = q
  generalize N % T = r
  rw [Nat.succ_mul]
  by_cases hr : t < r
  · right
    have h1 : t ≤ r := by omega
    have h2 : t + 1 ≤ r := by omega
    simp only [h1, h2, ↓reduceIte]
    omega
  · left
    have h1 : ¬ (t + 1 ≤ r) := by omega
    by_cases heq : t ≤ r
    · simp only [heq, h1, ↓reduceIte]; omega
    · simp only [heq, h1, ↓reduceIte]; omega

/-- Existence helper: every `i < parChunkStart k T N` lies in some chunk `t < k`. -/
theorem parChunk_exists_in_prefix (k T N i : Nat) (hi : i < parChunkStart k T N) :
    ∃ t, t < k ∧ parChunkStart t T N ≤ i ∧ i < parChunkEnd t T N := by
  induction k with
  | zero =>
    rw [parChunkStart_zero] at hi
    omega
  | succ m ih =>
    by_cases hlt : i < parChunkStart m T N
    · rcases ih hlt with ⟨t, htm, hlo, hhi⟩
      exact ⟨t, by omega, hlo, hhi⟩
    · refine ⟨m, by omega, by omega, ?_⟩
      exact hi

/-- Exact partition theorem: for ALL `T ≥ 1`, `N ≥ 0`, every iteration `i ∈ [0, N)` belongs to a
    UNIQUE worker `t ∈ [0, T)` (exact coverage + zero overlap). -/
theorem parChunk_exact_coverage (T N i : Nat) (hT : 0 < T) (hi : i < N) :
    ∃ t, t < T ∧ parChunkStart t T N ≤ i ∧ i < parChunkEnd t T N ∧
      ∀ t', t' < T → parChunkStart t' T N ≤ i → i < parChunkEnd t' T N → t' = t := by
  have hi' : i < parChunkStart T T N := by rw [parChunkStart_end T N hT]; exact hi
  rcases parChunk_exists_in_prefix T T N i hi' with ⟨t, htT, hlo, hhi⟩
  refine ⟨t, htT, hlo, hhi, ?_⟩
  intro t' _ hlo' hhi'
  by_cases hlt : t' < t
  · have hd := parChunk_disjoint t' t T N hlt
    omega
  · by_cases hgt : t < t'
    · have hd := parChunk_disjoint t t' T N hgt
      omega
    · omega

/-- Deterministic bounded worker count selector matching `abi_jit_par_threads_choose`. -/
def parThreadsChoose (n reqThreads maxThreads threshold : Nat) : Nat :=
  if n < threshold || maxThreads ≤ 1 then 1
  else
    let eff := if reqThreads > 0 && reqThreads < maxThreads then reqThreads else maxThreads
    if n < eff then n else eff

theorem parThreadsChoose_bounded (n reqThreads maxThreads threshold : Nat)
    (hmax1 : 1 ≤ maxThreads) (hmax8 : maxThreads ≤ 8) (hthr : 1 ≤ threshold) :
    1 ≤ parThreadsChoose n reqThreads maxThreads threshold ∧
    parThreadsChoose n reqThreads maxThreads threshold ≤ maxThreads ∧
    parThreadsChoose n reqThreads maxThreads threshold ≤ 8 := by
  unfold parThreadsChoose
  by_cases h1 : (n < threshold || maxThreads ≤ 1) = true
  · simp [h1]; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hge : threshold ≤ n := by
      cases hlt : decide (n < threshold)
      · exact Nat.le_of_not_lt (of_decide_eq_false hlt)
      · simp [hlt] at h1
    by_cases hreq : (reqThreads > 0 && reqThreads < maxThreads) = true
    · simp only [hreq, ↓reduceIte]
      have hreq' : reqThreads > 0 ∧ reqThreads < maxThreads := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hreq
      by_cases hneff : n < reqThreads
      · simp [hneff]; omega
      · simp [hneff]; omega
    · simp only [hreq, Bool.false_eq_true, ↓reduceIte]
      by_cases hneff : n < maxThreads
      · simp [hneff]; omega
      · simp [hneff]; omega

/-- 1D shifted affine write injectivity: distinct iterations write distinct buffer slots. -/
theorem parWrite1d_injective (i1 i2 off : Int) (hne : i1 ≠ i2) :
    i1 + off ≠ i2 + off := by
  omega

/-- 2D affine write injectivity: distinct outer rows `i1 ≠ i2` with in-bounds columns `0 ≤ c1, c2 < stride`
    ALWAYS address strictly disjoint linear indices `i1 * stride + c1 ≠ i2 * stride + c2`! -/
theorem parWrite2d_injective (i1 i2 c1 c2 stride : Nat)
    (hne : i1 ≠ i2) (hc1 : c1 < stride) (hc2 : c2 < stride) :
    i1 * stride + c1 ≠ i2 * stride + c2 := by
  intro heq
  by_cases hlt : i1 < i2
  · have hstep : (i1 + 1) * stride ≤ i2 * stride := Nat.mul_le_mul_right stride (by omega)
    have hsucc : (i1 + 1) * stride = i1 * stride + stride := Nat.succ_mul i1 stride
    omega
  · have hgt : i2 < i1 := by omega
    have hstep : (i2 + 1) * stride ≤ i1 * stride := Nat.mul_le_mul_right stride (by omega)
    have hsucc : (i2 + 1) * stride = i2 * stride + stride := Nat.succ_mul i2 stride
    omega

/-- Fail-closed parallel/GPU write-disjointness gate matching `abi_jit_par_write_disjoint_safe`. -/
def parWriteDisjointSafe (boundsOk indexInj aliasConflict hasTrappingOp : Nat) : Nat :=
  if boundsOk == 1 && indexInj == 1 && aliasConflict == 0 && hasTrappingOp == 0 then 1 else 0

theorem parWriteDisjointSafe_sound (boundsOk indexInj aliasConflict hasTrappingOp : Nat)
    (hok : parWriteDisjointSafe boundsOk indexInj aliasConflict hasTrappingOp = 1) :
    boundsOk = 1 ∧ indexInj = 1 ∧ aliasConflict = 0 ∧ hasTrappingOp = 0 := by
  unfold parWriteDisjointSafe at hok
  split at hok
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  · contradiction

/-- Negative controls: aliased shifted-read buffer, non-injective write, OOB, or trapping op MUST fail closed (`0`). -/
theorem parWriteDisjointSafe_rejects_alias_or_trap :
    parWriteDisjointSafe 1 1 1 0 = 0 ∧
    parWriteDisjointSafe 1 1 0 1 = 0 ∧
    parWriteDisjointSafe 1 0 0 0 = 0 ∧
    parWriteDisjointSafe 0 1 0 0 = 0 ∧
    parWriteDisjointSafe 1 1 0 0 = 1 := by
  decide

/-- Exact integer sum over `[lo, lo + len)`. -/
def sumRangeLen (f : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sumRangeLen f lo k + f (lo + k)

theorem sumRangeLen_split (f : Nat → Int) (lo a b : Nat) :
    sumRangeLen f lo (a + b) = sumRangeLen f lo a + sumRangeLen f (lo + a) b := by
  induction b with
  | zero =>
    simp [sumRangeLen]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumRangeLen]
    rw [ih]
    have h2 : lo + (a + k) = lo + a + k := by omega
    rw [h2]
    omega

/-- Deterministic ascending-order chunk reduction over workers `0 .. k - 1`. -/
def sumChunksPrefix (f : Nat → Int) (T N : Nat) : Nat → Int
  | 0 => 0
  | k + 1 =>
    let lo := parChunkStart k T N
    let hi := parChunkEnd k T N
    sumChunksPrefix f T N k + sumRangeLen f lo (hi - lo)

theorem sumChunksPrefix_eq_sumRange (f : Nat → Int) (T N k : Nat) :
    sumChunksPrefix f T N k = sumRangeLen f 0 (parChunkStart k T N) := by
  induction k with
  | zero =>
    simp [sumChunksPrefix, parChunkStart_zero, sumRangeLen]
  | succ m ih =>
    simp only [sumChunksPrefix]
    rw [ih]
    have hle : parChunkStart m T N ≤ parChunkEnd m T N :=
      parChunkStart_monotone m (m + 1) T N (by omega)
    have hsplit := sumRangeLen_split f 0 (parChunkStart m T N) (parChunkEnd m T N - parChunkStart m T N)
    have heq : parChunkStart m T N + (parChunkEnd m T N - parChunkStart m T N) = parChunkEnd m T N := by omega
    rw [heq, Nat.zero_add] at hsplit
    rw [← hsplit]
    rfl

/-- Main parallel reduction theorem: for ANY function `f : Nat → Int`, ANY worker count `T ≥ 1`, and ANY
    trip count `N ≥ 0`, deterministic per-chunk reduction folded in ascending worker order equals the
    exact sequential loop sum `sumRangeLen f 0 N`! -/
theorem parChunkReduction_exact (f : Nat → Int) (T N : Nat) (hT : 0 < T) :
    sumChunksPrefix f T N T = sumRangeLen f 0 N := by
  rw [sumChunksPrefix_eq_sumRange f T N T, parChunkStart_end T N hT]

/-- GPU threadgroup grid size matching `abi_jit_gpu_grid_groups`. -/
def gpuGridGroups (n tgSize maxGroups : Nat) : Nat :=
  if n == 0 then 0
  else
    let g := (n + tgSize - 1) / tgSize
    if g > maxGroups then maxGroups else g

theorem gpuGridGroups_covers (n tgSize maxGroups : Nat)
    (htg : 0 < tgSize) (_hmg : 0 < maxGroups) (hn : 0 < n) (hfit : n ≤ maxGroups * tgSize) :
    1 ≤ gpuGridGroups n tgSize maxGroups ∧
    gpuGridGroups n tgSize maxGroups ≤ maxGroups ∧
    n ≤ gpuGridGroups n tgSize maxGroups * tgSize := by
  unfold gpuGridGroups
  have hne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (n + tgSize - 1) tgSize
  have hmlt := Nat.mod_lt (n + tgSize - 1) htg
  have hdiv_le : (n + tgSize - 1) / tgSize ≤ maxGroups := by
    by_cases hgt : (n + tgSize - 1) / tgSize ≤ maxGroups
    · exact hgt
    · exfalso
      have hsucc : maxGroups + 1 ≤ (n + tgSize - 1) / tgSize := by omega
      have hmul := Nat.mul_le_mul_left tgSize hsucc
      have hma : tgSize * (maxGroups + 1) = tgSize * maxGroups + tgSize := by
        rw [Nat.mul_add, Nat.mul_one]
      have hcomm := Nat.mul_comm maxGroups tgSize
      omega
  have hnot_gt : ¬ ((n + tgSize - 1) / tgSize > maxGroups) := by omega
  simp only [hnot_gt, ↓reduceIte]
  have hdiv_ge1 : 1 ≤ (n + tgSize - 1) / tgSize := by
    cases hq : (n + tgSize - 1) / tgSize with
    | zero =>
      rw [hq] at hdm
      omega
    | succ m =>
      omega
  have hcov : n ≤ ((n + tgSize - 1) / tgSize) * tgSize := by
    have hcomm : tgSize * ((n + tgSize - 1) / tgSize) = ((n + tgSize - 1) / tgSize) * tgSize :=
      Nat.mul_comm _ _
    omega
  exact ⟨hdiv_ge1, hdiv_le, hcov⟩

-- =========================================================================
-- 22. A-09 Two-Sided 5-Color Runtime Effect Lattice & Zero-Alloc Lock Order
-- =========================================================================

def orderLockLo (a b : Int) : Int := if a ≤ b then a else b
def orderLockHi (a b : Int) : Int := if a ≤ b then b else a

theorem orderLockLoHi_sound (a b : Int) :
    orderLockLo a b ≤ orderLockHi a b ∧
    orderLockLo a b ≤ a ∧ orderLockLo a b ≤ b ∧
    a ≤ orderLockHi a b ∧ b ≤ orderLockHi a b ∧
    ((orderLockLo a b = a ∧ orderLockHi a b = b) ∨
     (orderLockLo a b = b ∧ orderLockHi a b = a)) := by
  unfold orderLockLo orderLockHi
  split <;> omega

def RT_EFF_HEAP_ALLOC   : Nat := 1
def RT_EFF_ATOMIC       : Nat := 2
def RT_EFF_LOCK         : Nat := 4
def RT_EFF_RAISE        : Nat := 8
def RT_EFF_REENTRANT    : Nat := 16
def RT_EFF_GC_SAFEPOINT : Nat := 32
def RT_EFF_WEAKREF      : Nat := 64
def RT_EFF_BLOCKING     : Nat := 128

def rtColorUpperMask (c : Nat) : Nat :=
  if c == 0 then 0
  else if c == 1 then 135
  else 255

def rtColorLeafNoAllocMask : Nat := 134

def rtColorEffectOk (eff mask : Nat) : Bool :=
  (eff &&& mask) == eff

def rtColorTwoSidedOk (eff mask req : Nat) : Bool :=
  ((eff &&& mask) == eff) && ((eff &&& req) == req)

def rtColorEdgeAllowed (caller callee : Nat) : Bool :=
  if caller == 0 then callee == 0
  else if caller == 1 then decide (callee ≤ 1)
  else true

theorem rtColorUpperMask_monotone (c1 c2 : Nat) (hle : c1 ≤ c2) :
    rtColorUpperMask c1 ≤ rtColorUpperMask c2 ∧
    ((rtColorUpperMask c1) &&& (rtColorUpperMask c2)) = rtColorUpperMask c1 := by
  unfold rtColorUpperMask
  by_cases h10 : c1 = 0
  · subst h10; simp
  · by_cases h11 : c1 = 1
    · subst h11
      by_cases h20 : c2 = 0
      · omega
      · by_cases h21 : c2 = 1
        · subst h21; decide
        · simp [h20, h21]
    · have h20 : c2 ≠ 0 := by omega
      have h21 : c2 ≠ 1 := by omega
      simp [h10, h11, h20, h21]

theorem rtColorLeafNoAllocMask_subset :
    (rtColorLeafNoAllocMask &&& rtColorUpperMask 1) = rtColorLeafNoAllocMask ∧
    (rtColorLeafNoAllocMask &&& RT_EFF_HEAP_ALLOC) = 0 ∧
    (rtColorLeafNoAllocMask &&& RT_EFF_RAISE) = 0 ∧
    (rtColorLeafNoAllocMask &&& RT_EFF_REENTRANT) = 0 ∧
    (rtColorLeafNoAllocMask &&& RT_EFF_GC_SAFEPOINT) = 0 ∧
    (rtColorLeafNoAllocMask &&& RT_EFF_WEAKREF) = 0 := by
  decide

theorem rtColorEffectOk_iff (eff mask : Nat) :
    rtColorEffectOk eff mask = true ↔ (eff &&& mask) = eff := by
  unfold rtColorEffectOk
  exact beq_iff_eq

theorem rtColor_pureLeaf_forbids_all_effects (eff : Nat)
    (hok : rtColorEffectOk eff (rtColorUpperMask 0) = true) :
    eff = 0 := by
  rw [rtColorEffectOk_iff] at hok
  unfold rtColorUpperMask at hok
  simp at hok
  exact hok.symm

theorem rtColor_leafLock_forbids_reentrant_gc_raise (eff : Nat)
    (hok : rtColorEffectOk eff (rtColorUpperMask 1) = true) :
    (eff &&& RT_EFF_RAISE) = 0 ∧
    (eff &&& RT_EFF_REENTRANT) = 0 ∧
    (eff &&& RT_EFF_GC_SAFEPOINT) = 0 ∧
    (eff &&& RT_EFF_WEAKREF) = 0 := by
  rw [rtColorEffectOk_iff] at hok
  have hm : rtColorUpperMask 1 = 135 := rfl
  rw [hm] at hok
  rw [← hok]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.and_assoc]; change (eff &&& (135 &&& 8)) = 0; simp
  · rw [Nat.and_assoc]; change (eff &&& (135 &&& 16)) = 0; simp
  · rw [Nat.and_assoc]; change (eff &&& (135 &&& 32)) = 0; simp
  · rw [Nat.and_assoc]; change (eff &&& (135 &&& 64)) = 0; simp

theorem rtColorTwoSidedOk_sound (eff mask req : Nat)
    (hok : rtColorTwoSidedOk eff mask req = true) :
    (eff &&& mask) = eff ∧ (eff &&& req) = req := by
  unfold rtColorTwoSidedOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  exact hok

theorem rtColorTwoSidedOk_rejects_stripped_effect (eff mask req : Nat)
    (hmiss : (eff &&& req) ≠ req) :
    rtColorTwoSidedOk eff mask req = false := by
  unfold rtColorTwoSidedOk
  have hf : ((eff &&& req) == req) = false := beq_false_of_ne hmiss
  simp [hf]

theorem rtColorEdgeAllowed_sound (caller callee : Nat)
    (hedge : rtColorEdgeAllowed caller callee = true) :
    (rtColorUpperMask callee &&& rtColorUpperMask caller) = rtColorUpperMask callee := by
  unfold rtColorEdgeAllowed at hedge
  by_cases h0 : caller = 0
  · subst h0
    simp at hedge
    subst hedge
    decide
  · by_cases h1 : caller = 1
    · subst h1
      simp at hedge
      exact (rtColorUpperMask_monotone callee 1 hedge).2
    · have hmc : rtColorUpperMask caller = 255 := by
        unfold rtColorUpperMask
        simp [h0, h1]
      rw [hmc]
      unfold rtColorUpperMask
      by_cases hc0 : callee = 0
      · subst hc0; decide
      · by_cases hc1 : callee = 1
        · subst hc1; decide
        · simp [hc0, hc1]

theorem rtColorEffect_union_preserved (e1 e2 mask : Nat)
    (h1 : rtColorEffectOk e1 mask = true)
    (h2 : rtColorEffectOk e2 mask = true) :
    rtColorEffectOk (e1 ||| e2) mask = true := by
  rw [rtColorEffectOk_iff] at h1 h2 ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  have hb1 := congrArg (fun n => n.testBit i) h1
  have hb2 := congrArg (fun n => n.testBit i) h2
  simp only [Nat.testBit_and, Nat.testBit_or] at hb1 hb2 ⊢
  cases hbe1 : e1.testBit i <;> cases hbe2 : e2.testBit i <;> cases hbm : mask.testBit i <;> simp_all

theorem rtColorEdgeAllowed_transitive_noninterference
    (caller callee eCaller eCallee : Nat)
    (hedge : rtColorEdgeAllowed caller callee = true)
    (hc : rtColorEffectOk eCaller (rtColorUpperMask caller) = true)
    (hd : rtColorEffectOk eCallee (rtColorUpperMask callee) = true) :
    rtColorEffectOk (eCaller ||| eCallee) (rtColorUpperMask caller) = true := by
  have hsub := rtColorEdgeAllowed_sound caller callee hedge
  have hd' : rtColorEffectOk eCallee (rtColorUpperMask caller) = true := by
    rw [rtColorEffectOk_iff] at hd ⊢
    calc
      eCallee &&& rtColorUpperMask caller
          = (eCallee &&& rtColorUpperMask callee) &&& rtColorUpperMask caller := by rw [hd]
      _   = eCallee &&& (rtColorUpperMask callee &&& rtColorUpperMask caller) := by rw [Nat.and_assoc]
      _   = eCallee &&& rtColorUpperMask callee := by rw [hsub]
      _   = eCallee := hd
  exact rtColorEffect_union_preserved eCaller eCallee (rtColorUpperMask caller) hc hd'

/-- Wave 3 OSR Monotonic Bounded While-Loop Soundness:
    Given `0 ≤ lim ≤ 2^29` (`OSR_MONOTONE_LIM_MAX = 536870912`) and `0 ≤ v ≤ 2 * lim`:
    1. Any quadratic guard `v * v < lim` implies `v < lim` (so `buf[v]` is in `[0, len(buf))` when `lim ≤ len(buf)`).
    2. `v * v < 2^63` (zero signed 64-bit overflow on `p * p`).
    3. Whenever `v < lim` and `0 < step ≤ lim`, `v + step ≤ 2 * lim` and `v + step < 2^63`
       (preserves the loop-entry invariant with zero signed 64-bit overflow). -/
theorem osrWhileMonotone_bounds_and_no_overflow
    (v lim step : Nat)
    (hlim : lim ≤ 536870912)
    (hv_ub : v ≤ 2 * lim) :
    (v * v < lim → v < lim) ∧
    (v * v < 9223372036854775808) ∧
    (v < lim → 0 < step → step ≤ lim → v + step ≤ 2 * lim ∧ v + step < 9223372036854775808) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsq
    by_cases hv0 : v = 0
    · omega
    · have hge1 : 1 ≤ v := by omega
      have hle : v ≤ v * v := Nat.le_mul_of_pos_right v (by omega)
      omega
  · have hv_le : v ≤ 1073741824 := by omega
    have hmul : v * v ≤ 1073741824 * 1073741824 := Nat.mul_le_mul hv_le hv_le
    omega
  · intro hlt _hpos hstep
    omega

/-- Wave 3 ByteArray Store Unsigned `< 256` Guard Soundness:
    For any signed `Int`, unsigned `K_ICMP_ULT v 256` holds iff `0 ≤ v ∧ v ≤ 255` (exact Python `ValueError` boundary). -/
theorem byteStoreRangeGuard_exact (v : Int) :
    (0 ≤ v ∧ v < 256) ↔ (0 ≤ v ∧ v ≤ 255) := by
  omega

-- =========================================================================
-- 22b. A-11 OPT-01 (Hardware FP Intrinsics) & OPT-02 (Bitmanip Intrinsics)
-- =========================================================================

/-- Production-mirror of `abi/jit_loop.taut::abi_jit_fp_exc_classify`. -/
def jitFpExcClassify (deoptFlag excCode : Nat) : Nat :=
  if deoptFlag ≠ 0 then 1
  else if excCode == 0 then 0
  else 1 + excCode

theorem jitFpExcClassify_exact (deoptFlag excCode : Nat)
    (hd : deoptFlag ≤ 1) (he : excCode ≤ 6) :
    (deoptFlag ≠ 0 → jitFpExcClassify deoptFlag excCode = 1) ∧
    (deoptFlag = 0 → excCode = 0 → jitFpExcClassify deoptFlag excCode = 0) ∧
    (deoptFlag = 0 → excCode > 0 → jitFpExcClassify deoptFlag excCode = 1 + excCode) ∧
    jitFpExcClassify deoptFlag excCode ≤ 7 := by
  unfold jitFpExcClassify
  by_cases h1 : deoptFlag = 0
  · subst h1
    by_cases h2 : excCode = 0
    · subst h2; simp
    · simp [h2]; omega
  · simp [h1]

/-- Production-mirror of `abi/jit_loop.taut::abi_jit_sqrt_domain_safe`. -/
def jitSqrtDomainSafe (isNeg isNan : Nat) : Nat :=
  if isNeg == 1 && isNan == 0 then 0 else 1

theorem jitSqrtDomainSafe_exact (isNeg isNan : Nat)
    (_hn : isNeg ≤ 1) (_ha : isNan ≤ 1) :
    (isNeg = 1 ∧ isNan = 0 → jitSqrtDomainSafe isNeg isNan = 0) ∧
    (isNeg = 0 ∨ isNan = 1 → jitSqrtDomainSafe isNeg isNan = 1) := by
  unfold jitSqrtDomainSafe
  by_cases h1 : isNeg = 1 <;> by_cases h2 : isNan = 0 <;> simp [h1, h2] <;> omega

/-- Abstract IEEE-754 binary64 value classification for guarded `FSQRT` domain safety. -/
inductive IeeeSqrtClass where
  | negInf
  | negFin
  | negZero
  | posZero
  | posFin
  | posInf
  | nan
  deriving DecidableEq

/-- Exact IEEE-754 ordered less-than-zero predicate (`FCMP_OLT x 0.0`).
    Crucially, `FCMP_OLT (-0.0) 0.0 = false` and `FCMP_OLT NaN 0.0 = false`. -/
def ieeeOltZero : IeeeSqrtClass → Bool
  | .negInf  => true
  | .negFin  => true
  | .negZero => false
  | .posZero => false
  | .posFin  => false
  | .posInf  => false
  | .nan     => false

theorem jitSqrtOltZero_matches_domain (v : IeeeSqrtClass) :
    jitSqrtDomainSafe (if ieeeOltZero v then 1 else 0) (if v == .nan then 1 else 0) = 1 ↔
      (v = .negZero ∨ v = .posZero ∨ v = .posFin ∨ v = .posInf ∨ v = .nan) := by
  cases v <;> decide

/-- Production-mirror of `abi/jit_loop.taut::abi_jit_round_int_route`. -/
def jitRoundIntRoute (inI64 isNan isInf : Nat) : Nat :=
  if isNan == 1 then 1
  else if isInf == 1 then 2
  else if inI64 == 1 then 0
  else 3

theorem jitRoundIntRoute_exact (inI64 isNan isInf : Nat)
    (_hr : inI64 ≤ 1) (_hn : isNan ≤ 1) (_hi : isInf ≤ 1) :
    (isNan = 1 → jitRoundIntRoute inI64 isNan isInf = 1) ∧
    (isNan = 0 → isInf = 1 → jitRoundIntRoute inI64 isNan isInf = 2) ∧
    (isNan = 0 → isInf = 0 → inI64 = 1 → jitRoundIntRoute inI64 isNan isInf = 0) ∧
    (isNan = 0 → isInf = 0 → inI64 = 0 → jitRoundIntRoute inI64 isNan isInf = 3) := by
  unfold jitRoundIntRoute
  by_cases h1 : isNan = 1 <;> by_cases h2 : isInf = 1 <;> by_cases h3 : inI64 = 1 <;>
    simp [h1, h2, h3] <;> omega

theorem jitRoundIntRoute_never_fptosi_on_nan_or_inf (inI64 isNan isInf : Nat)
    (hbad : isNan = 1 ∨ isInf = 1) :
    jitRoundIntRoute inI64 isNan isInf ≠ 0 := by
  unfold jitRoundIntRoute
  rcases hbad with rfl | rfl <;> simp
  split <;> omega

/-- Production-mirror of `abi/jit_loop.taut::abi_jit_fma_hw_allowed` (`DEF-295`). -/
def jitFmaHwAllowed (targetIsAarch64 kovaSingleRoundFma : Nat) : Nat :=
  if targetIsAarch64 == 1 || kovaSingleRoundFma == 1 then 1 else 0

theorem jitFmaHwAllowed_single_round_only (targetIsAarch64 kovaSingleRoundFma : Nat)
    (_ha : targetIsAarch64 ≤ 1) (_hk : kovaSingleRoundFma ≤ 1) :
    (targetIsAarch64 = 0 ∧ kovaSingleRoundFma = 0 → jitFmaHwAllowed targetIsAarch64 kovaSingleRoundFma = 0) ∧
    (targetIsAarch64 = 1 ∨ kovaSingleRoundFma = 1 → jitFmaHwAllowed targetIsAarch64 kovaSingleRoundFma = 1) := by
  unfold jitFmaHwAllowed
  by_cases h1 : targetIsAarch64 = 1 <;> by_cases h2 : kovaSingleRoundFma = 1 <;>
    simp [h1, h2] <;> omega

/-- Exact integer witnesses of the `DEF-295` single-rounding FMA identities:
    1. `(1 + 2^-12)^2 - (1 + 2^-11) = 2^-24 ≠ 0` (scaled by `2^24`: `4097^2 - (2^24 + 2^13) = 1`)
    2. `(1 + 2^-27)*(1 - 2^-27) - 1 = -2^-54 ≠ 0` (binary64: double-rounding gives `0`, single-rounding gives `-2^-54`). -/
theorem jitFmaSingleRound_def295_witness :
    ((4096 + 1 : Int) * (4096 + 1) - (16777216 + 8192) = 1) ∧
    ((134217728 + 1 : Int) * (134217728 - 1) - 18014398509481984 = -1) := by
  decide

/-- Production-mirror of `abi/jit_loop.taut::abi_jit_bit_length_from_clz`. -/
def jitBitLengthFromClz (clz64 : Nat) : Nat :=
  64 - clz64

theorem jitBitLengthFromClz_exact (clz64 : Nat) (h : clz64 ≤ 64) :
    jitBitLengthFromClz clz64 ≤ 64 ∧ jitBitLengthFromClz clz64 + clz64 = 64 := by
  unfold jitBitLengthFromClz
  omega

/-- Branchless 64-bit two's-complement magnitude `|x|` emitted by `emit_abs_u64_i64`
    for `int.bit_count()` (`K_INTRIN_POPCNT`) and `int.bit_length()` (`64 - K_INTRIN_CLZ`). -/
def absU64 (x : BitVec 64) : BitVec 64 :=
  let mask := x.sshiftRight 63
  (x ^^^ mask) - mask

private theorem sshiftRight63_of_msb_false (x : BitVec 64) (h : x.msb = false) :
    x.sshiftRight 63 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_sshiftRight]
  by_cases hi0 : i = 0
  · subst hi0
    simp [BitVec.msb_eq_getLsbD_last] at h ⊢
    exact h
  · have hnot : ¬ (63 + i < 64) := by omega
    simp [hnot, h]

private theorem sshiftRight63_of_msb_true (x : BitVec 64) (h : x.msb = true) :
    x.sshiftRight 63 = BitVec.allOnes 64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
  by_cases hi0 : i = 0
  · subst hi0
    simp [BitVec.msb_eq_getLsbD_last] at h ⊢
    exact h
  · have hnot : ¬ (63 + i < 64) := by omega
    simp [hnot, h]

private theorem xor_allOnes_sub_allOnes (x : BitVec 64) :
    (x ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = -x := by
  have h1 : x ^^^ BitVec.allOnes 64 = ~~~x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_allOnes, Bool.xor_true]
  rw [h1]
  have h2 : BitVec.allOnes 64 = (-1#64 : BitVec 64) := by decide
  rw [h2]
  have h3 : ~~~x - (-1#64 : BitVec 64) = ~~~x + 1#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  rw [h3]
  exact (BitVec.neg_eq_not_add x).symm

/-- Core `OPT-02` Soundness Theorem:
    For ALL `2^64` signed 64-bit integers `x : BitVec 64` (including `0`, negative ints, AND `INT64_MIN = -2^63`),
    the branchless 3-op sequence `(x ^ (x >>s 63)) -w (x >>s 63)` produces exact unsigned magnitude `x.toInt.natAbs`. -/
theorem intAbsU64_eq_natAbs (x : BitVec 64) :
    (absU64 x).toNat = x.toInt.natAbs := by
  unfold absU64
  cases hmsb : x.msb with
  | false =>
    rw [sshiftRight63_of_msb_false x hmsb]
    have hx0 : (x ^^^ 0#64) - 0#64 = x := by simp
    rw [hx0]
    rw [BitVec.toInt_eq_msb_cond]
    simp [hmsb]
  | true =>
    rw [sshiftRight63_of_msb_true x hmsb, xor_allOnes_sub_allOnes x]
    rw [BitVec.toInt_eq_msb_cond]
    simp only [hmsb, ↓reduceIte]
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    have hge : 2 ^ 63 ≤ x.toNat := by
      have hmsb2 := BitVec.msb_eq_decide x
      rw [hmsb] at hmsb2
      simpa using hmsb2
    have hpos : 0 < x.toNat := by omega
    rw [BitVec.toNat_neg]
    have hmod : (2 ^ 64 - x.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

/-- Exact binary popcount (`int.bit_count()` specification on natural magnitudes). -/
def popcountNat : Nat → Nat
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + popcountNat ((n + 1) / 2)

/-- Exact binary bit length (`int.bit_length()` specification on natural magnitudes). -/
def natBitLength : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + natBitLength ((n + 1) / 2)

theorem natBitLength_le_of_lt_pow2 : ∀ (k n : Nat), n < 2 ^ k → natBitLength n ≤ k
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [natBitLength]
  | k + 1, 0, _ => by simp [natBitLength]
  | k + 1, n + 1, h => by
    simp only [natBitLength]
    have hdiv : (n + 1) / 2 < 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have ih := natBitLength_le_of_lt_pow2 k ((n + 1) / 2) hdiv
    omega

/-- Hardware 64-bit `CLZ` (`K_INTRIN_CLZ`) model: `64 - natBitLength n` (equals `64` at `0`, `0` at `2^63`). -/
def clz64 (x : BitVec 64) : Nat :=
  64 - natBitLength x.toNat

/-- `OPT-02` `int.bit_count()` Soundness Theorem across ALL `2^64` `Int64` values (incl. negatives & `INT64_MIN`). -/
theorem intBitCount_absU64_exact (x : BitVec 64) :
    popcountNat (absU64 x).toNat = popcountNat x.toInt.natAbs := by
  rw [intAbsU64_eq_natAbs]

/-- `OPT-02` `int.bit_length()` Soundness Theorem across ALL `2^64` `Int64` values (incl. `0`, negatives & `INT64_MIN`). -/
theorem intBitLength_clz64_exact (x : BitVec 64) :
    jitBitLengthFromClz (clz64 (absU64 x)) = natBitLength x.toInt.natAbs := by
  unfold jitBitLengthFromClz clz64
  have hle : natBitLength (absU64 x).toNat ≤ 64 := natBitLength_le_of_lt_pow2 64 (absU64 x).toNat (absU64 x).isLt
  rw [intAbsU64_eq_natAbs] at hle ⊢
  omega

private def popcountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + popcountFuel k (n / 2)

private def bitLengthFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n = 0 then 0 else 1 + bitLengthFuel k (n / 2)

private theorem popcountFuel_zero (k : Nat) : popcountFuel k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popcountFuel, ih]

private theorem popcountFuel_eq_popcountNat : ∀ (k n : Nat), n < 2 ^ k → popcountFuel k n = popcountNat n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [popcountFuel, popcountNat]
  | k + 1, 0, _ => by simp [popcountFuel, popcountFuel_zero, popcountNat]
  | k + 1, n + 1, h => by
    simp only [popcountFuel, popcountNat]
    have hdiv : (n + 1) / 2 < 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [popcountFuel_eq_popcountNat k ((n + 1) / 2) hdiv]

private theorem bitLengthFuel_eq_natBitLength : ∀ (k n : Nat), n < 2 ^ k → bitLengthFuel k n = natBitLength n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [bitLengthFuel, natBitLength]
  | k + 1, 0, _ => by simp [bitLengthFuel, natBitLength]
  | k + 1, n + 1, h => by
    simp only [bitLengthFuel, natBitLength, Nat.succ_ne_zero, ↓reduceIte]
    have hdiv : (n + 1) / 2 < 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [bitLengthFuel_eq_natBitLength k ((n + 1) / 2) hdiv]

private theorem popcountNat_bv64 (x : BitVec 64) : popcountNat x.toNat = popcountFuel 64 x.toNat :=
  (popcountFuel_eq_popcountNat 64 x.toNat x.isLt).symm

private theorem natBitLength_bv64 (x : BitVec 64) : natBitLength x.toNat = bitLengthFuel 64 x.toNat :=
  (bitLengthFuel_eq_natBitLength 64 x.toNat x.isLt).symm

/-- Concrete edge-case parity witnesses (`0`, `-5`, `INT64_MIN = -2^63`, `INT64_MAX = 2^63 - 1`). -/
theorem intBitManip_edge_cases :
    (popcountNat (absU64 (0#64)).toNat = 0) ∧
    (jitBitLengthFromClz (clz64 (absU64 (0#64))) = 0) ∧
    (popcountNat (absU64 (-5#64)).toNat = 2) ∧
    (jitBitLengthFromClz (clz64 (absU64 (-5#64))) = 3) ∧
    (popcountNat (absU64 (BitVec.intMin 64)).toNat = 1) ∧
    (jitBitLengthFromClz (clz64 (absU64 (BitVec.intMin 64))) = 64) ∧
    (popcountNat (absU64 (BitVec.intMax 64)).toNat = 63) ∧
    (jitBitLengthFromClz (clz64 (absU64 (BitVec.intMax 64))) = 63) := by
  simp only [clz64, jitBitLengthFromClz, popcountNat_bv64, natBitLength_bv64]
  decide

-- =========================================================================
-- 22.5. General Dict/List Container OSR Forward-Progress, Nested `list[int32]`
--       SmallInt48 Overflow-Freedom & Per-Header Bounded-Deopt State Machine
-- =========================================================================

/-- Production mirror of `abi.abi_osr_step_advance`. -/
def osrStepAdvance (pc stepInc endPc : Nat) : Nat :=
  if stepInc ≥ 1 ∧ pc + stepInc ≤ endPc then 1 else 0

/-- Every accepted OSR opcode lowering step strictly advances `pc` within `endPc`. -/
theorem osrStepAdvance_strict_progress (pc stepInc endPc : Nat)
    (h : osrStepAdvance pc stepInc endPc = 1) :
    pc < pc + stepInc ∧ pc + stepInc ≤ endPc := by
  unfold osrStepAdvance at h
  split at h <;> omega

/-- Negative control: zero-advance (`step_inc = 0`) is unconditionally rejected fail-closed. -/
theorem osrStepAdvance_rejects_zero (pc endPc : Nat) :
    osrStepAdvance pc 0 endPc = 0 := by
  simp [osrStepAdvance]

/-- Production mirror of `abi.abi_osr_nested_int32_safe`. -/
def osrNestedInt32Safe (outerRem totalInner maxAbsDelta aliasFree : Nat) : Nat :=
  if outerRem ≤ 16384 ∧ totalInner ≤ 16777216 ∧ maxAbsDelta ≤ 1024 ∧ aliasFree = 1 then 1 else 0

/-- Nested `list[int32]` accumulation soundness: starting from any `|v0| ≤ 2^30` and applying
    at most `k ≤ totalInner ≤ 2^24` steps with `|delta| ≤ maxAbsDelta ≤ 1024` keeps the result
    strictly inside `SmallInt48 = [-2^47, 2^47 - 1]` (zero truncation, zero `Int64` overflow). -/
theorem osrNestedInt32Safe_fits_smallint48
    (outerRem totalInner maxAbsDelta aliasFree k : Nat)
    (initVal delta : Int)
    (hsafe : osrNestedInt32Safe outerRem totalInner maxAbsDelta aliasFree = 1)
    (hk : k ≤ totalInner)
    (hinitLo : -(1073741824 : Int) ≤ initVal)
    (hinitHi : initVal ≤ (1073741824 : Int))
    (hdLo : -(maxAbsDelta : Int) ≤ delta)
    (hdHi : delta ≤ (maxAbsDelta : Int)) :
    -(140737488355328 : Int) ≤ initVal + (k : Int) * delta ∧
    initVal + (k : Int) * delta ≤ (140737488355327 : Int) := by
  unfold osrNestedInt32Safe at hsafe
  split at hsafe
  · rename_i hcond
    have hk_le : k ≤ 16777216 := Nat.le_trans hk hcond.2.1
    have hd_lo : -(1024 : Int) ≤ delta := by omega
    have hd_hi : delta ≤ (1024 : Int) := by omega
    have hmul_hi : (k : Int) * delta ≤ (k : Int) * 1024 :=
      Int.mul_le_mul_of_nonneg_left hd_hi (Int.natCast_nonneg k)
    have hmul_lo : (k : Int) * (-(1024 : Int)) ≤ (k : Int) * delta :=
      Int.mul_le_mul_of_nonneg_left hd_lo (Int.natCast_nonneg k)
    have hk_int : (k : Int) ≤ 16777216 := Int.ofNat_le.mpr hk_le
    omega
  · cases hsafe

/-- Negative control: aliasing (`aliasFree = 0`) or excessive inner work (`> 2^24`) is rejected. -/
theorem osrNestedInt32Safe_rejects_alias_or_overflow
    (outerRem totalInner maxAbsDelta : Nat) :
    (osrNestedInt32Safe outerRem totalInner maxAbsDelta 0 = 0) ∧
    (osrNestedInt32Safe outerRem 16777217 maxAbsDelta 1 = 0) := by
  simp [osrNestedInt32Safe]

/-- Production mirror of `abi.abi_osr_header_next_tier`. -/
def osrHeaderNextTier (curTier execOk isCompiled deoptCnt maxDeopts : Nat) : Nat :=
  if curTier = 3 then 3
  else if execOk = 1 then 1
  else if isCompiled = 0 then 3
  else if deoptCnt + 1 ≥ maxDeopts then 3
  else 2

/-- Per-header OSR state machine stays in `[0, 3]` and tier `3` (disabled) is absorbing. -/
theorem osrHeaderNextTier_bounded_and_absorbing
    (curTier execOk isCompiled deoptCnt maxDeopts : Nat) :
    (osrHeaderNextTier curTier execOk isCompiled deoptCnt maxDeopts ≤ 3) ∧
    (osrHeaderNextTier 3 execOk isCompiled deoptCnt maxDeopts = 3) := by
  unfold osrHeaderNextTier
  constructor
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega
  · simp

/-- Exhausting the per-header deopt budget permanently disables retries (`tier = 3`). -/
theorem osrHeaderNextTier_exhausted_disables
    (curTier deoptCnt maxDeopts : Nat)
    (hexh : deoptCnt + 1 ≥ maxDeopts) :
    osrHeaderNextTier curTier 0 1 deoptCnt maxDeopts = 3 := by
  unfold osrHeaderNextTier
  split
  · rfl
  · simp

-- =========================================================================
-- 22.6. General Dict/List Container OSR Safety, Deopt State Equivalence,
--       Index Bounds Elision, Zero-Deopt Steady-State & Unboxed Memory Safety
-- =========================================================================

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_osr_container_guard_ok`. -/
def osrContainerGuard (kindMatch shapeMatch versionMatch stOk : Nat) : Nat :=
  if kindMatch = 1 ∧ shapeMatch = 1 ∧ versionMatch = 1 ∧ stOk = 1 then 1 else 0

theorem osrContainerGuard_exact (kindMatch shapeMatch versionMatch stOk : Nat)
    (_hk : kindMatch ≤ 1) (_hs : shapeMatch ≤ 1) (_hv : versionMatch ≤ 1) (_ht : stOk ≤ 1) :
    (kindMatch = 1 ∧ shapeMatch = 1 ∧ versionMatch = 1 ∧ stOk = 1 →
      osrContainerGuard kindMatch shapeMatch versionMatch stOk = 1) ∧
    (kindMatch = 0 ∨ shapeMatch = 0 ∨ versionMatch = 0 ∨ stOk = 0 →
      osrContainerGuard kindMatch shapeMatch versionMatch stOk = 0) := by
  unfold osrContainerGuard
  constructor
  · intro h; simp [h]
  · intro h
    split
    · omega
    · rfl

theorem osrContainerGuard_rejects_kind_mismatch (shapeMatch versionMatch stOk : Nat) :
    osrContainerGuard 0 shapeMatch versionMatch stOk = 0 := by
  simp [osrContainerGuard]

theorem osrContainerGuard_rejects_shape_mismatch (kindMatch versionMatch stOk : Nat) :
    osrContainerGuard kindMatch 0 versionMatch stOk = 0 := by
  simp [osrContainerGuard]

theorem osrContainerGuard_rejects_version_drift (kindMatch shapeMatch stOk : Nat) :
    osrContainerGuard kindMatch shapeMatch 0 stOk = 0 := by
  simp [osrContainerGuard]

theorem osrContainerGuard_rejects_multithread_st (kindMatch shapeMatch versionMatch : Nat) :
    osrContainerGuard kindMatch shapeMatch versionMatch 0 = 0 := by
  simp [osrContainerGuard]

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_osr_deopt_commit_plan`. -/
def osrDeoptCommitPlan (deoptFlag excCode hasMut : Nat) : Nat :=
  if deoptFlag = 1 then
    if hasMut = 1 then 3 else 1
  else if excCode > 0 then 2
  else 0

theorem osrDeoptCommitPlan_exact (deoptFlag excCode hasMut : Nat)
    (_hd : deoptFlag ≤ 1) (_he : excCode ≤ 6) (_hm : hasMut ≤ 1) :
    (deoptFlag = 1 ∧ hasMut = 1 → osrDeoptCommitPlan deoptFlag excCode hasMut = 3) ∧
    (deoptFlag = 1 ∧ hasMut = 0 → osrDeoptCommitPlan deoptFlag excCode hasMut = 1) ∧
    (deoptFlag = 0 ∧ excCode > 0 → osrDeoptCommitPlan deoptFlag excCode hasMut = 2) ∧
    (deoptFlag = 0 ∧ excCode = 0 → osrDeoptCommitPlan deoptFlag excCode hasMut = 0) ∧
    osrDeoptCommitPlan deoptFlag excCode hasMut ≤ 3 := by
  unfold osrDeoptCommitPlan
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · split
    · split <;> omega
    · split <;> omega

theorem osrDeoptCommitPlan_rejects_postmut_deopt (excCode : Nat) :
    osrDeoptCommitPlan 1 excCode 1 = 3 := by
  simp [osrDeoptCommitPlan]

theorem osrDeoptCommitPlan_clean_deopt_premut_only (deoptFlag excCode hasMut : Nat)
    (hm : hasMut ≤ 1)
    (h : osrDeoptCommitPlan deoptFlag excCode hasMut = 1) :
    deoptFlag = 1 ∧ hasMut = 0 := by
  unfold osrDeoptCommitPlan at h
  split at h
  · split at h <;> omega
  · split at h <;> omega

theorem osrDeoptCommitPlan_exc_never_replays (excCode hasMut : Nat) (hpos : excCode > 0) :
    osrDeoptCommitPlan 0 excCode hasMut = 2 := by
  simp [osrDeoptCommitPlan, hpos]

theorem osrDeoptCommitPlan_normal_zero_deopt (hasMut : Nat) :
    osrDeoptCommitPlan 0 0 hasMut = 0 := by
  simp [osrDeoptCommitPlan]

/-- Abstract OSR container loop state for deopt state-equivalence & prefix-commit proofs. -/
structure OsrExecState where
  mem     : List Int
  cur     : Nat
  deopt   : Bool
  exc     : Nat
  mutated : Bool
  deriving DecidableEq

/-- Single-iteration transition of a container OSR body (guard -> optional mutation -> cursor advance). -/
inductive OsrIterOutcome where
  | ok    (nextMem : List Int)
  | deopt
  | raise (excCode : Nat)
  deriving DecidableEq

def stepOsrIter (st : OsrExecState) (out : OsrIterOutcome) : OsrExecState :=
  if st.deopt || st.exc ≠ 0 then st
  else match out with
    | .ok m     => { mem := m, cur := st.cur + 1, deopt := false, exc := 0, mutated := true }
    | .deopt    => { st with deopt := true }
    | .raise ec => { st with exc := ec }

def runOsrTrace : OsrExecState → List OsrIterOutcome → OsrExecState
  | st, []      => st
  | st, o :: os => runOsrTrace (stepOsrIter st o) os

/-- Reference VM loop step on normal (non-deopt, non-raising) iterations. -/
def stepVmIter (_mem : List Int) (cur : Nat) (nextMem : List Int) : List Int × Nat :=
  (nextMem, cur + 1)

def runVmTrace : List Int → Nat → List (List Int) → List Int × Nat
  | mem, cur, []      => (mem, cur)
  | mem, cur, m :: ms =>
    let p := stepVmIter mem cur m
    runVmTrace p.1 p.2 ms

theorem osrCleanDeopt_preserves_mem (st : OsrExecState) (h0 : st.deopt = false) (he : st.exc = 0) :
    (stepOsrIter st .deopt).mem = st.mem := by
  simp [stepOsrIter, h0, he]

theorem osrCleanDeopt_preserves_cursor (st : OsrExecState) (h0 : st.deopt = false) (he : st.exc = 0) :
    (stepOsrIter st .deopt).cur = st.cur := by
  simp [stepOsrIter, h0, he]

theorem osrNormalStep_eq_vmStep (st : OsrExecState) (m : List Int)
    (h0 : st.deopt = false) (he : st.exc = 0) :
    let st' := stepOsrIter st (.ok m)
    (st'.mem, st'.cur) = stepVmIter st.mem st.cur m := by
  simp [stepOsrIter, stepVmIter, h0, he]

theorem osrNormalLoop_eq_vmLoop :
    ∀ (ms : List (List Int)) (st : OsrExecState),
      st.deopt = false → st.exc = 0 →
      let st' := runOsrTrace st (ms.map OsrIterOutcome.ok)
      (st'.mem, st'.cur) = runVmTrace st.mem st.cur ms ∧ st'.deopt = false ∧ st'.exc = 0
  | [], st, hd, he => by
    simp [runOsrTrace, runVmTrace, hd, he]
  | m :: ms, st, hd, he => by
    simp only [List.map_cons, runOsrTrace, runVmTrace, stepOsrIter, stepVmIter, hd, he,
      ne_eq, not_true_eq_false, Bool.false_or]
    exact osrNormalLoop_eq_vmLoop ms { mem := m, cur := st.cur + 1, deopt := false, exc := 0, mutated := true } rfl rfl

theorem osrExcStep_commits_exact_prefix
    (prefixMs : List (List Int)) (tail : List OsrIterOutcome)
    (st : OsrExecState) (ec : Nat)
    (hd : st.deopt = false) (he : st.exc = 0) (hec : ec ≠ 0) :
    let finalSt := runOsrTrace st (prefixMs.map OsrIterOutcome.ok ++ (.raise ec :: tail))
    (finalSt.mem, finalSt.cur) = runVmTrace st.mem st.cur prefixMs ∧
    finalSt.deopt = false ∧ finalSt.exc = ec := by
  have hrun_append : ∀ (xs ys : List OsrIterOutcome) (s : OsrExecState),
      runOsrTrace s (xs ++ ys) = runOsrTrace (runOsrTrace s xs) ys := by
    intro xs
    induction xs with
    | nil => intro ys s; rfl
    | cons x xs ih => intro ys s; exact ih ys (stepOsrIter s x)
  have hstuck : ∀ (ys : List OsrIterOutcome) (s : OsrExecState),
      s.exc ≠ 0 → runOsrTrace s ys = s := by
    intro ys
    induction ys with
    | nil => intro s _; rfl
    | cons y ys ih =>
      intro s hs
      have hstep : stepOsrIter s y = s := by
        unfold stepOsrIter
        simp [hs]
      simp [runOsrTrace, hstep, ih s hs]
  dsimp only
  rw [hrun_append]
  have hpref := osrNormalLoop_eq_vmLoop prefixMs st hd he
  rcases hpref with ⟨hvm, hpd, hpe⟩
  have hstepRaise :
      stepOsrIter (runOsrTrace st (prefixMs.map OsrIterOutcome.ok)) (.raise ec) =
      { runOsrTrace st (prefixMs.map OsrIterOutcome.ok) with exc := ec } := by
    unfold stepOsrIter
    simp [hpd, hpe]
  simp only [runOsrTrace, hstepRaise]
  rw [hstuck tail { runOsrTrace st (prefixMs.map OsrIterOutcome.ok) with exc := ec } hec]
  exact ⟨hvm, hpd, rfl⟩

theorem osrPostMutDeopt_forbidden_by_plan (st : OsrExecState) (m : List Int)
    (hd : st.deopt = false) (he : st.exc = 0) :
    let st1 := stepOsrIter st (.ok m)
    let st2 := stepOsrIter st1 .deopt
    osrDeoptCommitPlan (if st2.deopt then 1 else 0) st2.exc (if st2.mutated then 1 else 0) = 3 := by
  simp [stepOsrIter, osrDeoptCommitPlan, hd, he]

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_osr_list_idx_elision_ok`. -/
def osrListIdxElision (idxLo idxHi listLen listMutatedLen : Int) : Nat :=
  if idxLo ≥ idxHi then 1
  else if idxLo ≥ 0 ∧ idxHi ≤ listLen ∧ listMutatedLen = 0 then 1
  else 0

theorem osrListIdxElision_elem_safe (idxLo idxHi listLen listMutatedLen idx : Int)
    (hok : osrListIdxElision idxLo idxHi listLen listMutatedLen = 1)
    (hlo : idxLo ≤ idx) (hhi : idx < idxHi) :
    0 ≤ idx ∧ idx < listLen ∧ listMutatedLen = 0 := by
  unfold osrListIdxElision at hok
  split at hok
  · omega
  · split at hok <;> omega

theorem osrListIdxElision_empty_vacuous (idxLo idxHi listLen listMutatedLen : Int)
    (hempty : idxLo ≥ idxHi) :
    osrListIdxElision idxLo idxHi listLen listMutatedLen = 1 := by
  unfold osrListIdxElision
  simp [hempty]

theorem osrListIdxElision_rejects_len_mutation (idxLo idxHi listLen : Int) (hne : idxLo < idxHi) :
    osrListIdxElision idxLo idxHi listLen 1 = 0 := by
  unfold osrListIdxElision
  split
  · omega
  · split <;> omega

theorem osrListIdxElision_rejects_neg_lo (idxLo idxHi listLen listMutatedLen : Int)
    (hne : idxLo < idxHi) (hneg : idxLo < 0) :
    osrListIdxElision idxLo idxHi listLen listMutatedLen = 0 := by
  unfold osrListIdxElision
  split
  · omega
  · split <;> omega

theorem osrListIdxElision_rejects_oob_hi (idxLo idxHi listLen listMutatedLen : Int)
    (hne : idxLo < idxHi) (hoob : idxHi > listLen) :
    osrListIdxElision idxLo idxHi listLen listMutatedLen = 0 := by
  unfold osrListIdxElision
  split
  · omega
  · split <;> omega

theorem osrListIdxElision_monotone_len (idxLo idxHi len1 len2 listMutatedLen : Int)
    (hok : osrListIdxElision idxLo idxHi len1 listMutatedLen = 1) (hle : len1 ≤ len2) :
    osrListIdxElision idxLo idxHi len2 listMutatedLen = 1 := by
  unfold osrListIdxElision at hok ⊢
  split at hok
  · rename_i he; simp [he]
  · split at hok
    · rename_i hne hc
      split
      · rfl
      · split
        · rfl
        · omega
    · cases hok

theorem osrListIdxElision_subrange_preserved (lo1 hi1 lo2 hi2 listLen listMutatedLen : Int)
    (hok : osrListIdxElision lo1 hi1 listLen listMutatedLen = 1)
    (h1 : lo1 < hi1) (hsubLo : lo1 ≤ lo2) (hsubHi : hi2 ≤ hi1) :
    osrListIdxElision lo2 hi2 listLen listMutatedLen = 1 := by
  unfold osrListIdxElision at hok ⊢
  split at hok
  · omega
  · split at hok
    · split
      · rfl
      · split
        · rfl
        · omega
    · cases hok

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_osr_steady_state_preserve`. -/
def osrSteadyStatePreserve (curTier guardPassed elemFitsUnboxed lenUnchanged : Nat) : Nat :=
  if curTier = 1 ∧ guardPassed = 1 ∧ elemFitsUnboxed = 1 ∧ lenUnchanged = 1 then 1 else 0

theorem osrSteadyState_zero_deopt (curTier guardPassed elemFitsUnboxed lenUnchanged deoptCnt maxDeopts : Nat)
    (hs : osrSteadyStatePreserve curTier guardPassed elemFitsUnboxed lenUnchanged = 1) :
    curTier = 1 ∧ osrHeaderNextTier curTier 1 1 deoptCnt maxDeopts = 1 := by
  unfold osrSteadyStatePreserve at hs
  split at hs
  · rename_i hc
    refine ⟨hc.1, ?_⟩
    rw [hc.1]
    simp [osrHeaderNextTier]
  · cases hs

def osrSteadyRun (n : Nat) (tier deopts maxDeopts : Nat) : Nat × Nat :=
  match n with
  | 0     => (tier, deopts)
  | k + 1 =>
    let nextT := osrHeaderNextTier tier 1 1 deopts maxDeopts
    osrSteadyRun k nextT deopts maxDeopts

theorem osrSteadyState_multi_iter_zero_deopt (n maxDeopts : Nat) :
    osrSteadyRun n 1 0 maxDeopts = (1, 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [osrSteadyRun, osrHeaderNextTier]
    exact ih

theorem osrSteadyState_rejects_non_compiled (curTier guardPassed elemFitsUnboxed lenUnchanged : Nat)
    (hnc : curTier ≠ 1) :
    osrSteadyStatePreserve curTier guardPassed elemFitsUnboxed lenUnchanged = 0 := by
  unfold osrSteadyStatePreserve
  split <;> omega

theorem osrSteadyState_rejects_guard_fail (curTier elemFitsUnboxed lenUnchanged : Nat) :
    osrSteadyStatePreserve curTier 0 elemFitsUnboxed lenUnchanged = 0 := by
  simp [osrSteadyStatePreserve]

theorem osrSteadyState_rejects_box_overflow (curTier guardPassed lenUnchanged : Nat) :
    osrSteadyStatePreserve curTier guardPassed 0 lenUnchanged = 0 := by
  simp [osrSteadyStatePreserve]

theorem osrSteadyState_rejects_len_change (curTier guardPassed elemFitsUnboxed : Nat) :
    osrSteadyStatePreserve curTier guardPassed elemFitsUnboxed 0 = 0 := by
  simp [osrSteadyStatePreserve]

theorem osrHeaderNextTier_steady_fixed_point (deoptCnt maxDeopts : Nat) :
    osrHeaderNextTier 1 1 1 deoptCnt maxDeopts = 1 := by
  simp [osrHeaderNextTier]

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_osr_unboxed_elem_mem_safe`. -/
def osrUnboxedElemMemSafe (elemIdx listLen bufBytes isAliased : Int) : Nat :=
  if elemIdx ≥ 0 ∧ elemIdx < listLen ∧ (elemIdx + 1) * 8 ≤ bufBytes ∧ isAliased = 0 then 1 else 0

theorem osrUnboxedElem_byte_offset_in_bounds (elemIdx listLen bufBytes isAliased : Int)
    (hok : osrUnboxedElemMemSafe elemIdx listLen bufBytes isAliased = 1) :
    0 ≤ elemIdx * 8 ∧ elemIdx * 8 + 8 ≤ bufBytes ∧ isAliased = 0 := by
  unfold osrUnboxedElemMemSafe at hok
  split at hok <;> omega

theorem osrUnboxedElem_aligned_8 (elemIdx : Int) :
    (elemIdx * 8) % 8 = 0 := by
  omega

theorem osrUnboxedElem_distinct_indices_disjoint_bytes (i j : Int) (hne : i ≠ j) :
    i * 8 + 8 ≤ j * 8 ∨ j * 8 + 8 ≤ i * 8 := by
  omega

theorem osrUnboxedElem_rejects_alias (elemIdx listLen bufBytes : Int) :
    osrUnboxedElemMemSafe elemIdx listLen bufBytes 1 = 0 := by
  simp [osrUnboxedElemMemSafe]

theorem osrUnboxedElem_rejects_neg_idx (elemIdx listLen bufBytes isAliased : Int) (hn : elemIdx < 0) :
    osrUnboxedElemMemSafe elemIdx listLen bufBytes isAliased = 0 := by
  unfold osrUnboxedElemMemSafe
  split <;> omega

theorem osrUnboxedElem_rejects_oob_idx (elemIdx listLen bufBytes isAliased : Int) (ho : elemIdx ≥ listLen) :
    osrUnboxedElemMemSafe elemIdx listLen bufBytes isAliased = 0 := by
  unfold osrUnboxedElemMemSafe
  split <;> omega

theorem osrUnboxedElem_rejects_short_buf (elemIdx listLen bufBytes isAliased : Int)
    (hs : (elemIdx + 1) * 8 > bufBytes) :
    osrUnboxedElemMemSafe elemIdx listLen bufBytes isAliased = 0 := by
  unfold osrUnboxedElemMemSafe
  split <;> omega

theorem osrUnboxedElem_hiOr_smallInt48_keep (hiOr : Nat) (h : hiOr < 140737488355328) :
    hiOr / 140737488355328 = 0 := by
  omega

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_osr_dict_slot_version_ok`. -/
def osrDictSlotVersionOk (verEntry verCur keyFastHashable tableMask : Nat) : Nat :=
  if verEntry = verCur ∧ keyFastHashable = 1 ∧ tableMask ≥ 7 then 1 else 0

theorem osrDictSlotVersion_probe_in_bounds (verEntry verCur keyFastHashable tableMask h : Nat)
    (hok : osrDictSlotVersionOk verEntry verCur keyFastHashable tableMask = 1) :
    verEntry = verCur ∧ h % (tableMask + 1) ≤ tableMask := by
  unfold osrDictSlotVersionOk at hok
  split at hok
  · rename_i hc
    have hlt : h % (tableMask + 1) < tableMask + 1 := Nat.mod_lt h (by omega)
    exact ⟨hc.1, by omega⟩
  · cases hok

theorem osrDictSlotVersion_rejects_stale_ver (verEntry verCur keyFastHashable tableMask : Nat)
    (hne : verEntry ≠ verCur) :
    osrDictSlotVersionOk verEntry verCur keyFastHashable tableMask = 0 := by
  unfold osrDictSlotVersionOk
  split <;> omega

theorem osrDictSlotVersion_rejects_unhashable_key (verEntry verCur tableMask : Nat) :
    osrDictSlotVersionOk verEntry verCur 0 tableMask = 0 := by
  simp [osrDictSlotVersionOk]

theorem osrDictSlotVersion_rejects_small_mask (verEntry verCur keyFastHashable tableMask : Nat)
    (hsm : tableMask < 7) :
    osrDictSlotVersionOk verEntry verCur keyFastHashable tableMask = 0 := by
  unfold osrDictSlotVersionOk
  split <;> omega

-- =========================================================================
-- 22.7. A-11 v2 `.kbc` v2 Proof-Carrying `FACT` Soundness, SHA-256 Sealing,
--       CFG Dominance, `DEF-295` FP Firewall & Memory Write Invalidation
-- =========================================================================

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_header_flags_ok`. -/
def kbcV2HeaderFlags (ver flags : Int) : Nat :=
  if flags < 0 then 0
  else if ver = 1 then
    if flags ≤ 127 ∧ (((flags / 32) % 2) = 0 ∨ (flags % 2) = 1) then 1 else 0
  else if ver = 2 then
    if flags ≤ 255 ∧ (((flags / 32) % 2) = 0 ∨ (flags % 2) = 1) then 1 else 0
  else 0

theorem kbcV2HeaderFlags_exact (ver flags : Int) :
    (ver ≠ 1 ∧ ver ≠ 2 → kbcV2HeaderFlags ver flags = 0) ∧
    (flags < 0 → kbcV2HeaderFlags ver flags = 0) ∧
    (ver = 1 ∧ flags ≥ 128 → kbcV2HeaderFlags ver flags = 0) ∧
    (ver = 2 ∧ flags > 255 → kbcV2HeaderFlags ver flags = 0) ∧
    (((flags / 32) % 2) = 1 ∧ (flags % 2) = 0 → kbcV2HeaderFlags ver flags = 0) := by
  unfold kbcV2HeaderFlags
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    by_cases hn : flags < 0
    · simp [hn]
    · simp [hn, h1, h2]
  · intro hn; simp [hn]
  · intro ⟨h1, h2⟩
    subst h1
    have hnn : ¬ (flags < 0) := by omega
    have hgt : ¬ (flags ≤ 127) := by omega
    simp [hnn, hgt]
  · intro ⟨h1, h2⟩
    subst h1
    have hnn : ¬ (flags < 0) := by omega
    have hgt : ¬ (flags ≤ 255) := by omega
    simp [hnn, hgt]
  · intro ⟨h1, h2⟩
    split
    · rfl
    · split
      · split <;> omega
      · split
        · split <;> omega
        · rfl

theorem kbcV2HeaderFlags_rejects_v1_has_facts :
    kbcV2HeaderFlags 1 128 = 0 ∧ kbcV2HeaderFlags 1 129 = 0 := by
  decide

theorem kbcV2HeaderFlags_accepts_v2_has_facts :
    kbcV2HeaderFlags 2 128 = 1 ∧ kbcV2HeaderFlags 2 129 = 1 := by
  decide

theorem kbcV2HeaderFlags_rejects_v2_high_bits (flags : Int) (h : flags ≥ 256) :
    kbcV2HeaderFlags 2 flags = 0 := by
  unfold kbcV2HeaderFlags
  have hnn : ¬ (flags < 0) := by omega
  have hgt : ¬ (flags ≤ 255) := by omega
  simp [hnn, hgt]

theorem kbcV2HeaderFlags_rejects_orphan_reloc_ext (ver : Int) :
    kbcV2HeaderFlags ver 32 = 0 ∧ kbcV2HeaderFlags ver 160 = 0 := by
  unfold kbcV2HeaderFlags
  constructor
  · split; rfl; split; decide; split; decide; rfl
  · split; rfl; split; decide; split; decide; rfl

theorem kbcV2HeaderFlags_rejects_bad_ver (ver flags : Int) (h1 : ver ≠ 1) (h2 : ver ≠ 2) :
    kbcV2HeaderFlags ver flags = 0 := by
  exact (kbcV2HeaderFlags_exact ver flags).1 ⟨h1, h2⟩

theorem kbcV2HeaderFlags_v1_subset_v2 (flags : Int) (h : kbcV2HeaderFlags 1 flags = 1) :
    kbcV2HeaderFlags 2 flags = 1 := by
  unfold kbcV2HeaderFlags at h ⊢
  by_cases hnn : flags < 0
  · simp [hnn] at h
  · simp only [hnn, ↓reduceIte] at h ⊢
    simp only [show (2 : Int) ≠ 1 by decide, ↓reduceIte]
    split at h
    · rename_i hc
      have h255 : flags ≤ 255 ∧ ((flags / 32) % 2 = 0 ∨ flags % 2 = 1) := ⟨by omega, hc.2⟩
      simp [h255]
    · cases h

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_target_match_ok`. -/
def kbcV2FactTargetMatch (targetKind factKind : Nat) : Nat :=
  if targetKind = 0 then
    if factKind ≤ 2 ∨ factKind = 4 then 1 else 0
  else if targetKind = 1 then
    if factKind = 3 ∨ factKind = 5 then 1 else 0
  else 0

theorem kbcV2FactTargetMatch_exact (targetKind factKind : Nat) :
    (targetKind = 0 ∧ (factKind ≤ 2 ∨ factKind = 4) → kbcV2FactTargetMatch targetKind factKind = 1) ∧
    (targetKind = 1 ∧ (factKind = 3 ∨ factKind = 5) → kbcV2FactTargetMatch targetKind factKind = 1) ∧
    (targetKind > 1 ∨ factKind > 5 → kbcV2FactTargetMatch targetKind factKind = 0) := by
  unfold kbcV2FactTargetMatch
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · intro h; rcases h with h | h
    · split; omega; split; omega; rfl
    · split; split <;> omega; split; split <;> omega; rfl

theorem kbcV2FactTargetMatch_ssa_mem_disjoint (factKind : Nat) :
    ¬ (kbcV2FactTargetMatch 0 factKind = 1 ∧ kbcV2FactTargetMatch 1 factKind = 1) := by
  unfold kbcV2FactTargetMatch
  intro ⟨h0, h1⟩
  simp at h0 h1
  omega

theorem kbcV2FactTargetMatch_rejects_ssa_disjoint :
    kbcV2FactTargetMatch 0 3 = 0 ∧ kbcV2FactTargetMatch 0 5 = 0 := by
  decide

theorem kbcV2FactTargetMatch_rejects_mem_intrange_ssa :
    kbcV2FactTargetMatch 1 0 = 0 ∧ kbcV2FactTargetMatch 1 1 = 0 ∧
    kbcV2FactTargetMatch 1 2 = 0 ∧ kbcV2FactTargetMatch 1 4 = 0 := by
  decide

theorem kbcV2FactTargetMatch_rejects_invalid_tags (targetKind factKind : Nat)
    (h : targetKind ≥ 2 ∨ factKind ≥ 6) :
    kbcV2FactTargetMatch targetKind factKind = 0 := by
  exact (kbcV2FactTargetMatch_exact targetKind factKind).2.2 (by omega)

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_bounds_ok`. -/
def kbcV2FactBounds (kindTag bw : Nat) (val0 val1 memRegion : Int) : Nat :=
  if kindTag = 0 ∨ kindTag = 5 then
    if val0 > val1 then 0
    else if bw = 1 then if val0 ≥ 0 ∧ val1 ≤ 1 then 1 else 0
    else if bw = 8 then if val0 ≥ -128 ∧ val1 ≤ 127 then 1 else 0
    else if bw = 16 then if val0 ≥ -32768 ∧ val1 ≤ 32767 then 1 else 0
    else if bw = 32 then if val0 ≥ -2147483648 ∧ val1 ≤ 2147483647 then 1 else 0
    else if bw = 64 then 1
    else 0
  else if kindTag = 1 ∨ kindTag = 2 then
    if val0 = 0 ∧ val1 = 0 then 1 else 0
  else if kindTag = 3 then
    if memRegion ≥ 0 ∧ val0 ≥ 0 ∧ val0 ≠ memRegion ∧ val1 = 0 then 1 else 0
  else if kindTag = 4 then
    if val0 ≥ 0 ∧ val0 ≤ 1000000 ∧ val1 = 0 then 1 else 0
  else 0

theorem kbcV2FactBounds_exact (kindTag bw : Nat) (val0 val1 memRegion : Int) :
    (kindTag > 5 → kbcV2FactBounds kindTag bw val0 val1 memRegion = 0) ∧
    ((kindTag = 0 ∨ kindTag = 5) ∧ val0 > val1 → kbcV2FactBounds kindTag bw val0 val1 memRegion = 0) ∧
    ((kindTag = 1 ∨ kindTag = 2) → (kbcV2FactBounds kindTag bw val0 val1 memRegion = 1 ↔ val0 = 0 ∧ val1 = 0)) ∧
    (kindTag = 3 → (kbcV2FactBounds kindTag bw val0 val1 memRegion = 1 ↔
      memRegion ≥ 0 ∧ val0 ≥ 0 ∧ val0 ≠ memRegion ∧ val1 = 0)) ∧
    (kindTag = 4 → (kbcV2FactBounds kindTag bw val0 val1 memRegion = 1 ↔
      val0 ≥ 0 ∧ val0 ≤ 1000000 ∧ val1 = 0)) := by
  unfold kbcV2FactBounds
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; split; omega; split; omega; split; omega; split; omega; rfl
  · intro ⟨hk, hv⟩; simp [hk, hv]
  · intro hk
    have h05 : ¬ (kindTag = 0 ∨ kindTag = 5) := by omega
    simp [h05, hk]
  · intro hk; subst hk; simp
  · intro hk; subst hk; simp

theorem kbcV2FactBounds_rejects_inverted_range (bw : Nat) (lo hi memRegion : Int) (h : lo > hi) :
    kbcV2FactBounds 0 bw lo hi memRegion = 0 ∧ kbcV2FactBounds 5 bw lo hi memRegion = 0 := by
  simp [kbcV2FactBounds, h]

theorem kbcV2FactBounds_rejects_i1_oob (lo hi memRegion : Int) (h : lo < 0 ∨ hi > 1) :
    kbcV2FactBounds 0 1 lo hi memRegion = 0 := by
  unfold kbcV2FactBounds
  have hbad : ¬ (lo ≥ 0 ∧ hi ≤ 1) := by omega
  by_cases hinv : lo > hi <;> simp [hinv, hbad]

theorem kbcV2FactBounds_rejects_i8_oob (lo hi memRegion : Int) (h : lo < -128 ∨ hi > 127) :
    kbcV2FactBounds 0 8 lo hi memRegion = 0 := by
  unfold kbcV2FactBounds
  have hbad : ¬ (lo ≥ -128 ∧ hi ≤ 127) := by omega
  by_cases hinv : lo > hi <;> simp [hinv, hbad]

theorem kbcV2FactBounds_rejects_i16_oob (lo hi memRegion : Int) (h : lo < -32768 ∨ hi > 32767) :
    kbcV2FactBounds 0 16 lo hi memRegion = 0 := by
  unfold kbcV2FactBounds
  have hbad : ¬ (lo ≥ -32768 ∧ hi ≤ 32767) := by omega
  by_cases hinv : lo > hi <;> simp [hinv, hbad]

theorem kbcV2FactBounds_rejects_i32_oob (lo hi memRegion : Int) (h : lo < -2147483648 ∨ hi > 2147483647) :
    kbcV2FactBounds 0 32 lo hi memRegion = 0 := by
  unfold kbcV2FactBounds
  have hbad : ¬ (lo ≥ -2147483648 ∧ hi ≤ 2147483647) := by omega
  by_cases hinv : lo > hi <;> simp [hinv, hbad]

theorem kbcV2FactBounds_rejects_bad_bw (bw : Nat) (lo hi memRegion : Int)
    (h : bw ≠ 1 ∧ bw ≠ 8 ∧ bw ≠ 16 ∧ bw ≠ 32 ∧ bw ≠ 64) :
    kbcV2FactBounds 0 bw lo hi memRegion = 0 := by
  unfold kbcV2FactBounds
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

theorem kbcV2FactBounds_rejects_self_disjoint (bw : Nat) (r : Int) :
    kbcV2FactBounds 3 bw r 0 r = 0 := by
  simp [kbcV2FactBounds]

theorem kbcV2FactBounds_disjoint_symmetric (bw : Nat) (r0 r1 : Int) :
    kbcV2FactBounds 3 bw r1 0 r0 = kbcV2FactBounds 3 bw r0 0 r1 := by
  unfold kbcV2FactBounds
  simp
  by_cases h : r0 ≥ 0 ∧ r1 ≥ 0 ∧ r1 ≠ r0
  · have h2 : r1 ≥ 0 ∧ r0 ≥ 0 ∧ r0 ≠ r1 := ⟨h.2.1, h.1, h.2.2.symm⟩
    simp [h, h2]
  · have h2 : ¬ (r1 ≥ 0 ∧ r0 ≥ 0 ∧ r0 ≠ r1) := by intro ⟨a, b, c⟩; exact h ⟨b, a, c.symm⟩
    simp [h, h2]

theorem kbcV2FactBounds_rejects_ulp_oob (bw : Nat) (ulp memRegion : Int) (h : ulp < 0 ∨ ulp > 1000000) :
    kbcV2FactBounds 4 bw ulp 0 memRegion = 0 := by
  unfold kbcV2FactBounds
  have hbad : ¬ (ulp ≥ 0 ∧ ulp ≤ 1000000) := by omega
  simp [hbad]

theorem kbcV2FactBounds_rejects_nonzero_payload_nsw_finite (bw : Nat) (v0 v1 memRegion : Int)
    (h : v0 ≠ 0 ∨ v1 ≠ 0) :
    kbcV2FactBounds 1 bw v0 v1 memRegion = 0 ∧ kbcV2FactBounds 2 bw v0 v1 memRegion = 0 := by
  unfold kbcV2FactBounds
  have hbad : ¬ (v0 = 0 ∧ v1 = 0) := by omega
  simp [hbad]

theorem kbcV2FactBounds_smallInt48_valid_i64 :
    kbcV2FactBounds 0 64 (-140737488355328) 140737488355327 (-1) = 1 := by
  decide

theorem kbcV2FactBounds_intrange_subinterval_valid (bw : Nat) (lo1 hi1 lo2 hi2 memRegion : Int)
    (hok : kbcV2FactBounds 0 bw lo1 hi1 memRegion = 1)
    (hle : lo2 ≤ hi2) (h1 : lo1 ≤ lo2) (h2 : hi2 ≤ hi1) :
    kbcV2FactBounds 0 bw lo2 hi2 memRegion = 1 := by
  unfold kbcV2FactBounds at hok ⊢
  simp only [true_or, ↓reduceIte] at hok ⊢
  have hnot1 : ¬ (lo1 > hi1) := by omega
  have hnot2 : ¬ (lo2 > hi2) := by omega
  simp only [hnot1, ↓reduceIte] at hok
  simp only [hnot2, ↓reduceIte]
  by_cases hb1 : bw = 1
  · subst hb1; simp at hok ⊢; omega
  · by_cases hb8 : bw = 8
    · subst hb8; simp at hok ⊢; omega
    · by_cases hb16 : bw = 16
      · subst hb16; simp at hok ⊢; omega
      · by_cases hb32 : bw = 32
        · subst hb32; simp at hok ⊢; omega
        · by_cases hb64 : bw = 64
          · subst hb64; simp
          · simp [hb1, hb8, hb16, hb32, hb64] at hok

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_sha256_tag_ok`. -/
def kbcV2FactSha256Tag (hasPrefix tagLen sepColonOk allHexOk digestEq : Nat) : Nat :=
  if tagLen = 0 then 0
  else if hasPrefix = 0 then 1
  else if tagLen ≥ 82 ∧ sepColonOk = 1 ∧ allHexOk = 1 ∧ digestEq = 1 then 1
  else 0

theorem kbcV2FactSha256Tag_exact (hasPrefix tagLen sepColonOk allHexOk digestEq : Nat)
    (_hp : hasPrefix ≤ 1) (_hs : sepColonOk ≤ 1) (_hh : allHexOk ≤ 1) (_hd : digestEq ≤ 1) :
    (tagLen = 0 → kbcV2FactSha256Tag hasPrefix tagLen sepColonOk allHexOk digestEq = 0) ∧
    (hasPrefix = 0 ∧ tagLen > 0 → kbcV2FactSha256Tag hasPrefix tagLen sepColonOk allHexOk digestEq = 1) ∧
    (hasPrefix = 1 → (kbcV2FactSha256Tag hasPrefix tagLen sepColonOk allHexOk digestEq = 1 ↔
      tagLen ≥ 82 ∧ sepColonOk = 1 ∧ allHexOk = 1 ∧ digestEq = 1)) := by
  unfold kbcV2FactSha256Tag
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨h1, _h2⟩
    have hne : tagLen ≠ 0 := by omega
    simp [hne, h1]
  · intro hp; subst hp
    constructor
    · intro h
      by_cases h0 : tagLen = 0
      · simp [h0] at h
      · simp [h0] at h; exact h
    · intro h; have hne : tagLen ≠ 0 := by omega
      simp [hne, h]

theorem kbcV2FactSha256Tag_rejects_empty (hasPrefix sepColonOk allHexOk digestEq : Nat) :
    kbcV2FactSha256Tag hasPrefix 0 sepColonOk allHexOk digestEq = 0 := by
  simp [kbcV2FactSha256Tag]

theorem kbcV2FactSha256Tag_rejects_tampered_digest (tagLen sepColonOk allHexOk : Nat) :
    kbcV2FactSha256Tag 1 tagLen sepColonOk allHexOk 0 = 0 := by
  unfold kbcV2FactSha256Tag
  split; rfl; simp

theorem kbcV2FactSha256Tag_rejects_short_tag (tagLen sepColonOk allHexOk digestEq : Nat) (hs : tagLen < 82) :
    kbcV2FactSha256Tag 1 tagLen sepColonOk allHexOk digestEq = 0 := by
  unfold kbcV2FactSha256Tag
  have hbad : ¬ (tagLen ≥ 82) := by omega
  by_cases h0 : tagLen = 0 <;> simp [h0, hbad]

theorem kbcV2FactSha256Tag_rejects_bad_hex (tagLen sepColonOk digestEq : Nat) :
    kbcV2FactSha256Tag 1 tagLen sepColonOk 0 digestEq = 0 := by
  unfold kbcV2FactSha256Tag
  split; rfl; simp

theorem kbcV2FactSha256Tag_rejects_missing_colon (tagLen allHexOk digestEq : Nat) :
    kbcV2FactSha256Tag 1 tagLen 0 allHexOk digestEq = 0 := by
  unfold kbcV2FactSha256Tag
  split; rfl; simp

theorem kbcV2FactSha256Tag_accepts_valid_sealed (tagLen : Nat) (h : tagLen ≥ 82) :
    kbcV2FactSha256Tag 1 tagLen 1 1 1 = 1 := by
  unfold kbcV2FactSha256Tag
  split; omega; simp [h]

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_dominance_ok`. -/
def kbcV2FactDominance (targetIsSsa : Nat) (defBb validBb bbCount : Int) (defDomValid entryDomValid : Nat) : Nat :=
  if validBb < 0 ∨ validBb ≥ bbCount ∨ entryDomValid = 0 then 0
  else if targetIsSsa = 1 then
    if defBb ≥ 0 ∧ defBb < bbCount ∧ defDomValid = 1 then 1 else 0
  else 1

theorem kbcV2FactDominance_exact (targetIsSsa : Nat) (defBb validBb bbCount : Int)
    (defDomValid entryDomValid : Nat) (_ht : targetIsSsa ≤ 1) :
    (validBb < 0 ∨ validBb ≥ bbCount ∨ entryDomValid = 0 →
      kbcV2FactDominance targetIsSsa defBb validBb bbCount defDomValid entryDomValid = 0) ∧
    (targetIsSsa = 1 ∧ (defBb < 0 ∨ defBb ≥ bbCount ∨ defDomValid = 0) →
      kbcV2FactDominance targetIsSsa defBb validBb bbCount defDomValid entryDomValid = 0) ∧
    (targetIsSsa = 0 ∧ 0 ≤ validBb ∧ validBb < bbCount ∧ entryDomValid = 1 →
      kbcV2FactDominance targetIsSsa defBb validBb bbCount defDomValid entryDomValid = 1) ∧
    (targetIsSsa = 1 ∧ 0 ≤ validBb ∧ validBb < bbCount ∧ entryDomValid = 1 ∧
      0 ≤ defBb ∧ defBb < bbCount ∧ defDomValid = 1 →
      kbcV2FactDominance targetIsSsa defBb validBb bbCount defDomValid entryDomValid = 1) := by
  unfold kbcV2FactDominance
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; split; rfl; omega
  · intro ⟨h1, h2⟩
    have hbad : ¬ (defBb ≥ 0 ∧ defBb < bbCount ∧ defDomValid = 1) := by omega
    by_cases h0 : validBb < 0 ∨ validBb ≥ bbCount ∨ entryDomValid = 0 <;> simp [h0, h1, hbad]
  · intro ⟨h1, _h2, _h3, _h4⟩; split; omega; simp [h1]
  · intro ⟨h1, _h2, _h3, _h4, h5, h6, h7⟩
    have hno : ¬ (validBb < 0 ∨ validBb ≥ bbCount ∨ entryDomValid = 0) := by omega
    have hok : defBb ≥ 0 ∧ defBb < bbCount ∧ defDomValid = 1 := ⟨h5, h6, h7⟩
    simp [hno, h1, hok]

theorem kbcV2FactDominance_rejects_unreachable (targetIsSsa : Nat) (defBb validBb bbCount : Int) (defDomValid : Nat) :
    kbcV2FactDominance targetIsSsa defBb validBb bbCount defDomValid 0 = 0 := by
  simp [kbcV2FactDominance]

theorem kbcV2FactDominance_rejects_non_dominating_def (defBb validBb bbCount : Int) (entryDomValid : Nat) :
    kbcV2FactDominance 1 defBb validBb bbCount 0 entryDomValid = 0 := by
  unfold kbcV2FactDominance
  split; rfl; simp

theorem kbcV2FactDominance_rejects_oob_bb (targetIsSsa : Nat) (defBb validBb bbCount : Int)
    (defDomValid entryDomValid : Nat) (hoob : validBb < 0 ∨ validBb ≥ bbCount) :
    kbcV2FactDominance targetIsSsa defBb validBb bbCount defDomValid entryDomValid = 0 := by
  unfold kbcV2FactDominance
  split; rfl; omega

theorem kbcV2FactDominance_ssa_def_self_valid (bb bbCount : Int) (h0 : 0 ≤ bb) (h1 : bb < bbCount) :
    kbcV2FactDominance 1 bb bb bbCount 1 1 = 1 := by
  unfold kbcV2FactDominance
  have hok : bb ≥ 0 ∧ bb < bbCount := ⟨h0, h1⟩
  split; omega; simp [hok]

theorem kbcV2FactDominance_mem_entry_valid (bbCount : Int) (hpos : 0 < bbCount) :
    kbcV2FactDominance 0 (-1) 0 bbCount 0 1 = 1 := by
  unfold kbcV2FactDominance
  split; omega; simp

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_authorizes_fp_relax` (`DEF-295`). -/
def kbcV2FactAuthorizesFpRelax (_factKind _isFastFpQuery : Nat) : Nat := 0

theorem kbcV2FactAuthorizesFpRelax_always_zero (factKind isFastFpQuery : Nat) :
    kbcV2FactAuthorizesFpRelax factKind isFastFpQuery = 0 := rfl

theorem kbcV2FiniteFloat_never_fast_fp :
    kbcV2FactAuthorizesFpRelax 2 1 = 0 := rfl

theorem kbcV2FiniteFloat_never_contract :
    kbcV2FactAuthorizesFpRelax 2 0 = 0 := rfl

theorem kbcV2ErrorBoundUlp_never_contract :
    kbcV2FactAuthorizesFpRelax 4 0 = 0 ∧ kbcV2FactAuthorizesFpRelax 4 1 = 0 := ⟨rfl, rfl⟩

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_nonzero_interval_ok`. -/
def kbcV2NonZero (lo hi : Int) : Nat :=
  if lo ≤ hi ∧ (lo ≥ 1 ∨ hi ≤ -1) then 1 else 0

theorem kbcV2NonZero_excludes_zero (lo hi x : Int)
    (hok : kbcV2NonZero lo hi = 1) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x ≠ 0 := by
  unfold kbcV2NonZero at hok
  split at hok <;> omega

theorem kbcV2NonZero_rejects_zero_crossing (lo hi : Int) (hlo : lo ≤ 0) (hhi : hi ≥ 0) :
    kbcV2NonZero lo hi = 0 := by
  unfold kbcV2NonZero
  split <;> omega

theorem kbcV2NonZero_rejects_inverted (lo hi : Int) (hinv : lo > hi) :
    kbcV2NonZero lo hi = 0 := by
  unfold kbcV2NonZero
  split <;> omega

theorem kbcV2NonZero_const_sound (c : Int) (hne : c ≠ 0) :
    kbcV2NonZero c c = 1 := by
  unfold kbcV2NonZero
  split
  · rfl
  · omega

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_nsw_emission_ok`. -/
def kbcV2NswOk (hasNoWrap isSigned isBounded : Nat) : Nat :=
  if hasNoWrap = 1 ∧ isSigned = 1 ∧ isBounded = 1 then 1 else 0

theorem kbcV2Nsw_requires_bounded_signed (hasNoWrap isSigned isBounded : Nat) :
    kbcV2NswOk hasNoWrap isSigned isBounded = 1 ↔ (hasNoWrap = 1 ∧ isSigned = 1 ∧ isBounded = 1) := by
  unfold kbcV2NswOk
  split <;> simp [*]

theorem kbcV2Nsw_rejects_wrap (isSigned isBounded : Nat) :
    kbcV2NswOk 0 isSigned isBounded = 0 := by
  simp [kbcV2NswOk]

theorem kbcV2Nsw_smallInt48_add_no_i64_overflow (a b : Int)
    (ha0 : -140737488355328 ≤ a) (ha1 : a ≤ 140737488355327)
    (hb0 : -140737488355328 ≤ b) (hb1 : b ≤ 140737488355327) :
    -(9223372036854775808 : Int) ≤ a + b ∧ a + b ≤ (9223372036854775807 : Int) ∧
    -(9223372036854775808 : Int) ≤ a - b ∧ a - b ≤ (9223372036854775807 : Int) := by
  omega

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_fact_finite_float_ok`. -/
def kbcV2FiniteFloatOk (sourceKind expBits maxExp : Nat) : Nat :=
  if sourceKind = 0 then if expBits < maxExp then 1 else 0
  else if sourceKind = 1 then 1
  else 0

theorem kbcV2FiniteFloat_rejects_nan_inf_f64 :
    kbcV2FiniteFloatOk 0 2047 2047 = 0 := by
  decide

theorem kbcV2FiniteFloat_rejects_nan_inf_f32 :
    kbcV2FiniteFloatOk 0 255 255 = 0 := by
  decide

theorem kbcV2FiniteFloat_rejects_unguarded (expBits maxExp : Nat) :
    kbcV2FiniteFloatOk 2 expBits maxExp = 0 := by
  simp [kbcV2FiniteFloatOk]

theorem kbcV2FiniteFloat_accepts_subnormal_and_zero :
    kbcV2FiniteFloatOk 0 0 2047 = 1 ∧ kbcV2FiniteFloatOk 0 0 255 = 1 ∧
    kbcV2FiniteFloatOk 0 1023 2047 = 1 := by
  decide

theorem kbcV2FiniteFloat_accepts_itofp (expBits maxExp : Nat) :
    kbcV2FiniteFloatOk 1 expBits maxExp = 1 := by
  simp [kbcV2FiniteFloatOk]

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_kbc_v2_mem_fact_invalidated`. -/
def kbcV2MemFactInvalidated (factIsMem : Nat) (factReg : Int) (mayWrite : Nat) (writeReg : Int) (provedDisj : Nat) : Nat :=
  if mayWrite = 0 ∨ factIsMem = 0 then 0
  else if writeReg < 0 ∨ factReg < 0 ∨ writeReg = factReg ∨ provedDisj = 0 then 1
  else 0

theorem kbcV2MemFactInvalidated_exact (factIsMem : Nat) (factReg : Int) (mayWrite : Nat) (writeReg : Int) (provedDisj : Nat) :
    (mayWrite = 0 ∨ factIsMem = 0 → kbcV2MemFactInvalidated factIsMem factReg mayWrite writeReg provedDisj = 0) ∧
    (mayWrite = 1 ∧ factIsMem = 1 ∧ (writeReg < 0 ∨ factReg < 0 ∨ writeReg = factReg ∨ provedDisj = 0) →
      kbcV2MemFactInvalidated factIsMem factReg mayWrite writeReg provedDisj = 1) ∧
    (mayWrite = 1 ∧ factIsMem = 1 ∧ writeReg ≥ 0 ∧ factReg ≥ 0 ∧ writeReg ≠ factReg ∧ provedDisj = 1 →
      kbcV2MemFactInvalidated factIsMem factReg mayWrite writeReg provedDisj = 0) := by
  unfold kbcV2MemFactInvalidated
  refine ⟨?_, ?_, ?_⟩
  · intro h; split; rfl; omega
  · intro ⟨h1, h2, h3⟩
    have hno1 : ¬ (mayWrite = 0 ∨ factIsMem = 0) := by omega
    simp [hno1, h3]
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    have hno1 : ¬ (mayWrite = 0 ∨ factIsMem = 0) := by omega
    have hno2 : ¬ (writeReg < 0 ∨ factReg < 0 ∨ writeReg = factReg ∨ provedDisj = 0) := by omega
    simp [hno1, hno2]

theorem kbcV2MemFactInvalidated_ssa_unaffected (factReg writeReg : Int) (mayWrite provedDisj : Nat) :
    kbcV2MemFactInvalidated 0 factReg mayWrite writeReg provedDisj = 0 := by
  simp [kbcV2MemFactInvalidated]

theorem kbcV2MemFactInvalidated_drops_same_region (r : Int) (provedDisj : Nat) :
    kbcV2MemFactInvalidated 1 r 1 r provedDisj = 1 := by
  simp [kbcV2MemFactInvalidated]

theorem kbcV2MemFactInvalidated_drops_unknown_write (factReg : Int) (provedDisj : Nat) :
    kbcV2MemFactInvalidated 1 factReg 1 (-1) provedDisj = 1 := by
  unfold kbcV2MemFactInvalidated
  simp

theorem kbcV2MemFactInvalidated_drops_unproved_disjoint (factReg writeReg : Int) :
    kbcV2MemFactInvalidated 1 factReg 1 writeReg 0 = 1 := by
  simp [kbcV2MemFactInvalidated]

theorem kbcV2MemFactInvalidated_preserves_proved_disjoint (factReg writeReg : Int)
    (hf : factReg ≥ 0) (hw : writeReg ≥ 0) (hne : writeReg ≠ factReg) :
    kbcV2MemFactInvalidated 1 factReg 1 writeReg 1 = 0 := by
  exact (kbcV2MemFactInvalidated_exact 1 factReg 1 writeReg 1).2.2 ⟨rfl, rfl, hw, hf, hne, rfl⟩

theorem kbcV2MemFactInvalidated_noop_on_read (factIsMem provedDisj : Nat) (factReg writeReg : Int) :
    kbcV2MemFactInvalidated factIsMem factReg 0 writeReg provedDisj = 0 := by
  simp [kbcV2MemFactInvalidated]

-- =========================================================================
-- 22.8. A-11 v2 `TargetCaps` (`OPT-06`), `DEF-296` Independent Bitmanip
--       & `DEF-295` 4-Way FP Contract Separation
-- =========================================================================

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_target_x64_bitmanip_native` (`DEF-296`). -/
def targetX64Bitmanip (opKind hasPopcnt hasLzcnt hasBmi1 : Nat) : Nat :=
  if opKind = 0 then hasPopcnt
  else if opKind = 1 then hasLzcnt
  else hasBmi1

theorem targetX64Bitmanip_exact (opKind hasPopcnt hasLzcnt hasBmi1 : Nat) :
    (opKind = 0 → targetX64Bitmanip opKind hasPopcnt hasLzcnt hasBmi1 = hasPopcnt) ∧
    (opKind = 1 → targetX64Bitmanip opKind hasPopcnt hasLzcnt hasBmi1 = hasLzcnt) ∧
    (opKind = 2 → targetX64Bitmanip opKind hasPopcnt hasLzcnt hasBmi1 = hasBmi1) := by
  unfold targetX64Bitmanip
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp

theorem targetX64Bitmanip_popcnt_independent_of_bmi1_lzcnt (hasLzcnt hasBmi1 : Nat) :
    targetX64Bitmanip 0 0 hasLzcnt hasBmi1 = 0 ∧ targetX64Bitmanip 0 1 hasLzcnt hasBmi1 = 1 := by
  simp [targetX64Bitmanip]

theorem targetX64Bitmanip_lzcnt_independent_of_popcnt_bmi1 (hasPopcnt hasBmi1 : Nat) :
    targetX64Bitmanip 1 hasPopcnt 0 hasBmi1 = 0 ∧ targetX64Bitmanip 1 hasPopcnt 1 hasBmi1 = 1 := by
  simp [targetX64Bitmanip]

theorem targetX64Bitmanip_bmi1_independent_of_popcnt_lzcnt (hasPopcnt hasLzcnt : Nat) :
    targetX64Bitmanip 2 hasPopcnt hasLzcnt 0 = 0 ∧ targetX64Bitmanip 2 hasPopcnt hasLzcnt 1 = 1 := by
  simp [targetX64Bitmanip]

theorem targetX64Bitmanip_x64_v1_all_disabled :
    targetX64Bitmanip 0 0 0 0 = 0 ∧ targetX64Bitmanip 1 0 0 0 = 0 ∧ targetX64Bitmanip 2 0 0 0 = 0 := by
  decide

theorem targetX64Bitmanip_x64_v2_only_popcnt :
    targetX64Bitmanip 0 1 0 0 = 1 ∧ targetX64Bitmanip 1 1 0 0 = 0 ∧ targetX64Bitmanip 2 1 0 0 = 0 := by
  decide

theorem targetX64Bitmanip_x64_v3_all_enabled :
    targetX64Bitmanip 0 1 1 1 = 1 ∧ targetX64Bitmanip 1 1 1 1 = 1 ∧ targetX64Bitmanip 2 1 1 1 = 1 := by
  decide

theorem targetFeatBits_def296_pairwise_disjoint :
    let bmi1   : BitVec 64 := (1#64) <<< 11
    let popcnt : BitVec 64 := (1#64) <<< 33
    let lzcnt  : BitVec 64 := (1#64) <<< 34
    (bmi1 &&& popcnt = 0#64) ∧ (bmi1 &&& lzcnt = 0#64) ∧ (popcnt &&& lzcnt = 0#64) := by
  decide

theorem targetFeatBits_def296_all_nonzero :
    let bmi1   : BitVec 64 := (1#64) <<< 11
    let popcnt : BitVec 64 := (1#64) <<< 33
    let lzcnt  : BitVec 64 := (1#64) <<< 34
    bmi1 ≠ 0#64 ∧ popcnt ≠ 0#64 ∧ lzcnt ≠ 0#64 := by
  decide

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_target_fma_single_round_ok` (`DEF-295`). -/
def targetFmaSingleRound (archKind hasHwFma isF32 : Nat) : Nat :=
  if archKind = 0 then hasHwFma
  else if archKind = 1 then if hasHwFma = 1 ∨ isF32 = 1 then 1 else 0
  else 0

theorem targetFmaSingleRound_exact (archKind hasHwFma isF32 : Nat) :
    (archKind = 2 → targetFmaSingleRound archKind hasHwFma isF32 = 0) ∧
    (archKind = 0 → targetFmaSingleRound archKind hasHwFma isF32 = hasHwFma) ∧
    (archKind = 1 ∧ hasHwFma = 0 ∧ isF32 = 0 → targetFmaSingleRound archKind hasHwFma isF32 = 0) ∧
    (archKind = 1 ∧ (hasHwFma = 1 ∨ isF32 = 1) → targetFmaSingleRound archKind hasHwFma isF32 = 1) := by
  unfold targetFmaSingleRound
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; simp
  · intro h; subst h; simp
  · intro ⟨h1, h2, h3⟩; subst h1; simp [h2, h3]
  · intro ⟨h1, h2⟩; subst h1; simp [h2]

theorem targetFmaSingleRound_x64_no_hw_rejects_f64 :
    targetFmaSingleRound 1 0 0 = 0 := by
  decide

theorem targetFmaSingleRound_x64_hw_accepts_f64 :
    targetFmaSingleRound 1 1 0 = 1 := by
  decide

theorem targetFmaSingleRound_wasm_always_rejects (hasHwFma isF32 : Nat) :
    targetFmaSingleRound 2 hasHwFma isF32 = 0 := by
  simp [targetFmaSingleRound]

theorem targetFmaSingleRound_a64_requires_hw_fma :
    targetFmaSingleRound 0 0 0 = 0 ∧ targetFmaSingleRound 0 1 0 = 1 := by
  decide

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_target_fp_contract_allowed` (`DEF-295`). -/
def targetFpContractAllowed (mode hasHwFma : Nat) : Nat :=
  if mode = 1 then hasHwFma else 0

theorem targetFpContractAllowed_exact (mode hasHwFma : Nat) :
    (mode = 1 → targetFpContractAllowed mode hasHwFma = hasHwFma) ∧
    (mode ≠ 1 → targetFpContractAllowed mode hasHwFma = 0) := by
  unfold targetFpContractAllowed
  constructor
  · intro h; simp [h]
  · intro h; simp [h]

theorem targetFpContract_strictFma_never_contracts (hasHwFma : Nat) :
    targetFpContractAllowed 0 hasHwFma = 0 := by
  simp [targetFpContractAllowed]

theorem targetFpContract_finiteOnly_never_contracts (hasHwFma : Nat) :
    targetFpContractAllowed 2 hasHwFma = 0 := by
  simp [targetFpContractAllowed]

theorem targetFpContract_errorBound_never_contracts (hasHwFma : Nat) :
    targetFpContractAllowed 3 hasHwFma = 0 := by
  simp [targetFpContractAllowed]

theorem targetFpContract_requires_hw_fma (mode : Nat) :
    targetFpContractAllowed mode 0 = 0 := by
  unfold targetFpContractAllowed
  split <;> rfl

theorem targetFpContract_contractAllowed_with_hw_true :
    targetFpContractAllowed 1 1 = 1 := by
  decide

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_target_caps_lowering_path`. -/
def targetCapsLoweringPath (hasIsa hasPath kirLegal : Nat) : Nat :=
  if hasIsa = 1 ∧ hasPath = 1 then 0
  else if kirLegal = 1 then 1
  else 2

theorem targetCapsLoweringPath_exact (hasIsa hasPath kirLegal : Nat) :
    (hasIsa = 1 ∧ hasPath = 1 → targetCapsLoweringPath hasIsa hasPath kirLegal = 0) ∧
    ((hasIsa = 0 ∨ hasPath = 0) ∧ kirLegal = 1 → targetCapsLoweringPath hasIsa hasPath kirLegal = 1) ∧
    ((hasIsa = 0 ∨ hasPath = 0) ∧ kirLegal = 0 → targetCapsLoweringPath hasIsa hasPath kirLegal = 2) ∧
    targetCapsLoweringPath hasIsa hasPath kirLegal ≤ 2 := by
  unfold targetCapsLoweringPath
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨_h1, h2⟩
    have hno : ¬ (hasIsa = 1 ∧ hasPath = 1) := by omega
    simp [hno, h2]
  · intro ⟨_h1, h2⟩
    have hno : ¬ (hasIsa = 1 ∧ hasPath = 1) := by omega
    simp [hno, h2]
  · split; omega; split <;> omega

theorem targetCapsLoweringPath_native_priority (kirLegal : Nat) :
    targetCapsLoweringPath 1 1 kirLegal = 0 := by
  simp [targetCapsLoweringPath]

theorem targetCapsLoweringPath_legalize_fallback :
    targetCapsLoweringPath 0 0 1 = 1 ∧ targetCapsLoweringPath 1 0 1 = 1 := by
  decide

theorem targetCapsLoweringPath_rejects_unlowerable :
    targetCapsLoweringPath 0 0 0 = 2 ∧ targetCapsLoweringPath 1 0 0 = 2 ∧ targetCapsLoweringPath 0 1 0 = 2 := by
  decide

/-- Production mirror of `abi/kbc_facts_spec.taut::abi_target_cap_tier`. -/
def targetCapTier (vecBytes : Nat) : Nat :=
  if vecBytes ≥ 32 then 2
  else if vecBytes ≥ 16 then 1
  else 0

theorem targetCapTier_exact (vecBytes : Nat) :
    (vecBytes < 16 → targetCapTier vecBytes = 0) ∧
    (16 ≤ vecBytes ∧ vecBytes < 32 → targetCapTier vecBytes = 1) ∧
    (32 ≤ vecBytes → targetCapTier vecBytes = 2) ∧
    targetCapTier vecBytes ≤ 2 := by
  unfold targetCapTier
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h32 : ¬ (vecBytes ≥ 32) := by omega
    have h16 : ¬ (vecBytes ≥ 16) := by omega
    simp [h32, h16]
  · intro ⟨h1, h2⟩
    have h32 : ¬ (vecBytes ≥ 32) := by omega
    have h16 : vecBytes ≥ 16 := by omega
    simp [h32, h16]
  · intro h; simp [h]
  · split; omega; split <;> omega

theorem targetCapTier_monotone (v1 v2 : Nat) (hle : v1 ≤ v2) :
    targetCapTier v1 ≤ targetCapTier v2 := by
  unfold targetCapTier
  by_cases a32 : v1 ≥ 32 <;> by_cases b32 : v2 ≥ 32 <;>
    by_cases a16 : v1 ≥ 16 <;> by_cases b16 : v2 ≥ 16 <;>
    simp [a32, b32, a16, b16] <;> omega

theorem targetCapTier_v128_requires_16b (vecBytes : Nat) :
    targetCapTier vecBytes ≥ 1 ↔ vecBytes ≥ 16 := by
  unfold targetCapTier
  by_cases h32 : vecBytes ≥ 32 <;> by_cases h16 : vecBytes ≥ 16 <;> simp [h32, h16] <;> omega

theorem targetCapTier_v256_requires_32b (vecBytes : Nat) :
    targetCapTier vecBytes = 2 ↔ vecBytes ≥ 32 := by
  unfold targetCapTier
  by_cases h32 : vecBytes ≥ 32 <;> by_cases h16 : vecBytes ≥ 16 <;> simp [h32, h16] <;> omega

-- =========================================================================
-- 22.9. OSR & Tier-2 JIT Guard/Deopt Rollback, Integer Overflow to `PyInt`,
--       `range(len(xs))` BCE, Float-List Stores, `min`/`max` & Borrowed-Local RC
-- =========================================================================

/-- Production mirror of `abi/osr_jit_spec.taut::abi_osr_frame_writeback_ok`. -/
def osrFrameWritebackOk (isMod allowUnb wasWritten isIterTarget didIter : Nat) : Nat :=
  if isMod = 0 then 0
  else if allowUnb = 1 ∧ wasWritten = 0 then 0
  else if isIterTarget = 1 ∧ didIter = 0 then 0
  else 1

theorem osrFrameWriteback_exact (isMod allowUnb wasWritten isIterTarget didIter : Nat)
    (_hm : isMod ≤ 1) (_ha : allowUnb ≤ 1) (_hw : wasWritten ≤ 1)
    (_ht : isIterTarget ≤ 1) (_hd : didIter ≤ 1) :
    (isMod = 0 → osrFrameWritebackOk isMod allowUnb wasWritten isIterTarget didIter = 0) ∧
    (allowUnb = 1 ∧ wasWritten = 0 → osrFrameWritebackOk isMod allowUnb wasWritten isIterTarget didIter = 0) ∧
    (isIterTarget = 1 ∧ didIter = 0 → osrFrameWritebackOk isMod allowUnb wasWritten isIterTarget didIter = 0) ∧
    (isMod = 1 ∧ (allowUnb = 0 ∨ wasWritten = 1) ∧ (isIterTarget = 0 ∨ didIter = 1) →
      osrFrameWritebackOk isMod allowUnb wasWritten isIterTarget didIter = 1) ∧
    osrFrameWritebackOk isMod allowUnb wasWritten isIterTarget didIter ≤ 1 := by
  unfold osrFrameWritebackOk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨h1, h2⟩; by_cases hm0 : isMod = 0 <;> simp [hm0, h1, h2]
  · intro ⟨h1, h2⟩
    by_cases hm0 : isMod = 0
    · simp [hm0]
    · by_cases hau : allowUnb = 1 ∧ wasWritten = 0 <;> simp [hm0, hau, h1, h2]
  · intro ⟨h1, h2, h3⟩
    have hm0 : isMod ≠ 0 := by omega
    have hau : ¬ (allowUnb = 1 ∧ wasWritten = 0) := by omega
    have hit : ¬ (isIterTarget = 1 ∧ didIter = 0) := by omega
    simp [hm0, hau, hit]
  · split; omega; split; omega; split <;> omega

theorem osrFrameWriteback_skips_unmodified (allowUnb wasWritten isIterTarget didIter : Nat) :
    osrFrameWritebackOk 0 allowUnb wasWritten isIterTarget didIter = 0 := by
  simp [osrFrameWritebackOk]

theorem osrFrameWriteback_skips_unwritten_allow_unb (isMod isIterTarget didIter : Nat) :
    osrFrameWritebackOk isMod 1 0 isIterTarget didIter = 0 := by
  unfold osrFrameWritebackOk
  by_cases hm0 : isMod = 0 <;> simp [hm0]

theorem osrFrameWriteback_skips_zero_trip_iter_target (isMod allowUnb wasWritten : Nat) :
    osrFrameWritebackOk isMod allowUnb wasWritten 1 0 = 0 := by
  unfold osrFrameWritebackOk
  by_cases hm0 : isMod = 0
  · simp [hm0]
  · by_cases hau : allowUnb = 1 ∧ wasWritten = 0 <;> simp [hm0, hau]

theorem osrFrameWriteback_commits_written_var :
    osrFrameWritebackOk 1 1 1 0 0 = 1 ∧ osrFrameWritebackOk 1 0 0 1 1 = 1 := by
  decide

/-- Frame variable kinds supported across Pivot's OSR entry/exit bridge (`dict`, `list`, `float`, `int`). -/
inductive OsrVarKind where
  | dictKind
  | listKind
  | floatKind
  | intKind
  deriving DecidableEq

/-- Abstract VM frame slot with OSR writeback metadata. -/
structure OsrFrameSlot where
  kind         : OsrVarKind
  entryVal     : Int
  osrVal       : Int
  isMod        : Bool
  allowUnb     : Bool
  wasWritten   : Bool
  isIterTarget : Bool
  deriving DecidableEq

def applyOsrSlotWriteback (s : OsrFrameSlot) (didIter : Bool) : Int :=
  if osrFrameWritebackOk
      (if s.isMod then 1 else 0)
      (if s.allowUnb then 1 else 0)
      (if s.wasWritten then 1 else 0)
      (if s.isIterTarget then 1 else 0)
      (if didIter then 1 else 0) = 1
  then s.osrVal
  else s.entryVal

theorem osrFrameWriteback_zero_trip_preserves_iter_binding (s : OsrFrameSlot) (ht : s.isIterTarget = true) :
    applyOsrSlotWriteback s false = s.entryVal := by
  unfold applyOsrSlotWriteback
  rw [ht]
  simp [osrFrameWriteback_skips_zero_trip_iter_target]

theorem osrFrameWriteback_unmodified_preserves_entry (s : OsrFrameSlot) (didIter : Bool) (hm : s.isMod = false) :
    applyOsrSlotWriteback s didIter = s.entryVal := by
  unfold applyOsrSlotWriteback
  rw [hm]
  simp [osrFrameWriteback_skips_unmodified]

theorem osrFrameWriteback_unwritten_unbound_preserves_entry (s : OsrFrameSlot) (didIter : Bool)
    (ha : s.allowUnb = true) (hw : s.wasWritten = false) :
    applyOsrSlotWriteback s didIter = s.entryVal := by
  unfold applyOsrSlotWriteback
  rw [ha, hw]
  simp [osrFrameWriteback_skips_unwritten_allow_unb]

theorem osrFrameWriteback_all_four_kinds_commit (k : OsrVarKind) (ev ov : Int) :
    applyOsrSlotWriteback
      { kind := k, entryVal := ev, osrVal := ov, isMod := true, allowUnb := false, wasWritten := true, isIterTarget := false }
      true = ov := by
  cases k <;> simp [applyOsrSlotWriteback, osrFrameWritebackOk]

/-- Production mirror of `abi/osr_jit_spec.taut::abi_jit_deopt_rollback_sound`. -/
def jitDeoptRollbackSound (guardPassed mutatedBefore ioBefore : Nat) (rcDelta : Int) : Nat :=
  if guardPassed = 0 ∧ mutatedBefore = 0 ∧ ioBefore = 0 ∧ rcDelta = 0 then 1 else 0

theorem jitDeoptRollback_exact (guardPassed mutatedBefore ioBefore : Nat) (rcDelta : Int)
    (_hg : guardPassed ≤ 1) (_hm : mutatedBefore ≤ 1) (_hi : ioBefore ≤ 1) :
    (guardPassed = 1 → jitDeoptRollbackSound guardPassed mutatedBefore ioBefore rcDelta = 0) ∧
    (mutatedBefore = 1 ∨ ioBefore = 1 ∨ rcDelta ≠ 0 →
      jitDeoptRollbackSound guardPassed mutatedBefore ioBefore rcDelta = 0) ∧
    (guardPassed = 0 ∧ mutatedBefore = 0 ∧ ioBefore = 0 ∧ rcDelta = 0 →
      jitDeoptRollbackSound guardPassed mutatedBefore ioBefore rcDelta = 1) ∧
    jitDeoptRollbackSound guardPassed mutatedBefore ioBefore rcDelta ≤ 1 := by
  unfold jitDeoptRollbackSound
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    split
    · omega
    · rfl
  · intro h; simp [h]
  · split <;> omega

theorem jitDeoptRollback_rejects_passed_guard (mutatedBefore ioBefore : Nat) (rcDelta : Int) :
    jitDeoptRollbackSound 1 mutatedBefore ioBefore rcDelta = 0 := by
  simp [jitDeoptRollbackSound]

theorem jitDeoptRollback_rejects_postmut (guardPassed ioBefore : Nat) (rcDelta : Int) :
    jitDeoptRollbackSound guardPassed 1 ioBefore rcDelta = 0 := by
  simp [jitDeoptRollbackSound]

theorem jitDeoptRollback_rejects_post_io (guardPassed mutatedBefore : Nat) (rcDelta : Int) :
    jitDeoptRollbackSound guardPassed mutatedBefore 1 rcDelta = 0 := by
  simp [jitDeoptRollbackSound]

theorem jitDeoptRollback_rejects_rc_leak (guardPassed mutatedBefore ioBefore : Nat) :
    jitDeoptRollbackSound guardPassed mutatedBefore ioBefore 1 = 0 ∧
    jitDeoptRollbackSound guardPassed mutatedBefore ioBefore (-1) = 0 := by
  simp [jitDeoptRollbackSound]

/-- Observable side-effect state for speculative Tier-2 guard rollback proofs. -/
structure DeoptObsState where
  heap  : List Int
  ioLog : List Nat
  rcSum : Int
  deriving DecidableEq

def applyGuardedPrefix (s : DeoptObsState) (mutHeap : Option (List Int)) (ioEv : Option Nat) (rcDelta : Int) :
    DeoptObsState :=
  { heap := mutHeap.getD s.heap,
    ioLog := match ioEv with | some e => s.ioLog ++ [e] | none => s.ioLog,
    rcSum := s.rcSum + rcDelta }

theorem jitDeoptRollback_zero_observable_leak
    (s : DeoptObsState) (mutHeap : Option (List Int)) (ioEv : Option Nat) (rcDelta : Int)
    (hok : jitDeoptRollbackSound 0 (if mutHeap.isSome then 1 else 0) (if ioEv.isSome then 1 else 0) rcDelta = 1) :
    applyGuardedPrefix s mutHeap ioEv rcDelta = s := by
  cases mutHeap with
  | some _ => simp [jitDeoptRollbackSound] at hok
  | none =>
    cases ioEv with
    | some _ => simp [jitDeoptRollbackSound] at hok
    | none =>
      unfold jitDeoptRollbackSound at hok
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and] at hok
      have hrc : rcDelta = 0 := by split at hok <;> omega
      subst hrc
      simp [applyGuardedPrefix]

theorem jitDeoptRollback_postmut_counterexample :
    let s : DeoptObsState := { heap := [1, 2], ioLog := [], rcSum := 4 }
    applyGuardedPrefix s (some [99, 2]) none 0 ≠ s ∧
    jitDeoptRollbackSound 0 1 0 0 = 0 := by
  decide

theorem jitDeoptRollback_postio_counterexample :
    let s : DeoptObsState := { heap := [1, 2], ioLog := [], rcSum := 4 }
    applyGuardedPrefix s none (some 42) 0 ≠ s ∧
    jitDeoptRollbackSound 0 0 1 0 = 0 := by
  decide

/-- Production mirror of `abi/osr_jit_spec.taut::abi_jit_int_overflow_deopt_plan`. -/
def jitIntOverflowDeoptPlan (fitsI64 needBox48 fitsSmall48 : Nat) : Nat :=
  if fitsI64 = 0 then 2
  else if needBox48 = 1 then
    if fitsSmall48 = 1 then 1 else 2
  else 0

theorem jitIntOverflowDeopt_exact (fitsI64 needBox48 fitsSmall48 : Nat)
    (_hf : fitsI64 ≤ 1) (_hn : needBox48 ≤ 1) (_hs : fitsSmall48 ≤ 1) :
    (fitsI64 = 0 → jitIntOverflowDeoptPlan fitsI64 needBox48 fitsSmall48 = 2) ∧
    (fitsI64 = 1 ∧ needBox48 = 1 ∧ fitsSmall48 = 0 → jitIntOverflowDeoptPlan fitsI64 needBox48 fitsSmall48 = 2) ∧
    (fitsI64 = 1 ∧ needBox48 = 1 ∧ fitsSmall48 = 1 → jitIntOverflowDeoptPlan fitsI64 needBox48 fitsSmall48 = 1) ∧
    (fitsI64 = 1 ∧ needBox48 = 0 → jitIntOverflowDeoptPlan fitsI64 needBox48 fitsSmall48 = 0) ∧
    jitIntOverflowDeoptPlan fitsI64 needBox48 fitsSmall48 ≤ 2 := by
  unfold jitIntOverflowDeoptPlan
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨h1, h2, h3⟩; simp [h1, h2, h3]
  · intro ⟨h1, h2, h3⟩; simp [h1, h2, h3]
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · split; omega; split; (split <;> omega); omega

theorem jitIntOverflowDeopt_i64_ovf_always_deopts (needBox48 fitsSmall48 : Nat) :
    jitIntOverflowDeoptPlan 0 needBox48 fitsSmall48 = 2 := by
  simp [jitIntOverflowDeoptPlan]

theorem jitIntOverflowDeopt_big_small48_deopts :
    jitIntOverflowDeoptPlan 1 1 0 = 2 := by
  decide

theorem jitIntOverflowDeopt_small48_boxes :
    jitIntOverflowDeoptPlan 1 1 1 = 1 := by
  decide

theorem jitIntOverflowDeopt_unboxed_stays_i64 (fitsSmall48 : Nat) :
    jitIntOverflowDeoptPlan 1 0 fitsSmall48 = 0 := by
  simp [jitIntOverflowDeoptPlan]

/-- Production mirror of `abi/osr_jit_spec.taut::abi_jit_i64_add_no_overflow`. -/
def jitI64AddNoOverflow (a b : Int) : Nat :=
  if b > 0 then
    if a ≤ 9223372036854775807 - b then 1 else 0
  else if b < 0 then
    if a ≥ -9223372036854775808 - b then 1 else 0
  else 1

theorem jitI64AddNoOverflow_exact (a b : Int)
    (haLo : -9223372036854775808 ≤ a) (haHi : a ≤ 9223372036854775807)
    (hbLo : -9223372036854775808 ≤ b) (hbHi : b ≤ 9223372036854775807) :
    jitI64AddNoOverflow a b = 1 ↔ (-9223372036854775808 ≤ a + b ∧ a + b ≤ 9223372036854775807) := by
  unfold jitI64AddNoOverflow
  split
  · split <;> omega
  · split
    · split <;> omega
    · omega

theorem jitI64AddNoOverflow_rejects_i64Max_plus_1 :
    jitI64AddNoOverflow 9223372036854775807 1 = 0 := by
  decide

theorem jitI64AddNoOverflow_rejects_i64Min_minus_1 :
    jitI64AddNoOverflow (-9223372036854775808) (-1) = 0 ∧
    jitI64AddNoOverflow (-9223372036854775807) (-2) = 0 := by
  decide

theorem jitI64AddNoOverflow_zero_always_safe (a : Int)
    (haLo : -9223372036854775808 ≤ a) (haHi : a ≤ 9223372036854775807) :
    jitI64AddNoOverflow a 0 = 1 ∧ jitI64AddNoOverflow 0 a = 1 := by
  unfold jitI64AddNoOverflow
  constructor
  · simp
  · split
    · split <;> omega
    · split
      · split <;> omega
      · rfl

theorem jitI64AddNoOverflow_symmetric (a b : Int)
    (haLo : -9223372036854775808 ≤ a) (haHi : a ≤ 9223372036854775807)
    (hbLo : -9223372036854775808 ≤ b) (hbHi : b ≤ 9223372036854775807) :
    jitI64AddNoOverflow a b = jitI64AddNoOverflow b a := by
  have h1 := jitI64AddNoOverflow_exact a b haLo haHi hbLo hbHi
  have h2 := jitI64AddNoOverflow_exact b a hbLo hbHi haLo haHi
  have hval : ∀ x y : Int, jitI64AddNoOverflow x y = 0 ∨ jitI64AddNoOverflow x y = 1 := by
    intro x y; unfold jitI64AddNoOverflow
    split; (split <;> simp); split; (split <;> simp); simp
  rcases hval a b with ha0 | ha1 <;> rcases hval b a with hb0 | hb1 <;> omega

theorem jitSmallInt48_exact_boundaries :
    let fits48 := fun (v : Int) => -140737488355328 ≤ v ∧ v ≤ 140737488355327
    fits48 140737488355327 ∧ fits48 (-140737488355328) ∧
    ¬ fits48 140737488355328 ∧ ¬ fits48 (-140737488355329) := by
  decide

theorem jitIntNeg_i64Min_overflows_to_pyint :
    -(-9223372036854775808 : Int) > 9223372036854775807 ∧
    jitIntOverflowDeoptPlan 0 0 0 = 2 := by
  decide

/-- Widened OSR `k=3` accumulator bound (`[-2^50, 2^50]` entry guard, `rem ≤ 2^24`, `|delta| ≤ 2^37`)
    provably stays strictly within signed 64-bit `[-2^63, 2^63 - 1]` (zero i64 overflow!). -/
theorem osrIntListAccum_no_i64_overflow (k : Nat) (acc0 delta : Int)
    (hk : k ≤ 16777216)
    (haLo : -1125899906842624 ≤ acc0) (haHi : acc0 ≤ 1125899906842624)
    (hdLo : -137438953472 ≤ delta) (hdHi : delta ≤ 137438953472) :
    -9223372036854775808 ≤ acc0 + (k : Int) * delta ∧
    acc0 + (k : Int) * delta ≤ 9223372036854775807 := by
  have hk_int : (k : Int) ≤ 16777216 := Int.ofNat_le.mpr hk
  have hmul_hi : (k : Int) * delta ≤ (k : Int) * 137438953472 :=
    Int.mul_le_mul_of_nonneg_left hdHi (Int.natCast_nonneg k)
  have hmul_lo : (k : Int) * (-137438953472 : Int) ≤ (k : Int) * delta :=
    Int.mul_le_mul_of_nonneg_left hdLo (Int.natCast_nonneg k)
  omega

/-- Production mirror of `abi/osr_jit_spec.taut::abi_osr_range_len_bce_ok`. -/
def osrRangeLenBceOk (cur stop step listLen : Int) (lenMutated : Nat) : Nat :=
  if cur ≥ 0 ∧ step ≥ 1 ∧ step ≤ 536870912 ∧ stop ≥ 0 ∧ stop ≤ listLen ∧ stop ≤ 536870912 ∧ lenMutated = 0 then 1
  else 0

theorem osrRangeLenBce_elem_safe (cur stop step listLen : Int) (lenMutated k : Nat)
    (hok : osrRangeLenBceOk cur stop step listLen lenMutated = 1)
    (hlt : cur + (k : Int) * step < stop) :
    0 ≤ cur + (k : Int) * step ∧
    cur + (k : Int) * step < listLen ∧
    cur + ((k + 1 : Nat) : Int) * step ≤ 1073741824 ∧
    lenMutated = 0 := by
  unfold osrRangeLenBceOk at hok
  split at hok
  · rename_i hc
    have hmul_nonneg : 0 ≤ (k : Int) * step := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
    have hnext : cur + ((k + 1 : Nat) : Int) * step = (cur + (k : Int) * step) + step := by
      push_cast; rw [Int.add_mul]; omega
    omega
  · cases hok

theorem osrRangeLenBce_first_iter_safe (cur stop step listLen : Int) (lenMutated : Nat)
    (hok : osrRangeLenBceOk cur stop step listLen lenMutated = 1) (hlt : cur < stop) :
    0 ≤ cur ∧ cur < listLen := by
  have h := osrRangeLenBce_elem_safe cur stop step listLen lenMutated 0 hok (by simpa using hlt)
  have h0 : cur + (0 : Int) * step = cur := by omega
  exact ⟨by omega, by omega⟩

theorem osrRangeLenBce_rejects_mutated_len (cur stop step listLen : Int) :
    osrRangeLenBceOk cur stop step listLen 1 = 0 := by
  simp [osrRangeLenBceOk]

theorem osrRangeLenBce_rejects_neg_start (cur stop step listLen : Int) (lenMutated : Nat) (hneg : cur < 0) :
    osrRangeLenBceOk cur stop step listLen lenMutated = 0 := by
  unfold osrRangeLenBceOk
  split
  · omega
  · rfl

theorem osrRangeLenBce_rejects_zero_step (cur stop listLen : Int) (lenMutated : Nat) :
    osrRangeLenBceOk cur stop 0 listLen lenMutated = 0 := by
  simp [osrRangeLenBceOk]

theorem osrRangeLenBce_rejects_neg_step (cur stop step listLen : Int) (lenMutated : Nat) (hneg : step < 0) :
    osrRangeLenBceOk cur stop step listLen lenMutated = 0 := by
  unfold osrRangeLenBceOk
  split
  · omega
  · rfl

theorem osrRangeLenBce_rejects_stop_gt_len (cur stop step listLen : Int) (lenMutated : Nat) (hoob : stop > listLen) :
    osrRangeLenBceOk cur stop step listLen lenMutated = 0 := by
  unfold osrRangeLenBceOk
  split
  · omega
  · rfl

theorem osrRangeLenBce_rejects_overflow_stop (cur stop step listLen : Int) (lenMutated : Nat)
    (hov : stop > 536870912) :
    osrRangeLenBceOk cur stop step listLen lenMutated = 0 := by
  unfold osrRangeLenBceOk
  split
  · omega
  · rfl

theorem osrRangeLenBce_rejects_overflow_step (cur stop step listLen : Int) (lenMutated : Nat)
    (hov : step > 536870912) :
    osrRangeLenBceOk cur stop step listLen lenMutated = 0 := by
  unfold osrRangeLenBceOk
  split
  · omega
  · rfl

theorem osrRangeLenBce_monotone_len (cur stop step len1 len2 : Int) (lenMutated : Nat)
    (hok : osrRangeLenBceOk cur stop step len1 lenMutated = 1) (hle : len1 ≤ len2) :
    osrRangeLenBceOk cur stop step len2 lenMutated = 1 := by
  unfold osrRangeLenBceOk at hok ⊢
  split at hok
  · split
    · rfl
    · omega
  · cases hok

theorem osrRangeLenBce_range_len_canonical (n : Int) (h0 : 0 ≤ n) (hlim : n ≤ 536870912) :
    osrRangeLenBceOk 0 n 1 n 0 = 1 := by
  unfold osrRangeLenBceOk
  split
  · rfl
  · omega

/-- Production mirror of `abi/osr_jit_spec.taut::abi_osr_float_list_store_safe`. -/
def osrFloatListStoreSafe (allFloat nanCanon inBounds singleThread : Nat) : Nat :=
  if allFloat = 1 ∧ nanCanon = 1 ∧ inBounds = 1 ∧ singleThread = 1 then 1 else 0

theorem osrFloatListStoreSafe_exact (allFloat nanCanon inBounds singleThread : Nat)
    (_hf : allFloat ≤ 1) (_hn : nanCanon ≤ 1) (_hb : inBounds ≤ 1) (_hs : singleThread ≤ 1) :
    (allFloat = 1 ∧ nanCanon = 1 ∧ inBounds = 1 ∧ singleThread = 1 →
      osrFloatListStoreSafe allFloat nanCanon inBounds singleThread = 1) ∧
    (allFloat = 0 ∨ nanCanon = 0 ∨ inBounds = 0 ∨ singleThread = 0 →
      osrFloatListStoreSafe allFloat nanCanon inBounds singleThread = 0) := by
  unfold osrFloatListStoreSafe
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem osrFloatListStore_rejects_mixed_list (nanCanon inBounds singleThread : Nat) :
    osrFloatListStoreSafe 0 nanCanon inBounds singleThread = 0 := by
  simp [osrFloatListStoreSafe]

theorem osrFloatListStore_rejects_raw_nan (allFloat inBounds singleThread : Nat) :
    osrFloatListStoreSafe allFloat 0 inBounds singleThread = 0 := by
  simp [osrFloatListStoreSafe]

theorem osrFloatListStore_rejects_oob (allFloat nanCanon singleThread : Nat) :
    osrFloatListStoreSafe allFloat nanCanon 0 singleThread = 0 := by
  simp [osrFloatListStoreSafe]

theorem osrFloatListStore_rejects_multithread (allFloat nanCanon inBounds : Nat) :
    osrFloatListStoreSafe allFloat nanCanon inBounds 0 = 0 := by
  simp [osrFloatListStoreSafe]

theorem osrFloatListStore_canonNan_preserves_float_tag :
    tagClass 0x7FF8 = 0 ∧ 0x7FF8 < 0xFFF8 := by
  decide

/-- Production mirror of `abi/osr_jit_spec.taut::abi_jit_py_minmax_select_rhs`. -/
def jitPyMinMaxSelectRhs (isMin bLtA bGtA : Nat) : Nat :=
  if isMin = 1 then bLtA else bGtA

theorem jitPyMinMaxSelect_exact (isMin bLtA bGtA : Nat)
    (_hm : isMin ≤ 1) (_hl : bLtA ≤ 1) (_hg : bGtA ≤ 1) :
    (isMin = 1 → jitPyMinMaxSelectRhs isMin bLtA bGtA = bLtA) ∧
    (isMin = 0 → jitPyMinMaxSelectRhs isMin bLtA bGtA = bGtA) ∧
    jitPyMinMaxSelectRhs isMin bLtA bGtA ≤ 1 := by
  unfold jitPyMinMaxSelectRhs
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h; simp [h]
  · split <;> omega

/-- Abstract IEEE-754 total 4-way comparison relation between `(b, a)`. -/
inductive IeeeOrdPair where
  | bLtA
  | bEqA
  | bGtA
  | unordNan
  deriving DecidableEq

def ieeeSelectMinMax (isMin : Bool) (ord : IeeeOrdPair) : Nat :=
  jitPyMinMaxSelectRhs
    (if isMin then 1 else 0)
    (if ord == .bLtA then 1 else 0)
    (if ord == .bGtA then 1 else 0)

theorem jitPyMinMax_nan_left_bias :
    ieeeSelectMinMax true .unordNan = 0 ∧ ieeeSelectMinMax false .unordNan = 0 := by
  decide

theorem jitPyMinMax_zero_eq_left_bias :
    ieeeSelectMinMax true .bEqA = 0 ∧ ieeeSelectMinMax false .bEqA = 0 := by
  decide

theorem jitPyMinMax_strict_order_selects_rhs :
    ieeeSelectMinMax true .bLtA = 1 ∧ ieeeSelectMinMax true .bGtA = 0 ∧
    ieeeSelectMinMax false .bGtA = 1 ∧ ieeeSelectMinMax false .bLtA = 0 := by
  decide

/-- Production mirror of `abi/osr_jit_spec.taut::abi_oop_borrow_local_rc_safe`. -/
def oopBorrowLocalRcSafe (ncells matStore matEscape : Nat) : Nat :=
  if ncells = 0 ∧ matStore = 1 ∧ matEscape = 1 then 1 else 0

theorem oopBorrowLocalRc_exact (ncells matStore matEscape : Nat)
    (_ms : matStore ≤ 1) (_me : matEscape ≤ 1) :
    (ncells = 0 ∧ matStore = 1 ∧ matEscape = 1 → oopBorrowLocalRcSafe ncells matStore matEscape = 1) ∧
    (ncells ≠ 0 ∨ matStore = 0 ∨ matEscape = 0 → oopBorrowLocalRcSafe ncells matStore matEscape = 0) := by
  unfold oopBorrowLocalRcSafe
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem oopBorrowLocalRc_rejects_cells (ncells matStore matEscape : Nat) (hpos : ncells > 0) :
    oopBorrowLocalRcSafe ncells matStore matEscape = 0 := by
  unfold oopBorrowLocalRcSafe
  split; omega; rfl

theorem oopBorrowLocalRc_rejects_unmaterialized_store (ncells matEscape : Nat) :
    oopBorrowLocalRcSafe ncells 0 matEscape = 0 := by
  simp [oopBorrowLocalRcSafe]

theorem oopBorrowLocalRc_rejects_unmaterialized_escape (ncells matStore : Nat) :
    oopBorrowLocalRcSafe ncells matStore 0 = 0 := by
  simp [oopBorrowLocalRcSafe]

/-- Operational model of Polymorphic OOP borrowed-local RC safety on `x = f(x, x)`. -/
structure OopBorrowState where
  localRc    : Nat
  borrowCnt  : Nat
  ownedOnStk : Nat
  deriving DecidableEq

def oopBorrowLoad (s : OopBorrowState) : OopBorrowState :=
  { s with borrowCnt := s.borrowCnt + 1 }

def oopMaterializeBorrows (s : OopBorrowState) : OopBorrowState :=
  { localRc := s.localRc + s.borrowCnt, borrowCnt := 0, ownedOnStk := s.ownedOnStk + s.borrowCnt }

def oopOverwriteLocal (s : OopBorrowState) : OopBorrowState :=
  { s with localRc := s.localRc - 1 }

theorem oopBorrowLoad_zero_rc_delta (s : OopBorrowState) :
    (oopBorrowLoad s).localRc = s.localRc := by
  rfl

theorem oopMaterializeOverwrite_preserves_live_rc (s : OopBorrowState)
    (hlive : s.localRc ≥ 1) (hb : s.borrowCnt ≥ 1) :
    let s1 := oopOverwriteLocal (oopMaterializeBorrows s)
    s1.localRc ≥ s.borrowCnt ∧ s1.borrowCnt = 0 ∧ s1.ownedOnStk = s.ownedOnStk + s.borrowCnt := by
  simp [oopOverwriteLocal, oopMaterializeBorrows]
  omega

theorem oopUnmaterializedOverwrite_uaf_counterexample :
    let s : OopBorrowState := { localRc := 1, borrowCnt := 1, ownedOnStk := 0 }
    (oopOverwriteLocal s).localRc = 0 ∧ (oopOverwriteLocal s).borrowCnt = 1 := by
  decide

/-- Production mirror of `abi/osr_jit_spec.taut::abi_osr_inst_method_arg_safe`. -/
def osrInstMethodArgSafe (shapeDescOk hasPyval shapeMatches singleThread : Nat) : Nat :=
  if shapeDescOk = 1 ∧ hasPyval = 1 ∧ shapeMatches = 1 ∧ singleThread = 1 then 1 else 0

theorem osrInstMethodArg_exact (shapeDescOk hasPyval shapeMatches singleThread : Nat)
    (_hd : shapeDescOk ≤ 1) (_hp : hasPyval ≤ 1) (_hm : shapeMatches ≤ 1) (_hs : singleThread ≤ 1) :
    (shapeDescOk = 1 ∧ hasPyval = 1 ∧ shapeMatches = 1 ∧ singleThread = 1 →
      osrInstMethodArgSafe shapeDescOk hasPyval shapeMatches singleThread = 1) ∧
    (shapeDescOk = 0 ∨ hasPyval = 0 ∨ shapeMatches = 0 ∨ singleThread = 0 →
      osrInstMethodArgSafe shapeDescOk hasPyval shapeMatches singleThread = 0) := by
  unfold osrInstMethodArgSafe
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem osrInstMethodArg_rejects_missing_guard (a b c : Nat) :
    osrInstMethodArgSafe 0 a b c = 0 ∧
    osrInstMethodArgSafe a 0 b c = 0 ∧
    osrInstMethodArgSafe a b 0 c = 0 ∧
    osrInstMethodArgSafe a b c 0 = 0 := by
  simp [osrInstMethodArgSafe]

-- =========================================================================
-- 22.10. Python 3.14 Object Model & Collection Semantics:
--        `dict` Probe Termination & Rehash Bijection, `list`/`slice.indices`,
--        UTF-8 `str`/`bytes` Bounds & `DEF-284` JSON Cycle Termination
-- =========================================================================

/-- Production mirror of `abi/py314_collection_spec.taut::abi_dict_probe_next_slot`. -/
def dictProbeNextSlot (slot bcap : Nat) : Nat :=
  if slot + 1 < bcap then slot + 1 else 0

theorem dictProbeNextSlot_exact (slot bcap : Nat) (hcap : 8 ≤ bcap) (hslot : slot < bcap) :
    dictProbeNextSlot slot bcap < bcap ∧
    dictProbeNextSlot slot bcap = (slot + 1) % bcap := by
  unfold dictProbeNextSlot
  split
  · rename_i hlt
    exact ⟨hlt, (Nat.mod_eq_of_lt hlt).symm⟩
  · rename_i hge
    have heq : slot + 1 = bcap := by omega
    rw [heq, Nat.mod_self]
    omega

/-- `k`-step linear probe index `(slot + k) % bcap`. -/
def dictProbeIter (k slot bcap : Nat) : Nat :=
  (slot + k) % bcap

theorem dictProbeIter_step_eq (k slot bcap : Nat) (hcap : 8 ≤ bcap) :
    dictProbeNextSlot (dictProbeIter k slot bcap) bcap = dictProbeIter (k + 1) slot bcap := by
  have hlt : dictProbeIter k slot bcap < bcap := Nat.mod_lt _ (by omega)
  have hex := (dictProbeNextSlot_exact (dictProbeIter k slot bcap) bcap hcap hlt).2
  rw [hex]
  unfold dictProbeIter
  have hadd : slot + (k + 1) = (slot + k) + 1 := by omega
  rw [hadd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem dictProbeIter_in_bounds (k slot bcap : Nat) (hcap : 0 < bcap) :
    dictProbeIter k slot bcap < bcap := by
  exact Nat.mod_lt _ hcap

theorem dictProbeIter_injective_on_period (slot bcap j k : Nat)
    (_hcap : 0 < bcap) (hj : j < k) (hk : k < bcap) :
    dictProbeIter j slot bcap ≠ dictProbeIter k slot bcap := by
  unfold dictProbeIter
  intro heq
  have h1 := Nat.div_add_mod (slot + j) bcap
  have h2 := Nat.div_add_mod (slot + k) bcap
  have hq : (slot + j) / bcap < (slot + k) / bcap := by
    by_cases hlt : (slot + j) / bcap < (slot + k) / bcap
    · exact hlt
    · have hge : (slot + k) / bcap ≤ (slot + j) / bcap := by omega
      have hmul : bcap * ((slot + k) / bcap) ≤ bcap * ((slot + j) / bcap) := Nat.mul_le_mul_left bcap hge
      omega
  have hq1 : (slot + j) / bcap + 1 ≤ (slot + k) / bcap := by omega
  have hmul2 : bcap * ((slot + j) / bcap + 1) ≤ bcap * ((slot + k) / bcap) := Nat.mul_le_mul_left bcap hq1
  rw [Nat.mul_add, Nat.mul_one] at hmul2
  omega

theorem dictProbeIter_surjective (slot t bcap : Nat) (hslot : slot < bcap) (ht : t < bcap) :
    ∃ k, k < bcap ∧ dictProbeIter k slot bcap = t := by
  by_cases hle : slot ≤ t
  · refine ⟨t - slot, by omega, ?_⟩
    unfold dictProbeIter
    have hsum : slot + (t - slot) = t := by omega
    rw [hsum, Nat.mod_eq_of_lt ht]
  · refine ⟨bcap + t - slot, by omega, ?_⟩
    unfold dictProbeIter
    have hsum : slot + (bcap + t - slot) = bcap + t := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- Linear probing over an open-addressing table with at least one empty slot terminates in `< bcap` steps. -/
theorem dictProbe_terminates_with_empty_slot
    (isEmpty : Nat → Bool) (slot e bcap : Nat)
    (hslot : slot < bcap) (he : e < bcap) (hempty : isEmpty e = true) :
    ∃ k, k < bcap ∧ isEmpty (dictProbeIter k slot bcap) = true := by
  rcases dictProbeIter_surjective slot e bcap hslot he with ⟨k, hk, heq⟩
  exact ⟨k, hk, by rw [heq]; exact hempty⟩

/-- Production mirror of `abi/py314_collection_spec.taut::abi_dict_resize_next_cap`. -/
def dictResizeNextCap (live bcap : Nat) : Nat :=
  if live * 2 ≥ bcap then bcap * 2 else bcap

theorem dictResizeNextCap_exact (live bcap : Nat) (hcap : 8 ≤ bcap) (hlive : live ≤ bcap) :
    dictResizeNextCap live bcap ≥ bcap ∧
    live * 2 ≤ dictResizeNextCap live bcap ∧
    (live * 2 ≥ bcap → dictResizeNextCap live bcap = bcap * 2) ∧
    (live * 2 < bcap → dictResizeNextCap live bcap = bcap) := by
  unfold dictResizeNextCap
  refine ⟨?_, ?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · intro h; simp [h]
  · intro h
    have hnot : ¬ (live * 2 ≥ bcap) := by omega
    simp [hnot]

theorem dictResizeNextCap_leaves_empty_slot (live bcap : Nat) (hcap : 8 ≤ bcap) (hlive : live ≤ bcap) :
    live < dictResizeNextCap live bcap := by
  have h := (dictResizeNextCap_exact live bcap hcap hlive).2.1
  have hge := (dictResizeNextCap_exact live bcap hcap hlive).1
  omega

theorem dictResizeNextCap_preserves_pow2 (live p : Nat) (_hp : 3 ≤ p) :
    dictResizeNextCap live (2 ^ p) = 2 ^ p ∨ dictResizeNextCap live (2 ^ p) = 2 ^ (p + 1) := by
  unfold dictResizeNextCap
  split
  · right; rw [Nat.pow_succ]
  · left; rfl

/-- Production mirror of `abi/py314_collection_spec.taut::abi_dict_insert_order_ok`. -/
def dictInsertOrderOk (isExisting oldUsed : Nat) (oldPos : Int) (newPos newUsed : Nat) : Nat :=
  if isExisting = 1 then
    if oldPos ≥ 0 ∧ oldPos < (oldUsed : Int) ∧ (newPos : Int) = oldPos ∧ newUsed = oldUsed then 1 else 0
  else
    if newPos = oldUsed ∧ newUsed = oldUsed + 1 then 1 else 0

theorem dictInsertOrderPreserved_exact (isExisting oldUsed : Nat) (oldPos : Int) (newPos newUsed : Nat)
    (_he : isExisting ≤ 1) :
    (isExisting = 1 ∧ 0 ≤ oldPos ∧ oldPos < (oldUsed : Int) ∧ (newPos : Int) = oldPos ∧ newUsed = oldUsed →
      dictInsertOrderOk isExisting oldUsed oldPos newPos newUsed = 1) ∧
    (isExisting = 1 ∧ (oldPos < 0 ∨ oldPos ≥ (oldUsed : Int) ∨ (newPos : Int) ≠ oldPos ∨ newUsed ≠ oldUsed) →
      dictInsertOrderOk isExisting oldUsed oldPos newPos newUsed = 0) ∧
    (isExisting = 0 ∧ newPos = oldUsed ∧ newUsed = oldUsed + 1 →
      dictInsertOrderOk isExisting oldUsed oldPos newPos newUsed = 1) ∧
    (isExisting = 0 ∧ (newPos ≠ oldUsed ∨ newUsed ≠ oldUsed + 1) →
      dictInsertOrderOk isExisting oldUsed oldPos newPos newUsed = 0) := by
  unfold dictInsertOrderOk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2, h3, h4, h5⟩; simp [h1, h2, h3, h4, h5]
  · intro ⟨h1, hbad⟩
    simp only [h1, ↓reduceIte]
    split; omega; rfl
  · intro ⟨h1, h2, h3⟩; simp [h1, h2, h3]
  · intro ⟨h1, hbad⟩
    simp only [h1, Nat.zero_ne_one, ↓reduceIte]
    split; omega; rfl

theorem dictInsertOrder_rejects_existing_pos_change (oldUsed newPos newUsed : Nat) (oldPos : Int)
    (hneq : (newPos : Int) ≠ oldPos) :
    dictInsertOrderOk 1 oldUsed oldPos newPos newUsed = 0 := by
  unfold dictInsertOrderOk
  simp only [↓reduceIte]
  split; omega; rfl

theorem dictInsertOrder_rejects_new_non_tail (oldUsed newPos newUsed : Nat) (oldPos : Int)
    (hneq : newPos ≠ oldUsed) :
    dictInsertOrderOk 0 oldUsed oldPos newPos newUsed = 0 := by
  unfold dictInsertOrderOk
  simp only [Nat.zero_ne_one, ↓reduceIte]
  split; omega; rfl

/-- Ordered dense entry model for Python 3.14 `dict` compaction/rehash bijection proofs. -/
structure DictDenseEntry where
  key  : Nat
  val  : Int
  live : Bool
  deriving DecidableEq

def compactLiveEntries (es : List DictDenseEntry) : List DictDenseEntry :=
  es.filter (·.live)

def liveEntryKeys (es : List DictDenseEntry) : List Nat :=
  (compactLiveEntries es).map (·.key)

theorem dictRehash_preserves_live_keys_exact (es : List DictDenseEntry) :
    liveEntryKeys (compactLiveEntries es) = liveEntryKeys es := by
  unfold liveEntryKeys compactLiveEntries
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases h : e.live <;> simp [h] <;> exact ih

theorem dictRehash_key_membership_bijection (es : List DictDenseEntry) (k : Nat) :
    k ∈ liveEntryKeys es ↔ ∃ e ∈ es, e.live = true ∧ e.key = k := by
  unfold liveEntryKeys compactLiveEntries
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨hmem, hlive⟩, hkey⟩
    exact ⟨e, hmem, hlive, hkey⟩
  · rintro ⟨e, hmem, hlive, hkey⟩
    exact ⟨e, ⟨hmem, hlive⟩, hkey⟩

theorem dictRehash_preserves_live_count (es : List DictDenseEntry) :
    (compactLiveEntries (compactLiveEntries es)).length = (compactLiveEntries es).length := by
  have h := congrArg List.length (dictRehash_preserves_live_keys_exact es)
  simpa [liveEntryKeys] using h

theorem dictInsert_fresh_appends_key_tail (es : List DictDenseEntry) (k : Nat) (v : Int) :
    liveEntryKeys (es ++ [{ key := k, val := v, live := true }]) = liveEntryKeys es ++ [k] := by
  unfold liveEntryKeys compactLiveEntries
  simp [List.filter_append, List.map_append]

def dictUpdateInPlace (es : List DictDenseEntry) (k : Nat) (nv : Int) : List DictDenseEntry :=
  es.map (fun e => if e.live && e.key == k then { e with val := nv } else e)

theorem dictUpdate_existing_preserves_order (es : List DictDenseEntry) (k : Nat) (nv : Int) :
    liveEntryKeys (dictUpdateInPlace es k nv) = liveEntryKeys es := by
  unfold liveEntryKeys compactLiveEntries dictUpdateInPlace
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases hl : e.live with
    | false =>
      simp only [List.map_cons, List.filter_cons, hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      by_cases hk : e.key = k
      · simp only [List.map_cons, List.filter_cons, hl, hk, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [ih]
      · simp only [List.map_cons, List.filter_cons, hl, Bool.true_and, beq_eq_false_iff_ne.mpr hk,
          Bool.false_eq_true, ↓reduceIte]
        rw [ih]

/-- Production mirror of `abi/py314_collection_spec.taut::abi_slice_clamp_bound`. -/
def sliceClampBound (n rawIdx : Int) (hasVal isStop stepPos : Nat) : Int :=
  if hasVal = 0 then
    if stepPos = 1 then
      if isStop = 0 then 0 else n
    else
      if isStop = 0 then n - 1 else -1
  else if stepPos = 1 then
    if rawIdx < -n then 0
    else if rawIdx < 0 then rawIdx + n
    else if rawIdx ≤ n then rawIdx
    else n
  else
    if rawIdx < -n then -1
    else if rawIdx < 0 then rawIdx + n
    else if rawIdx < n then rawIdx
    else n - 1

theorem sliceClampBound_exact (n rawIdx : Int) (hasVal isStop stepPos : Nat)
    (hn : 0 ≤ n) (_hv : hasVal ≤ 1) (_hs : isStop ≤ 1) (_hp : stepPos ≤ 1) :
    (stepPos = 1 → 0 ≤ sliceClampBound n rawIdx hasVal isStop stepPos ∧
      sliceClampBound n rawIdx hasVal isStop stepPos ≤ n) ∧
    (stepPos = 0 → -1 ≤ sliceClampBound n rawIdx hasVal isStop stepPos ∧
      sliceClampBound n rawIdx hasVal isStop stepPos ≤ n - 1) := by
  unfold sliceClampBound
  constructor
  · intro hp1
    simp only [hp1, ↓reduceIte]
    split
    · split <;> omega
    · split; omega; split; omega; split <;> omega
  · intro hp0
    simp only [hp0, Nat.zero_ne_one, ↓reduceIte]
    split
    · split <;> omega
    · split; omega; split; omega; split <;> omega

theorem sliceClampBound_pos_none_defaults (n rawIdx : Int) :
    sliceClampBound n rawIdx 0 0 1 = 0 ∧ sliceClampBound n rawIdx 0 1 1 = n := by
  simp [sliceClampBound]

theorem sliceClampBound_neg_none_defaults (n rawIdx : Int) :
    sliceClampBound n rawIdx 0 0 0 = n - 1 ∧ sliceClampBound n rawIdx 0 1 0 = -1 := by
  simp [sliceClampBound]

theorem sliceClampBound_pos_neg_wrap (n rawIdx : Int) (isStop : Nat)
    (hlo : -n ≤ rawIdx) (hhi : rawIdx < 0) :
    sliceClampBound n rawIdx 1 isStop 1 = rawIdx + n := by
  unfold sliceClampBound
  have h1 : ¬ (rawIdx < -n) := by omega
  simp [h1, hhi]

theorem sliceClampBound_pos_underflow_zero (n rawIdx : Int) (isStop : Nat) (hlt : rawIdx < -n) :
    sliceClampBound n rawIdx 1 isStop 1 = 0 := by
  simp [sliceClampBound, hlt]

theorem sliceClampBound_pos_overflow_n (n rawIdx : Int) (isStop : Nat) (hn : 0 ≤ n) (hgt : n < rawIdx) :
    sliceClampBound n rawIdx 1 isStop 1 = n := by
  unfold sliceClampBound
  have h1 : ¬ (rawIdx < -n) := by omega
  have h2 : ¬ (rawIdx < 0) := by omega
  have h3 : ¬ (rawIdx ≤ n) := by omega
  simp [h1, h2, h3]

theorem sliceClampBound_neg_underflow_neg1 (n rawIdx : Int) (isStop : Nat) (hlt : rawIdx < -n) :
    sliceClampBound n rawIdx 1 isStop 0 = -1 := by
  simp [sliceClampBound, hlt]

theorem sliceClampBound_neg_overflow_n_minus_1 (n rawIdx : Int) (isStop : Nat) (hn : 0 ≤ n) (hge : n ≤ rawIdx) :
    sliceClampBound n rawIdx 1 isStop 0 = n - 1 := by
  unfold sliceClampBound
  have h1 : ¬ (rawIdx < -n) := by omega
  have h2 : ¬ (rawIdx < 0) := by omega
  have h3 : ¬ (rawIdx < n) := by omega
  simp [h1, h2, h3]

/-- Production mirror of `abi/py314_collection_spec.taut::abi_slice_result_span`. -/
def sliceResultSpan (lo hi step : Int) : Int :=
  if step = 0 then -1
  else if step > 0 then
    if lo ≥ hi then 0 else hi - lo
  else
    if lo ≤ hi then 0 else lo - hi

/-- Exact CPython 3.14 `PySlice_AdjustIndices` element count from directional span. -/
def sliceElemCount (lo hi step : Int) : Nat :=
  let sp := sliceResultSpan lo hi step
  if sp ≤ 0 then 0
  else
    let absStep := if step > 0 then step.toNat else (-step).toNat
    (sp.toNat - 1) / absStep + 1

theorem sliceResultLen_exact (lo hi step : Int) :
    (step = 0 → sliceResultSpan lo hi step = -1 ∧ sliceElemCount lo hi step = 0) ∧
    (step > 0 ∧ lo ≥ hi → sliceResultSpan lo hi step = 0 ∧ sliceElemCount lo hi step = 0) ∧
    (step > 0 ∧ lo < hi → sliceResultSpan lo hi step = hi - lo ∧
      sliceElemCount lo hi step = ((hi - lo).toNat - 1) / step.toNat + 1) ∧
    (step < 0 ∧ lo ≤ hi → sliceResultSpan lo hi step = 0 ∧ sliceElemCount lo hi step = 0) ∧
    (step < 0 ∧ lo > hi → sliceResultSpan lo hi step = lo - hi ∧
      sliceElemCount lo hi step = ((lo - hi).toNat - 1) / (-step).toNat + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0; simp [sliceResultSpan, sliceElemCount, h0]
  · intro ⟨hp, hge⟩
    have h0 : step ≠ 0 := by omega
    simp [sliceResultSpan, sliceElemCount, h0, hp, hge]
  · intro ⟨hp, hlt⟩
    have h0 : step ≠ 0 := by omega
    have hng : ¬ (lo ≥ hi) := by omega
    have hpos : ¬ (hi - lo ≤ 0) := by omega
    simp [sliceResultSpan, sliceElemCount, h0, hp, hng, hpos]
  · intro ⟨hn, hle⟩
    have h0 : step ≠ 0 := by omega
    have hnp : ¬ (step > 0) := by omega
    simp [sliceResultSpan, sliceElemCount, h0, hnp, hle]
  · intro ⟨hn, hgt⟩
    have h0 : step ≠ 0 := by omega
    have hnp : ¬ (step > 0) := by omega
    have hnl : ¬ (lo ≤ hi) := by omega
    have hpos : ¬ (lo - hi ≤ 0) := by omega
    simp [sliceResultSpan, sliceElemCount, h0, hnp, hnl, hpos]

theorem sliceResultSpan_rejects_zero_step (lo hi : Int) :
    sliceResultSpan lo hi 0 = -1 := by
  simp [sliceResultSpan]

theorem sliceElemCount_step1_exact (lo hi : Int) (hlt : lo < hi) :
    sliceElemCount lo hi 1 = (hi - lo).toNat := by
  have h := (sliceResultLen_exact lo hi 1).2.2.1 ⟨by omega, hlt⟩
  rw [h.2]
  have hpos : 0 < (hi - lo).toNat := by omega
  simp only [Int.toNat_one, Nat.div_one]
  omega

theorem sliceElemCount_neg1_exact (lo hi : Int) (hgt : hi < lo) :
    sliceElemCount lo hi (-1) = (lo - hi).toNat := by
  have h := (sliceResultLen_exact lo hi (-1)).2.2.2.2 ⟨by omega, hgt⟩
  rw [h.2]
  have hpos : 0 < (lo - hi).toNat := by omega
  have h1 : (-(-1 : Int)).toNat = 1 := by decide
  rw [h1, Nat.div_one]
  omega

theorem sliceElemAt_pos_in_bounds (n lo hi step : Int) (k : Nat)
    (hstep : 0 < step) (hlo : 0 ≤ lo) (hhi : hi ≤ n)
    (hk : k < sliceElemCount lo hi step) :
    0 ≤ lo + (k : Int) * step ∧ lo + (k : Int) * step < hi ∧ lo + (k : Int) * step < n := by
  by_cases hlt : lo < hi
  · have hc := ((sliceResultLen_exact lo hi step).2.2.1 ⟨hstep, hlt⟩).2
    rw [hc] at hk
    have hle_div : k ≤ ((hi - lo).toNat - 1) / step.toNat := by omega
    have hmul_nat : k * step.toNat ≤ (hi - lo).toNat - 1 :=
      Nat.le_trans (Nat.mul_le_mul_right step.toNat hle_div) (Nat.div_mul_le_self _ _)
    have hcast : ((k * step.toNat : Nat) : Int) = (k : Int) * step := by
      push_cast
      have hs : (step.toNat : Int) = step := Int.toNat_of_nonneg (by omega)
      rw [hs]
    have hspan_pos : 1 ≤ (hi - lo).toNat := by omega
    have hspan_int : (((hi - lo).toNat - 1 : Nat) : Int) = hi - lo - 1 := by omega
    have hmul_int : (k : Int) * step ≤ hi - lo - 1 := by
      have hm := Int.ofNat_le.mpr hmul_nat
      rw [hcast, hspan_int] at hm
      exact hm
    have hnonneg : 0 ≤ (k : Int) * step := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
    omega
  · have hc := ((sliceResultLen_exact lo hi step).2.1 ⟨hstep, by omega⟩).2
    rw [hc] at hk
    omega

theorem sliceElemAt_neg_in_bounds (n lo hi step : Int) (k : Nat)
    (hstep : step < 0) (hhi : -1 ≤ hi) (hlo : lo < n)
    (hk : k < sliceElemCount lo hi step) :
    0 ≤ lo + (k : Int) * step ∧ hi < lo + (k : Int) * step ∧ lo + (k : Int) * step < n := by
  by_cases hgt : lo > hi
  · have hc := ((sliceResultLen_exact lo hi step).2.2.2.2 ⟨hstep, hgt⟩).2
    rw [hc] at hk
    have hle_div : k ≤ ((lo - hi).toNat - 1) / (-step).toNat := by omega
    have hmul_nat : k * (-step).toNat ≤ (lo - hi).toNat - 1 :=
      Nat.le_trans (Nat.mul_le_mul_right (-step).toNat hle_div) (Nat.div_mul_le_self _ _)
    have hcast : ((k * (-step).toNat : Nat) : Int) = (k : Int) * (-step) := by
      push_cast
      have hs : ((-step).toNat : Int) = -step := Int.toNat_of_nonneg (by omega)
      rw [hs]
    have hspan_int : (((lo - hi).toNat - 1 : Nat) : Int) = lo - hi - 1 := by omega
    have hmul_int : (k : Int) * (-step) ≤ lo - hi - 1 := by
      have hm := Int.ofNat_le.mpr hmul_nat
      rw [hcast, hspan_int] at hm
      exact hm
    have hneg_eq : (k : Int) * (-step) = -((k : Int) * step) := Int.mul_neg (k : Int) step
    have hnonneg : 0 ≤ (k : Int) * (-step) := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
    omega
  · have hc := ((sliceResultLen_exact lo hi step).2.2.2.1 ⟨hstep, by omega⟩).2
    rw [hc] at hk
    omega

theorem sliceElemAt_pos_strictly_increasing (lo step : Int) (j k : Nat) (hstep : 0 < step) (hjk : j < k) :
    lo + (j : Int) * step < lo + (k : Int) * step := by
  have hlt : (j : Int) < (k : Int) := Int.ofNat_lt.mpr hjk
  have hmul : (j : Int) * step < (k : Int) * step := Int.mul_lt_mul_of_pos_right hlt hstep
  omega

theorem sliceElemAt_neg_strictly_decreasing (lo step : Int) (j k : Nat) (hstep : step < 0) (hjk : j < k) :
    lo + (k : Int) * step < lo + (j : Int) * step := by
  have hlt : (j : Int) < (k : Int) := Int.ofNat_lt.mpr hjk
  have hmul : (j : Int) * (-step) < (k : Int) * (-step) := Int.mul_lt_mul_of_pos_right hlt (by omega)
  rw [Int.mul_neg, Int.mul_neg] at hmul
  omega

theorem sliceElemCount_le_len (n lo hi step : Int) (hn : 0 ≤ n)
    (hbound : (step > 0 ∧ 0 ≤ lo ∧ hi ≤ n) ∨ (step < 0 ∧ -1 ≤ hi ∧ lo ≤ n - 1)) :
    (sliceElemCount lo hi step : Int) ≤ n := by
  rcases hbound with ⟨hp, hlo, hhi⟩ | ⟨hng, hhi, hlo⟩
  · by_cases hlt : lo < hi
    · have hc := ((sliceResultLen_exact lo hi step).2.2.1 ⟨hp, hlt⟩).2
      rw [hc]
      have hdiv : ((hi - lo).toNat - 1) / step.toNat ≤ (hi - lo).toNat - 1 := Nat.div_le_self _ _
      omega
    · have hc := ((sliceResultLen_exact lo hi step).2.1 ⟨hp, by omega⟩).2
      rw [hc]; omega
  · by_cases hgt : lo > hi
    · have hc := ((sliceResultLen_exact lo hi step).2.2.2.2 ⟨hng, hgt⟩).2
      rw [hc]
      have hdiv : ((lo - hi).toNat - 1) / (-step).toNat ≤ (lo - hi).toNat - 1 := Nat.div_le_self _ _
      omega
    · have hc := ((sliceResultLen_exact lo hi step).2.2.2.1 ⟨hng, by omega⟩).2
      rw [hc]; omega

/-- Production mirror of `abi/py314_collection_spec.taut::abi_utf8_lead_seq_len`. -/
def utf8LeadSeqLen (b0 : Nat) : Nat :=
  if b0 < 128 then 1
  else if b0 < 192 then 1
  else if b0 < 224 then 2
  else if b0 < 240 then 3
  else if b0 < 248 then 4
  else 1

theorem utf8LeadSeqLen_exact (b0 : Nat) (_hb : b0 ≤ 255) :
    1 ≤ utf8LeadSeqLen b0 ∧ utf8LeadSeqLen b0 ≤ 4 ∧
    (b0 < 128 → utf8LeadSeqLen b0 = 1) ∧
    (128 ≤ b0 ∧ b0 < 192 → utf8LeadSeqLen b0 = 1) ∧
    (192 ≤ b0 ∧ b0 < 224 → utf8LeadSeqLen b0 = 2) ∧
    (224 ≤ b0 ∧ b0 < 240 → utf8LeadSeqLen b0 = 3) ∧
    (240 ≤ b0 ∧ b0 < 248 → utf8LeadSeqLen b0 = 4) ∧
    (248 ≤ b0 → utf8LeadSeqLen b0 = 1) := by
  unfold utf8LeadSeqLen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split; omega; split; omega; split; omega; split; omega; split <;> omega
  · split; omega; split; omega; split; omega; split; omega; split <;> omega
  · intro h; simp [h]
  · intro ⟨h1, h2⟩
    have n1 : ¬ (b0 < 128) := by omega
    simp [n1, h2]
  · intro ⟨h1, h2⟩
    have n1 : ¬ (b0 < 128) := by omega
    have n2 : ¬ (b0 < 192) := by omega
    simp [n1, n2, h2]
  · intro ⟨h1, h2⟩
    have n1 : ¬ (b0 < 128) := by omega
    have n2 : ¬ (b0 < 192) := by omega
    have n3 : ¬ (b0 < 224) := by omega
    simp [n1, n2, n3, h2]
  · intro ⟨h1, h2⟩
    have n1 : ¬ (b0 < 128) := by omega
    have n2 : ¬ (b0 < 192) := by omega
    have n3 : ¬ (b0 < 224) := by omega
    have n4 : ¬ (b0 < 240) := by omega
    simp [n1, n2, n3, n4, h2]
  · intro h1
    have n1 : ¬ (b0 < 128) := by omega
    have n2 : ¬ (b0 < 192) := by omega
    have n3 : ¬ (b0 < 224) := by omega
    have n4 : ¬ (b0 < 240) := by omega
    have n5 : ¬ (b0 < 248) := by omega
    simp [n1, n2, n3, n4, n5]

theorem utf8LeadSeqLen_strict_progress (b0 : Nat) (hb : b0 ≤ 255) :
    utf8LeadSeqLen b0 ≥ 1 :=
  (utf8LeadSeqLen_exact b0 hb).1

/-- Inductive UTF-8 codepoint counter matching `runtime/utf8_str.taut`. -/
def utf8CharCount : List Nat → Nat
  | []      => 0
  | b :: bs => 1 + utf8CharCount (bs.drop (utf8LeadSeqLen b - 1))
termination_by bs => bs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem utf8CharCount_le_byteLen : ∀ (bs : List Nat), utf8CharCount bs ≤ bs.length
  | []      => by simp [utf8CharCount]
  | b :: bs => by
    rw [utf8CharCount]
    have ih := utf8CharCount_le_byteLen (bs.drop (utf8LeadSeqLen b - 1))
    simp only [List.length_drop, List.length_cons] at ih ⊢
    omega
termination_by bs => bs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem utf8CharCount_ascii_eq_byteLen : ∀ (bs : List Nat), (∀ b ∈ bs, b < 128) → utf8CharCount bs = bs.length
  | [], _        => by simp [utf8CharCount]
  | b :: bs, hasc => by
    have hb : b < 128 := hasc b (List.mem_cons_self)
    have hlen : utf8LeadSeqLen b = 1 := by simp [utf8LeadSeqLen, hb]
    rw [utf8CharCount, hlen]
    simp only [Nat.sub_self, List.drop_zero, List.length_cons]
    have ih := utf8CharCount_ascii_eq_byteLen bs (fun x hx => hasc x (List.mem_cons_of_mem b hx))
    omega

/-- Production mirror of `abi/py314_collection_spec.taut::abi_utf8_char_slice_bounds_ok`. -/
def utf8CharSliceBoundsOk (charLen byteLen blo bhi : Int) : Nat :=
  if charLen ≤ byteLen ∧ 0 ≤ blo ∧ blo ≤ bhi ∧ bhi ≤ byteLen then 1 else 0

theorem utf8CharSliceBounds_exact (charLen byteLen blo bhi : Int) :
    (charLen ≤ byteLen ∧ 0 ≤ blo ∧ blo ≤ bhi ∧ bhi ≤ byteLen →
      utf8CharSliceBoundsOk charLen byteLen blo bhi = 1) ∧
    (charLen > byteLen ∨ blo < 0 ∨ blo > bhi ∨ bhi > byteLen →
      utf8CharSliceBoundsOk charLen byteLen blo bhi = 0) := by
  unfold utf8CharSliceBoundsOk
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem utf8CharSliceBounds_rejects_invalid (charLen byteLen blo bhi : Int) :
    (charLen > byteLen → utf8CharSliceBoundsOk charLen byteLen blo bhi = 0) ∧
    (blo < 0 → utf8CharSliceBoundsOk charLen byteLen blo bhi = 0) ∧
    (blo > bhi → utf8CharSliceBoundsOk charLen byteLen blo bhi = 0) ∧
    (bhi > byteLen → utf8CharSliceBoundsOk charLen byteLen blo bhi = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact (utf8CharSliceBounds_exact charLen byteLen blo bhi).2 (by omega)

theorem utf8CharSliceBounds_subslice_len_le (charLen byteLen blo bhi : Int)
    (hok : utf8CharSliceBoundsOk charLen byteLen blo bhi = 1) :
    0 ≤ bhi - blo ∧ bhi - blo ≤ byteLen := by
  unfold utf8CharSliceBoundsOk at hok
  split at hok <;> omega

/-- Production mirror of `abi/py314_collection_spec.taut::abi_json_cycle_guard_step`. -/
def jsonCycleGuardStep (checkCirc alreadyInStack stackDepth totalObjs : Nat) : Nat :=
  if checkCirc = 0 then 1
  else if alreadyInStack = 1 ∨ stackDepth ≥ totalObjs then 0
  else 1

theorem jsonCycleGuard_exact (checkCirc alreadyInStack stackDepth totalObjs : Nat)
    (_hc : checkCirc ≤ 1) (_ha : alreadyInStack ≤ 1) (_ht : 1 ≤ totalObjs) :
    (checkCirc = 1 ∧ alreadyInStack = 1 → jsonCycleGuardStep checkCirc alreadyInStack stackDepth totalObjs = 0) ∧
    (checkCirc = 1 ∧ alreadyInStack = 0 ∧ stackDepth ≥ totalObjs →
      jsonCycleGuardStep checkCirc alreadyInStack stackDepth totalObjs = 0) ∧
    (checkCirc = 1 ∧ alreadyInStack = 0 ∧ stackDepth < totalObjs →
      jsonCycleGuardStep checkCirc alreadyInStack stackDepth totalObjs = 1) ∧
    (checkCirc = 0 → jsonCycleGuardStep checkCirc alreadyInStack stackDepth totalObjs = 1) := by
  unfold jsonCycleGuardStep
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · intro ⟨h1, h2, h3⟩; simp [h1, h2, h3]
  · intro ⟨h1, h2, h3⟩
    have hn : ¬ (alreadyInStack = 1 ∨ stackDepth ≥ totalObjs) := by omega
    simp [h1, hn]
  · intro h0; simp [h0]

theorem jsonCycleGuard_rejects_revisited (stackDepth totalObjs : Nat) :
    jsonCycleGuardStep 1 1 stackDepth totalObjs = 0 := by
  simp [jsonCycleGuardStep]

theorem jsonCycleGuard_rejects_depth_at_total (alreadyInStack totalObjs : Nat) :
    jsonCycleGuardStep 1 alreadyInStack totalObjs totalObjs = 0 := by
  simp [jsonCycleGuardStep]

theorem jsonCycleGuard_remaining_budget_strictly_decreases
    (stackDepth totalObjs : Nat)
    (hok : jsonCycleGuardStep 1 0 stackDepth totalObjs = 1) :
    totalObjs - (stackDepth + 1) < totalObjs - stackDepth := by
  unfold jsonCycleGuardStep at hok
  simp only [Nat.one_ne_zero, ↓reduceIte] at hok
  split at hok
  · cases hok
  · omega

theorem jsonCycleGuard_push_preserves_nodup (stk : List Nat) (objId : Nat)
    (hnd : stk.Nodup) (hnot : objId ∉ stk) :
    (objId :: stk).Nodup :=
  List.nodup_cons.mpr ⟨hnot, hnd⟩

theorem jsonCycleGuard_self_and_mutual_cycle_rejected (a b : Nat) (totalObjs : Nat) :
    a ∈ [a] ∧ a ∈ [b, a] ∧
    jsonCycleGuardStep 1 1 1 totalObjs = 0 ∧
    jsonCycleGuardStep 1 1 2 totalObjs = 0 := by
  simp [jsonCycleGuardStep]

private theorem list_filter_lt_add_eq_len (n : Nat) :
    ∀ (xs : List Nat), (∀ x ∈ xs, x < n + 1) →
      xs.length = (xs.filter (fun x => decide (x < n))).length + (xs.filter (fun x => decide (x = n))).length
  | [], _ => by simp
  | x :: xs, hall => by
    have hx : x < n + 1 := hall x List.mem_cons_self
    have ih := list_filter_lt_add_eq_len n xs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    by_cases hlt : x < n
    · have hne : x ≠ n := by omega
      simp [hlt, hne]
      omega
    · have heq : x = n := by omega
      simp [heq]
      omega

private theorem list_nodup_filter_eq_le_one (n : Nat) :
    ∀ (xs : List Nat), xs.Nodup → (xs.filter (fun x => decide (x = n))).length ≤ 1
  | [], _ => by simp
  | x :: xs, hnd => by
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases heq : x = n
    · subst heq
      have hzero : ∀ (zs : List Nat), x ∉ zs → zs.filter (fun y => decide (y = x)) = [] := by
        intro zs
        induction zs with
        | nil => intro _; rfl
        | cons y ys ihy =>
          intro hn
          have hne : y ≠ x := fun h => hn (h ▸ List.mem_cons_self)
          have hnot' : x ∉ ys := fun h => hn (List.mem_cons_of_mem y h)
          simp [hne, ihy hnot']
      simp [hzero xs hnot]
    · simp [heq]
      exact list_nodup_filter_eq_le_one n xs hnd'

/-- Constructive Pigeonhole Principle for `DEF-284` JSON circular-reference detection:
    any duplicate-free ancestor stack of object IDs `< totalObjs` has length `≤ totalObjs`,
    guaranteeing finite DFS termination on every finite Python object graph! -/
theorem jsonCycleGuard_nodup_length_le_bound :
    ∀ (totalObjs : Nat) (stk : List Nat), stk.Nodup → (∀ x ∈ stk, x < totalObjs) → stk.length ≤ totalObjs
  | 0, [], _, _ => by simp
  | 0, x :: _, _, hall => by
    have hx := hall x List.mem_cons_self
    omega
  | n + 1, stk, hnd, hall => by
    have hsplit := list_filter_lt_add_eq_len n stk hall
    have hnd_lt : (stk.filter (fun x => decide (x < n))).Nodup := hnd.filter _
    have hall_lt : ∀ x ∈ stk.filter (fun x => decide (x < n)), x < n := by
      intro x hx
      have hp := (List.mem_filter.mp hx).2
      simpa using hp
    have ih := jsonCycleGuard_nodup_length_le_bound n (stk.filter (fun x => decide (x < n))) hnd_lt hall_lt
    have h1 := list_nodup_filter_eq_le_one n stk hnd
    omega

-- =========================================================================
-- 22.11. Exception Unwinding Depth Conservation, Generator 4-State Totality,
--        GC Root-Set Preservation Across `.kbc v2 FACTs` & `libkova` W^X Pinning
-- =========================================================================

/-- Production mirror of `abi/vm_runtime_safety_spec.taut::abi_exc_unwind_depth_step`. -/
def excUnwindDepthStep (kind tryDepth withDepth maxDepth : Nat) : Nat :=
  if kind = 0 then 1
  else if kind = 1 then (if tryDepth < maxDepth then 1 else 0)
  else if kind = 2 then (if tryDepth ≥ 1 then 1 else 0)
  else if kind = 3 then (if withDepth < maxDepth then 1 else 0)
  else if kind = 4 then (if withDepth ≥ 1 then 1 else 0)
  else if tryDepth = 0 ∧ withDepth = 0 then 1 else 0

theorem excUnwindDepthStep_exact (kind tryDepth withDepth maxDepth : Nat)
    (_hk : kind ≤ 5) (_hm : 1 ≤ maxDepth) :
    (kind = 0 → excUnwindDepthStep kind tryDepth withDepth maxDepth = 1) ∧
    (kind = 1 → (excUnwindDepthStep kind tryDepth withDepth maxDepth = 1 ↔ tryDepth < maxDepth)) ∧
    (kind = 2 → (excUnwindDepthStep kind tryDepth withDepth maxDepth = 1 ↔ tryDepth ≥ 1)) ∧
    (kind = 3 → (excUnwindDepthStep kind tryDepth withDepth maxDepth = 1 ↔ withDepth < maxDepth)) ∧
    (kind = 4 → (excUnwindDepthStep kind tryDepth withDepth maxDepth = 1 ↔ withDepth ≥ 1)) ∧
    (kind = 5 → (excUnwindDepthStep kind tryDepth withDepth maxDepth = 1 ↔ tryDepth = 0 ∧ withDepth = 0)) := by
  unfold excUnwindDepthStep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h; simp only [h, Nat.one_ne_zero, ↓reduceIte]; split <;> omega
  · intro h; simp only [h, (by decide : 2 ≠ 0), (by decide : 2 ≠ 1), ↓reduceIte]; split <;> omega
  · intro h; simp only [h, (by decide : 3 ≠ 0), (by decide : 3 ≠ 1), (by decide : 3 ≠ 2), ↓reduceIte]; split <;> omega
  · intro h
    simp only [h, (by decide : 4 ≠ 0), (by decide : 4 ≠ 1), (by decide : 4 ≠ 2), (by decide : 4 ≠ 3), ↓reduceIte]
    split <;> omega
  · intro h
    simp only [h, (by decide : 5 ≠ 0), (by decide : 5 ≠ 1), (by decide : 5 ≠ 2), (by decide : 5 ≠ 3),
      (by decide : 5 ≠ 4), ↓reduceIte]
    split <;> omega

theorem excUnwindDepthStep_rejects_underflow (maxDepth : Nat) :
    excUnwindDepthStep 2 0 0 maxDepth = 0 ∧ excUnwindDepthStep 4 0 0 maxDepth = 0 := by
  simp [excUnwindDepthStep]

theorem excUnwindDepthStep_rejects_overflow (maxDepth : Nat) :
    excUnwindDepthStep 1 maxDepth 0 maxDepth = 0 ∧ excUnwindDepthStep 3 0 maxDepth maxDepth = 0 := by
  simp [excUnwindDepthStep]

theorem excUnwindDepthStep_rejects_unclean_return (d maxDepth : Nat) (hpos : d ≥ 1) :
    excUnwindDepthStep 5 d 0 maxDepth = 0 ∧ excUnwindDepthStep 5 0 d maxDepth = 0 := by
  unfold excUnwindDepthStep
  have hne : d ≠ 0 := by omega
  simp [hne]

/-- Operational handler-stack transition for exception unwinding depth conservation. -/
def stepExcDepth (kind tryD withD : Nat) : Nat × Nat :=
  if kind = 1 then (tryD + 1, withD)
  else if kind = 2 then (tryD - 1, withD)
  else if kind = 3 then (tryD, withD + 1)
  else if kind = 4 then (tryD, withD - 1)
  else (tryD, withD)

theorem excTrace_step_preserves_bounds (kind tryD withD maxD : Nat)
    (ht : tryD ≤ maxD) (hw : withD ≤ maxD) (hk : kind ≤ 5)
    (hok : excUnwindDepthStep kind tryD withD maxD = 1) :
    let p := stepExcDepth kind tryD withD
    p.1 ≤ maxD ∧ p.2 ≤ maxD := by
  unfold excUnwindDepthStep at hok
  unfold stepExcDepth
  by_cases h0 : kind = 0
  · subst h0; simp; exact ⟨ht, hw⟩
  · by_cases h1 : kind = 1
    · subst h1; simp only [Nat.one_ne_zero, ↓reduceIte] at hok ⊢; split at hok <;> omega
    · by_cases h2 : kind = 2
      · subst h2; simp only [h0, h1, ↓reduceIte] at hok ⊢; omega
      · by_cases h3 : kind = 3
        · subst h3; simp only [h0, h1, h2, ↓reduceIte] at hok ⊢; split at hok <;> omega
        · by_cases h4 : kind = 4
          · subst h4; simp only [h0, h1, h2, h3, ↓reduceIte] at hok ⊢; omega
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact ⟨ht, hw⟩

theorem excTrace_matched_try_conserves_depth (tryD withD : Nat) :
    let p1 := stepExcDepth 1 tryD withD
    stepExcDepth 2 p1.1 p1.2 = (tryD, withD) := by
  simp [stepExcDepth]

theorem excTrace_matched_with_conserves_depth (tryD withD : Nat) :
    let p1 := stepExcDepth 3 tryD withD
    stepExcDepth 4 p1.1 p1.2 = (tryD, withD) := by
  simp [stepExcDepth]

/-- Production mirror of `abi/vm_runtime_safety_spec.taut::abi_exc_table_range_match`. -/
def excTableRangeMatch (errPc startPc endPc : Nat) (handlerPc : Int) (insLen targetSp curSp : Nat) : Nat :=
  if startPc ≤ errPc ∧ errPc < endPc ∧ 0 ≤ handlerPc ∧ handlerPc < (insLen : Int) ∧ targetSp ≤ curSp then 1
  else 0

theorem excTableRangeMatch_exact (errPc startPc endPc : Nat) (handlerPc : Int) (insLen targetSp curSp : Nat) :
    (startPc ≤ errPc ∧ errPc < endPc ∧ 0 ≤ handlerPc ∧ handlerPc < (insLen : Int) ∧ targetSp ≤ curSp →
      excTableRangeMatch errPc startPc endPc handlerPc insLen targetSp curSp = 1) ∧
    (errPc < startPc ∨ errPc ≥ endPc ∨ handlerPc < 0 ∨ handlerPc ≥ (insLen : Int) ∨ targetSp > curSp →
      excTableRangeMatch errPc startPc endPc handlerPc insLen targetSp curSp = 0) := by
  unfold excTableRangeMatch
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem excTableRangeMatch_rejects_pc_oob (errPc startPc endPc : Nat) (handlerPc : Int) (insLen targetSp curSp : Nat)
    (hoob : errPc < startPc ∨ errPc ≥ endPc) :
    excTableRangeMatch errPc startPc endPc handlerPc insLen targetSp curSp = 0 :=
  (excTableRangeMatch_exact errPc startPc endPc handlerPc insLen targetSp curSp).2 (by omega)

theorem excTableRangeMatch_rejects_bad_handler (errPc startPc endPc : Nat) (handlerPc : Int)
    (insLen targetSp curSp : Nat) (hbad : handlerPc < 0 ∨ handlerPc ≥ (insLen : Int)) :
    excTableRangeMatch errPc startPc endPc handlerPc insLen targetSp curSp = 0 :=
  (excTableRangeMatch_exact errPc startPc endPc handlerPc insLen targetSp curSp).2 (by omega)

theorem excTableRangeMatch_rejects_sp_underflow (errPc startPc endPc : Nat) (handlerPc : Int)
    (insLen targetSp curSp : Nat) (hbad : targetSp > curSp) :
    excTableRangeMatch errPc startPc endPc handlerPc insLen targetSp curSp = 0 :=
  (excTableRangeMatch_exact errPc startPc endPc handlerPc insLen targetSp curSp).2 (by omega)

theorem excUnwindSp_exact_pops (targetSp curSp : Nat) (hle : targetSp ≤ curSp) :
    curSp - (curSp - targetSp) = targetSp := by
  omega

/-- Production mirror of `abi/vm_runtime_safety_spec.taut::abi_gen_state_transition`. -/
def genStateTransition (st ev : Nat) : Int :=
  if st = 0 then
    if ev = 0 ∨ ev = 4 then 1
    else if ev = 1 then -1
    else if ev = 5 then 3
    else -3
  else if st = 1 then
    if ev = 2 then 2
    else if ev = 3 then 3
    else -2
  else if st = 2 then
    if ev = 2 ∨ ev = 3 then -3 else 1
  else
    if ev = 2 ∨ ev = 3 then -3 else 3

theorem genStateTransition_exact (st ev : Nat) (hs : st ≤ 3) (he : ev ≤ 5) :
    (-3 ≤ genStateTransition st ev ∧ genStateTransition st ev ≤ 3) ∧
    (st = 0 ∧ (ev = 0 ∨ ev = 4) → genStateTransition st ev = 1) ∧
    (st = 0 ∧ ev = 1 → genStateTransition st ev = -1) ∧
    (st = 0 ∧ ev = 5 → genStateTransition st ev = 3) ∧
    (st = 1 ∧ (ev = 0 ∨ ev = 1 ∨ ev = 4 ∨ ev = 5) → genStateTransition st ev = -2) ∧
    (st = 1 ∧ ev = 2 → genStateTransition st ev = 2) ∧
    (st = 1 ∧ ev = 3 → genStateTransition st ev = 3) ∧
    (st = 2 ∧ (ev = 0 ∨ ev = 1 ∨ ev = 4 ∨ ev = 5) → genStateTransition st ev = 1) ∧
    (st = 3 ∧ (ev = 0 ∨ ev = 1 ∨ ev = 4 ∨ ev = 5) → genStateTransition st ev = 3) := by
  have hst : st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 := by omega
  have hev : ev = 0 ∨ ev = 1 ∨ ev = 2 ∨ ev = 3 ∨ ev = 4 ∨ ev = 5 := by omega
  rcases hst with rfl | rfl | rfl | rfl <;>
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem genStateTransition_rejects_double_resume :
    genStateTransition 1 0 = -2 := by
  decide

theorem genStateTransition_rejects_reentrant_send_throw_close :
    genStateTransition 1 1 = -2 ∧ genStateTransition 1 4 = -2 ∧ genStateTransition 1 5 = -2 := by
  decide

theorem genStateTransition_rejects_created_send_non_none :
    genStateTransition 0 1 = -1 := by
  decide

theorem genStateTransition_created_close_immediate :
    genStateTransition 0 5 = 3 := by
  decide

theorem genStateTransition_yield_and_resume :
    genStateTransition 1 2 = 2 ∧ genStateTransition 2 0 = 1 ∧ genStateTransition 2 1 = 1 := by
  decide

theorem genStateTransition_non_running_rejects_yield_return (st : Nat) (hs : st ≤ 3) (hneq : st ≠ 1) :
    genStateTransition st 2 = -3 ∧ genStateTransition st 3 = -3 := by
  have hst : st = 0 ∨ st = 2 ∨ st = 3 := by omega
  rcases hst with rfl | rfl | rfl <;> decide

/-- External caller events on a generator (`Next=0`, `SendNonNone=1`, `Throw=4`, `Close=5`). -/
def isExternalGenEvent (ev : Nat) : Bool :=
  ev == 0 || ev == 1 || ev == 4 || ev == 5

def genRunExternal : Nat → List Nat → Nat
  | st, []      => st
  | st, e :: es =>
    let nxt := genStateTransition st e
    let st' := if nxt ≥ 0 then nxt.toNat else st
    genRunExternal st' es

theorem genRunClosed_absorbing :
    ∀ (evs : List Nat), (∀ e ∈ evs, isExternalGenEvent e = true) → genRunExternal 3 evs = 3
  | [], _        => rfl
  | e :: es, hall => by
    have he : isExternalGenEvent e = true := hall e List.mem_cons_self
    have hcases : e = 0 ∨ e = 1 ∨ e = 4 ∨ e = 5 := by
      unfold isExternalGenEvent at he
      simp only [Bool.or_eq_true, beq_iff_eq] at he
      omega
    have hstep : genStateTransition 3 e = 3 := by
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    simp only [genRunExternal, hstep, (by decide : (3 : Int) ≥ 0), ↓reduceIte, (by decide : (3 : Int).toNat = 3)]
    exact genRunClosed_absorbing es (fun x hx => hall x (List.mem_cons_of_mem e hx))

/-- Production mirror of `abi/vm_runtime_safety_spec.taut::abi_gc_root_set_preserved`. -/
def gcRootSetPreserved (framePinned jitConstImmortal libkovaPinned factHeapRefs : Nat) : Nat :=
  if framePinned = 1 ∧ jitConstImmortal = 1 ∧ libkovaPinned = 1 ∧ factHeapRefs = 0 then 1 else 0

theorem gcRootSetPreserved_exact (framePinned jitConstImmortal libkovaPinned factHeapRefs : Nat)
    (_hf : framePinned ≤ 1) (_hj : jitConstImmortal ≤ 1) (_hl : libkovaPinned ≤ 1) :
    (framePinned = 1 ∧ jitConstImmortal = 1 ∧ libkovaPinned = 1 ∧ factHeapRefs = 0 →
      gcRootSetPreserved framePinned jitConstImmortal libkovaPinned factHeapRefs = 1) ∧
    (framePinned = 0 ∨ jitConstImmortal = 0 ∨ libkovaPinned = 0 ∨ factHeapRefs ≠ 0 →
      gcRootSetPreserved framePinned jitConstImmortal libkovaPinned factHeapRefs = 0) := by
  unfold gcRootSetPreserved
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem gcRootSetPreserved_rejects_unpinned_frame (j l r : Nat) :
    gcRootSetPreserved 0 j l r = 0 := by
  simp [gcRootSetPreserved]

theorem gcRootSetPreserved_rejects_non_immortal_const (f l r : Nat) :
    gcRootSetPreserved f 0 l r = 0 := by
  simp [gcRootSetPreserved]

theorem gcRootSetPreserved_rejects_unpinned_libkova (f j r : Nat) :
    gcRootSetPreserved f j 0 r = 0 := by
  simp [gcRootSetPreserved]

theorem gcRootSetPreserved_rejects_fact_heap_ref (f j l r : Nat) (hpos : r > 0) :
    gcRootSetPreserved f j l r = 0 := by
  unfold gcRootSetPreserved
  split; omega; rfl

theorem kbcV2Facts_zero_gc_root_interference (f j l : Nat) :
    gcRootSetPreserved f j l 0 = 1 ↔ (f = 1 ∧ j = 1 ∧ l = 1) := by
  unfold gcRootSetPreserved
  split <;> simp_all

/-- Production mirror of `abi/vm_runtime_safety_spec.taut::abi_libkova_pin_lifecycle_ok`. -/
def libkovaPinLifecycleOk (rxPublished wxWritable icacheFlushed codeLen libAbiOk : Nat) : Nat :=
  if rxPublished = 1 ∧ wxWritable = 0 ∧ icacheFlushed = 1 ∧ codeLen > 0 ∧ libAbiOk = 1 then 1 else 0

theorem libkovaPinLifecycle_exact (rxPublished wxWritable icacheFlushed codeLen libAbiOk : Nat)
    (_hr : rxPublished ≤ 1) (_hw : wxWritable ≤ 1) (_hi : icacheFlushed ≤ 1) (_ha : libAbiOk ≤ 1) :
    (rxPublished = 1 ∧ wxWritable = 0 ∧ icacheFlushed = 1 ∧ codeLen > 0 ∧ libAbiOk = 1 →
      libkovaPinLifecycleOk rxPublished wxWritable icacheFlushed codeLen libAbiOk = 1) ∧
    (rxPublished = 0 ∨ wxWritable = 1 ∨ icacheFlushed = 0 ∨ codeLen = 0 ∨ libAbiOk = 0 →
      libkovaPinLifecycleOk rxPublished wxWritable icacheFlushed codeLen libAbiOk = 0) := by
  unfold libkovaPinLifecycleOk
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem libkovaPin_wx_mutual_exclusion (rxPublished wxWritable icacheFlushed codeLen libAbiOk : Nat)
    (hok : libkovaPinLifecycleOk rxPublished wxWritable icacheFlushed codeLen libAbiOk = 1) :
    ¬ (rxPublished = 1 ∧ wxWritable = 1) := by
  unfold libkovaPinLifecycleOk at hok
  split at hok <;> omega

theorem libkovaPin_rejects_wx_violation (r i c a : Nat) :
    libkovaPinLifecycleOk r 1 i c a = 0 := by
  simp [libkovaPinLifecycleOk]

theorem libkovaPin_rejects_unflushed_icache (r w c a : Nat) :
    libkovaPinLifecycleOk r w 0 c a = 0 := by
  simp [libkovaPinLifecycleOk]

theorem libkovaPin_rejects_empty_code (r w i a : Nat) :
    libkovaPinLifecycleOk r w i 0 a = 0 := by
  simp [libkovaPinLifecycleOk]

theorem libkovaPin_rejects_bad_abi (r w i c : Nat) :
    libkovaPinLifecycleOk r w i c 0 = 0 := by
  simp [libkovaPinLifecycleOk]

/-- Production mirror of `abi/vm_runtime_safety_spec.taut::abi_gc_trial_del_collect_ok`. -/
def gcTrialDelCollectOk (gcRefs extReachable isImmortal isPinnedRoot : Nat) : Nat :=
  if gcRefs = 0 ∧ extReachable = 0 ∧ isImmortal = 0 ∧ isPinnedRoot = 0 then 1 else 0

theorem gcTrialDelSound_exact (gcRefs extReachable isImmortal isPinnedRoot : Nat)
    (_he : extReachable ≤ 1) (_hi : isImmortal ≤ 1) (_hp : isPinnedRoot ≤ 1) :
    (gcRefs = 0 ∧ extReachable = 0 ∧ isImmortal = 0 ∧ isPinnedRoot = 0 →
      gcTrialDelCollectOk gcRefs extReachable isImmortal isPinnedRoot = 1) ∧
    (gcRefs > 0 ∨ extReachable = 1 ∨ isImmortal = 1 ∨ isPinnedRoot = 1 →
      gcTrialDelCollectOk gcRefs extReachable isImmortal isPinnedRoot = 0) := by
  unfold gcTrialDelCollectOk
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem gcTrialDel_never_collects_live_refs (gcRefs e i p : Nat) (hpos : gcRefs > 0) :
    gcTrialDelCollectOk gcRefs e i p = 0 := by
  unfold gcTrialDelCollectOk
  split; omega; rfl

theorem gcTrialDel_never_collects_ext_reachable (g i p : Nat) :
    gcTrialDelCollectOk g 1 i p = 0 := by
  simp [gcTrialDelCollectOk]

theorem gcTrialDel_never_collects_immortal (g e p : Nat) :
    gcTrialDelCollectOk g e 1 p = 0 := by
  simp [gcTrialDelCollectOk]

theorem gcTrialDel_never_collects_pinned_root (g e i : Nat) :
    gcTrialDelCollectOk g e i 1 = 0 := by
  simp [gcTrialDelCollectOk]

/-- Production mirror of `abi/vm_runtime_safety_spec.taut::abi_rc_transfer_balance_ok`. -/
def rcTransferBalanceOk (transferKind : Nat) (deltaRc : Int) : Nat :=
  if transferKind = 0 ∨ transferKind = 1 then
    if deltaRc = 0 then 1 else 0
  else if transferKind = 2 then
    if deltaRc = 1 then 1 else 0
  else
    if deltaRc = -1 then 1 else 0

theorem rcTransferBalance_exact (transferKind : Nat) (deltaRc : Int) (hk : transferKind ≤ 3) :
    ((transferKind = 0 ∨ transferKind = 1) → (rcTransferBalanceOk transferKind deltaRc = 1 ↔ deltaRc = 0)) ∧
    (transferKind = 2 → (rcTransferBalanceOk transferKind deltaRc = 1 ↔ deltaRc = 1)) ∧
    (transferKind = 3 → (rcTransferBalanceOk transferKind deltaRc = 1 ↔ deltaRc = -1)) := by
  unfold rcTransferBalanceOk
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp only [h, ↓reduceIte]; split <;> omega
  · intro h; subst h; simp only [(by decide : ¬ (2 = 0 ∨ 2 = 1)), ↓reduceIte]; split <;> omega
  · intro h; subst h; simp only [(by decide : ¬ (3 = 0 ∨ 3 = 1)), (by decide : 3 ≠ 2), ↓reduceIte]; split <;> omega

theorem rcTransferBalance_rejects_mismatched_deltas :
    rcTransferBalanceOk 0 1 = 0 ∧ rcTransferBalanceOk 1 (-1) = 0 ∧
    rcTransferBalanceOk 2 0 = 0 ∧ rcTransferBalanceOk 3 0 = 0 := by
  decide

/-- Inductive RC transfer sequence conservation: net RC delta over valid transfers equals `#Clones - #Drops`. -/
def rcTransferSeqDelta : List (Nat × Int) → Int
  | []           => 0
  | (_, d) :: xs => d + rcTransferSeqDelta xs

def rcTransferSeqExpected : List (Nat × Int) → Int
  | []           => 0
  | (k, _) :: xs => (if k = 2 then 1 else if k = 3 then -1 else 0) + rcTransferSeqExpected xs

theorem rcTransferSeq_conserves_balance :
    ∀ (ts : List (Nat × Int)),
      (∀ p ∈ ts, p.1 ≤ 3 ∧ rcTransferBalanceOk p.1 p.2 = 1) →
      rcTransferSeqDelta ts = rcTransferSeqExpected ts
  | [], _        => rfl
  | (k, d) :: ts, hall => by
    have ⟨hk, hok⟩ := hall (k, d) List.mem_cons_self
    have ih := rcTransferSeq_conserves_balance ts (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    have hd : d = (if k = 2 then 1 else if k = 3 then -1 else 0) := by
      have hex := rcTransferBalance_exact k d hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have := (hex.1 (Or.inl rfl)).mp hok; simp [this]
      · have := (hex.1 (Or.inr rfl)).mp hok; simp [this]
      · have := (hex.2.1 rfl).mp hok; simp [this]
      · have := (hex.2.2 rfl).mp hok; simp [this]
    simp only [rcTransferSeqDelta, rcTransferSeqExpected, hd, ih]

-- =========================================================================
-- 22b. NaN-Boxing Tag/Payload Bijections & Overflow-Safe Integer/Float Fast-Path Proofs
--      (`abi/nanbox_arith_spec.taut`)
-- =========================================================================

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_nanbox_canon_f64_hi16`. -/
def nanboxCanonF64Hi16 (hi : Nat) : Nat :=
  if hi ≥ 65528 then 32760 else hi

theorem nanboxCanonF64Hi16_exact (hi : Nat) (_h : hi ≤ 65535) :
    nanboxCanonF64Hi16 hi < 65528 ∧
    (hi ≥ 65528 → nanboxCanonF64Hi16 hi = 32760) ∧
    (hi < 65528 → nanboxCanonF64Hi16 hi = hi) := by
  unfold nanboxCanonF64Hi16
  split <;> omega

theorem nanboxCanonF64Hi16_always_float_tag (hi : Nat) :
    nanboxCanonF64Hi16 hi < 65528 := by
  unfold nanboxCanonF64Hi16; split <;> omega

theorem nanboxCanonF64Hi16_idempotent (hi : Nat) :
    nanboxCanonF64Hi16 (nanboxCanonF64Hi16 hi) = nanboxCanonF64Hi16 hi := by
  unfold nanboxCanonF64Hi16
  by_cases h : hi ≥ 65528 <;> simp [h]

theorem nanboxCanonF64Hi16_bijective_on_floats (h1 h2 : Nat)
    (hf1 : h1 < 65528) (hf2 : h2 < 65528) (heq : nanboxCanonF64Hi16 h1 = nanboxCanonF64Hi16 h2) :
    h1 = h2 := by
  unfold nanboxCanonF64Hi16 at heq
  split at heq <;> split at heq <;> omega

theorem nanboxCanonF64Hi16_maps_all_tagged_to_qnan (hi : Nat) (ht : hi ≥ 65528) :
    nanboxCanonF64Hi16 hi = 32760 := by
  unfold nanboxCanonF64Hi16; simp [ht]

theorem nanboxCanonF64Hi16_disjoint_from_tags (hi : Nat) :
    nanboxCanonF64Hi16 hi ≠ 65528 ∧ nanboxCanonF64Hi16 hi ≠ 65529 ∧ nanboxCanonF64Hi16 hi ≠ 65530 := by
  have := nanboxCanonF64Hi16_always_float_tag hi
  omega

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_nanbox_ptr48_valid`. -/
def nanboxPtr48Valid (ptr : Int) : Nat :=
  if ptr > 0 ∧ ptr < 281474976710656 ∧ ptr % 8 = 0 then 1 else 0

theorem nanboxPtr48Valid_exact (ptr : Int) :
    (ptr > 0 ∧ ptr < 281474976710656 ∧ ptr % 8 = 0 → nanboxPtr48Valid ptr = 1) ∧
    (ptr ≤ 0 ∨ ptr ≥ 281474976710656 ∨ ptr % 8 ≠ 0 → nanboxPtr48Valid ptr = 0) := by
  unfold nanboxPtr48Valid
  constructor
  · intro h; simp [h]
  · intro h; split; omega; rfl

theorem nanboxPtr48Valid_rejects_null :
    nanboxPtr48Valid 0 = 0 := by
  decide

theorem nanboxPtr48Valid_rejects_unaligned (ptr : Int) (hu : ptr % 8 ≠ 0) :
    nanboxPtr48Valid ptr = 0 :=
  (nanboxPtr48Valid_exact ptr).2 (Or.inr (Or.inr hu))

theorem nanboxPtr48Valid_rejects_high_bits (ptr : Int) (hh : ptr ≥ 281474976710656) :
    nanboxPtr48Valid ptr = 0 :=
  (nanboxPtr48Valid_exact ptr).2 (Or.inr (Or.inl hh))

theorem nanboxPtr48Valid_roundtrip_pack_unpack (ptr : Nat) (hv : nanboxPtr48Valid (ptr : Int) = 1) :
    let word := 65530 * 281474976710656 + ptr
    word / 281474976710656 = 65530 ∧ word % 281474976710656 = ptr := by
  unfold nanboxPtr48Valid at hv
  split at hv
  · dsimp only; omega
  · omega

theorem nanboxPtr48Valid_injective (p1 p2 : Nat)
    (h1 : nanboxPtr48Valid (p1 : Int) = 1) (h2 : nanboxPtr48Valid (p2 : Int) = 1)
    (heq : 65530 * 281474976710656 + p1 = 65530 * 281474976710656 + p2) :
    p1 = p2 := by
  have _ := h1; have _ := h2; omega

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_nanbox_special_kind`. -/
def nanboxSpecialKind (lo : Nat) : Int :=
  if lo ≤ 4 then (lo : Int) else -1

theorem nanboxSpecialKind_exact (lo : Nat) :
    (-1 ≤ nanboxSpecialKind lo ∧ nanboxSpecialKind lo ≤ 4) ∧
    (lo ≤ 4 → nanboxSpecialKind lo = (lo : Int)) ∧
    (lo > 4 → nanboxSpecialKind lo = -1) := by
  unfold nanboxSpecialKind
  split <;> omega

theorem nanboxSpecialKind_bijective_on_valid (l1 l2 : Nat) (h1 : l1 ≤ 4) (h2 : l2 ≤ 4)
    (heq : nanboxSpecialKind l1 = nanboxSpecialKind l2) : l1 = l2 := by
  unfold nanboxSpecialKind at heq
  simp [h1, h2] at heq; omega

theorem nanboxSpecialKind_surjective_on_0_to_4 (k : Nat) (hk : k ≤ 4) :
    ∃ lo : Nat, lo ≤ 4 ∧ nanboxSpecialKind lo = (k : Int) :=
  ⟨k, hk, by unfold nanboxSpecialKind; simp [hk]⟩

theorem nanboxSpecialKind_rejects_reserved (lo : Nat) (hr : lo ≥ 5) :
    nanboxSpecialKind lo = -1 := by
  unfold nanboxSpecialKind; split <;> omega

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_jit_i64_sub_no_overflow`. -/
def jitI64SubNoOverflow (a b : Int) : Nat :=
  if b > 0 then
    if a ≥ -9223372036854775808 + b then 1 else 0
  else if b < 0 then
    if a ≤ 9223372036854775807 + b then 1 else 0
  else
    1

theorem jitI64SubNoOverflow_exact (a b : Int)
    (ha : -9223372036854775808 ≤ a ∧ a ≤ 9223372036854775807)
    (hb : -9223372036854775808 ≤ b ∧ b ≤ 9223372036854775807) :
    jitI64SubNoOverflow a b = 1 ↔ (-9223372036854775808 ≤ a - b ∧ a - b ≤ 9223372036854775807) := by
  unfold jitI64SubNoOverflow
  split
  · split <;> omega
  · split
    · split <;> omega
    · omega

theorem jitI64SubNoOverflow_rejects_i64Min_minus_1 :
    jitI64SubNoOverflow (-9223372036854775808) 1 = 0 := by
  decide

theorem jitI64SubNoOverflow_rejects_i64Max_minus_neg1 :
    jitI64SubNoOverflow 9223372036854775807 (-1) = 0 := by
  decide

theorem jitI64SubNoOverflow_zero_always_safe (a : Int) :
    jitI64SubNoOverflow a 0 = 1 := by
  simp [jitI64SubNoOverflow]

theorem jitI64SubNoOverflow_self_always_safe (a : Int)
    (ha : -9223372036854775808 ≤ a ∧ a ≤ 9223372036854775807) :
    jitI64SubNoOverflow a a = 1 := by
  exact (jitI64SubNoOverflow_exact a a ha ha).2 (by omega)

theorem jitI64SubNoOverflow_bounds_diff (a b : Int)
    (ha : -9223372036854775808 ≤ a ∧ a ≤ 9223372036854775807)
    (hb : -9223372036854775808 ≤ b ∧ b ≤ 9223372036854775807)
    (hok : jitI64SubNoOverflow a b = 1) :
    -9223372036854775808 ≤ a - b ∧ a - b ≤ 9223372036854775807 :=
  (jitI64SubNoOverflow_exact a b ha hb).1 hok

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_jit_i64_mul_bound_safe`. -/
def jitI64MulBoundSafe (a b : Int) : Nat :=
  if a ≥ -2147483647 ∧ a ≤ 2147483647 ∧ b ≥ -2147483647 ∧ b ≤ 2147483647 then 1 else 0

theorem jitI64MulBoundSafe_exact (a b : Int) :
    jitI64MulBoundSafe a b = 1 ↔
      (-2147483647 ≤ a ∧ a ≤ 2147483647 ∧ -2147483647 ≤ b ∧ b ≤ 2147483647) := by
  unfold jitI64MulBoundSafe
  split <;> omega

theorem jitI64MulBoundSafe_no_i64_overflow (a b : Int) (hok : jitI64MulBoundSafe a b = 1) :
    -9223372036854775808 ≤ a * b ∧ a * b ≤ 9223372036854775807 := by
  have ⟨ha1, ha2, hb1, hb2⟩ := (jitI64MulBoundSafe_exact a b).1 hok
  have hna : a.natAbs ≤ 2147483647 := by omega
  have hnb : b.natAbs ≤ 2147483647 := by omega
  have hmul : a.natAbs * b.natAbs ≤ 2147483647 * 2147483647 := Nat.mul_le_mul hna hnb
  have hprod : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
  have hbound : (a * b).natAbs ≤ 4611686014132420609 := by omega
  omega

theorem jitI64MulBoundSafe_symmetric (a b : Int) :
    jitI64MulBoundSafe a b = jitI64MulBoundSafe b a := by
  unfold jitI64MulBoundSafe
  by_cases h1 : a ≥ -2147483647 ∧ a ≤ 2147483647 ∧ b ≥ -2147483647 ∧ b ≤ 2147483647
  · simp [h1]
  · have h2 : ¬ (b ≥ -2147483647 ∧ b ≤ 2147483647 ∧ a ≥ -2147483647 ∧ a ≤ 2147483647) := by omega
    simp [h1, h2]

theorem jitI64MulBoundSafe_rejects_i32Min :
    jitI64MulBoundSafe (-2147483648) 1 = 0 ∧ jitI64MulBoundSafe 1 (-2147483648) = 0 := by
  decide

theorem jitI64MulBoundSafe_smallInt_half_closed (a b : Int)
    (ha : -8388607 ≤ a ∧ a ≤ 8388607) (hb : -8388607 ≤ b ∧ b ≤ 8388607) :
    jitI64MulBoundSafe a b = 1 :=
  (jitI64MulBoundSafe_exact a b).2 (by omega)

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_jit_py_floordiv_safe`. -/
def jitPyFloordivSafe (aIsMin bIsZero bIsNeg1 : Nat) : Nat :=
  if bIsZero = 1 then 0
  else if aIsMin = 1 ∧ bIsNeg1 = 1 then 2
  else 1

theorem jitPyFloordivSafe_exact (aIsMin bIsZero bIsNeg1 : Nat)
    (_ha : aIsMin ≤ 1) (_hz : bIsZero ≤ 1) (_hn : bIsNeg1 ≤ 1) :
    jitPyFloordivSafe aIsMin bIsZero bIsNeg1 ≤ 2 ∧
    (bIsZero = 1 → jitPyFloordivSafe aIsMin bIsZero bIsNeg1 = 0) ∧
    (bIsZero = 0 ∧ aIsMin = 1 ∧ bIsNeg1 = 1 → jitPyFloordivSafe aIsMin bIsZero bIsNeg1 = 2) ∧
    (bIsZero = 0 ∧ (aIsMin = 0 ∨ bIsNeg1 = 0) → jitPyFloordivSafe aIsMin bIsZero bIsNeg1 = 1) := by
  unfold jitPyFloordivSafe
  split
  · omega
  · split <;> omega

theorem jitPyFloordivSafe_rejects_zero_div (a n : Nat) :
    jitPyFloordivSafe a 1 n = 0 := by
  simp [jitPyFloordivSafe]

theorem jitPyFloordivSafe_deopts_i64Min_neg1 :
    jitPyFloordivSafe 1 0 1 = 2 := by
  decide

theorem jitPyFloordivSafe_zero_priority_over_min :
    jitPyFloordivSafe 1 1 1 = 0 := by
  decide

theorem jitPyFloordiv_exact_euclidean (a b : Int) :
    b * (a.fdiv b) + a.fmod b = a := by
  rw [Int.fmod_def]
  omega

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_jit_f64_fastpath_ok`. -/
def jitF64FastpathOk (isFinA isFinB opKind rhsZero lhsNeg : Nat) : Nat :=
  if isFinA = 0 ∨ isFinB = 0 then 0
  else if opKind = 0 then 1
  else if opKind = 1 ∨ opKind = 3 then
    if rhsZero = 0 then 1 else 0
  else
    if lhsNeg = 0 then 1 else 0

theorem jitF64FastpathOk_exact (isFinA isFinB opKind rhsZero lhsNeg : Nat)
    (ha : isFinA ≤ 1) (hb : isFinB ≤ 1) (ho : opKind ≤ 3) (hz : rhsZero ≤ 1) (hn : lhsNeg ≤ 1) :
    (isFinA = 0 ∨ isFinB = 0 → jitF64FastpathOk isFinA isFinB opKind rhsZero lhsNeg = 0) ∧
    (isFinA = 1 ∧ isFinB = 1 ∧ opKind = 0 → jitF64FastpathOk isFinA isFinB opKind rhsZero lhsNeg = 1) ∧
    (isFinA = 1 ∧ isFinB = 1 ∧ (opKind = 1 ∨ opKind = 3) →
      (jitF64FastpathOk isFinA isFinB opKind rhsZero lhsNeg = 1 ↔ rhsZero = 0)) ∧
    (isFinA = 1 ∧ isFinB = 1 ∧ opKind = 2 →
      (jitF64FastpathOk isFinA isFinB opKind rhsZero lhsNeg = 1 ↔ lhsNeg = 0)) := by
  have ha' : isFinA = 0 ∨ isFinA = 1 := by omega
  have hb' : isFinB = 0 ∨ isFinB = 1 := by omega
  have ho' : opKind = 0 ∨ opKind = 1 ∨ opKind = 2 ∨ opKind = 3 := by omega
  have hz' : rhsZero = 0 ∨ rhsZero = 1 := by omega
  have hn' : lhsNeg = 0 ∨ lhsNeg = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    rcases ho' with rfl | rfl | rfl | rfl <;> rcases hz' with rfl | rfl <;>
    rcases hn' with rfl | rfl <;> decide

theorem jitF64FastpathOk_rejects_nonfinite (opKind rhsZero lhsNeg : Nat) :
    jitF64FastpathOk 0 1 opKind rhsZero lhsNeg = 0 ∧
    jitF64FastpathOk 1 0 opKind rhsZero lhsNeg = 0 := by
  simp [jitF64FastpathOk]

theorem jitF64FastpathOk_rejects_div_zero (a b n : Nat) :
    jitF64FastpathOk a b 1 1 n = 0 ∧ jitF64FastpathOk a b 3 1 n = 0 := by
  unfold jitF64FastpathOk
  constructor <;> (split; rfl; simp)

theorem jitF64FastpathOk_rejects_neg_sqrt (a b z : Nat) :
    jitF64FastpathOk a b 2 z 1 = 0 := by
  unfold jitF64FastpathOk
  split; rfl; simp

theorem jitF64FastpathOk_accepts_finite_add_mul (z n : Nat) :
    jitF64FastpathOk 1 1 0 z n = 1 := by
  simp [jitF64FastpathOk]

/-- Production mirror of `abi/nanbox_arith_spec.taut::abi_small_int_arith_closed`. -/
def smallIntArithClosed (a b : Int) (isSub : Nat) : Nat :=
  let r := if isSub = 0 then a + b else a - b
  if r ≥ -140737488355328 ∧ r ≤ 140737488355327 then 1 else 0

theorem smallIntArithClosed_exact (a b : Int) (isSub : Nat) :
    (isSub = 0 → (smallIntArithClosed a b isSub = 1 ↔ (-140737488355328 ≤ a + b ∧ a + b ≤ 140737488355327))) ∧
    (isSub ≠ 0 → (smallIntArithClosed a b isSub = 1 ↔ (-140737488355328 ≤ a - b ∧ a - b ≤ 140737488355327))) := by
  unfold smallIntArithClosed
  constructor
  · intro h; subst h; simp only [↓reduceIte]; split <;> omega
  · intro h; simp only [h, ↓reduceIte]; split <;> omega

theorem smallIntArithClosed_half_range_add_always_closed (a b : Int)
    (ha : -70368744177664 ≤ a ∧ a ≤ 70368744177663)
    (hb : -70368744177664 ≤ b ∧ b ≤ 70368744177663) :
    smallIntArithClosed a b 0 = 1 :=
  (smallIntArithClosed_exact a b 0).1 rfl |>.2 (by omega)

theorem smallIntArithClosed_half_range_sub_always_closed (a b : Int)
    (ha : -70368744177663 ≤ a ∧ a ≤ 70368744177663)
    (hb : -70368744177663 ≤ b ∧ b ≤ 70368744177663) :
    smallIntArithClosed a b 1 = 1 :=
  (smallIntArithClosed_exact a b 1).2 (by omega) |>.2 (by omega)

theorem smallIntArithClosed_rejects_max_plus_1 :
    smallIntArithClosed 140737488355327 1 0 = 0 := by
  decide

theorem smallIntArithClosed_rejects_min_minus_1 :
    smallIntArithClosed (-140737488355328) 1 1 = 0 := by
  decide

-- =========================================================================
-- 22c. OSR / Tier-2 JIT Type-Feedback Lattice, Guard-to-Deopt Preservation & PIC Proofs
--      (`abi/jit_lattice_spec.taut`)
-- =========================================================================

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_jty_lattice_join`. -/
def jtyLatticeJoin (a b : Nat) : Nat :=
  if a = 0 then b
  else if b = 0 then a
  else if a = b then a
  else 3

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_jty_lattice_leq`. -/
def jtyLatticeLeq (a b : Nat) : Nat :=
  if a = 0 ∨ b = 3 ∨ a = b then 1 else 0

theorem jtyLatticeJoin_exact (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3) :
    jtyLatticeJoin a b ≤ 3 ∧
    (a = 0 → jtyLatticeJoin a b = b) ∧
    (b = 0 → jtyLatticeJoin a b = a) ∧
    (a = b → jtyLatticeJoin a b = a) ∧
    ((a = 3 ∨ b = 3) → jtyLatticeJoin a b = 3) ∧
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) → jtyLatticeJoin a b = 3) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;> decide

theorem jtyLatticeJoin_comm (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3) :
    jtyLatticeJoin a b = jtyLatticeJoin b a := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;> decide

theorem jtyLatticeJoin_assoc (a b c : Nat) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) :
    jtyLatticeJoin (jtyLatticeJoin a b) c = jtyLatticeJoin a (jtyLatticeJoin b c) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl <;> decide

theorem jtyLatticeJoin_idem (a : Nat) (ha : a ≤ 3) :
    jtyLatticeJoin a a = a := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> decide

theorem jtyLatticeJoin_bot_identity (a : Nat) (ha : a ≤ 3) :
    jtyLatticeJoin 0 a = a ∧ jtyLatticeJoin a 0 = a := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> decide

theorem jtyLatticeJoin_top_absorbing (a : Nat) (ha : a ≤ 3) :
    jtyLatticeJoin 3 a = 3 ∧ jtyLatticeJoin a 3 = 3 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> decide

theorem jtyLatticeLeq_exact (a b : Nat) (_ha : a ≤ 3) (_hb : b ≤ 3) :
    jtyLatticeLeq a b = 1 ↔ (a = 0 ∨ b = 3 ∨ a = b) := by
  unfold jtyLatticeLeq
  split <;> simp_all

theorem jtyLatticeLeq_iff_join (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3) :
    jtyLatticeLeq a b = 1 ↔ jtyLatticeJoin a b = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;> decide

theorem jtyLatticeLeq_refl (a : Nat) :
    jtyLatticeLeq a a = 1 := by
  simp [jtyLatticeLeq]

theorem jtyLatticeLeq_antisym (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3)
    (h1 : jtyLatticeLeq a b = 1) (h2 : jtyLatticeLeq b a = 1) : a = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    simp_all [jtyLatticeLeq]

theorem jtyLatticeLeq_trans (a b c : Nat) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (h1 : jtyLatticeLeq a b = 1) (h2 : jtyLatticeLeq b c = 1) : jtyLatticeLeq a c = 1 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl <;> simp_all [jtyLatticeLeq]

theorem jtyLatticeJoin_monotone (a1 a2 b1 b2 : Nat)
    (ha1 : a1 ≤ 3) (ha2 : a2 ≤ 3) (hb1 : b1 ≤ 3) (hb2 : b2 ≤ 3)
    (h1 : jtyLatticeLeq a1 a2 = 1) (h2 : jtyLatticeLeq b1 b2 = 1) :
    jtyLatticeLeq (jtyLatticeJoin a1 b1) (jtyLatticeJoin a2 b2) = 1 := by
  have ha1' : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
  have ha2' : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
  have hb1' : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 := by omega
  have hb2' : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 ∨ b2 = 3 := by omega
  rcases ha1' with rfl | rfl | rfl | rfl <;> rcases ha2' with rfl | rfl | rfl | rfl <;>
    rcases hb1' with rfl | rfl | rfl | rfl <;> rcases hb2' with rfl | rfl | rfl | rfl <;>
    simp_all [jtyLatticeLeq, jtyLatticeJoin]

theorem jtyLatticeJoin_lub (a b u : Nat) (ha : a ≤ 3) (hb : b ≤ 3) (hu : u ≤ 3) :
    (jtyLatticeLeq a u = 1 ∧ jtyLatticeLeq b u = 1) ↔ jtyLatticeLeq (jtyLatticeJoin a b) u = 1 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    rcases hu' with rfl | rfl | rfl | rfl <;> decide

/-- Finite lattice height (`0=Bot`, `1=Int|Float`, `2=Top`): strictly increases on any non-trivial join. -/
def jtyLatticeHeight (a : Nat) : Nat :=
  if a = 0 then 0 else if a = 3 then 2 else 1

theorem jtyLatticeRank_strict_progress (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3)
    (hchange : jtyLatticeJoin a b ≠ a) :
    jtyLatticeHeight a < jtyLatticeHeight (jtyLatticeJoin a b) ∧ jtyLatticeHeight (jtyLatticeJoin a b) ≤ 2 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    simp_all [jtyLatticeJoin, jtyLatticeHeight]

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_jit_guard_elim_sound`. -/
def jitGuardElimSound (domTy reqTy domOk redefined sideEffect : Nat) : Nat :=
  if domOk = 1 ∧ redefined = 0 ∧ sideEffect = 0 ∧ (domTy = 1 ∨ domTy = 2) ∧ (domTy = reqTy ∨ reqTy = 3) then
    1
  else 0

theorem jitGuardElimSound_exact (domTy reqTy domOk redefined sideEffect : Nat) :
    jitGuardElimSound domTy reqTy domOk redefined sideEffect = 1 ↔
      (domOk = 1 ∧ redefined = 0 ∧ sideEffect = 0 ∧ (domTy = 1 ∨ domTy = 2) ∧ (domTy = reqTy ∨ reqTy = 3)) := by
  unfold jitGuardElimSound
  split <;> simp_all

theorem jitGuardElimSound_rejects_non_dom (d r rd se : Nat) :
    jitGuardElimSound d r 0 rd se = 0 := by
  simp [jitGuardElimSound]

theorem jitGuardElimSound_rejects_redefined (d r dm se : Nat) :
    jitGuardElimSound d r dm 1 se = 0 := by
  simp [jitGuardElimSound]

theorem jitGuardElimSound_rejects_side_effect (d r dm rd : Nat) :
    jitGuardElimSound d r dm rd 1 = 0 := by
  simp [jitGuardElimSound]

theorem jitGuardElimSound_rejects_bot_or_top_dom (r dm rd se : Nat) :
    jitGuardElimSound 0 r dm rd se = 0 ∧ jitGuardElimSound 3 r dm rd se = 0 := by
  simp [jitGuardElimSound]

theorem jitGuardElimSound_rejects_int_vs_float_mismatch (dm rd se : Nat) :
    jitGuardElimSound 1 2 dm rd se = 0 ∧ jitGuardElimSound 2 1 dm rd se = 0 := by
  simp [jitGuardElimSound]

theorem jitGuardElimSound_preserves_safety (domTy reqTy domOk redefined sideEffect : Nat)
    (hok : jitGuardElimSound domTy reqTy domOk redefined sideEffect = 1) :
    jtyLatticeLeq domTy reqTy = 1 := by
  have ⟨_, _, _, _, hmatch⟩ := (jitGuardElimSound_exact domTy reqTy domOk redefined sideEffect).1 hok
  unfold jtyLatticeLeq
  rcases hmatch with rfl | rfl <;> simp

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_osr_deopt_frame_map_ok`. -/
def osrDeoptFrameMapOk (nLive nLocals allMapped noDupSlot deoptPc insLen : Nat) : Nat :=
  if nLive ≤ nLocals ∧ allMapped = 1 ∧ noDupSlot = 1 ∧ deoptPc < insLen then 1 else 0

theorem osrDeoptFrameMap_exact (nLive nLocals allMapped noDupSlot deoptPc insLen : Nat) :
    osrDeoptFrameMapOk nLive nLocals allMapped noDupSlot deoptPc insLen = 1 ↔
      (nLive ≤ nLocals ∧ allMapped = 1 ∧ noDupSlot = 1 ∧ deoptPc < insLen) := by
  unfold osrDeoptFrameMapOk
  split <;> simp_all

theorem osrDeoptFrameMap_rejects_live_gt_locals (nLive nLocals a d pc len : Nat) (hgt : nLive > nLocals) :
    osrDeoptFrameMapOk nLive nLocals a d pc len = 0 := by
  unfold osrDeoptFrameMapOk; split; omega; rfl

theorem osrDeoptFrameMap_rejects_unmapped (l n d pc len : Nat) :
    osrDeoptFrameMapOk l n 0 d pc len = 0 := by
  simp [osrDeoptFrameMapOk]

theorem osrDeoptFrameMap_rejects_dup_slot (l n a pc len : Nat) :
    osrDeoptFrameMapOk l n a 0 pc len = 0 := by
  simp [osrDeoptFrameMapOk]

theorem osrDeoptFrameMap_rejects_pc_oob (l n a d pc len : Nat) (hoob : pc ≥ len) :
    osrDeoptFrameMapOk l n a d pc len = 0 := by
  unfold osrDeoptFrameMapOk; split; omega; rfl

/-- Applying a duplicate-free deopt slot map commits every live `(slot, val)` entry exactly once. -/
def applyDeoptMap (frame : Nat → Int) : List (Nat × Int) → Nat → Int
  | [],            k => frame k
  | (s, v) :: rem, k => applyDeoptMap (fun i => if i = s then v else frame i) rem k

theorem applyDeoptMap_preserves_unmentioned (s : Nat) (v : Int) :
    ∀ (rest : List (Nat × Int)) (f : Nat → Int),
      f s = v → (∀ p ∈ rest, p.1 ≠ s) → applyDeoptMap f rest s = v
  | [],            f, hf, _      => hf
  | (s', v') :: xs, f, hf, hnodup => by
    have hne : s' ≠ s := hnodup (s', v') List.mem_cons_self
    have hrem : ∀ p ∈ xs, p.1 ≠ s := fun p hp => hnodup p (List.mem_cons_of_mem _ hp)
    simp only [applyDeoptMap]
    exact applyDeoptMap_preserves_unmentioned s v xs (fun i => if i = s' then v' else f i)
      (by simp [Ne.symm hne, hf]) hrem

theorem osrDeoptFrameMap_bijective_writeback (frame : Nat → Int) (s : Nat) (v : Int)
    (rest : List (Nat × Int)) (hnodup : ∀ p ∈ rest, p.1 ≠ s) :
    applyDeoptMap frame ((s, v) :: rest) s = v := by
  simp only [applyDeoptMap]
  exact applyDeoptMap_preserves_unmentioned s v rest (fun i => if i = s then v else frame i) (by simp) hnodup

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_jit_pic_state_next`. -/
def jitPicStateNext (curSt cacheHit waysUsed : Nat) : Nat :=
  if curSt = 3 then 3
  else if curSt = 0 then 1
  else if cacheHit = 1 then curSt
  else if waysUsed ≥ 4 then 3
  else 2

theorem jitPicStateNext_exact (curSt cacheHit waysUsed : Nat)
    (hs : curSt ≤ 3) (hh : cacheHit ≤ 1) (hw : waysUsed ≤ 4) :
    curSt ≤ jitPicStateNext curSt cacheHit waysUsed ∧
    jitPicStateNext curSt cacheHit waysUsed ≤ 3 ∧
    (curSt = 3 → jitPicStateNext curSt cacheHit waysUsed = 3) ∧
    (curSt = 0 → jitPicStateNext curSt cacheHit waysUsed = 1) ∧
    (curSt = 1 ∧ cacheHit = 1 → jitPicStateNext curSt cacheHit waysUsed = 1) ∧
    (curSt = 1 ∧ cacheHit = 0 ∧ waysUsed < 4 → jitPicStateNext curSt cacheHit waysUsed = 2) ∧
    (curSt ≥ 1 ∧ cacheHit = 0 ∧ waysUsed ≥ 4 → jitPicStateNext curSt cacheHit waysUsed = 3) := by
  have hs' : curSt = 0 ∨ curSt = 1 ∨ curSt = 2 ∨ curSt = 3 := by omega
  have hh' : cacheHit = 0 ∨ cacheHit = 1 := by omega
  have hw' : waysUsed = 0 ∨ waysUsed = 1 ∨ waysUsed = 2 ∨ waysUsed = 3 ∨ waysUsed = 4 := by omega
  rcases hs' with rfl | rfl | rfl | rfl <;> rcases hh' with rfl | rfl <;>
    rcases hw' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem jitPicStateNext_monotone (curSt cacheHit waysUsed : Nat) (hs : curSt ≤ 3) :
    curSt ≤ jitPicStateNext curSt cacheHit waysUsed ∧ jitPicStateNext curSt cacheHit waysUsed ≤ 3 := by
  unfold jitPicStateNext
  by_cases h3 : curSt = 3
  · simp [h3]
  · by_cases h0 : curSt = 0
    · simp [h0]
    · by_cases hh : cacheHit = 1
      · simp [h3, h0, hh]; omega
      · by_cases hw : waysUsed ≥ 4
        · simp [h3, h0, hh, hw]; omega
        · simp [h3, h0, hh, hw]; omega

theorem jitPicStateNext_mega_absorbing (h w : Nat) :
    jitPicStateNext 3 h w = 3 := by
  simp [jitPicStateNext]

theorem jitPicStateNext_hit_preserves_settled (s w : Nat) (hge : s ≥ 1) (hle : s ≤ 3) :
    jitPicStateNext s 1 w = s := by
  unfold jitPicStateNext
  split; omega; split; omega; rfl

def jitPicRun : Nat → List (Nat × Nat) → Nat
  | st, []           => st
  | st, (h, w) :: xs => jitPicRun (jitPicStateNext st h w) xs

theorem jitPicRun_monotone :
    ∀ (evs : List (Nat × Nat)) (st : Nat), st ≤ 3 → st ≤ jitPicRun st evs ∧ jitPicRun st evs ≤ 3
  | [],           st, hs => ⟨Nat.le_refl st, hs⟩
  | (h, w) :: xs, st, hs => by
    have ⟨hge, hle⟩ := jitPicStateNext_monotone st h w hs
    have ⟨hge2, hle2⟩ := jitPicRun_monotone xs (jitPicStateNext st h w) hle
    exact ⟨Nat.le_trans hge hge2, hle2⟩

theorem jitPicRun_mega_absorbing :
    ∀ (evs : List (Nat × Nat)), jitPicRun 3 evs = 3
  | []           => rfl
  | (h, w) :: xs => by
    simp only [jitPicRun, jitPicStateNext_mega_absorbing]
    exact jitPicRun_mega_absorbing xs

def jitPicPromotions : Nat → List (Nat × Nat) → Nat
  | _,  []           => 0
  | st, (h, w) :: xs =>
    let nxt := jitPicStateNext st h w
    (if nxt > st then 1 else 0) + jitPicPromotions nxt xs

theorem jitPicStateNext_strict_promotions_bounded :
    ∀ (evs : List (Nat × Nat)) (st : Nat), st ≤ 3 → st + jitPicPromotions st evs ≤ 3
  | [],           st, hs => by simp [jitPicPromotions]; omega
  | (h, w) :: xs, st, hs => by
    have ⟨hge, hle⟩ := jitPicStateNext_monotone st h w hs
    have ih := jitPicStateNext_strict_promotions_bounded xs (jitPicStateNext st h w) hle
    simp only [jitPicPromotions]
    split <;> omega

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_jit_dep_version_valid`. -/
def jitDepVersionValid (curVer snapVer depKind stOrLocked : Nat) : Nat :=
  if depKind ≤ 3 ∧ curVer = snapVer ∧ stOrLocked = 1 then 1 else 0

theorem jitDepVersionValid_exact (curVer snapVer depKind stOrLocked : Nat) :
    jitDepVersionValid curVer snapVer depKind stOrLocked = 1 ↔
      (depKind ≤ 3 ∧ curVer = snapVer ∧ stOrLocked = 1) := by
  unfold jitDepVersionValid
  split <;> simp_all

theorem jitDepVersionValid_rejects_stale_ver (c s k l : Nat) (hne : c ≠ s) :
    jitDepVersionValid c s k l = 0 := by
  unfold jitDepVersionValid; split; omega; rfl

theorem jitDepVersionValid_rejects_bad_kind (c s k l : Nat) (hbad : k ≥ 4) :
    jitDepVersionValid c s k l = 0 := by
  unfold jitDepVersionValid; split; omega; rfl

theorem jitDepVersionValid_rejects_unlocked_mt (c s k : Nat) :
    jitDepVersionValid c s k 0 = 0 := by
  simp [jitDepVersionValid]

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_osr_loop_backedge_safe`. -/
def osrLoopBackedgeSafe (tripCnt threshold curTier blacklisted excDepth : Nat) : Nat :=
  if tripCnt ≥ threshold ∧ curTier = 0 ∧ blacklisted = 0 ∧ excDepth = 0 then 1 else 0

theorem osrLoopBackedgeSafe_exact (tripCnt threshold curTier blacklisted excDepth : Nat) :
    osrLoopBackedgeSafe tripCnt threshold curTier blacklisted excDepth = 1 ↔
      (tripCnt ≥ threshold ∧ curTier = 0 ∧ blacklisted = 0 ∧ excDepth = 0) := by
  unfold osrLoopBackedgeSafe
  split <;> simp_all

theorem osrLoopBackedgeSafe_rejects_cold_loop (tc th t b e : Nat) (hcold : tc < th) :
    osrLoopBackedgeSafe tc th t b e = 0 := by
  unfold osrLoopBackedgeSafe; split; omega; rfl

theorem osrLoopBackedgeSafe_rejects_blacklisted (tc th t e : Nat) :
    osrLoopBackedgeSafe tc th t 1 e = 0 := by
  simp [osrLoopBackedgeSafe]

theorem osrLoopBackedgeSafe_rejects_active_exc (tc th t b e : Nat) (he : e > 0) :
    osrLoopBackedgeSafe tc th t b e = 0 := by
  unfold osrLoopBackedgeSafe; split; omega; rfl

/-- Production mirror of `abi/jit_lattice_spec.taut::abi_jit_speculative_narrow_ok`. -/
def jitSpeculativeNarrowOk (fromTy toTy guardEmitted mutsBefore : Nat) : Nat :=
  if fromTy = 3 ∧ (toTy = 1 ∨ toTy = 2) ∧ guardEmitted = 1 ∧ mutsBefore = 0 then 1 else 0

theorem jitSpeculativeNarrow_exact (fromTy toTy guardEmitted mutsBefore : Nat) :
    jitSpeculativeNarrowOk fromTy toTy guardEmitted mutsBefore = 1 ↔
      (fromTy = 3 ∧ (toTy = 1 ∨ toTy = 2) ∧ guardEmitted = 1 ∧ mutsBefore = 0) := by
  unfold jitSpeculativeNarrowOk
  split <;> simp_all

theorem jitSpeculativeNarrow_rejects_unguarded (f t m : Nat) :
    jitSpeculativeNarrowOk f t 0 m = 0 := by
  simp [jitSpeculativeNarrowOk]

theorem jitSpeculativeNarrow_rejects_postmut (f t g : Nat) :
    jitSpeculativeNarrowOk f t g 1 = 0 := by
  simp [jitSpeculativeNarrowOk]

theorem jitSpeculativeNarrow_rejects_non_top_source (f t g m : Nat) (hne : f ≠ 3) :
    jitSpeculativeNarrowOk f t g m = 0 := by
  unfold jitSpeculativeNarrowOk; split; omega; rfl

-- =========================================================================
-- 22d. Reference-Counting, Cyclic GC, `rt_mem` & Universal Lock-Held Non-Reentrancy
--      (`abi/rc_gc_lock_spec.taut`)
-- =========================================================================

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_lock_held_call_allowed`. -/
def lockHeldCallAllowed (lockDepth calleeColor calleeReentrant calleeGcSp calleeRaises : Nat) : Nat :=
  if lockDepth = 0 then 1
  else if calleeColor ≤ 1 ∧ calleeReentrant = 0 ∧ calleeGcSp = 0 ∧ calleeRaises = 0 then 1
  else 0

theorem lockHeldCallAllowed_exact (lockDepth calleeColor calleeReentrant calleeGcSp calleeRaises : Nat) :
    (lockDepth = 0 → lockHeldCallAllowed lockDepth calleeColor calleeReentrant calleeGcSp calleeRaises = 1) ∧
    (lockDepth > 0 → (lockHeldCallAllowed lockDepth calleeColor calleeReentrant calleeGcSp calleeRaises = 1 ↔
      (calleeColor ≤ 1 ∧ calleeReentrant = 0 ∧ calleeGcSp = 0 ∧ calleeRaises = 0))) := by
  unfold lockHeldCallAllowed
  constructor
  · intro h; simp [h]
  · intro h
    have hne : lockDepth ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    split <;> simp_all

theorem lockHeldCallAllowed_unlocked_permissive (c r g e : Nat) :
    lockHeldCallAllowed 0 c r g e = 1 := by
  simp [lockHeldCallAllowed]

theorem lockHeldCallAllowed_rejects_reentrant_under_lock (d c g e : Nat) (hd : d > 0) :
    lockHeldCallAllowed d c 1 g e = 0 := by
  unfold lockHeldCallAllowed
  have hne : d ≠ 0 := by omega
  simp [hne]

theorem lockHeldCallAllowed_rejects_gc_sp_under_lock (d c r e : Nat) (hd : d > 0) :
    lockHeldCallAllowed d c r 1 e = 0 := by
  unfold lockHeldCallAllowed
  have hne : d ≠ 0 := by omega
  simp [hne]

theorem lockHeldCallAllowed_rejects_raise_under_lock (d c r g : Nat) (hd : d > 0) :
    lockHeldCallAllowed d c r g 1 = 0 := by
  unfold lockHeldCallAllowed
  have hne : d ≠ 0 := by omega
  simp [hne]

theorem lockHeldCallAllowed_rejects_high_color_under_lock (d c r g e : Nat) (hd : d > 0) (hc : c ≥ 2) :
    lockHeldCallAllowed d c r g e = 0 := by
  unfold lockHeldCallAllowed
  split; omega; split; omega; rfl

theorem lockHeldCallAllowed_monotone_in_depth (d1 d2 c r g e : Nat) (h1 : d1 > 0) (h2 : d2 > 0) :
    lockHeldCallAllowed d1 c r g e = lockHeldCallAllowed d2 c r g e := by
  unfold lockHeldCallAllowed
  have hne1 : d1 ≠ 0 := by omega
  have hne2 : d2 ≠ 0 := by omega
  simp [hne1, hne2]

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_lock_depth_step`. -/
def lockDepthStep (op depth maxDepth : Nat) : Int :=
  if op = 0 then
    if depth < maxDepth then (depth + 1 : Int) else -1
  else if op = 1 then
    if depth ≥ 1 then (depth - 1 : Int) else -1
  else
    if depth = 0 then 0 else -1

theorem lockDepthStep_exact (op depth maxDepth : Nat) (hop : op ≤ 2) (hle : depth ≤ maxDepth) :
    (-1 ≤ lockDepthStep op depth maxDepth ∧ lockDepthStep op depth maxDepth ≤ (maxDepth : Int)) ∧
    (op = 0 ∧ depth < maxDepth → lockDepthStep op depth maxDepth = (depth + 1 : Int)) ∧
    (op = 0 ∧ depth ≥ maxDepth → lockDepthStep op depth maxDepth = -1) ∧
    (op = 1 ∧ depth ≥ 1 → lockDepthStep op depth maxDepth = (depth - 1 : Int)) ∧
    (op = 1 ∧ depth = 0 → lockDepthStep op depth maxDepth = -1) ∧
    (op = 2 ∧ depth = 0 → lockDepthStep op depth maxDepth = 0) ∧
    (op = 2 ∧ depth > 0 → lockDepthStep op depth maxDepth = -1) := by
  unfold lockDepthStep
  have hcases : op = 0 ∨ op = 1 ∨ op = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> (simp only [↓reduceIte]; split <;> omega)

theorem lockDepthStep_rejects_double_unlock (maxD : Nat) :
    lockDepthStep 1 0 maxD = -1 := by
  simp [lockDepthStep]

theorem lockDepthStep_rejects_overflow (maxD : Nat) :
    lockDepthStep 0 maxD maxD = -1 := by
  simp [lockDepthStep]

theorem lockDepthStep_rejects_leaked_lock_on_exit (d maxD : Nat) (hpos : d > 0) :
    lockDepthStep 2 d maxD = -1 := by
  unfold lockDepthStep
  have hne : d ≠ 0 := by omega
  simp [hne]

theorem lockDepthStep_acq_rel_roundtrip (d maxD : Nat) (hlt : d < maxD) :
    lockDepthStep 1 (lockDepthStep 0 d maxD).toNat maxD = (d : Int) := by
  unfold lockDepthStep
  simp only [↓reduceIte, hlt]
  have h1 : (d + 1 : Int).toNat = d + 1 := by omega
  rw [h1]
  simp only [Nat.succ_pos, Nat.succ_le_iff, ↓reduceIte]
  omega

def lockDepthRun (maxD : Nat) : Nat → List Nat → Option Nat
  | d, []       => some d
  | d, op :: os =>
    let nxt := lockDepthStep op d maxD
    if nxt ≥ 0 then lockDepthRun maxD nxt.toNat os else none

theorem lockDepthTrace_balanced_exits_clean (maxD : Nat) :
    ∀ (ops : List Nat) (d d' : Nat),
      d ≤ maxD → lockDepthRun maxD d ops = some d' → d' ≤ maxD
  | [],       d, d', hle, heq => by simp [lockDepthRun] at heq; subst heq; exact hle
  | op :: os, d, d', hle, heq => by
    simp only [lockDepthRun] at heq
    split at heq
    · rename_i hge
      have hnxt_le : (lockDepthStep op d maxD).toNat ≤ maxD := by
        unfold lockDepthStep at hge ⊢
        by_cases h0 : op = 0
        · simp only [h0, ↓reduceIte] at hge ⊢; split at hge <;> omega
        · by_cases h1 : op = 1
          · simp only [h1, ↓reduceIte] at hge ⊢; split at hge <;> omega
          · simp only [h0, h1, ↓reduceIte] at hge ⊢; split at hge <;> omega
      exact lockDepthTrace_balanced_exits_clean maxD os _ d' hnxt_le heq
    · cases heq

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_rt_mem_bounds_ok`. -/
def rtMemBoundsOk (ptrNonNull : Nat) (off accessLen bufCap : Int) : Nat :=
  if ptrNonNull = 1 ∧ off ≥ 0 ∧ accessLen ≥ 0 ∧ off ≤ bufCap ∧ accessLen ≤ bufCap - off then 1 else 0

theorem rtMemBoundsOk_exact (ptrNonNull : Nat) (off accessLen bufCap : Int) :
    rtMemBoundsOk ptrNonNull off accessLen bufCap = 1 ↔
      (ptrNonNull = 1 ∧ off ≥ 0 ∧ accessLen ≥ 0 ∧ off + accessLen ≤ bufCap) := by
  unfold rtMemBoundsOk
  split <;> omega

theorem rtMemBoundsOk_rejects_null_ptr (off accessLen bufCap : Int) :
    rtMemBoundsOk 0 off accessLen bufCap = 0 := by
  simp [rtMemBoundsOk]

theorem rtMemBoundsOk_rejects_neg_off (p off accessLen bufCap : Int) (hneg : off < 0) :
    rtMemBoundsOk p.toNat off accessLen bufCap = 0 := by
  unfold rtMemBoundsOk; split; omega; rfl

theorem rtMemBoundsOk_rejects_overflow_span (off accessLen bufCap : Int) (hov : off + accessLen > bufCap) :
    rtMemBoundsOk 1 off accessLen bufCap = 0 := by
  unfold rtMemBoundsOk; split; omega; rfl

theorem rtMemBoundsOk_elem_in_bounds (off accessLen bufCap k : Int)
    (hok : rtMemBoundsOk 1 off accessLen bufCap = 1) (hk : 0 ≤ k ∧ k < accessLen) :
    0 ≤ off + k ∧ off + k < bufCap := by
  have ⟨_, _, _, hsum⟩ := (rtMemBoundsOk_exact 1 off accessLen bufCap).1 hok
  omega

theorem rtMemBoundsOk_subslice_preserved (off accessLen subOff subLen bufCap : Int)
    (hok : rtMemBoundsOk 1 off accessLen bufCap = 1)
    (hsub : rtMemBoundsOk 1 subOff subLen accessLen = 1) :
    rtMemBoundsOk 1 (off + subOff) subLen bufCap = 1 := by
  have ⟨_, h1, h2, h3⟩ := (rtMemBoundsOk_exact 1 off accessLen bufCap).1 hok
  have ⟨_, h4, h5, h6⟩ := (rtMemBoundsOk_exact 1 subOff subLen accessLen).1 hsub
  exact (rtMemBoundsOk_exact 1 (off + subOff) subLen bufCap).2 (by omega)

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_rt_tls_pool_depth_step`. -/
def rtTlsPoolDepthStep (isPush curCnt maxDepth : Nat) : Int :=
  if isPush = 1 then
    if curCnt < maxDepth then (curCnt + 1 : Int) else -1
  else
    if curCnt > 0 then (curCnt - 1 : Int) else -1

theorem rtTlsPoolDepthStep_exact (isPush curCnt maxDepth : Nat) (hle : curCnt ≤ maxDepth) :
    (-1 ≤ rtTlsPoolDepthStep isPush curCnt maxDepth ∧ rtTlsPoolDepthStep isPush curCnt maxDepth ≤ (maxDepth : Int)) ∧
    (isPush = 1 ∧ curCnt < maxDepth → rtTlsPoolDepthStep isPush curCnt maxDepth = (curCnt + 1 : Int)) ∧
    (isPush = 1 ∧ curCnt ≥ maxDepth → rtTlsPoolDepthStep isPush curCnt maxDepth = -1) ∧
    (isPush = 0 ∧ curCnt > 0 → rtTlsPoolDepthStep isPush curCnt maxDepth = (curCnt - 1 : Int)) ∧
    (isPush = 0 ∧ curCnt = 0 → rtTlsPoolDepthStep isPush curCnt maxDepth = -1) := by
  unfold rtTlsPoolDepthStep
  split <;> split <;> omega

theorem rtTlsPoolDepthStep_push_pop_roundtrip (c maxD : Nat) (hlt : c < maxD) :
    rtTlsPoolDepthStep 0 (rtTlsPoolDepthStep 1 c maxD).toNat maxD = (c : Int) := by
  unfold rtTlsPoolDepthStep
  simp only [↓reduceIte, hlt]
  have h1 : (c + 1 : Int).toNat = c + 1 := by omega
  rw [h1]
  simp only [Nat.succ_pos, ↓reduceIte]
  omega

theorem rtTlsPoolDepthStep_rejects_full_push (maxD : Nat) :
    rtTlsPoolDepthStep 1 maxD maxD = -1 := by
  simp [rtTlsPoolDepthStep]

theorem rtTlsPoolDepthStep_rejects_empty_pop (maxD : Nat) :
    rtTlsPoolDepthStep 0 0 maxD = -1 := by
  simp [rtTlsPoolDepthStep]

def rtTlsPoolRun (maxD : Nat) : Nat → List Nat → Nat
  | c, []      => c
  | c, p :: ps =>
    let nxt := rtTlsPoolDepthStep p c maxD
    rtTlsPoolRun maxD (if nxt ≥ 0 then nxt.toNat else c) ps

theorem rtTlsPoolTrace_stays_bounded (maxD : Nat) :
    ∀ (ops : List Nat) (c : Nat), c ≤ maxD → rtTlsPoolRun maxD c ops ≤ maxD
  | [],      c, hle => hle
  | p :: ps, c, hle => by
    simp only [rtTlsPoolRun]
    have hstep : (if rtTlsPoolDepthStep p c maxD ≥ 0 then (rtTlsPoolDepthStep p c maxD).toNat else c) ≤ maxD := by
      split
      · rename_i hge
        unfold rtTlsPoolDepthStep at hge ⊢
        split at hge <;> split at hge <;> omega
      · exact hle
    exact rtTlsPoolTrace_stays_bounded maxD ps _ hstep

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_biased_rc_owner_step`. -/
def biasedRcOwnerStep (isImmortal isOwner isMerged : Nat) : Nat :=
  if isImmortal = 1 then 0
  else if isOwner = 1 ∧ isMerged = 0 then 1
  else 2

theorem biasedRcOwnerStep_exact (isImmortal isOwner isMerged : Nat)
    (_hi : isImmortal ≤ 1) (_ho : isOwner ≤ 1) (_hm : isMerged ≤ 1) :
    biasedRcOwnerStep isImmortal isOwner isMerged ≤ 2 ∧
    (isImmortal = 1 → biasedRcOwnerStep isImmortal isOwner isMerged = 0) ∧
    (isImmortal = 0 ∧ isOwner = 1 ∧ isMerged = 0 → biasedRcOwnerStep isImmortal isOwner isMerged = 1) ∧
    (isImmortal = 0 ∧ (isOwner = 0 ∨ isMerged = 1) → biasedRcOwnerStep isImmortal isOwner isMerged = 2) := by
  unfold biasedRcOwnerStep
  split
  · omega
  · split <;> omega

theorem biasedRcOwnerStep_immortal_never_mutates (o m : Nat) :
    biasedRcOwnerStep 1 o m = 0 := by
  simp [biasedRcOwnerStep]

theorem biasedRcOwnerStep_non_owner_always_atomic (m : Nat) :
    biasedRcOwnerStep 0 0 m = 2 := by
  simp [biasedRcOwnerStep]

theorem biasedRcOwnerStep_merged_always_atomic (o : Nat) :
    biasedRcOwnerStep 0 o 1 = 2 := by
  simp [biasedRcOwnerStep]

theorem biasedRcOwnerStep_local_fast_unique_owner (i o m : Nat) (hi : i ≤ 1) (_ho : o ≤ 1) (_hm : m ≤ 1)
    (hfast : biasedRcOwnerStep i o m = 1) :
    i = 0 ∧ o = 1 ∧ m = 0 := by
  unfold biasedRcOwnerStep at hfast
  split at hfast; omega; split at hfast <;> omega

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_gc_tricolor_edge_ok`. -/
def gcTricolorEdgeOk (srcColor dstColor barrierRequeued : Nat) : Nat :=
  if srcColor = 2 ∧ dstColor = 0 ∧ barrierRequeued = 0 then 0 else 1

theorem gcTricolorEdgeOk_exact (srcColor dstColor barrierRequeued : Nat) :
    gcTricolorEdgeOk srcColor dstColor barrierRequeued = 0 ↔
      (srcColor = 2 ∧ dstColor = 0 ∧ barrierRequeued = 0) := by
  unfold gcTricolorEdgeOk
  split <;> simp_all

theorem gcTricolorEdgeOk_forbids_unbarriered_black_to_white :
    gcTricolorEdgeOk 2 0 0 = 0 := by
  decide

theorem gcTricolorEdgeOk_barrier_restores_invariant (s d : Nat) :
    gcTricolorEdgeOk s d 1 = 1 := by
  simp [gcTricolorEdgeOk]

theorem gcTricolorEdgeOk_gray_or_white_src_always_safe (s d b : Nat) (hs : s ≤ 1) :
    gcTricolorEdgeOk s d b = 1 := by
  unfold gcTricolorEdgeOk; split; omega; rfl

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_qsbr_epoch_advance_safe`. -/
def qsbrEpochAdvanceSafe (curEp retireEp minActiveEp hasActive lockHeld : Nat) : Nat :=
  if lockHeld = 0 ∧ retireEp ≤ curEp ∧ (hasActive = 0 ∨ retireEp < minActiveEp) then 1 else 0

theorem qsbrEpochAdvanceSafe_exact (curEp retireEp minActiveEp hasActive lockHeld : Nat) :
    qsbrEpochAdvanceSafe curEp retireEp minActiveEp hasActive lockHeld = 1 ↔
      (lockHeld = 0 ∧ retireEp ≤ curEp ∧ (hasActive = 0 ∨ retireEp < minActiveEp)) := by
  unfold qsbrEpochAdvanceSafe
  split <;> simp_all

theorem qsbrEpochAdvanceSafe_rejects_held_lock (c r m a : Nat) :
    qsbrEpochAdvanceSafe c r m a 1 = 0 := by
  simp [qsbrEpochAdvanceSafe]

theorem qsbrEpochAdvanceSafe_rejects_active_old_reader (c r m l : Nat) (hold : r ≥ m) :
    qsbrEpochAdvanceSafe c r m 1 l = 0 := by
  unfold qsbrEpochAdvanceSafe; split; omega; rfl

theorem qsbrEpochAdvanceSafe_rejects_future_retire (c r m a l : Nat) (hfut : r > c) :
    qsbrEpochAdvanceSafe c r m a l = 0 := by
  unfold qsbrEpochAdvanceSafe; split; omega; rfl

theorem qsbrEpochAdvanceSafe_no_active_reader_unlocked_safe (c r m : Nat) (hle : r ≤ c) :
    qsbrEpochAdvanceSafe c r m 0 0 = 1 := by
  unfold qsbrEpochAdvanceSafe; simp [hle]

/-- Production mirror of `abi/rc_gc_lock_spec.taut::abi_weakref_invalidate_before_free`. -/
def weakrefInvalidateBeforeFree (hasWeakref cleared : Nat) (rcTotal : Int) : Nat :=
  if rcTotal ≤ 0 ∧ (hasWeakref = 0 ∨ cleared = 1) then 1 else 0

theorem weakrefInvalidateBeforeFree_exact (hasWeakref cleared : Nat) (rcTotal : Int) :
    weakrefInvalidateBeforeFree hasWeakref cleared rcTotal = 1 ↔
      (rcTotal ≤ 0 ∧ (hasWeakref = 0 ∨ cleared = 1)) := by
  unfold weakrefInvalidateBeforeFree
  split <;> simp_all

theorem weakrefInvalidateBeforeFree_rejects_dangling_weakref (rc : Int) :
    weakrefInvalidateBeforeFree 1 0 rc = 0 := by
  simp [weakrefInvalidateBeforeFree]

theorem weakrefInvalidateBeforeFree_rejects_live_rc (hw cl : Nat) (rc : Int) (hlive : rc > 0) :
    weakrefInvalidateBeforeFree hw cl rc = 0 := by
  unfold weakrefInvalidateBeforeFree; split; omega; rfl

theorem weakrefInvalidateBeforeFree_cleared_zero_rc_safe (hw : Nat) :
    weakrefInvalidateBeforeFree hw 1 0 = 1 := by
  simp [weakrefInvalidateBeforeFree]

-- =========================================================================
-- 22e. Bytecode/SSA Verifier & `.kbc v2 FACT` Join/Rebind/Strip/CFG Soundness
--      (`abi/bytecode_ssa_spec.taut`)
-- =========================================================================

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_bc_stack_depth_step`. -/
def bcStackDepthStep (curSp pops pushes maxStack : Nat) : Int :=
  if curSp < pops then -1
  else if curSp - pops + pushes > maxStack then -1
  else ((curSp - pops + pushes : Nat) : Int)

theorem bcStackDepthStep_exact (curSp pops pushes maxStack : Nat) :
    (-1 ≤ bcStackDepthStep curSp pops pushes maxStack ∧
      bcStackDepthStep curSp pops pushes maxStack ≤ (maxStack : Int)) ∧
    (curSp < pops ∨ curSp - pops + pushes > maxStack → bcStackDepthStep curSp pops pushes maxStack = -1) ∧
    (curSp ≥ pops ∧ curSp - pops + pushes ≤ maxStack →
      bcStackDepthStep curSp pops pushes maxStack = ((curSp - pops + pushes : Nat) : Int)) := by
  unfold bcStackDepthStep
  split
  · exact ⟨by omega, fun _ => rfl, fun h => by omega⟩
  · split
    · exact ⟨by omega, fun _ => rfl, fun h => by omega⟩
    · exact ⟨by omega, fun h => by omega, fun _ => rfl⟩

theorem bcStackDepthStep_rejects_underflow (curSp pops pushes maxStack : Nat) (hu : curSp < pops) :
    bcStackDepthStep curSp pops pushes maxStack = -1 := by
  unfold bcStackDepthStep; simp [hu]

theorem bcStackDepthStep_rejects_overflow (curSp pops pushes maxStack : Nat)
    (hov : curSp - pops + pushes > maxStack) :
    bcStackDepthStep curSp pops pushes maxStack = -1 := by
  unfold bcStackDepthStep
  split <;> rfl

theorem bcStackDepthStep_preserves_bounds (curSp pops pushes maxStack : Nat)
    (hok : bcStackDepthStep curSp pops pushes maxStack ≥ 0) :
    (bcStackDepthStep curSp pops pushes maxStack).toNat ≤ maxStack := by
  unfold bcStackDepthStep at hok ⊢
  split at hok; omega; split at hok <;> omega

def bcStackRun (maxStack : Nat) : Nat → List (Nat × Nat) → Option Nat
  | sp, []           => some sp
  | sp, (po, pu) :: xs =>
    let nxt := bcStackDepthStep sp po pu maxStack
    if nxt ≥ 0 then bcStackRun maxStack nxt.toNat xs else none

theorem bcStackTrace_valid_bounded (maxStack : Nat) :
    ∀ (ops : List (Nat × Nat)) (sp sp' : Nat),
      sp ≤ maxStack → bcStackRun maxStack sp ops = some sp' → sp' ≤ maxStack
  | [],           sp, sp', hle, heq => by simp [bcStackRun] at heq; subst heq; exact hle
  | (po, pu) :: xs, sp, sp', hle, heq => by
    simp only [bcStackRun] at heq
    split at heq
    · rename_i hge
      have hnxt := bcStackDepthStep_preserves_bounds sp po pu maxStack hge
      exact bcStackTrace_valid_bounded maxStack xs _ sp' hnxt heq
    · cases heq

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_bc_cell_fast_disjoint`. -/
def bcCellFastDisjoint (isCellLocal isFastOp : Nat) : Nat :=
  if isCellLocal = 1 ∧ isFastOp = 1 then 0 else 1

theorem bcCellFastDisjoint_exact (isCellLocal isFastOp : Nat) :
    bcCellFastDisjoint isCellLocal isFastOp = 0 ↔ (isCellLocal = 1 ∧ isFastOp = 1) := by
  unfold bcCellFastDisjoint
  split <;> simp_all

theorem bcCellFastDisjoint_rejects_p0_10_violation :
    bcCellFastDisjoint 1 1 = 0 := by
  decide

theorem bcCellFastDisjoint_allows_deref_on_cell :
    bcCellFastDisjoint 1 0 = 1 := by
  decide

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_bc_table_idx_bounds`. -/
def bcTableIdxBounds (idx : Int) (tblLen : Nat) : Nat :=
  if idx ≥ 0 ∧ idx < (tblLen : Int) then 1 else 0

theorem bcTableIdxBounds_exact (idx : Int) (tblLen : Nat) :
    bcTableIdxBounds idx tblLen = 1 ↔ (0 ≤ idx ∧ idx < (tblLen : Int)) := by
  unfold bcTableIdxBounds
  split <;> omega

theorem bcTableIdxBounds_rejects_neg (idx : Int) (tblLen : Nat) (hn : idx < 0) :
    bcTableIdxBounds idx tblLen = 0 := by
  unfold bcTableIdxBounds; split; omega; rfl

theorem bcTableIdxBounds_rejects_oob (idx : Int) (tblLen : Nat) (ho : idx ≥ (tblLen : Int)) :
    bcTableIdxBounds idx tblLen = 0 := by
  unfold bcTableIdxBounds; split; omega; rfl

theorem bcTableIdxBounds_empty_table_always_rejects (idx : Int) :
    bcTableIdxBounds idx 0 = 0 := by
  unfold bcTableIdxBounds; split; omega; rfl

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_ssa_use_dom_def_ok`. -/
def ssaUseDomDefOk (defBb useBb defPos usePos : Int) (defDomUse : Nat) : Nat :=
  if defBb < 0 ∨ useBb < 0 ∨ defPos < 0 ∨ usePos < 0 then 0
  else if defBb = useBb then
    if defPos < usePos then 1 else 0
  else
    defDomUse

theorem ssaUseDomDefOk_exact (defBb useBb defPos usePos : Int) (defDomUse : Nat) (_hd : defDomUse ≤ 1) :
    (defBb < 0 ∨ useBb < 0 ∨ defPos < 0 ∨ usePos < 0 →
      ssaUseDomDefOk defBb useBb defPos usePos defDomUse = 0) ∧
    (defBb ≥ 0 ∧ useBb ≥ 0 ∧ defPos ≥ 0 ∧ usePos ≥ 0 ∧ defBb = useBb →
      (ssaUseDomDefOk defBb useBb defPos usePos defDomUse = 1 ↔ defPos < usePos)) ∧
    (defBb ≥ 0 ∧ useBb ≥ 0 ∧ defPos ≥ 0 ∧ usePos ≥ 0 ∧ defBb ≠ useBb →
      ssaUseDomDefOk defBb useBb defPos usePos defDomUse = defDomUse) := by
  unfold ssaUseDomDefOk
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨h1, h2, h3, h4, heq⟩
    split
    · omega
    · split
      · rename_i hlt; exact ⟨fun _ => hlt, fun _ => rfl⟩
      · rename_i hlt; exact ⟨fun h => by omega, fun h => absurd h hlt⟩
  · intro ⟨h1, h2, h3, h4, hne⟩
    split
    · omega
    · rfl

theorem ssaUseDomDefOk_rejects_undef_bb (u dp up dm : Int) :
    ssaUseDomDefOk (-1) u dp up dm.toNat = 0 := by
  simp [ssaUseDomDefOk]

theorem ssaUseDomDefOk_rejects_same_bb_use_before_def (bb dp up : Int) (dm : Nat) (hge : dp ≥ up) :
    ssaUseDomDefOk bb bb dp up dm = 0 := by
  unfold ssaUseDomDefOk
  split; rfl; simp only [↓reduceIte]; split; omega; rfl

theorem ssaUseDomDefOk_rejects_same_bb_self_use (bb p : Int) (dm : Nat) :
    ssaUseDomDefOk bb bb p p dm = 0 :=
  ssaUseDomDefOk_rejects_same_bb_use_before_def bb p p dm (Int.le_refl p)

theorem ssaUseDomDefOk_rejects_non_dominating_cross_bb (db ub dp up : Int) (hne : db ≠ ub) :
    ssaUseDomDefOk db ub dp up 0 = 0 := by
  unfold ssaUseDomDefOk
  split <;> rfl

theorem ssaUseDomDefOk_accepts_dominating_cross_bb (db ub dp up : Int)
    (h1 : db ≥ 0) (h2 : ub ≥ 0) (h3 : dp ≥ 0) (h4 : up ≥ 0) (hne : db ≠ ub) :
    ssaUseDomDefOk db ub dp up 1 = 1 :=
  (ssaUseDomDefOk_exact db ub dp up 1 (by omega)).2.2 ⟨h1, h2, h3, h4, hne⟩

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_kbc_v2_fact_join_ok`. -/
def kbcV2FactJoinOk (validL validR : Nat) (loL hiL loR hiR : Int) : Nat :=
  if validL = 1 ∧ validR = 1 ∧ loL ≤ hiL ∧ loR ≤ hiR then 1 else 0

def kbcV2FactJoinHull (loL hiL loR hiR : Int) : Int × Int :=
  (min loL loR, max hiL hiR)

theorem kbcV2FactJoinOk_exact (validL validR : Nat) (loL hiL loR hiR : Int) :
    kbcV2FactJoinOk validL validR loL hiL loR hiR = 1 ↔
      (validL = 1 ∧ validR = 1 ∧ loL ≤ hiL ∧ loR ≤ hiR) := by
  unfold kbcV2FactJoinOk
  split <;> simp_all

theorem kbcV2FactJoinOk_rejects_missing_branch (loL hiL loR hiR : Int) :
    kbcV2FactJoinOk 0 1 loL hiL loR hiR = 0 ∧ kbcV2FactJoinOk 1 0 loL hiL loR hiR = 0 := by
  simp [kbcV2FactJoinOk]

theorem kbcV2FactJoinOk_rejects_inverted_interval (loL hiL loR hiR : Int) (hinv : loL > hiL ∨ loR > hiR) :
    kbcV2FactJoinOk 1 1 loL hiL loR hiR = 0 := by
  unfold kbcV2FactJoinOk; split; omega; rfl

theorem kbcV2FactJoinHull_overapprox_left (loL hiL loR hiR x : Int)
    (hx : loL ≤ x ∧ x ≤ hiL) :
    let h := kbcV2FactJoinHull loL hiL loR hiR
    h.1 ≤ x ∧ x ≤ h.2 := by
  simp only [kbcV2FactJoinHull]; omega

theorem kbcV2FactJoinHull_overapprox_right (loL hiL loR hiR x : Int)
    (hx : loR ≤ x ∧ x ≤ hiR) :
    let h := kbcV2FactJoinHull loL hiL loR hiR
    h.1 ≤ x ∧ x ≤ h.2 := by
  simp only [kbcV2FactJoinHull]; omega

theorem kbcV2FactJoinHull_nonempty (loL hiL loR hiR : Int)
    (hok : kbcV2FactJoinOk 1 1 loL hiL loR hiR = 1) :
    let h := kbcV2FactJoinHull loL hiL loR hiR
    h.1 ≤ h.2 := by
  have ⟨_, _, h1, h2⟩ := (kbcV2FactJoinOk_exact 1 1 loL hiL loR hiR).1 hok
  simp only [kbcV2FactJoinHull]; omega

theorem kbcV2FactJoinHull_comm (loL hiL loR hiR : Int) :
    kbcV2FactJoinHull loL hiL loR hiR = kbcV2FactJoinHull loR hiR loL hiL := by
  simp only [kbcV2FactJoinHull, Prod.mk.injEq]
  omega

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_kbc_v2_fact_rebind_ok`. -/
def kbcV2FactRebindOk (inlinedSsa inlinedBb : Int) (remappedDomOk memVerOk : Nat) : Nat :=
  if inlinedSsa ≥ 0 ∧ inlinedBb ≥ 0 ∧ remappedDomOk = 1 ∧ memVerOk = 1 then 1 else 0

theorem kbcV2FactRebindOk_exact (inlinedSsa inlinedBb : Int) (remappedDomOk memVerOk : Nat) :
    kbcV2FactRebindOk inlinedSsa inlinedBb remappedDomOk memVerOk = 1 ↔
      (inlinedSsa ≥ 0 ∧ inlinedBb ≥ 0 ∧ remappedDomOk = 1 ∧ memVerOk = 1) := by
  unfold kbcV2FactRebindOk
  split <;> simp_all

theorem kbcV2FactRebindOk_rejects_neg_ssa (bb : Int) (d m : Nat) :
    kbcV2FactRebindOk (-1) bb d m = 0 := by
  simp [kbcV2FactRebindOk]

theorem kbcV2FactRebindOk_rejects_broken_dom (s b : Int) (m : Nat) :
    kbcV2FactRebindOk s b 0 m = 0 := by
  simp [kbcV2FactRebindOk]

theorem kbcV2FactRebindOk_rejects_stale_mem_ver (s b : Int) (d : Nat) :
    kbcV2FactRebindOk s b d 0 = 0 := by
  simp [kbcV2FactRebindOk]

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_kbc_v2_fact_strip_preserve`. -/
def kbcV2FactStripPreserve (ver flags codeBytesEq dataBytesEq : Nat) : Nat :=
  if (ver = 2 ∨ flags ≤ 127) ∧ ((flags / 32) % 2 = 0 ∨ flags % 2 = 1) ∧ codeBytesEq = 1 ∧ dataBytesEq = 1 then
    1
  else 0

theorem kbcV2FactStripPreserve_exact (ver flags codeBytesEq dataBytesEq : Nat) :
    kbcV2FactStripPreserve ver flags codeBytesEq dataBytesEq = 1 ↔
      ((ver = 2 ∨ flags ≤ 127) ∧ ((flags / 32) % 2 = 0 ∨ flags % 2 = 1) ∧ codeBytesEq = 1 ∧ dataBytesEq = 1) := by
  unfold kbcV2FactStripPreserve
  split <;> simp_all

theorem kbcV2FactStripPreserve_stripped_flags_valid_v1 (ver flags : Nat)
    (_hver : ver = 1 ∨ ver = 2) (_hfl : flags ≤ 255)
    (hok : kbcV2FactStripPreserve ver flags 1 1 = 1) :
    kbcV2HeaderFlags 1 ((flags % 128 : Nat) : Int) = 1 := by
  have ⟨_, hrel, _, _⟩ := (kbcV2FactStripPreserve_exact ver flags 1 1).1 hok
  unfold kbcV2HeaderFlags
  have h0 : ¬ (((flags % 128 : Nat) : Int) < 0) := by omega
  have h1 : ((flags % 128 : Nat) : Int) ≤ 127 := by omega
  have h2 : (((((flags % 128 : Nat) : Int) / 32) % 2 = 0) ∨ (((flags % 128 : Nat) : Int) % 2 = 1)) := by omega
  simp only [h0, ↓reduceIte, h1, h2, and_self]

theorem kbcV2FactStripPreserve_rejects_code_drift (v f d : Nat) :
    kbcV2FactStripPreserve v f 0 d = 0 := by
  simp [kbcV2FactStripPreserve]

theorem kbcV2FactStripPreserve_rejects_data_drift (v f c : Nat) :
    kbcV2FactStripPreserve v f c 0 = 0 := by
  simp [kbcV2FactStripPreserve]

theorem kbcV2FactStripPreserve_rejects_orphan_reloc_ext (v : Nat) :
    kbcV2FactStripPreserve v 32 1 1 = 0 ∧ kbcV2FactStripPreserve v 160 1 1 = 0 := by
  unfold kbcV2FactStripPreserve; simp

/-- Production mirror of `abi/bytecode_ssa_spec.taut::abi_jit_ir_cfg_edge_ok`. -/
def jitIrCfgEdgeOk (targetBb : Int) (nb : Nat) (edgeArgc : Int) (targetParamCnt : Nat) : Nat :=
  if targetBb ≥ 0 ∧ targetBb < (nb : Int) ∧ edgeArgc = (targetParamCnt : Int) then 1 else 0

theorem jitIrCfgEdgeOk_exact (targetBb : Int) (nb : Nat) (edgeArgc : Int) (targetParamCnt : Nat) :
    jitIrCfgEdgeOk targetBb nb edgeArgc targetParamCnt = 1 ↔
      (0 ≤ targetBb ∧ targetBb < (nb : Int) ∧ edgeArgc = (targetParamCnt : Int)) := by
  unfold jitIrCfgEdgeOk
  split <;> omega

theorem jitIrCfgEdgeOk_rejects_oob_bb (targetBb : Int) (nb : Nat) (ea : Int) (pc : Nat)
    (hoob : targetBb < 0 ∨ targetBb ≥ (nb : Int)) :
    jitIrCfgEdgeOk targetBb nb ea pc = 0 := by
  unfold jitIrCfgEdgeOk; split; omega; rfl

theorem jitIrCfgEdgeOk_rejects_arity_mismatch (targetBb : Int) (nb : Nat) (ea : Int) (pc : Nat)
    (hne : ea ≠ (pc : Int)) :
    jitIrCfgEdgeOk targetBb nb ea pc = 0 := by
  unfold jitIrCfgEdgeOk; split; omega; rfl

theorem jitIrCfgEdgeOk_zero_param_edge_valid (targetBb : Int) (nb : Nat)
    (hin : 0 ≤ targetBb ∧ targetBb < (nb : Int)) :
    jitIrCfgEdgeOk targetBb nb 0 0 = 1 :=
  (jitIrCfgEdgeOk_exact targetBb nb 0 0).2 ⟨hin.1, hin.2, rfl⟩

-- =========================================================================
-- 22.5. C3 MRO, Descriptor Precedence, Exception Hierarchy, Coroutine Await,
--       BigInt 30-Bit Limb Conservation, OSR Budgets, PEP 442 GC & C-API RefSteal
-- =========================================================================

def c3HeadValid (inAnyTail alreadyEmitted : Nat) : Nat :=
  if inAnyTail == 0 && alreadyEmitted == 0 then 1 else 0

theorem c3HeadValid_exact (inAnyTail alreadyEmitted : Nat) :
    c3HeadValid inAnyTail alreadyEmitted = 1 ↔ inAnyTail = 0 ∧ alreadyEmitted = 0 := by
  unfold c3HeadValid
  by_cases h1 : inAnyTail = 0 <;> by_cases h2 : alreadyEmitted = 0 <;> simp [h1, h2]

theorem c3HeadValid_rejects_tail (alreadyEmitted : Nat) :
    c3HeadValid 1 alreadyEmitted = 0 := by
  unfold c3HeadValid; simp

theorem c3HeadValid_rejects_duplicate (inAnyTail : Nat) :
    c3HeadValid inAnyTail 1 = 0 := by
  unfold c3HeadValid; simp

theorem c3HeadValid_bounded (inAnyTail alreadyEmitted : Nat) :
    c3HeadValid inAnyTail alreadyEmitted ≤ 1 := by
  unfold c3HeadValid
  by_cases h1 : inAnyTail = 0 <;> by_cases h2 : alreadyEmitted = 0 <;> simp [h1, h2]

def c3MergeStepOk (nonemptyLists foundGoodHead totalRemaining : Nat) : Int :=
  if nonemptyLists == 0 then 0
  else if foundGoodHead == 1 && totalRemaining > 0 then 1
  else -1

theorem c3MergeStepOk_exact (nonemptyLists foundGoodHead totalRemaining : Nat) :
    (nonemptyLists = 0 → c3MergeStepOk nonemptyLists foundGoodHead totalRemaining = 0) ∧
    (nonemptyLists > 0 ∧ foundGoodHead = 1 ∧ totalRemaining > 0 →
      c3MergeStepOk nonemptyLists foundGoodHead totalRemaining = 1) ∧
    (nonemptyLists > 0 ∧ (foundGoodHead ≠ 1 ∨ totalRemaining = 0) →
      c3MergeStepOk nonemptyLists foundGoodHead totalRemaining = -1) := by
  unfold c3MergeStepOk
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · rintro ⟨h1, h2, h3⟩; have hne : nonemptyLists ≠ 0 := by omega
    simp [hne, h2, h3]
  · rintro ⟨h1, h2⟩; have hne : nonemptyLists ≠ 0 := by omega
    rcases h2 with hfg | htr
    · simp [hne, hfg]
    · simp [hne, htr]

theorem c3MergeStepOk_complete_at_zero (foundGoodHead totalRemaining : Nat) :
    c3MergeStepOk 0 foundGoodHead totalRemaining = 0 := by
  unfold c3MergeStepOk; simp

theorem c3MergeStepOk_rejects_inconsistent (nonemptyLists totalRemaining : Nat)
    (hne : nonemptyLists > 0) :
    c3MergeStepOk nonemptyLists 0 totalRemaining = -1 := by
  unfold c3MergeStepOk
  have hne' : nonemptyLists ≠ 0 := by omega
  simp [hne']

theorem c3MergeStepOk_progress_decreases_measure (nonemptyLists totalRemaining : Nat)
    (hstep : c3MergeStepOk nonemptyLists 1 totalRemaining = 1) :
    totalRemaining - 1 < totalRemaining := by
  unfold c3MergeStepOk at hstep
  by_cases h1 : nonemptyLists = 0
  · simp [h1] at hstep
  · by_cases h2 : totalRemaining > 0
    · omega
    · simp [h1, h2] at hstep

def descrLookupSlot (hasData hasDict hasNondata hasCls : Nat) : Nat :=
  if hasData == 1 then 1
  else if hasDict == 1 then 2
  else if hasNondata == 1 then 3
  else if hasCls == 1 then 4
  else 0

theorem descrLookupSlot_exact (hasData hasDict hasNondata hasCls : Nat) :
    descrLookupSlot hasData hasDict hasNondata hasCls ≤ 4 ∧
    (hasData = 1 → descrLookupSlot hasData hasDict hasNondata hasCls = 1) ∧
    (hasData ≠ 1 ∧ hasDict = 1 → descrLookupSlot hasData hasDict hasNondata hasCls = 2) ∧
    (hasData ≠ 1 ∧ hasDict ≠ 1 ∧ hasNondata = 1 → descrLookupSlot hasData hasDict hasNondata hasCls = 3) ∧
    (hasData ≠ 1 ∧ hasDict ≠ 1 ∧ hasNondata ≠ 1 ∧ hasCls = 1 → descrLookupSlot hasData hasDict hasNondata hasCls = 4) ∧
    (hasData ≠ 1 ∧ hasDict ≠ 1 ∧ hasNondata ≠ 1 ∧ hasCls ≠ 1 → descrLookupSlot hasData hasDict hasNondata hasCls = 0) := by
  unfold descrLookupSlot
  by_cases h1 : hasData = 1 <;> by_cases h2 : hasDict = 1 <;>
    by_cases h3 : hasNondata = 1 <;> by_cases h4 : hasCls = 1 <;>
    simp [h1, h2, h3, h4]

theorem descrLookupSlot_data_overrides_dict (hasDict hasNondata hasCls : Nat) :
    descrLookupSlot 1 hasDict hasNondata hasCls = 1 := by
  unfold descrLookupSlot; simp

theorem descrLookupSlot_dict_overrides_nondata (hasNondata hasCls : Nat) :
    descrLookupSlot 0 1 hasNondata hasCls = 2 := by
  unfold descrLookupSlot; simp

theorem descrLookupSlot_nondata_overrides_cls (hasCls : Nat) :
    descrLookupSlot 0 0 1 hasCls = 3 := by
  unfold descrLookupSlot; simp

theorem descrLookupSlot_missing_attr_zero :
    descrLookupSlot 0 0 0 0 = 0 := by
  decide

def descrSetattrRoute (hasDataSet isReadonlyProp isSlot hasDict : Nat) : Nat :=
  if hasDataSet == 1 then 1
  else if isReadonlyProp == 1 then 2
  else if isSlot == 1 then 3
  else if hasDict == 1 then 4
  else 2

theorem descrSetattrRoute_exact (hasDataSet isReadonlyProp isSlot hasDict : Nat) :
    1 ≤ descrSetattrRoute hasDataSet isReadonlyProp isSlot hasDict ∧
    descrSetattrRoute hasDataSet isReadonlyProp isSlot hasDict ≤ 4 ∧
    (hasDataSet = 1 → descrSetattrRoute hasDataSet isReadonlyProp isSlot hasDict = 1) ∧
    (hasDataSet ≠ 1 ∧ isReadonlyProp = 1 → descrSetattrRoute hasDataSet isReadonlyProp isSlot hasDict = 2) ∧
    (hasDataSet ≠ 1 ∧ isReadonlyProp ≠ 1 ∧ isSlot = 1 → descrSetattrRoute hasDataSet isReadonlyProp isSlot hasDict = 3) ∧
    (hasDataSet ≠ 1 ∧ isReadonlyProp ≠ 1 ∧ isSlot ≠ 1 ∧ hasDict = 1 →
      descrSetattrRoute hasDataSet isReadonlyProp isSlot hasDict = 4) ∧
    (hasDataSet ≠ 1 ∧ isReadonlyProp ≠ 1 ∧ isSlot ≠ 1 ∧ hasDict ≠ 1 →
      descrSetattrRoute hasDataSet isReadonlyProp isSlot hasDict = 2) := by
  unfold descrSetattrRoute
  by_cases h1 : hasDataSet = 1 <;> by_cases h2 : isReadonlyProp = 1 <;>
    by_cases h3 : isSlot = 1 <;> by_cases h4 : hasDict = 1 <;>
    simp [h1, h2, h3, h4]

theorem descrSetattrRoute_readonly_blocks_dict_write (isSlot hasDict : Nat) :
    descrSetattrRoute 0 1 isSlot hasDict = 2 := by
  unfold descrSetattrRoute; simp

theorem descrSetattrRoute_no_dict_no_slot_rejects :
    descrSetattrRoute 0 0 0 0 = 2 := by
  decide

def excSubclassMatch (excId targetId targetIsBase targetIsExc excIsBaseOnly : Nat) : Nat :=
  if excId == targetId || targetIsBase == 1 || (targetIsExc == 1 && excIsBaseOnly == 0) then 1 else 0

theorem excSubclassMatch_exact (excId targetId targetIsBase targetIsExc excIsBaseOnly : Nat) :
    excSubclassMatch excId targetId targetIsBase targetIsExc excIsBaseOnly = 1 ↔
      excId = targetId ∨ targetIsBase = 1 ∨ (targetIsExc = 1 ∧ excIsBaseOnly = 0) := by
  unfold excSubclassMatch
  by_cases h1 : excId = targetId <;> by_cases h2 : targetIsBase = 1 <;>
    by_cases h3 : targetIsExc = 1 <;> by_cases h4 : excIsBaseOnly = 0 <;>
    simp [h1, h2, h3, h4]

theorem excSubclassMatch_refl (excId targetIsBase targetIsExc excIsBaseOnly : Nat) :
    excSubclassMatch excId excId targetIsBase targetIsExc excIsBaseOnly = 1 :=
  (excSubclassMatch_exact excId excId targetIsBase targetIsExc excIsBaseOnly).2 (Or.inl rfl)

theorem excSubclassMatch_base_catches_all (excId targetId targetIsExc excIsBaseOnly : Nat) :
    excSubclassMatch excId targetId 1 targetIsExc excIsBaseOnly = 1 :=
  (excSubclassMatch_exact excId targetId 1 targetIsExc excIsBaseOnly).2 (Or.inr (Or.inl rfl))

theorem excSubclassMatch_exception_never_catches_base_only (excId targetId : Nat)
    (hne : excId ≠ targetId) :
    excSubclassMatch excId targetId 0 1 1 = 0 := by
  unfold excSubclassMatch
  simp [hne]

def excHandlerStackStep (curDepth maxDepth op : Nat) : Int :=
  if op == 0 then
    if curDepth < maxDepth then (curDepth + 1 : Int) else -1
  else if op == 1 then
    if curDepth > 0 && curDepth - 1 ≤ maxDepth then (curDepth - 1 : Int) else -1
  else
    if curDepth > 0 && curDepth ≤ maxDepth then (curDepth : Int) else -1

theorem excHandlerStackStep_exact (curDepth maxDepth op : Nat) :
    (op = 0 ∧ curDepth < maxDepth → excHandlerStackStep curDepth maxDepth op = (curDepth + 1 : Int)) ∧
    (op = 0 ∧ curDepth ≥ maxDepth → excHandlerStackStep curDepth maxDepth op = -1) ∧
    (op = 1 ∧ curDepth > 0 ∧ curDepth - 1 ≤ maxDepth →
      excHandlerStackStep curDepth maxDepth op = (curDepth - 1 : Int)) ∧
    (op = 1 ∧ (curDepth = 0 ∨ curDepth - 1 > maxDepth) →
      excHandlerStackStep curDepth maxDepth op = -1) ∧
    (op ≠ 0 ∧ op ≠ 1 ∧ curDepth > 0 ∧ curDepth ≤ maxDepth →
      excHandlerStackStep curDepth maxDepth op = (curDepth : Int)) ∧
    (op ≠ 0 ∧ op ≠ 1 ∧ (curDepth = 0 ∨ curDepth > maxDepth) →
      excHandlerStackStep curDepth maxDepth op = -1) := by
  unfold excHandlerStackStep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0, hlt⟩; simp [h0, hlt]
  · rintro ⟨h0, hge⟩; have hnlt : ¬ curDepth < maxDepth := by omega
    simp [h0, hnlt]
  · rintro ⟨h1, hpos, hle⟩; simp [h1, hpos, hle]
  · rintro ⟨h1, hbad⟩
    rcases hbad with hz | hgt
    · simp [h1, hz]
    · have hnle : ¬ curDepth - 1 ≤ maxDepth := by omega
      simp [h1, hnle]
  · rintro ⟨h0, h1, hpos, hle⟩; simp [h0, h1, hpos, hle]
  · rintro ⟨h0, h1, hbad⟩
    rcases hbad with hz | hgt
    · simp [h0, h1, hz]
    · have hnle : ¬ curDepth ≤ maxDepth := by omega
      simp [h0, h1, hnle]

theorem excHandlerStackStep_push_pop_roundtrip (d maxDepth : Nat) (hlt : d < maxDepth) :
    excHandlerStackStep (d + 1) maxDepth 1 = (d : Int) := by
  unfold excHandlerStackStep
  have hle : d ≤ maxDepth := by omega
  simp [hle]

theorem excHandlerStackStep_rejects_underflow (maxDepth : Nat) :
    excHandlerStackStep 0 maxDepth 1 = -1 := by
  unfold excHandlerStackStep; simp

theorem excHandlerStackStep_rejects_overflow (maxDepth : Nat) :
    excHandlerStackStep maxDepth maxDepth 0 = -1 := by
  unfold excHandlerStackStep; simp

def superMroStartIdx (clsPos mroLen : Int) : Int :=
  if clsPos ≥ 0 && clsPos + 1 < mroLen then clsPos + 1 else -1

theorem superMroStartIdx_exact (clsPos mroLen : Int) :
    (clsPos ≥ 0 ∧ clsPos + 1 < mroLen → superMroStartIdx clsPos mroLen = clsPos + 1) ∧
    (clsPos < 0 ∨ clsPos + 1 ≥ mroLen → superMroStartIdx clsPos mroLen = -1) := by
  unfold superMroStartIdx
  constructor
  · rintro ⟨h1, h2⟩; simp [h1, h2]
  · intro h; rcases h with h1 | h2
    · have hn : ¬ clsPos ≥ 0 := by omega
      simp [hn]
    · have hn : ¬ clsPos + 1 < mroLen := by omega
      simp [hn]

theorem superMroStartIdx_strictly_advances (clsPos mroLen : Int)
    (h1 : clsPos ≥ 0) (h2 : clsPos + 1 < mroLen) :
    clsPos < superMroStartIdx clsPos mroLen ∧ superMroStartIdx clsPos mroLen < mroLen := by
  have heq := (superMroStartIdx_exact clsPos mroLen).1 ⟨h1, h2⟩
  omega

theorem superMroStartIdx_rejects_last_mro_entry (mroLen : Int) (_hpos : mroLen > 0) :
    superMroStartIdx (mroLen - 1) mroLen = -1 :=
  (superMroStartIdx_exact (mroLen - 1) mroLen).2 (Or.inr (by omega))

def slotsLayoutSize (baseSlots ownSlots hasDict hasWeakref : Nat) : Nat :=
  baseSlots + ownSlots + hasDict + hasWeakref

theorem slotsLayoutSize_exact (baseSlots ownSlots hasDict hasWeakref : Nat) :
    slotsLayoutSize baseSlots ownSlots hasDict hasWeakref =
      baseSlots + ownSlots + hasDict + hasWeakref := rfl

theorem slotsLayoutSize_monotone (b1 b2 o1 o2 d1 d2 w1 w2 : Nat)
    (hb : b1 ≤ b2) (ho : o1 ≤ o2) (hd : d1 ≤ d2) (hw : w1 ≤ w2) :
    slotsLayoutSize b1 o1 d1 w1 ≤ slotsLayoutSize b2 o2 d2 w2 := by
  unfold slotsLayoutSize; omega

theorem slotsLayoutSize_ge_explicit_slots (baseSlots ownSlots hasDict hasWeakref : Nat) :
    baseSlots + ownSlots ≤ slotsLayoutSize baseSlots ownSlots hasDict hasWeakref := by
  unfold slotsLayoutSize; omega

def kwargBindPlan (posGiven posOnly argcount hasVarargs : Nat) : Int :=
  if posOnly > argcount then -1
  else if posGiven ≤ argcount then 0
  else if hasVarargs == 1 then 1
  else -1

theorem kwargBindPlan_exact (posGiven posOnly argcount hasVarargs : Nat) :
    (posOnly > argcount → kwargBindPlan posGiven posOnly argcount hasVarargs = -1) ∧
    (posOnly ≤ argcount ∧ posGiven ≤ argcount → kwargBindPlan posGiven posOnly argcount hasVarargs = 0) ∧
    (posOnly ≤ argcount ∧ posGiven > argcount ∧ hasVarargs = 1 →
      kwargBindPlan posGiven posOnly argcount hasVarargs = 1) ∧
    (posOnly ≤ argcount ∧ posGiven > argcount ∧ hasVarargs ≠ 1 →
      kwargBindPlan posGiven posOnly argcount hasVarargs = -1) := by
  unfold kwargBindPlan
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩; have hn : ¬ posOnly > argcount := by omega
    simp [hn, h2]
  · rintro ⟨h1, h2, h3⟩
    have hn1 : ¬ posOnly > argcount := by omega
    have hn2 : ¬ posGiven ≤ argcount := by omega
    simp [hn1, hn2, h3]
  · rintro ⟨h1, h2, h3⟩
    have hn1 : ¬ posOnly > argcount := by omega
    have hn2 : ¬ posGiven ≤ argcount := by omega
    simp [hn1, hn2, h3]

theorem kwargBindPlan_rejects_excess_without_varargs (posGiven posOnly argcount : Nat)
    (hex : posGiven > argcount) :
    kwargBindPlan posGiven posOnly argcount 0 = -1 := by
  unfold kwargBindPlan
  by_cases h1 : posOnly > argcount
  · simp [h1]
  · have hn2 : ¬ posGiven ≤ argcount := by omega
    simp [h1, hn2]

theorem kwargBindPlan_varargs_spills_excess (posGiven posOnly argcount : Nat)
    (hpo : posOnly ≤ argcount) (hex : posGiven > argcount) :
    kwargBindPlan posGiven posOnly argcount 1 = 1 :=
  (kwargBindPlan_exact posGiven posOnly argcount 1).2.2.1 ⟨hpo, hex, rfl⟩

def coroAwaitStateNext (curSt ev : Nat) : Int :=
  if curSt == 0 || curSt == 2 then
    if ev == 0 then 1 else if ev == 3 then 3 else -1
  else if curSt == 1 then
    if ev == 1 then 2 else if ev == 2 then 3 else -1
  else
    if ev == 3 then 3 else -1

theorem coroAwaitStateNext_exact (curSt ev : Nat) (hst : curSt ≤ 3) (hev : ev ≤ 3) :
    ((curSt = 0 ∨ curSt = 2) ∧ ev = 0 → coroAwaitStateNext curSt ev = 1) ∧
    ((curSt = 0 ∨ curSt = 2) ∧ ev = 3 → coroAwaitStateNext curSt ev = 3) ∧
    ((curSt = 0 ∨ curSt = 2) ∧ ev ≠ 0 ∧ ev ≠ 3 → coroAwaitStateNext curSt ev = -1) ∧
    (curSt = 1 ∧ ev = 1 → coroAwaitStateNext curSt ev = 2) ∧
    (curSt = 1 ∧ ev = 2 → coroAwaitStateNext curSt ev = 3) ∧
    (curSt = 1 ∧ ev ≠ 1 ∧ ev ≠ 2 → coroAwaitStateNext curSt ev = -1) ∧
    (curSt = 3 ∧ ev = 3 → coroAwaitStateNext curSt ev = 3) ∧
    (curSt = 3 ∧ ev ≠ 3 → coroAwaitStateNext curSt ev = -1) := by
  have : curSt = 0 ∨ curSt = 1 ∨ curSt = 2 ∨ curSt = 3 := by omega
  have : ev = 0 ∨ ev = 1 ∨ ev = 2 ∨ ev = 3 := by omega
  rcases ‹curSt = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
    rcases ‹ev = 0 ∨ _› with rfl | rfl | rfl | rfl <;> decide

theorem coroAwaitStateNext_rejects_reentrant_send :
    coroAwaitStateNext 1 0 = -1 := by decide

theorem coroAwaitStateNext_rejects_close_while_running :
    coroAwaitStateNext 1 3 = -1 := by decide

theorem coroAwaitStateNext_closed_rejects_send :
    coroAwaitStateNext 3 0 = -1 := by decide

theorem coroAwaitStateNext_closed_close_absorbing :
    coroAwaitStateNext 3 3 = 3 := by decide

theorem coroAwaitStateNext_send_yield_roundtrip :
    coroAwaitStateNext 0 0 = 1 ∧ coroAwaitStateNext 1 1 = 2 ∧ coroAwaitStateNext 2 0 = 1 := by
  decide

def contextExitSuppress (excActive exitTruthy : Nat) : Nat :=
  if excActive == 1 && exitTruthy == 1 then 1 else 0

theorem contextExitSuppress_exact (excActive exitTruthy : Nat) :
    contextExitSuppress excActive exitTruthy = 1 ↔ excActive = 1 ∧ exitTruthy = 1 := by
  unfold contextExitSuppress
  by_cases h1 : excActive = 1 <;> by_cases h2 : exitTruthy = 1 <;> simp [h1, h2]

theorem contextExitSuppress_no_exc_never_suppresses (exitTruthy : Nat) :
    contextExitSuppress 0 exitTruthy = 0 := by
  unfold contextExitSuppress; simp

theorem contextExitSuppress_falsy_exit_reraises (excActive : Nat) :
    contextExitSuppress excActive 0 = 0 := by
  unfold contextExitSuppress; simp

def importLevelResolve (pkgDepth relLevel : Nat) : Int :=
  if relLevel == 0 then 0
  else if relLevel - 1 ≤ pkgDepth then (pkgDepth - (relLevel - 1) : Int)
  else -1

theorem importLevelResolve_exact (pkgDepth relLevel : Nat) :
    (relLevel = 0 → importLevelResolve pkgDepth relLevel = 0) ∧
    (relLevel ≥ 1 ∧ relLevel - 1 ≤ pkgDepth →
      importLevelResolve pkgDepth relLevel = (pkgDepth - (relLevel - 1) : Int)) ∧
    (relLevel ≥ 1 ∧ relLevel - 1 > pkgDepth → importLevelResolve pkgDepth relLevel = -1) := by
  unfold importLevelResolve
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩; have hne : relLevel ≠ 0 := by omega
    simp [hne, h2]
  · rintro ⟨h1, h2⟩
    have hne : relLevel ≠ 0 := by omega
    have hnle : ¬ relLevel - 1 ≤ pkgDepth := by omega
    simp [hne, hnle]

theorem importLevelResolve_rejects_beyond_toplevel (pkgDepth relLevel : Nat)
    (h : relLevel > pkgDepth + 1) :
    importLevelResolve pkgDepth relLevel = -1 :=
  (importLevelResolve_exact pkgDepth relLevel).2.2 ⟨by omega, by omega⟩

theorem importLevelResolve_bounded (pkgDepth relLevel : Nat) :
    -1 ≤ importLevelResolve pkgDepth relLevel ∧ importLevelResolve pkgDepth relLevel ≤ (pkgDepth : Int) := by
  unfold importLevelResolve
  by_cases h0 : relLevel = 0
  · simp [h0]
  · by_cases hle : relLevel - 1 ≤ pkgDepth
    · simp [h0, hle]; omega
    · simp [h0, hle]

theorem importLevelResolve_dot_same_pkg (pkgDepth : Nat) :
    importLevelResolve pkgDepth 1 = (pkgDepth : Int) := by
  unfold importLevelResolve; simp

-- BigInt 30-bit Base-2^30 Limb Addition & Subtraction Conservation
def BIGINT_BASE : Nat := 1073741824

def bigintLimbAddSum (a b carryIn : Nat) : Nat :=
  let s := a + b + carryIn
  if s ≥ BIGINT_BASE then s - BIGINT_BASE else s

def bigintLimbAddCarry (a b carryIn : Nat) : Nat :=
  if a + b + carryIn ≥ BIGINT_BASE then 1 else 0

theorem bigintLimbAdd_conserves (a b carryIn : Nat)
    (ha : a < BIGINT_BASE) (hb : b < BIGINT_BASE) (hc : carryIn ≤ 1) :
    bigintLimbAddSum a b carryIn + BIGINT_BASE * bigintLimbAddCarry a b carryIn = a + b + carryIn ∧
    bigintLimbAddSum a b carryIn < BIGINT_BASE ∧
    bigintLimbAddCarry a b carryIn ≤ 1 := by
  unfold bigintLimbAddSum bigintLimbAddCarry BIGINT_BASE at *
  by_cases h : a + b + carryIn ≥ 1073741824
  · simp [h]; omega
  · simp [h]; omega

theorem bigintLimbAdd_comm (a b carryIn : Nat) :
    bigintLimbAddSum a b carryIn = bigintLimbAddSum b a carryIn ∧
    bigintLimbAddCarry a b carryIn = bigintLimbAddCarry b a carryIn := by
  unfold bigintLimbAddSum bigintLimbAddCarry BIGINT_BASE
  constructor <;> by_cases h : a + b + carryIn ≥ 1073741824 <;>
    have h' : b + a + carryIn ≥ 1073741824 ↔ a + b + carryIn ≥ 1073741824 := by omega
  · simp [h, h'.2 h]; omega
  · simp [h, mt h'.1 h]; omega
  · simp [h, h'.2 h]
  · simp [h, mt h'.1 h]

theorem bigintLimbAdd_zero_right (a : Nat) (ha : a < BIGINT_BASE) :
    bigintLimbAddSum a 0 0 = a ∧ bigintLimbAddCarry a 0 0 = 0 := by
  unfold bigintLimbAddSum bigintLimbAddCarry BIGINT_BASE at *
  have h : ¬ 1073741824 ≤ a := by omega
  simp [h]

theorem bigintLimbAdd_max_limbs_carry_one :
    bigintLimbAddSum 1073741823 1073741823 1 = 1073741823 ∧
    bigintLimbAddCarry 1073741823 1073741823 1 = 1 := by
  decide

def bigintLimbSubDiff (a b borrowIn : Nat) : Nat :=
  if a ≥ b + borrowIn then a - (b + borrowIn) else a + BIGINT_BASE - (b + borrowIn)

def bigintLimbSubBorrow (a b borrowIn : Nat) : Nat :=
  if a < b + borrowIn then 1 else 0

theorem bigintLimbSub_conserves (a b borrowIn : Nat)
    (ha : a < BIGINT_BASE) (hb : b < BIGINT_BASE) (hc : borrowIn ≤ 1) :
    (bigintLimbSubDiff a b borrowIn : Int) - (BIGINT_BASE : Int) * (bigintLimbSubBorrow a b borrowIn : Int) =
      (a : Int) - (b : Int) - (borrowIn : Int) ∧
    bigintLimbSubDiff a b borrowIn < BIGINT_BASE ∧
    bigintLimbSubBorrow a b borrowIn ≤ 1 := by
  unfold bigintLimbSubDiff bigintLimbSubBorrow BIGINT_BASE at *
  by_cases h : a ≥ b + borrowIn
  · have hnlt : ¬ a < b + borrowIn := by omega
    simp [h, hnlt]; omega
  · have hlt : a < b + borrowIn := by omega
    simp [h, hlt]; omega

theorem bigintLimbSub_self_zero (a : Nat) (_ha : a < BIGINT_BASE) :
    bigintLimbSubDiff a a 0 = 0 ∧ bigintLimbSubBorrow a a 0 = 0 := by
  unfold bigintLimbSubDiff bigintLimbSubBorrow BIGINT_BASE at *
  simp

theorem bigintLimbSub_zero_minus_one_borrows :
    bigintLimbSubDiff 0 1 0 = 1073741823 ∧ bigintLimbSubBorrow 0 1 0 = 1 := by
  decide

theorem bigintLimbAdd_sub_inverse (a b : Nat) (ha : a < BIGINT_BASE) (_hb : b < BIGINT_BASE) :
    let s := bigintLimbAddSum a b 0
    let c := bigintLimbAddCarry a b 0
    bigintLimbSubDiff s b 0 = a ∧ bigintLimbSubBorrow s b 0 = c := by
  unfold bigintLimbAddSum bigintLimbAddCarry bigintLimbSubDiff bigintLimbSubBorrow BIGINT_BASE at *
  by_cases h : 1073741824 ≤ a + b
  · have hlt : a + b - 1073741824 < b := by omega
    have hge : ¬ b ≤ a + b - 1073741824 := by omega
    simp [h, hlt, hge]
  · have hge : b ≤ a + b := by omega
    have hnlt : ¬ a + b < b := by omega
    simp [h, hge, hnlt]

def bigintShiftGuard (shift maxShift : Int) : Int :=
  if shift < 0 then -1
  else if shift > maxShift then -2
  else 1

theorem bigintShiftGuard_exact (shift maxShift : Int) (hm : maxShift ≥ 0) :
    (shift < 0 → bigintShiftGuard shift maxShift = -1) ∧
    (shift > maxShift → bigintShiftGuard shift maxShift = -2) ∧
    (0 ≤ shift ∧ shift ≤ maxShift → bigintShiftGuard shift maxShift = 1) := by
  unfold bigintShiftGuard
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h; have hn : ¬ shift < 0 := by omega
    simp [hn, h]
  · rintro ⟨h1, h2⟩
    have hn1 : ¬ shift < 0 := by omega
    have hn2 : ¬ shift > maxShift := by omega
    simp [hn1, hn2]

theorem bigintShiftGuard_rejects_negative (shift maxShift : Int) (hneg : shift < 0) :
    bigintShiftGuard shift maxShift = -1 := by
  unfold bigintShiftGuard; simp [hneg]

theorem bigintShiftGuard_rejects_overflow (shift maxShift : Int) (hm : maxShift ≥ 0) (hov : shift > maxShift) :
    bigintShiftGuard shift maxShift = -2 :=
  (bigintShiftGuard_exact shift maxShift hm).2.1 hov

def smallintLshiftSafe (a : Int) (sh : Nat) : Nat :=
  if a == 0 || sh == 0 || (sh ≤ 16 && a ≥ -1073741824 && a ≤ 1073741823) then 1 else 0

theorem smallintLshiftSafe_exact (a : Int) (sh : Nat) :
    smallintLshiftSafe a sh = 1 ↔
      a = 0 ∨ sh = 0 ∨ (sh ≤ 16 ∧ -1073741824 ≤ a ∧ a ≤ 1073741823) := by
  unfold smallintLshiftSafe
  by_cases h1 : a = 0 <;> by_cases h2 : sh = 0 <;>
    by_cases h3 : sh ≤ 16 <;> by_cases h4 : a ≥ -1073741824 <;> by_cases h5 : a ≤ 1073741823 <;>
    simp [h1, h2, h3, h4, h5] <;> omega

theorem smallintLshiftSafe_fits_smallint48 (a : Int) (sh : Nat)
    (ha : -140737488355328 ≤ a ∧ a ≤ 140737488355327)
    (hsafe : smallintLshiftSafe a sh = 1) :
    -140737488355328 ≤ a * ((2 ^ sh : Nat) : Int) ∧ a * ((2 ^ sh : Nat) : Int) ≤ 140737488355327 := by
  have h := (smallintLshiftSafe_exact a sh).1 hsafe
  rcases h with rfl | rfl | ⟨hsh, hlo, hhi⟩
  · simp
  · simp; omega
  · have hnat : 2 ^ sh ≤ 65536 := by
      have h1 : 2 ^ sh ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hsh
      have h2 : (2 ^ 16 : Nat) = 65536 := by decide
      omega
    have hpow_le : ((2 ^ sh : Nat) : Int) ≤ 65536 := Int.ofNat_le.mpr hnat
    have hpow_pos : (0 : Int) ≤ ((2 ^ sh : Nat) : Int) := Int.natCast_nonneg (2 ^ sh)
    constructor
    · have h1 : (-1073741824 : Int) * ((2 ^ sh : Nat) : Int) ≤ a * ((2 ^ sh : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right hlo hpow_pos
      have h2 : (-1073741824 : Int) * 65536 ≤ (-1073741824 : Int) * ((2 ^ sh : Nat) : Int) :=
        Int.mul_le_mul_of_nonpos_left (by omega) hpow_le
      omega
    · have h1 : a * ((2 ^ sh : Nat) : Int) ≤ 1073741823 * ((2 ^ sh : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right hhi hpow_pos
      have h2 : (1073741823 : Int) * ((2 ^ sh : Nat) : Int) ≤ 1073741823 * 65536 :=
        Int.mul_le_mul_of_nonneg_left hpow_le (by omega)
      omega

theorem smallintLshiftSafe_rejects_large_shift :
    smallintLshiftSafe 1 17 = 0 := by decide

def pyDivmodSignFixup (rem divisor : Int) : Nat :=
  if (rem < 0 && divisor > 0) || (rem > 0 && divisor < 0) then 1 else 0

theorem pyDivmodSignFixup_exact (rem divisor : Int) :
    pyDivmodSignFixup rem divisor = 1 ↔ (rem < 0 ∧ divisor > 0) ∨ (rem > 0 ∧ divisor < 0) := by
  unfold pyDivmodSignFixup
  by_cases h1 : rem < 0 <;> by_cases h2 : divisor > 0 <;>
    by_cases h3 : rem > 0 <;> by_cases h4 : divisor < 0 <;>
    simp [h1, h2, h3, h4]

theorem pyDivmodSignFixup_zero_rem_never_adjusts (divisor : Int) :
    pyDivmodSignFixup 0 divisor = 0 := by
  unfold pyDivmodSignFixup; simp

theorem pyDivmodSignFixup_same_sign_never_adjusts (rem divisor : Int)
    (h : (rem ≥ 0 ∧ divisor ≥ 0) ∨ (rem ≤ 0 ∧ divisor ≤ 0)) :
    pyDivmodSignFixup rem divisor = 0 := by
  unfold pyDivmodSignFixup
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hn1 : ¬ rem < 0 := by omega
    have hn4 : ¬ divisor < 0 := by omega
    simp [hn1, hn4]
  · have hn2 : ¬ divisor > 0 := by omega
    have hn3 : ¬ rem > 0 := by omega
    simp [hn2, hn3]

theorem pyDivmodSignFixup_restores_python_range (q rem divisor : Int)
    (hpos : divisor > 0) (htrunc : -divisor < rem ∧ rem < divisor) :
    let adj := pyDivmodSignFixup rem divisor
    let pyQ := q - (adj : Int)
    let pyR := rem + (adj : Int) * divisor
    pyQ * divisor + pyR = q * divisor + rem ∧ 0 ≤ pyR ∧ pyR < divisor := by
  unfold pyDivmodSignFixup
  by_cases hneg : rem < 0
  · simp [hneg, hpos]
    refine ⟨?_, by omega, by omega⟩
    rw [Int.sub_mul, Int.one_mul]
    omega
  · have hnd : ¬ divisor < 0 := by omega
    simp [hneg, hnd]; omega

def jitOsrSlotTagOk (slotIdx nlocals actualTag expectedTag : Int) : Nat :=
  if slotIdx ≥ 0 && slotIdx < nlocals && actualTag == expectedTag then 1 else 0

theorem jitOsrSlotTagOk_exact (slotIdx nlocals actualTag expectedTag : Int) :
    jitOsrSlotTagOk slotIdx nlocals actualTag expectedTag = 1 ↔
      0 ≤ slotIdx ∧ slotIdx < nlocals ∧ actualTag = expectedTag := by
  unfold jitOsrSlotTagOk
  by_cases h1 : slotIdx ≥ 0 <;> by_cases h2 : slotIdx < nlocals <;>
    by_cases h3 : actualTag = expectedTag <;> simp [h1, h2, h3]

theorem jitOsrSlotTagOk_rejects_oob (slotIdx nlocals actualTag expectedTag : Int)
    (hoob : slotIdx < 0 ∨ slotIdx ≥ nlocals) :
    jitOsrSlotTagOk slotIdx nlocals actualTag expectedTag = 0 := by
  unfold jitOsrSlotTagOk
  rcases hoob with h1 | h2
  · have hn : ¬ slotIdx ≥ 0 := by omega
    simp [hn]
  · have hn : ¬ slotIdx < nlocals := by omega
    simp [hn]

theorem jitOsrSlotTagOk_rejects_tag_mismatch (slotIdx nlocals actualTag expectedTag : Int)
    (hne : actualTag ≠ expectedTag) :
    jitOsrSlotTagOk slotIdx nlocals actualTag expectedTag = 0 := by
  unfold jitOsrSlotTagOk; simp [hne]

def jitGuardChainBudget (guardCnt maxGuards deoptCnt maxDeopts : Nat) : Nat :=
  if guardCnt ≤ maxGuards && deoptCnt < maxDeopts then 1 else 0

theorem jitGuardChainBudget_exact (guardCnt maxGuards deoptCnt maxDeopts : Nat) :
    jitGuardChainBudget guardCnt maxGuards deoptCnt maxDeopts = 1 ↔
      guardCnt ≤ maxGuards ∧ deoptCnt < maxDeopts := by
  unfold jitGuardChainBudget
  by_cases h1 : guardCnt ≤ maxGuards <;> by_cases h2 : deoptCnt < maxDeopts <;> simp [h1, h2]

theorem jitGuardChainBudget_rejects_guard_overflow (guardCnt maxGuards deoptCnt maxDeopts : Nat)
    (h : guardCnt > maxGuards) :
    jitGuardChainBudget guardCnt maxGuards deoptCnt maxDeopts = 0 := by
  unfold jitGuardChainBudget
  have hn : ¬ guardCnt ≤ maxGuards := by omega
  simp [hn]

theorem jitGuardChainBudget_rejects_deopt_thrash (guardCnt maxGuards deoptCnt maxDeopts : Nat)
    (h : deoptCnt ≥ maxDeopts) :
    jitGuardChainBudget guardCnt maxGuards deoptCnt maxDeopts = 0 := by
  unfold jitGuardChainBudget
  have hn : ¬ deoptCnt < maxDeopts := by omega
  simp [hn]

theorem jitGuardChainBudget_monotone_deopts (guardCnt maxGuards d1 d2 maxDeopts : Nat)
    (hle : d1 ≤ d2) (hok : jitGuardChainBudget guardCnt maxGuards d2 maxDeopts = 1) :
    jitGuardChainBudget guardCnt maxGuards d1 maxDeopts = 1 := by
  have h := (jitGuardChainBudget_exact guardCnt maxGuards d2 maxDeopts).1 hok
  exact (jitGuardChainBudget_exact guardCnt maxGuards d1 maxDeopts).2 ⟨h.1, by omega⟩

def gcFinalizerStateNext (curSt ev : Nat) : Int :=
  if curSt == 0 then
    if ev == 0 then 1 else 0
  else if curSt == 1 then
    if ev == 1 then 2 else if ev == 2 then 3 else -1
  else if curSt == 2 then
    if ev == 0 || ev == 2 then 3 else 2
  else
    3

theorem gcFinalizerStateNext_exact (curSt ev : Nat) (hst : curSt ≤ 3) (hev : ev ≤ 2) :
    (curSt = 0 ∧ ev = 0 → gcFinalizerStateNext curSt ev = 1) ∧
    (curSt = 0 ∧ ev ≠ 0 → gcFinalizerStateNext curSt ev = 0) ∧
    (curSt = 1 ∧ ev = 1 → gcFinalizerStateNext curSt ev = 2) ∧
    (curSt = 1 ∧ ev = 2 → gcFinalizerStateNext curSt ev = 3) ∧
    (curSt = 1 ∧ ev = 0 → gcFinalizerStateNext curSt ev = -1) ∧
    (curSt = 2 ∧ (ev = 0 ∨ ev = 2) → gcFinalizerStateNext curSt ev = 3) ∧
    (curSt = 2 ∧ ev = 1 → gcFinalizerStateNext curSt ev = 2) ∧
    (curSt = 3 → gcFinalizerStateNext curSt ev = 3) := by
  have : curSt = 0 ∨ curSt = 1 ∨ curSt = 2 ∨ curSt = 3 := by omega
  have : ev = 0 ∨ ev = 1 ∨ ev = 2 := by omega
  rcases ‹curSt = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
    rcases ‹ev = 0 ∨ _› with rfl | rfl | rfl <;> decide

theorem gcFinalizerStateNext_resurrected_never_refinalizes (ev : Nat) (hev : ev ≤ 2) :
    gcFinalizerStateNext 2 ev ≠ 1 := by
  have : ev = 0 ∨ ev = 1 ∨ ev = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem gcFinalizerStateNext_dead_absorbing (ev : Nat) :
    gcFinalizerStateNext 3 ev = 3 := by
  unfold gcFinalizerStateNext; simp

theorem gcFinalizerStateNext_rejects_double_finalize :
    gcFinalizerStateNext 1 0 = -1 := by decide

def gcGenPromoteIdx (gen survived : Nat) : Int :=
  if survived == 0 then -1
  else if gen < 2 then (gen + 1 : Int)
  else 2

theorem gcGenPromoteIdx_exact (gen survived : Nat) (hg : gen ≤ 2) (hs : survived ≤ 1) :
    (survived = 0 → gcGenPromoteIdx gen survived = -1) ∧
    (survived = 1 ∧ gen < 2 → gcGenPromoteIdx gen survived = (gen + 1 : Int)) ∧
    (survived = 1 ∧ gen = 2 → gcGenPromoteIdx gen survived = 2) := by
  have : gen = 0 ∨ gen = 1 ∨ gen = 2 := by omega
  have : survived = 0 ∨ survived = 1 := by omega
  rcases ‹gen = 0 ∨ _› with rfl | rfl | rfl <;>
    rcases ‹survived = 0 ∨ _› with rfl | rfl <;> decide

theorem gcGenPromoteIdx_monotone_survivor (gen : Nat) (hg : gen ≤ 2) :
    (gen : Int) ≤ gcGenPromoteIdx gen 1 ∧ gcGenPromoteIdx gen 1 ≤ 2 := by
  have : gen = 0 ∨ gen = 1 ∨ gen = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem gcGenPromoteIdx_gen2_absorbing :
    gcGenPromoteIdx 2 1 = 2 := by decide

def capiRefcntStealDelta (isNull stealsRef : Nat) : Int :=
  if isNull == 0 && stealsRef == 1 then -1 else 0

theorem capiRefcntStealDelta_exact (isNull stealsRef : Nat) :
    (isNull = 0 ∧ stealsRef = 1 → capiRefcntStealDelta isNull stealsRef = -1) ∧
    (isNull ≠ 0 ∨ stealsRef ≠ 1 → capiRefcntStealDelta isNull stealsRef = 0) := by
  unfold capiRefcntStealDelta
  by_cases h1 : isNull = 0 <;> by_cases h2 : stealsRef = 1 <;> simp [h1, h2]

theorem capiRefcntStealDelta_null_never_decrefs (stealsRef : Nat) :
    capiRefcntStealDelta 1 stealsRef = 0 := by
  unfold capiRefcntStealDelta; simp

theorem capiRefcntStealDelta_borrow_never_decrefs (isNull : Nat) :
    capiRefcntStealDelta isNull 0 = 0 := by
  unfold capiRefcntStealDelta; simp

-- =========================================================================
-- 22.5. CPython 3.14t C-API Allocation, Refcount & Boundary Invariants (`abi/capi_spec.taut`)
-- =========================================================================

def capiMallocSizeSafe (n maxBytes : Int) : Nat :=
  if 0 ≤ n && n ≤ maxBytes then 1 else 0

theorem capiMallocSizeSafe_exact (n maxBytes : Int) :
    capiMallocSizeSafe n maxBytes = 1 ↔ 0 ≤ n ∧ n ≤ maxBytes := by
  unfold capiMallocSizeSafe
  by_cases h1 : 0 ≤ n <;> by_cases h2 : n ≤ maxBytes <;> simp [h1, h2]

theorem capiMallocSizeSafe_rejects_negative (n maxBytes : Int) (hneg : n < 0) :
    capiMallocSizeSafe n maxBytes = 0 := by
  unfold capiMallocSizeSafe
  have hn : ¬ 0 ≤ n := by omega
  simp [hn]

theorem capiMallocSizeSafe_rejects_exceed (n maxBytes : Int) (hhi : n > maxBytes) :
    capiMallocSizeSafe n maxBytes = 0 := by
  unfold capiMallocSizeSafe
  have hn : ¬ n ≤ maxBytes := by omega
  simp [hn]

theorem capiMallocSizeSafe_zero_valid (maxBytes : Int) (hm : 1 ≤ maxBytes) :
    capiMallocSizeSafe 0 maxBytes = 1 := by
  exact (capiMallocSizeSafe_exact 0 maxBytes).2 ⟨by omega, by omega⟩

def capiCallocSizeSafe (nmemb sz maxBytes : Int) : Nat :=
  if nmemb < 0 || sz < 0 then 0
  else if nmemb == 0 then 1
  else if sz ≤ maxBytes / nmemb then 1
  else 0

theorem capiCallocSizeSafe_exact (nmemb sz maxBytes : Int) :
    capiCallocSizeSafe nmemb sz maxBytes = 1 ↔
      0 ≤ nmemb ∧ 0 ≤ sz ∧ (nmemb = 0 ∨ sz ≤ maxBytes / nmemb) := by
  unfold capiCallocSizeSafe
  by_cases h1 : nmemb < 0 <;> by_cases h2 : sz < 0 <;> by_cases h3 : nmemb = 0 <;>
    by_cases h4 : sz ≤ maxBytes / nmemb <;> simp [h1, h2, h3, h4] <;> omega

theorem capiCallocSizeSafe_no_overflow (nmemb sz maxBytes : Int)
    (hm : 1 ≤ maxBytes) (hok : capiCallocSizeSafe nmemb sz maxBytes = 1) :
    0 ≤ nmemb * sz ∧ nmemb * sz ≤ maxBytes := by
  have h := (capiCallocSizeSafe_exact nmemb sz maxBytes).1 hok
  rcases h with ⟨hn, hs, hzero | hdiv⟩
  · subst hzero; simp; omega
  · constructor
    · exact Int.mul_nonneg hn hs
    · by_cases hz : nmemb = 0
      · subst hz; simp; omega
      · have hmul : nmemb * sz ≤ nmemb * (maxBytes / nmemb) :=
          Int.mul_le_mul_of_nonneg_left hdiv hn
        have hrem : 0 ≤ maxBytes % nmemb := Int.emod_nonneg maxBytes hz
        have heq : nmemb * (maxBytes / nmemb) + maxBytes % nmemb = maxBytes :=
          Int.mul_ediv_add_emod maxBytes nmemb
        omega

theorem capiCallocSizeSafe_rejects_neg_nmemb (nmemb sz maxBytes : Int) (h : nmemb < 0) :
    capiCallocSizeSafe nmemb sz maxBytes = 0 := by
  unfold capiCallocSizeSafe; simp [h]

theorem capiCallocSizeSafe_rejects_neg_sz (nmemb sz maxBytes : Int) (h : sz < 0) :
    capiCallocSizeSafe nmemb sz maxBytes = 0 := by
  unfold capiCallocSizeSafe; simp [h]

theorem capiCallocSizeSafe_zero_count_valid (sz maxBytes : Int) (hs : 0 ≤ sz) :
    capiCallocSizeSafe 0 sz maxBytes = 1 :=
  (capiCallocSizeSafe_exact 0 sz maxBytes).2 ⟨by omega, hs, Or.inl rfl⟩

def capiTypeAllocSizeSafe (bsz nitems isz maxBytes : Int) : Nat :=
  if bsz < 0 || bsz > maxBytes || nitems < 0 || isz < 0 then 0
  else if nitems == 0 then 1
  else if isz ≤ (maxBytes - bsz) / nitems then 1
  else 0

theorem capiTypeAllocSizeSafe_exact (bsz nitems isz maxBytes : Int) :
    capiTypeAllocSizeSafe bsz nitems isz maxBytes = 1 ↔
      0 ≤ bsz ∧ bsz ≤ maxBytes ∧ 0 ≤ nitems ∧ 0 ≤ isz ∧
        (nitems = 0 ∨ isz ≤ (maxBytes - bsz) / nitems) := by
  unfold capiTypeAllocSizeSafe
  by_cases h1 : bsz < 0 <;> by_cases h2 : bsz > maxBytes <;>
    by_cases h3 : nitems < 0 <;> by_cases h4 : isz < 0 <;>
    by_cases h5 : nitems = 0 <;> by_cases h6 : isz ≤ (maxBytes - bsz) / nitems <;>
    simp [h1, h2, h3, h4, h5, h6] <;> omega

theorem capiTypeAllocSizeSafe_no_overflow (bsz nitems isz maxBytes : Int)
    (hok : capiTypeAllocSizeSafe bsz nitems isz maxBytes = 1) :
    0 ≤ bsz + nitems * isz ∧ bsz + nitems * isz ≤ maxBytes := by
  have h := (capiTypeAllocSizeSafe_exact bsz nitems isz maxBytes).1 hok
  rcases h with ⟨hb0, hbm, hn0, hi0, hzero | hdiv⟩
  · subst hzero; simp; omega
  · constructor
    · have hp : 0 ≤ nitems * isz := Int.mul_nonneg hn0 hi0
      omega
    · by_cases hz : nitems = 0
      · subst hz; simp; omega
      · have hmul : nitems * isz ≤ nitems * ((maxBytes - bsz) / nitems) :=
          Int.mul_le_mul_of_nonneg_left hdiv hn0
        have hrem : 0 ≤ (maxBytes - bsz) % nitems := Int.emod_nonneg (maxBytes - bsz) hz
        have heq : nitems * ((maxBytes - bsz) / nitems) + (maxBytes - bsz) % nitems = maxBytes - bsz :=
          Int.mul_ediv_add_emod (maxBytes - bsz) nitems
        omega

theorem capiTypeAllocSizeSafe_rejects_neg_nitems (bsz nitems isz maxBytes : Int) (h : nitems < 0) :
    capiTypeAllocSizeSafe bsz nitems isz maxBytes = 0 := by
  unfold capiTypeAllocSizeSafe; simp [h]

def capiNullPtrAction (isNull : Nat) : Nat :=
  if isNull == 1 then 0 else 1

theorem capiNullPtrAction_null_noop :
    capiNullPtrAction 1 = 0 ∧ capiNullPtrAction 0 = 1 := by
  decide

theorem capiNullPtrAction_exact (isNull : Nat) (h : isNull ≤ 1) :
    (isNull = 1 → capiNullPtrAction isNull = 0) ∧ (isNull = 0 → capiNullPtrAction isNull = 1) := by
  have : isNull = 0 ∨ isNull = 1 := by omega
  rcases this with rfl | rfl <;> decide

def capiBufReleaseDecref (viewIsNull hasOwner : Nat) : Nat :=
  if viewIsNull == 0 && hasOwner == 1 then 1 else 0

theorem capiBufRelease_idempotent (viewIsNull hasOwner : Nat) :
    (viewIsNull = 0 ∧ hasOwner = 1 → capiBufReleaseDecref viewIsNull hasOwner = 1) ∧
    (viewIsNull ≠ 0 ∨ hasOwner ≠ 1 → capiBufReleaseDecref viewIsNull hasOwner = 0) ∧
    capiBufReleaseDecref viewIsNull 0 = 0 := by
  unfold capiBufReleaseDecref
  by_cases h1 : viewIsNull = 0 <;> by_cases h2 : hasOwner = 1 <;> simp [h1, h2]

theorem capiBufRelease_null_view_noop (hasOwner : Nat) :
    capiBufReleaseDecref 1 hasOwner = 0 := by
  unfold capiBufReleaseDecref; simp

def capiExcTokClamp (excTok : Int) : Int :=
  if 1 ≤ excTok && excTok ≤ 17 then excTok else 14

theorem capiExcTokClamp_bounded (excTok : Int) :
    1 ≤ capiExcTokClamp excTok ∧ capiExcTokClamp excTok ≤ 17 ∧
    (1 ≤ excTok ∧ excTok ≤ 17 → capiExcTokClamp excTok = excTok) ∧
    (excTok < 1 ∨ excTok > 17 → capiExcTokClamp excTok = 14) := by
  unfold capiExcTokClamp
  by_cases h1 : 1 ≤ excTok <;> by_cases h2 : excTok ≤ 17 <;> simp [h1, h2] <;> omega

theorem capiExcTokClamp_idempotent (excTok : Int) :
    capiExcTokClamp (capiExcTokClamp excTok) = capiExcTokClamp excTok := by
  have hb := capiExcTokClamp_bounded excTok
  exact (capiExcTokClamp_bounded (capiExcTokClamp excTok)).2.2.1 ⟨hb.1, hb.2.1⟩

def capiErrClearState (_curExc : Nat) : Nat := 0

theorem capiErrClear_resets (curExc : Nat) :
    capiErrClearState curExc = 0 ∧ capiErrClearState (capiErrClearState curExc) = 0 := by
  unfold capiErrClearState; simp

def capiInitExSigs (initsigs : Int) : Nat :=
  if initsigs ≠ 0 then 1 else 0

theorem capiInitExSigs_exact (initsigs : Int) :
    (initsigs = 0 → capiInitExSigs initsigs = 0) ∧
    (initsigs ≠ 0 → capiInitExSigs initsigs = 1) := by
  unfold capiInitExSigs
  by_cases h : initsigs = 0 <;> simp [h]

def capiGilReleaseState (_st : Int) : Int := 0

theorem capiGilRelease_nogil_zero (st : Int) :
    capiGilReleaseState st = 0 := by
  unfold capiGilReleaseState; rfl

def capiUnboxKindRoute (isNull kind allowFloat : Nat) : Nat :=
  if isNull == 1 then 0
  else if kind == 1 || kind == 4 then 1
  else if allowFloat == 1 && kind == 2 then 2
  else 3

theorem capiUnboxKindRoute_exact (isNull kind allowFloat : Nat) (hn : isNull ≤ 1) (hf : allowFloat ≤ 1) :
    (isNull = 1 → capiUnboxKindRoute isNull kind allowFloat = 0) ∧
    (isNull = 0 ∧ (kind = 1 ∨ kind = 4) → capiUnboxKindRoute isNull kind allowFloat = 1) ∧
    (isNull = 0 ∧ allowFloat = 1 ∧ kind = 2 → capiUnboxKindRoute isNull kind allowFloat = 2) ∧
    (isNull = 0 ∧ kind ≠ 1 ∧ kind ≠ 4 ∧ (allowFloat = 0 ∨ kind ≠ 2) → capiUnboxKindRoute isNull kind allowFloat = 3) := by
  unfold capiUnboxKindRoute
  have : isNull = 0 ∨ isNull = 1 := by omega
  have : allowFloat = 0 ∨ allowFloat = 1 := by omega
  rcases ‹isNull = 0 ∨ _› with rfl | rfl <;>
    rcases ‹allowFloat = 0 ∨ _› with rfl | rfl <;>
    by_cases h1 : kind = 1 <;> by_cases h2 : kind = 2 <;> by_cases h4 : kind = 4 <;>
    simp [h1, h2, h4]

theorem capiUnboxKindRoute_null_rejects (kind allowFloat : Nat) :
    capiUnboxKindRoute 1 kind allowFloat = 0 := by
  unfold capiUnboxKindRoute; simp

theorem capiUnboxKindRoute_int_forbids_float :
    capiUnboxKindRoute 0 2 0 = 3 := by decide

theorem capiUnboxKindRoute_float_accepts_int_and_bool :
    capiUnboxKindRoute 0 1 1 = 1 ∧ capiUnboxKindRoute 0 4 1 = 1 ∧ capiUnboxKindRoute 0 2 1 = 2 := by
  decide

-- =========================================================================
-- 23. Axiom Audit (`#print axioms` for every theorem — parsed by `tools/verify_lean4`)
-- =========================================================================

#print axioms tag_class_bounded
#print axioms tag_float_iff
#print axioms tag_special_iff
#print axioms tag_int_iff
#print axioms tag_ptr_iff
#print axioms tag_disjoint_int_ptr
#print axioms tag_disjoint_special_int
#print axioms tag_disjoint_special_ptr
#print axioms tag_canon_qnan_is_float
#print axioms encodeSmallIntLo_bounds
#print axioms encodeSmallIntLo_neg_high
#print axioms encodeSmallIntLo_nonneg_low
#print axioms smallInt_roundtrip
#print axioms smallInt_decode_bounds
#print axioms smallInt_encode_injective
#print axioms nanbox_unpack_hi
#print axioms nanbox_unpack_lo
#print axioms nanbox_distinct_tags_distinct_words
#print axioms rcInit_valid
#print axioms rcOwnerInc_preserves
#print axioms rcOwnerDec_preserves
#print axioms rcOtherInc_preserves
#print axioms rcOtherDec_preserves
#print axioms rc_never_frees_with_live_refs
#print axioms rc_frees_when_last_ref_dropped
#print axioms rcStep_preserves
#print axioms rcRun_preserves
#print axioms orderLockAddrs_sorted
#print axioms orderLockAddrs_symmetric
#print axioms orderLockAddrs_preserves_set
#print axioms orderLockAddrs_no_inversion
#print axioms orderLockAddrs_idempotent
#print axioms qsbr_inactive_always_safe
#print axioms qsbr_active_old_reader_blocked
#print axioms qsbr_active_new_reader_allowed
#print axioms qsbr_monotone_in_reader_ep
#print axioms bufSlice_sound
#print axioms bufSlice_complete
#print axioms bufSlice_neg_offset_rejected
#print axioms bufSlice_neg_len_rejected
#print axioms bufSlice_nested_subslice_valid
#print axioms arg32_roundtrip
#print axioms arg32_encode_bounds
#print axioms instr_unpack_op
#print axioms instr_unpack_aux
#print axioms instr_unpack_argU
#print axioms pep659_add_int_exact
#print axioms pep659_add_int_deopts_on_float
#print axioms pep659_add_int_deopts_on_overflow
#print axioms jitListGuard_in_bounds
#print axioms jitListGuard_rejects_oob
#print axioms stripHead_length_le
#print axioms stripHead_head_strictly_shorter
#print axioms totalLen_filter_le
#print axioms totalLen_map_stripHead_le
#print axioms stripHeadAll_totalLen_lt
#print axioms goodHead_not_in_any_tail
#print axioms goodHead_preserves_nonhead_order
#print axioms pivotAbiTagId_range
#print axioms pivotAbiTagId_injective
#print axioms pivotAbiTagId_disjoint_from_cpython
#print axioms legacy_py312_rejected
#print axioms gil_enabled_rejected
#print axioms py314t_accepted
#print axioms t2DeoptGuard_sound
#print axioms t2DeoptGuard_rejects_tag_mismatch
#print axioms t2DeoptGuard_rejects_oob
#print axioms structFieldOffset_aligned
#print axioms structFieldOffset_in_bounds
#print axioms structFieldOffset_disjoint
#print axioms bufElemInBounds_sound
#print axioms bufElemInBounds_rejects_neg
#print axioms bufElemInBounds_monotone_len
#print axioms osrTierNext_monotone
#print axioms osrTierNext_bounded
#print axioms osrTierNext_promotes_at_thresh
#print axioms osrTierNext_tier2_absorbing
#print axioms slotAttrOffset_aligned
#print axioms slotAttrOffset_in_bounds
#print axioms slotAttrOffset_disjoint
#print axioms dlpackByteSizeSafe_sound
#print axioms dlpackByteSizeSafe_rejects_overflow
#print axioms dlpackStrideInBounds_sound
#print axioms coroStepValid_monotone
#print axioms coroStepValid_done_absorbing
#print axioms coroStepValid_no_resurrect_from_suspended
#print axioms jitLoopBoundsHoist_elem_safe
#print axioms jitLoopBoundsHoist_empty_always_safe
#print axioms jitLoopBoundsHoist_rejects_neg_start
#print axioms jitLoopBoundsHoist_rejects_overflow_stop
#print axioms simd8_main_partition
#print axioms simd2_main_partition
#print axioms simd8_vector_lanes_in_bounds
#print axioms pyModPosFixup_range
#print axioms pyModPosFixup_congruent
#print axioms tstrTemplate_concat_preserves
#print axioms excGroupSplit_bounds
#print axioms annotationFormat_bounds
#print axioms confVerdict_allSkipped_not_pass
#print axioms confVerdict_pass_requires_executed_nonzero
#print axioms confVerdict_tag_injective
#print axioms stdlibMountMode_tag_injective
#print axioms qsbrSlotIdx_in_bounds
#print axioms qsbrSlotIdx_eq_mod
#print axioms qsbrSlotIdx_bijective_probe
#print axioms qsbrScanComplete_covers_all
#print axioms qsbrPartialScan64_misses_high_slot
#print axioms qsbrMinEpochStep_le
#print axioms qsbrMinScan_le_global
#print axioms qsbrMinScan_le_prefix
#print axioms qsbrMinScan_covers_all_slots
#print axioms qsbrMinScan_reclaim_safe
#print axioms qsbrTeardownOutsideLock_safe
#print axioms qsbrTeardownOutsideLock_rejects_held
#print axioms verifyIrSeq_implies_noClearZero
#print axioms execIrSeq_deopt_monotone
#print axioms execIrSeq_helper_summary
#print axioms execIrSeq_verified_deopt_zero_muts
#print axioms execIrSeq_no_deopt_eq_vm
#print axioms jitDeoptBeforeMut_forbids_repeat
#print axioms jitDeoptBeforeMut_clean_prefix_ok
#print axioms jitInterproc_rejects_p0_05_witness
#print axioms jitUncheckedCallDeopt_counterexample
#print axioms jitOverlapEnvStore_counterexample
#print axioms jitEraseDeoptFlag_counterexample
#print axioms smallInt48StoreGuarded_no_trunc
#print axioms qsbrSegmentedTable_injective
#print axioms bcHandlerBalance_return_clean
#print axioms dictProbeWrite_safe
#print axioms dictProbeWrite_unchecked_oob_witness
#print axioms mersenne61_pow2_mod
#print axioms mersenne61_pow2_mul61
#print axioms mersenne61_pow2_period
#print axioms pyHashNormalize_never_neg_one
#print axioms pyHashIntSigned_never_neg_one
#print axioms pyHashIntFloat_signed_agree
#print axioms pyHash_neg_one_normalized
#print axioms pyHashIntFloat_agree
#print axioms recursionDepthAllowed_bounded
#print axioms recursionDepthAllowed_rejects_at_limit
#print axioms richcmpReflect_involutive
#print axioms richcmpReflect_in_bounds
#print axioms ieee754HexExp_bounds
#print axioms ieee754HexExp_normal_injective
#print axioms iterRemainingLen_monotone
#print axioms iterRemainingLen_exhausted_zero
#print axioms structOffsetInBounds_no_overflow
#print axioms structOffsetInBounds_rejects_huge_offset
#print axioms b64EncodedLen_exact
#print axioms b64EncodedLen_rejects_plus4_bug
#print axioms b64EncodedLen_monotone
#print axioms mangleEligible_excludes_dunder
#print axioms mangleEligible_requires_prefix
#print axioms iterVersionProj_injective
#print axioms iterVersionValid_exact
#print axioms iterVersionValid_rejects_mutated
#print axioms iterVersionValid_full64_sound
#print axioms iterVersionValid_no_2pow30_collision
#print axioms errnoOserrorSubclass_bounded
#print axioms errnoOserrorSubclass_enoent_canonical
#print axioms weakrefDerefState_sound
#print axioms weakrefDerefState_dead_fails_closed
#print axioms byteInRange_exact
#print axioms byteInRange_rejects_oob
#print axioms packPos_roundtrip
#print axioms packPos_bounded_62bit
#print axioms genReentryAllowed_sound
#print axioms genReentryAllowed_rejects_running
#print axioms memviewIsCContiguous_exact
#print axioms memviewIsCContiguous_rejects_strided
#print axioms lenSsizeClassify_exact
#print axioms lenSsizeClassify_neg_priority
#print axioms cmpToRichcmp_bijective
#print axioms intExactInF64_exact
#print axioms intExactInF64_rejects_2pow53_plus_1
#print axioms intExactInF64_unsigned_trick
#print axioms f64RoundInt_injective_on_exact
#print axioms f64RoundInt_collides_above_2pow53
#print axioms jitJtyIsNumeric_exact
#print axioms jitJtyIsNumeric_rejects_none_pyval_containers
#print axioms jitCmpPlan_sound
#print axioms jitFcmpPred_never_one
#print axioms jitFcmp_matches_python_ieee754
#print axioms jitFcmp_nan_eq_false_ne_true
#print axioms fcmpOne_violates_python_nan_ne
#print axioms jitIcmpPred_exact
#print axioms jitTruthyPlan_sound
#print axioms jitTruthyFloat_matches_python_ieee754
#print axioms fcmpOne_violates_python_nan_truthy
#print axioms jitAffine2dBoundsSafe_elem_safe
#print axioms jitAffine2dBoundsSafe_no_i64_overflow
#print axioms jitAffine2dBoundsSafe_rejects_short_buf
#print axioms jitAffine2dBoundsSafe_rejects_col_gt_stride
#print axioms jitAffine2dBoundsSafe_last_elem_safe
#print axioms jitGemmTileBoundsSafe_elem_safe
#print axioms jitGemmTileBoundsSafe_rejects_alias
#print axioms jitGemmTile_order_exact
#print axioms jitGemmTile2_partition
#print axioms jitMemviewContigU8Safe_exact
#print axioms jitMemviewContigU8Safe_rejects_released_or_strided
#print axioms jitIntervalBoundsSafe_elem_safe
#print axioms jitIntervalBoundsSafe_rejects_neg_lo
#print axioms jitIntervalBoundsSafe_rejects_oob_hi
#print axioms jitAffine2dIntervalSafe_elem_safe
#print axioms jitAffine2dIntervalSafe_rejects_oob
#print axioms jitBoundedAccumSafe_no_i64_overflow
#print axioms jitBoundedAccumSafe_u8_1gib
#print axioms jitExitStatusClassify_exact
#print axioms execExcJit_verified_prefix_sound
#print axioms jitExcAbort_exact_prefix_no_replay
#print axioms jitExcAbort_unchecked_postmut_rejected
#print axioms jitCountedLoopExitVal_exact
#print axioms jitMtPureDepsProtocol_safety
#print axioms jitMtPureDepsProtocol_no_spurious_deopt
#print axioms jitMtPureDepsOldProtocol_spurious_deopt_witness
#print axioms parChunkStart_zero
#print axioms parChunkStart_end
#print axioms parChunkStart_monotone
#print axioms parChunk_bounds
#print axioms parChunk_disjoint
#print axioms parChunk_balanced
#print axioms parChunk_exact_coverage
#print axioms parThreadsChoose_bounded
#print axioms parWrite1d_injective
#print axioms parWrite2d_injective
#print axioms parWriteDisjointSafe_sound
#print axioms parWriteDisjointSafe_rejects_alias_or_trap
#print axioms sumRangeLen_split
#print axioms sumChunksPrefix_eq_sumRange
#print axioms parChunkReduction_exact
#print axioms gpuGridGroups_covers
#print axioms orderLockLoHi_sound
#print axioms rtColorUpperMask_monotone
#print axioms rtColorLeafNoAllocMask_subset
#print axioms rtColorEffectOk_iff
#print axioms rtColor_pureLeaf_forbids_all_effects
#print axioms rtColor_leafLock_forbids_reentrant_gc_raise
#print axioms rtColorTwoSidedOk_sound
#print axioms rtColorTwoSidedOk_rejects_stripped_effect
#print axioms rtColorEdgeAllowed_sound
#print axioms rtColorEffect_union_preserved
#print axioms rtColorEdgeAllowed_transitive_noninterference
#print axioms osrWhileMonotone_bounds_and_no_overflow
#print axioms byteStoreRangeGuard_exact
#print axioms jitFpExcClassify_exact
#print axioms jitSqrtDomainSafe_exact
#print axioms jitSqrtOltZero_matches_domain
#print axioms jitRoundIntRoute_exact
#print axioms jitRoundIntRoute_never_fptosi_on_nan_or_inf
#print axioms jitFmaHwAllowed_single_round_only
#print axioms jitFmaSingleRound_def295_witness
#print axioms jitBitLengthFromClz_exact
#print axioms intAbsU64_eq_natAbs
#print axioms natBitLength_le_of_lt_pow2
#print axioms intBitCount_absU64_exact
#print axioms intBitLength_clz64_exact
#print axioms intBitManip_edge_cases
#print axioms osrStepAdvance_strict_progress
#print axioms osrStepAdvance_rejects_zero
#print axioms osrNestedInt32Safe_fits_smallint48
#print axioms osrNestedInt32Safe_rejects_alias_or_overflow
#print axioms osrHeaderNextTier_bounded_and_absorbing
#print axioms osrHeaderNextTier_exhausted_disables
#print axioms osrContainerGuard_exact
#print axioms osrContainerGuard_rejects_kind_mismatch
#print axioms osrContainerGuard_rejects_shape_mismatch
#print axioms osrContainerGuard_rejects_version_drift
#print axioms osrContainerGuard_rejects_multithread_st
#print axioms osrDeoptCommitPlan_exact
#print axioms osrDeoptCommitPlan_rejects_postmut_deopt
#print axioms osrDeoptCommitPlan_clean_deopt_premut_only
#print axioms osrDeoptCommitPlan_exc_never_replays
#print axioms osrDeoptCommitPlan_normal_zero_deopt
#print axioms osrCleanDeopt_preserves_mem
#print axioms osrCleanDeopt_preserves_cursor
#print axioms osrNormalStep_eq_vmStep
#print axioms osrNormalLoop_eq_vmLoop
#print axioms osrExcStep_commits_exact_prefix
#print axioms osrPostMutDeopt_forbidden_by_plan
#print axioms osrListIdxElision_elem_safe
#print axioms osrListIdxElision_empty_vacuous
#print axioms osrListIdxElision_rejects_len_mutation
#print axioms osrListIdxElision_rejects_neg_lo
#print axioms osrListIdxElision_rejects_oob_hi
#print axioms osrListIdxElision_monotone_len
#print axioms osrListIdxElision_subrange_preserved
#print axioms osrSteadyState_zero_deopt
#print axioms osrSteadyState_multi_iter_zero_deopt
#print axioms osrSteadyState_rejects_non_compiled
#print axioms osrSteadyState_rejects_guard_fail
#print axioms osrSteadyState_rejects_box_overflow
#print axioms osrSteadyState_rejects_len_change
#print axioms osrHeaderNextTier_steady_fixed_point
#print axioms osrUnboxedElem_byte_offset_in_bounds
#print axioms osrUnboxedElem_aligned_8
#print axioms osrUnboxedElem_distinct_indices_disjoint_bytes
#print axioms osrUnboxedElem_rejects_alias
#print axioms osrUnboxedElem_rejects_neg_idx
#print axioms osrUnboxedElem_rejects_oob_idx
#print axioms osrUnboxedElem_rejects_short_buf
#print axioms osrUnboxedElem_hiOr_smallInt48_keep
#print axioms osrDictSlotVersion_probe_in_bounds
#print axioms osrDictSlotVersion_rejects_stale_ver
#print axioms osrDictSlotVersion_rejects_unhashable_key
#print axioms osrDictSlotVersion_rejects_small_mask
#print axioms kbcV2HeaderFlags_exact
#print axioms kbcV2HeaderFlags_rejects_v1_has_facts
#print axioms kbcV2HeaderFlags_accepts_v2_has_facts
#print axioms kbcV2HeaderFlags_rejects_v2_high_bits
#print axioms kbcV2HeaderFlags_rejects_orphan_reloc_ext
#print axioms kbcV2HeaderFlags_rejects_bad_ver
#print axioms kbcV2HeaderFlags_v1_subset_v2
#print axioms kbcV2FactTargetMatch_exact
#print axioms kbcV2FactTargetMatch_ssa_mem_disjoint
#print axioms kbcV2FactTargetMatch_rejects_ssa_disjoint
#print axioms kbcV2FactTargetMatch_rejects_mem_intrange_ssa
#print axioms kbcV2FactTargetMatch_rejects_invalid_tags
#print axioms kbcV2FactBounds_exact
#print axioms kbcV2FactBounds_rejects_inverted_range
#print axioms kbcV2FactBounds_rejects_i1_oob
#print axioms kbcV2FactBounds_rejects_i8_oob
#print axioms kbcV2FactBounds_rejects_i16_oob
#print axioms kbcV2FactBounds_rejects_i32_oob
#print axioms kbcV2FactBounds_rejects_bad_bw
#print axioms kbcV2FactBounds_rejects_self_disjoint
#print axioms kbcV2FactBounds_disjoint_symmetric
#print axioms kbcV2FactBounds_rejects_ulp_oob
#print axioms kbcV2FactBounds_rejects_nonzero_payload_nsw_finite
#print axioms kbcV2FactBounds_smallInt48_valid_i64
#print axioms kbcV2FactBounds_intrange_subinterval_valid
#print axioms kbcV2FactSha256Tag_exact
#print axioms kbcV2FactSha256Tag_rejects_empty
#print axioms kbcV2FactSha256Tag_rejects_tampered_digest
#print axioms kbcV2FactSha256Tag_rejects_short_tag
#print axioms kbcV2FactSha256Tag_rejects_bad_hex
#print axioms kbcV2FactSha256Tag_rejects_missing_colon
#print axioms kbcV2FactSha256Tag_accepts_valid_sealed
#print axioms kbcV2FactDominance_exact
#print axioms kbcV2FactDominance_rejects_unreachable
#print axioms kbcV2FactDominance_rejects_non_dominating_def
#print axioms kbcV2FactDominance_rejects_oob_bb
#print axioms kbcV2FactDominance_ssa_def_self_valid
#print axioms kbcV2FactDominance_mem_entry_valid
#print axioms kbcV2FactAuthorizesFpRelax_always_zero
#print axioms kbcV2FiniteFloat_never_fast_fp
#print axioms kbcV2FiniteFloat_never_contract
#print axioms kbcV2ErrorBoundUlp_never_contract
#print axioms kbcV2NonZero_excludes_zero
#print axioms kbcV2NonZero_rejects_zero_crossing
#print axioms kbcV2NonZero_rejects_inverted
#print axioms kbcV2NonZero_const_sound
#print axioms kbcV2Nsw_requires_bounded_signed
#print axioms kbcV2Nsw_rejects_wrap
#print axioms kbcV2Nsw_smallInt48_add_no_i64_overflow
#print axioms kbcV2FiniteFloat_rejects_nan_inf_f64
#print axioms kbcV2FiniteFloat_rejects_nan_inf_f32
#print axioms kbcV2FiniteFloat_rejects_unguarded
#print axioms kbcV2FiniteFloat_accepts_subnormal_and_zero
#print axioms kbcV2FiniteFloat_accepts_itofp
#print axioms kbcV2MemFactInvalidated_exact
#print axioms kbcV2MemFactInvalidated_ssa_unaffected
#print axioms kbcV2MemFactInvalidated_drops_same_region
#print axioms kbcV2MemFactInvalidated_drops_unknown_write
#print axioms kbcV2MemFactInvalidated_drops_unproved_disjoint
#print axioms kbcV2MemFactInvalidated_preserves_proved_disjoint
#print axioms kbcV2MemFactInvalidated_noop_on_read
#print axioms targetX64Bitmanip_exact
#print axioms targetX64Bitmanip_popcnt_independent_of_bmi1_lzcnt
#print axioms targetX64Bitmanip_lzcnt_independent_of_popcnt_bmi1
#print axioms targetX64Bitmanip_bmi1_independent_of_popcnt_lzcnt
#print axioms targetX64Bitmanip_x64_v1_all_disabled
#print axioms targetX64Bitmanip_x64_v2_only_popcnt
#print axioms targetX64Bitmanip_x64_v3_all_enabled
#print axioms targetFeatBits_def296_pairwise_disjoint
#print axioms targetFeatBits_def296_all_nonzero
#print axioms targetFmaSingleRound_exact
#print axioms targetFmaSingleRound_x64_no_hw_rejects_f64
#print axioms targetFmaSingleRound_x64_hw_accepts_f64
#print axioms targetFmaSingleRound_wasm_always_rejects
#print axioms targetFmaSingleRound_a64_requires_hw_fma
#print axioms targetFpContractAllowed_exact
#print axioms targetFpContract_strictFma_never_contracts
#print axioms targetFpContract_finiteOnly_never_contracts
#print axioms targetFpContract_errorBound_never_contracts
#print axioms targetFpContract_requires_hw_fma
#print axioms targetFpContract_contractAllowed_with_hw_true
#print axioms targetCapsLoweringPath_exact
#print axioms targetCapsLoweringPath_native_priority
#print axioms targetCapsLoweringPath_legalize_fallback
#print axioms targetCapsLoweringPath_rejects_unlowerable
#print axioms targetCapTier_exact
#print axioms targetCapTier_monotone
#print axioms targetCapTier_v128_requires_16b
#print axioms targetCapTier_v256_requires_32b
#print axioms osrFrameWriteback_exact
#print axioms osrFrameWriteback_skips_unmodified
#print axioms osrFrameWriteback_skips_unwritten_allow_unb
#print axioms osrFrameWriteback_skips_zero_trip_iter_target
#print axioms osrFrameWriteback_commits_written_var
#print axioms osrFrameWriteback_zero_trip_preserves_iter_binding
#print axioms osrFrameWriteback_unmodified_preserves_entry
#print axioms osrFrameWriteback_unwritten_unbound_preserves_entry
#print axioms osrFrameWriteback_all_four_kinds_commit
#print axioms jitDeoptRollback_exact
#print axioms jitDeoptRollback_rejects_passed_guard
#print axioms jitDeoptRollback_rejects_postmut
#print axioms jitDeoptRollback_rejects_post_io
#print axioms jitDeoptRollback_rejects_rc_leak
#print axioms jitDeoptRollback_zero_observable_leak
#print axioms jitDeoptRollback_postmut_counterexample
#print axioms jitDeoptRollback_postio_counterexample
#print axioms jitIntOverflowDeopt_exact
#print axioms jitIntOverflowDeopt_i64_ovf_always_deopts
#print axioms jitIntOverflowDeopt_big_small48_deopts
#print axioms jitIntOverflowDeopt_small48_boxes
#print axioms jitIntOverflowDeopt_unboxed_stays_i64
#print axioms jitI64AddNoOverflow_exact
#print axioms jitI64AddNoOverflow_rejects_i64Max_plus_1
#print axioms jitI64AddNoOverflow_rejects_i64Min_minus_1
#print axioms jitI64AddNoOverflow_zero_always_safe
#print axioms jitI64AddNoOverflow_symmetric
#print axioms jitSmallInt48_exact_boundaries
#print axioms jitIntNeg_i64Min_overflows_to_pyint
#print axioms osrIntListAccum_no_i64_overflow
#print axioms osrRangeLenBce_elem_safe
#print axioms osrRangeLenBce_first_iter_safe
#print axioms osrRangeLenBce_rejects_mutated_len
#print axioms osrRangeLenBce_rejects_neg_start
#print axioms osrRangeLenBce_rejects_zero_step
#print axioms osrRangeLenBce_rejects_neg_step
#print axioms osrRangeLenBce_rejects_stop_gt_len
#print axioms osrRangeLenBce_rejects_overflow_stop
#print axioms osrRangeLenBce_rejects_overflow_step
#print axioms osrRangeLenBce_monotone_len
#print axioms osrRangeLenBce_range_len_canonical
#print axioms osrFloatListStoreSafe_exact
#print axioms osrFloatListStore_rejects_mixed_list
#print axioms osrFloatListStore_rejects_raw_nan
#print axioms osrFloatListStore_rejects_oob
#print axioms osrFloatListStore_rejects_multithread
#print axioms osrFloatListStore_canonNan_preserves_float_tag
#print axioms jitPyMinMaxSelect_exact
#print axioms jitPyMinMax_nan_left_bias
#print axioms jitPyMinMax_zero_eq_left_bias
#print axioms jitPyMinMax_strict_order_selects_rhs
#print axioms oopBorrowLocalRc_exact
#print axioms oopBorrowLocalRc_rejects_cells
#print axioms oopBorrowLocalRc_rejects_unmaterialized_store
#print axioms oopBorrowLocalRc_rejects_unmaterialized_escape
#print axioms oopBorrowLoad_zero_rc_delta
#print axioms oopMaterializeOverwrite_preserves_live_rc
#print axioms oopUnmaterializedOverwrite_uaf_counterexample
#print axioms osrInstMethodArg_exact
#print axioms osrInstMethodArg_rejects_missing_guard
#print axioms dictProbeNextSlot_exact
#print axioms dictProbeIter_step_eq
#print axioms dictProbeIter_in_bounds
#print axioms dictProbeIter_injective_on_period
#print axioms dictProbeIter_surjective
#print axioms dictProbe_terminates_with_empty_slot
#print axioms dictResizeNextCap_exact
#print axioms dictResizeNextCap_leaves_empty_slot
#print axioms dictResizeNextCap_preserves_pow2
#print axioms dictInsertOrderPreserved_exact
#print axioms dictInsertOrder_rejects_existing_pos_change
#print axioms dictInsertOrder_rejects_new_non_tail
#print axioms dictRehash_preserves_live_keys_exact
#print axioms dictRehash_key_membership_bijection
#print axioms dictRehash_preserves_live_count
#print axioms dictInsert_fresh_appends_key_tail
#print axioms dictUpdate_existing_preserves_order
#print axioms sliceClampBound_exact
#print axioms sliceClampBound_pos_none_defaults
#print axioms sliceClampBound_neg_none_defaults
#print axioms sliceClampBound_pos_neg_wrap
#print axioms sliceClampBound_pos_underflow_zero
#print axioms sliceClampBound_pos_overflow_n
#print axioms sliceClampBound_neg_underflow_neg1
#print axioms sliceClampBound_neg_overflow_n_minus_1
#print axioms sliceResultLen_exact
#print axioms sliceResultSpan_rejects_zero_step
#print axioms sliceElemCount_step1_exact
#print axioms sliceElemCount_neg1_exact
#print axioms sliceElemAt_pos_in_bounds
#print axioms sliceElemAt_neg_in_bounds
#print axioms sliceElemAt_pos_strictly_increasing
#print axioms sliceElemAt_neg_strictly_decreasing
#print axioms sliceElemCount_le_len
#print axioms utf8LeadSeqLen_exact
#print axioms utf8LeadSeqLen_strict_progress
#print axioms utf8CharCount_le_byteLen
#print axioms utf8CharCount_ascii_eq_byteLen
#print axioms utf8CharSliceBounds_exact
#print axioms utf8CharSliceBounds_rejects_invalid
#print axioms utf8CharSliceBounds_subslice_len_le
#print axioms jsonCycleGuard_exact
#print axioms jsonCycleGuard_rejects_revisited
#print axioms jsonCycleGuard_rejects_depth_at_total
#print axioms jsonCycleGuard_remaining_budget_strictly_decreases
#print axioms jsonCycleGuard_push_preserves_nodup
#print axioms jsonCycleGuard_self_and_mutual_cycle_rejected
#print axioms jsonCycleGuard_nodup_length_le_bound
#print axioms excUnwindDepthStep_exact
#print axioms excUnwindDepthStep_rejects_underflow
#print axioms excUnwindDepthStep_rejects_overflow
#print axioms excUnwindDepthStep_rejects_unclean_return
#print axioms excTrace_step_preserves_bounds
#print axioms excTrace_matched_try_conserves_depth
#print axioms excTrace_matched_with_conserves_depth
#print axioms excTableRangeMatch_exact
#print axioms excTableRangeMatch_rejects_pc_oob
#print axioms excTableRangeMatch_rejects_bad_handler
#print axioms excTableRangeMatch_rejects_sp_underflow
#print axioms excUnwindSp_exact_pops
#print axioms genStateTransition_exact
#print axioms genStateTransition_rejects_double_resume
#print axioms genStateTransition_rejects_reentrant_send_throw_close
#print axioms genStateTransition_rejects_created_send_non_none
#print axioms genStateTransition_created_close_immediate
#print axioms genStateTransition_yield_and_resume
#print axioms genStateTransition_non_running_rejects_yield_return
#print axioms genRunClosed_absorbing
#print axioms gcRootSetPreserved_exact
#print axioms gcRootSetPreserved_rejects_unpinned_frame
#print axioms gcRootSetPreserved_rejects_non_immortal_const
#print axioms gcRootSetPreserved_rejects_unpinned_libkova
#print axioms gcRootSetPreserved_rejects_fact_heap_ref
#print axioms kbcV2Facts_zero_gc_root_interference
#print axioms libkovaPinLifecycle_exact
#print axioms libkovaPin_wx_mutual_exclusion
#print axioms libkovaPin_rejects_wx_violation
#print axioms libkovaPin_rejects_unflushed_icache
#print axioms libkovaPin_rejects_empty_code
#print axioms libkovaPin_rejects_bad_abi
#print axioms gcTrialDelSound_exact
#print axioms gcTrialDel_never_collects_live_refs
#print axioms gcTrialDel_never_collects_ext_reachable
#print axioms gcTrialDel_never_collects_immortal
#print axioms gcTrialDel_never_collects_pinned_root
#print axioms rcTransferBalance_exact
#print axioms rcTransferBalance_rejects_mismatched_deltas
#print axioms rcTransferSeq_conserves_balance
#print axioms nanboxCanonF64Hi16_exact
#print axioms nanboxCanonF64Hi16_always_float_tag
#print axioms nanboxCanonF64Hi16_idempotent
#print axioms nanboxCanonF64Hi16_bijective_on_floats
#print axioms nanboxCanonF64Hi16_maps_all_tagged_to_qnan
#print axioms nanboxCanonF64Hi16_disjoint_from_tags
#print axioms nanboxPtr48Valid_exact
#print axioms nanboxPtr48Valid_rejects_null
#print axioms nanboxPtr48Valid_rejects_unaligned
#print axioms nanboxPtr48Valid_rejects_high_bits
#print axioms nanboxPtr48Valid_roundtrip_pack_unpack
#print axioms nanboxPtr48Valid_injective
#print axioms nanboxSpecialKind_exact
#print axioms nanboxSpecialKind_bijective_on_valid
#print axioms nanboxSpecialKind_surjective_on_0_to_4
#print axioms nanboxSpecialKind_rejects_reserved
#print axioms jitI64SubNoOverflow_exact
#print axioms jitI64SubNoOverflow_rejects_i64Min_minus_1
#print axioms jitI64SubNoOverflow_rejects_i64Max_minus_neg1
#print axioms jitI64SubNoOverflow_zero_always_safe
#print axioms jitI64SubNoOverflow_self_always_safe
#print axioms jitI64SubNoOverflow_bounds_diff
#print axioms jitI64MulBoundSafe_exact
#print axioms jitI64MulBoundSafe_no_i64_overflow
#print axioms jitI64MulBoundSafe_symmetric
#print axioms jitI64MulBoundSafe_rejects_i32Min
#print axioms jitI64MulBoundSafe_smallInt_half_closed
#print axioms jitPyFloordivSafe_exact
#print axioms jitPyFloordivSafe_rejects_zero_div
#print axioms jitPyFloordivSafe_deopts_i64Min_neg1
#print axioms jitPyFloordivSafe_zero_priority_over_min
#print axioms jitPyFloordiv_exact_euclidean
#print axioms jitF64FastpathOk_exact
#print axioms jitF64FastpathOk_rejects_nonfinite
#print axioms jitF64FastpathOk_rejects_div_zero
#print axioms jitF64FastpathOk_rejects_neg_sqrt
#print axioms jitF64FastpathOk_accepts_finite_add_mul
#print axioms smallIntArithClosed_exact
#print axioms smallIntArithClosed_half_range_add_always_closed
#print axioms smallIntArithClosed_half_range_sub_always_closed
#print axioms smallIntArithClosed_rejects_max_plus_1
#print axioms smallIntArithClosed_rejects_min_minus_1
#print axioms jtyLatticeJoin_exact
#print axioms jtyLatticeJoin_comm
#print axioms jtyLatticeJoin_assoc
#print axioms jtyLatticeJoin_idem
#print axioms jtyLatticeJoin_bot_identity
#print axioms jtyLatticeJoin_top_absorbing
#print axioms jtyLatticeLeq_exact
#print axioms jtyLatticeLeq_iff_join
#print axioms jtyLatticeLeq_refl
#print axioms jtyLatticeLeq_antisym
#print axioms jtyLatticeLeq_trans
#print axioms jtyLatticeJoin_monotone
#print axioms jtyLatticeJoin_lub
#print axioms jtyLatticeRank_strict_progress
#print axioms jitGuardElimSound_exact
#print axioms jitGuardElimSound_rejects_non_dom
#print axioms jitGuardElimSound_rejects_redefined
#print axioms jitGuardElimSound_rejects_side_effect
#print axioms jitGuardElimSound_rejects_bot_or_top_dom
#print axioms jitGuardElimSound_rejects_int_vs_float_mismatch
#print axioms jitGuardElimSound_preserves_safety
#print axioms osrDeoptFrameMap_exact
#print axioms osrDeoptFrameMap_rejects_live_gt_locals
#print axioms osrDeoptFrameMap_rejects_unmapped
#print axioms osrDeoptFrameMap_rejects_dup_slot
#print axioms osrDeoptFrameMap_rejects_pc_oob
#print axioms applyDeoptMap_preserves_unmentioned
#print axioms osrDeoptFrameMap_bijective_writeback
#print axioms jitPicStateNext_exact
#print axioms jitPicStateNext_monotone
#print axioms jitPicStateNext_mega_absorbing
#print axioms jitPicStateNext_hit_preserves_settled
#print axioms jitPicRun_monotone
#print axioms jitPicRun_mega_absorbing
#print axioms jitPicStateNext_strict_promotions_bounded
#print axioms jitDepVersionValid_exact
#print axioms jitDepVersionValid_rejects_stale_ver
#print axioms jitDepVersionValid_rejects_bad_kind
#print axioms jitDepVersionValid_rejects_unlocked_mt
#print axioms osrLoopBackedgeSafe_exact
#print axioms osrLoopBackedgeSafe_rejects_cold_loop
#print axioms osrLoopBackedgeSafe_rejects_blacklisted
#print axioms osrLoopBackedgeSafe_rejects_active_exc
#print axioms jitSpeculativeNarrow_exact
#print axioms jitSpeculativeNarrow_rejects_unguarded
#print axioms jitSpeculativeNarrow_rejects_postmut
#print axioms jitSpeculativeNarrow_rejects_non_top_source
#print axioms lockHeldCallAllowed_exact
#print axioms lockHeldCallAllowed_unlocked_permissive
#print axioms lockHeldCallAllowed_rejects_reentrant_under_lock
#print axioms lockHeldCallAllowed_rejects_gc_sp_under_lock
#print axioms lockHeldCallAllowed_rejects_raise_under_lock
#print axioms lockHeldCallAllowed_rejects_high_color_under_lock
#print axioms lockHeldCallAllowed_monotone_in_depth
#print axioms lockDepthStep_exact
#print axioms lockDepthStep_rejects_double_unlock
#print axioms lockDepthStep_rejects_overflow
#print axioms lockDepthStep_rejects_leaked_lock_on_exit
#print axioms lockDepthStep_acq_rel_roundtrip
#print axioms lockDepthTrace_balanced_exits_clean
#print axioms rtMemBoundsOk_exact
#print axioms rtMemBoundsOk_rejects_null_ptr
#print axioms rtMemBoundsOk_rejects_neg_off
#print axioms rtMemBoundsOk_rejects_overflow_span
#print axioms rtMemBoundsOk_elem_in_bounds
#print axioms rtMemBoundsOk_subslice_preserved
#print axioms rtTlsPoolDepthStep_exact
#print axioms rtTlsPoolDepthStep_push_pop_roundtrip
#print axioms rtTlsPoolDepthStep_rejects_full_push
#print axioms rtTlsPoolDepthStep_rejects_empty_pop
#print axioms rtTlsPoolTrace_stays_bounded
#print axioms biasedRcOwnerStep_exact
#print axioms biasedRcOwnerStep_immortal_never_mutates
#print axioms biasedRcOwnerStep_non_owner_always_atomic
#print axioms biasedRcOwnerStep_merged_always_atomic
#print axioms biasedRcOwnerStep_local_fast_unique_owner
#print axioms gcTricolorEdgeOk_exact
#print axioms gcTricolorEdgeOk_forbids_unbarriered_black_to_white
#print axioms gcTricolorEdgeOk_barrier_restores_invariant
#print axioms gcTricolorEdgeOk_gray_or_white_src_always_safe
#print axioms qsbrEpochAdvanceSafe_exact
#print axioms qsbrEpochAdvanceSafe_rejects_held_lock
#print axioms qsbrEpochAdvanceSafe_rejects_active_old_reader
#print axioms qsbrEpochAdvanceSafe_rejects_future_retire
#print axioms qsbrEpochAdvanceSafe_no_active_reader_unlocked_safe
#print axioms weakrefInvalidateBeforeFree_exact
#print axioms weakrefInvalidateBeforeFree_rejects_dangling_weakref
#print axioms weakrefInvalidateBeforeFree_rejects_live_rc
#print axioms weakrefInvalidateBeforeFree_cleared_zero_rc_safe
#print axioms bcStackDepthStep_exact
#print axioms bcStackDepthStep_rejects_underflow
#print axioms bcStackDepthStep_rejects_overflow
#print axioms bcStackDepthStep_preserves_bounds
#print axioms bcStackTrace_valid_bounded
#print axioms bcCellFastDisjoint_exact
#print axioms bcCellFastDisjoint_rejects_p0_10_violation
#print axioms bcCellFastDisjoint_allows_deref_on_cell
#print axioms bcTableIdxBounds_exact
#print axioms bcTableIdxBounds_rejects_neg
#print axioms bcTableIdxBounds_rejects_oob
#print axioms bcTableIdxBounds_empty_table_always_rejects
#print axioms ssaUseDomDefOk_exact
#print axioms ssaUseDomDefOk_rejects_undef_bb
#print axioms ssaUseDomDefOk_rejects_same_bb_use_before_def
#print axioms ssaUseDomDefOk_rejects_same_bb_self_use
#print axioms ssaUseDomDefOk_rejects_non_dominating_cross_bb
#print axioms ssaUseDomDefOk_accepts_dominating_cross_bb
#print axioms kbcV2FactJoinOk_exact
#print axioms kbcV2FactJoinOk_rejects_missing_branch
#print axioms kbcV2FactJoinOk_rejects_inverted_interval
#print axioms kbcV2FactJoinHull_overapprox_left
#print axioms kbcV2FactJoinHull_overapprox_right
#print axioms kbcV2FactJoinHull_nonempty
#print axioms kbcV2FactJoinHull_comm
#print axioms kbcV2FactRebindOk_exact
#print axioms kbcV2FactRebindOk_rejects_neg_ssa
#print axioms kbcV2FactRebindOk_rejects_broken_dom
#print axioms kbcV2FactRebindOk_rejects_stale_mem_ver
#print axioms kbcV2FactStripPreserve_exact
#print axioms kbcV2FactStripPreserve_stripped_flags_valid_v1
#print axioms kbcV2FactStripPreserve_rejects_code_drift
#print axioms kbcV2FactStripPreserve_rejects_data_drift
#print axioms kbcV2FactStripPreserve_rejects_orphan_reloc_ext
#print axioms jitIrCfgEdgeOk_exact
#print axioms jitIrCfgEdgeOk_rejects_oob_bb
#print axioms jitIrCfgEdgeOk_rejects_arity_mismatch
#print axioms jitIrCfgEdgeOk_zero_param_edge_valid
#print axioms c3HeadValid_exact
#print axioms c3HeadValid_rejects_tail
#print axioms c3HeadValid_rejects_duplicate
#print axioms c3HeadValid_bounded
#print axioms c3MergeStepOk_exact
#print axioms c3MergeStepOk_complete_at_zero
#print axioms c3MergeStepOk_rejects_inconsistent
#print axioms c3MergeStepOk_progress_decreases_measure
#print axioms descrLookupSlot_exact
#print axioms descrLookupSlot_data_overrides_dict
#print axioms descrLookupSlot_dict_overrides_nondata
#print axioms descrLookupSlot_nondata_overrides_cls
#print axioms descrLookupSlot_missing_attr_zero
#print axioms descrSetattrRoute_exact
#print axioms descrSetattrRoute_readonly_blocks_dict_write
#print axioms descrSetattrRoute_no_dict_no_slot_rejects
#print axioms excSubclassMatch_exact
#print axioms excSubclassMatch_refl
#print axioms excSubclassMatch_base_catches_all
#print axioms excSubclassMatch_exception_never_catches_base_only
#print axioms excHandlerStackStep_exact
#print axioms excHandlerStackStep_push_pop_roundtrip
#print axioms excHandlerStackStep_rejects_underflow
#print axioms excHandlerStackStep_rejects_overflow
#print axioms superMroStartIdx_exact
#print axioms superMroStartIdx_strictly_advances
#print axioms superMroStartIdx_rejects_last_mro_entry
#print axioms slotsLayoutSize_exact
#print axioms slotsLayoutSize_monotone
#print axioms slotsLayoutSize_ge_explicit_slots
#print axioms kwargBindPlan_exact
#print axioms kwargBindPlan_rejects_excess_without_varargs
#print axioms kwargBindPlan_varargs_spills_excess
#print axioms coroAwaitStateNext_exact
#print axioms coroAwaitStateNext_rejects_reentrant_send
#print axioms coroAwaitStateNext_rejects_close_while_running
#print axioms coroAwaitStateNext_closed_rejects_send
#print axioms coroAwaitStateNext_closed_close_absorbing
#print axioms coroAwaitStateNext_send_yield_roundtrip
#print axioms contextExitSuppress_exact
#print axioms contextExitSuppress_no_exc_never_suppresses
#print axioms contextExitSuppress_falsy_exit_reraises
#print axioms importLevelResolve_exact
#print axioms importLevelResolve_rejects_beyond_toplevel
#print axioms importLevelResolve_bounded
#print axioms importLevelResolve_dot_same_pkg
#print axioms bigintLimbAdd_conserves
#print axioms bigintLimbAdd_comm
#print axioms bigintLimbAdd_zero_right
#print axioms bigintLimbAdd_max_limbs_carry_one
#print axioms bigintLimbSub_conserves
#print axioms bigintLimbSub_self_zero
#print axioms bigintLimbSub_zero_minus_one_borrows
#print axioms bigintLimbAdd_sub_inverse
#print axioms bigintShiftGuard_exact
#print axioms bigintShiftGuard_rejects_negative
#print axioms bigintShiftGuard_rejects_overflow
#print axioms smallintLshiftSafe_exact
#print axioms smallintLshiftSafe_fits_smallint48
#print axioms smallintLshiftSafe_rejects_large_shift
#print axioms pyDivmodSignFixup_exact
#print axioms pyDivmodSignFixup_zero_rem_never_adjusts
#print axioms pyDivmodSignFixup_same_sign_never_adjusts
#print axioms pyDivmodSignFixup_restores_python_range
#print axioms jitOsrSlotTagOk_exact
#print axioms jitOsrSlotTagOk_rejects_oob
#print axioms jitOsrSlotTagOk_rejects_tag_mismatch
#print axioms jitGuardChainBudget_exact
#print axioms jitGuardChainBudget_rejects_guard_overflow
#print axioms jitGuardChainBudget_rejects_deopt_thrash
#print axioms jitGuardChainBudget_monotone_deopts
#print axioms gcFinalizerStateNext_exact
#print axioms gcFinalizerStateNext_resurrected_never_refinalizes
#print axioms gcFinalizerStateNext_dead_absorbing
#print axioms gcFinalizerStateNext_rejects_double_finalize
#print axioms gcGenPromoteIdx_exact
#print axioms gcGenPromoteIdx_monotone_survivor
#print axioms gcGenPromoteIdx_gen2_absorbing
#print axioms capiRefcntStealDelta_exact
#print axioms capiRefcntStealDelta_null_never_decrefs
#print axioms capiRefcntStealDelta_borrow_never_decrefs
#print axioms capiMallocSizeSafe_exact
#print axioms capiMallocSizeSafe_rejects_negative
#print axioms capiMallocSizeSafe_rejects_exceed
#print axioms capiMallocSizeSafe_zero_valid
#print axioms capiCallocSizeSafe_exact
#print axioms capiCallocSizeSafe_no_overflow
#print axioms capiCallocSizeSafe_rejects_neg_nmemb
#print axioms capiCallocSizeSafe_rejects_neg_sz
#print axioms capiCallocSizeSafe_zero_count_valid
#print axioms capiTypeAllocSizeSafe_exact
#print axioms capiTypeAllocSizeSafe_no_overflow
#print axioms capiTypeAllocSizeSafe_rejects_neg_nitems
#print axioms capiNullPtrAction_null_noop
#print axioms capiNullPtrAction_exact
#print axioms capiBufRelease_idempotent
#print axioms capiBufRelease_null_view_noop
#print axioms capiExcTokClamp_bounded
#print axioms capiExcTokClamp_idempotent
#print axioms capiErrClear_resets
#print axioms capiInitExSigs_exact
#print axioms capiGilRelease_nogil_zero
#print axioms capiUnboxKindRoute_exact
#print axioms capiUnboxKindRoute_null_rejects
#print axioms capiUnboxKindRoute_int_forbids_float
#print axioms capiUnboxKindRoute_float_accepts_int_and_bool

-- =========================================================================
-- Tier-1 Proof Coverage Wave 2: VM, JIT & Runtime Boundary Kernels
-- (`abi/wave2_vm_rt_spec.taut`, 15 ABI kernels, 115 theorems, 0 sorry)
-- =========================================================================

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_vm_stack_subscr_sp`. -/
def vmStackSubscrSp (spIn popN pushN hasErr : Int) : Int :=
  if hasErr == 1 || spIn < popN then spIn else spIn - popN + pushN

theorem vmStackSubscrSp_exact (spIn popN pushN hasErr : Int) :
    ((hasErr = 1 ∨ spIn < popN) → vmStackSubscrSp spIn popN pushN hasErr = spIn) ∧
    (hasErr ≠ 1 ∧ spIn ≥ popN → vmStackSubscrSp spIn popN pushN hasErr = spIn - popN + pushN) := by
  unfold vmStackSubscrSp
  by_cases h1 : hasErr = 1 <;> by_cases h2 : spIn < popN <;> simp [h1, h2] <;> omega

theorem vmStackSubscrSp_nonneg (spIn popN pushN hasErr : Int)
    (hsp : 0 ≤ spIn) (_hpop : 0 ≤ popN) (hpush : 0 ≤ pushN) :
    0 ≤ vmStackSubscrSp spIn popN pushN hasErr := by
  unfold vmStackSubscrSp
  by_cases h1 : hasErr = 1 <;> by_cases h2 : spIn < popN <;> simp [h1, h2] <;> omega

theorem vmStackSubscrSp_err_preserves (spIn popN pushN : Int) :
    vmStackSubscrSp spIn popN pushN 1 = spIn := by
  simp [vmStackSubscrSp]

theorem vmStackSubscrSp_underflow_preserves (spIn popN pushN hasErr : Int) (h : spIn < popN) :
    vmStackSubscrSp spIn popN pushN hasErr = spIn := by
  unfold vmStackSubscrSp; by_cases h1 : hasErr = 1 <;> simp [h1, h]

theorem vmStackSubscrSp_load_subscr_decrements (spIn : Int) (h : 2 ≤ spIn) :
    vmStackSubscrSp spIn 2 1 0 = spIn - 1 := by
  have hx := (vmStackSubscrSp_exact spIn 2 1 0).2 ⟨by omega, by omega⟩; omega

theorem vmStackSubscrSp_store_subscr_drops_three (spIn : Int) (h : 3 ≤ spIn) :
    vmStackSubscrSp spIn 3 0 0 = spIn - 3 := by
  have hx := (vmStackSubscrSp_exact spIn 3 0 0).2 ⟨by omega, by omega⟩; omega

theorem vmStackSubscrSp_upper_bound (spIn popN pushN hasErr : Int)
    (hsp : spIn ≤ 1048576) (hpop : 0 ≤ popN) (hpush : pushN ≤ 8) :
    vmStackSubscrSp spIn popN pushN hasErr ≤ 1048584 := by
  unfold vmStackSubscrSp
  by_cases h1 : hasErr = 1 <;> by_cases h2 : spIn < popN <;> simp [h1, h2] <;> omega

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_vm_stack_grow_cap`. -/
def vmStackGrowCap (curCap maxCap : Int) : Int :=
  if curCap == 0 then 16
  else if curCap * 2 > maxCap then maxCap
  else if curCap * 2 < 16 then 16
  else curCap * 2

theorem vmStackGrowCap_exact (curCap maxCap : Int) (hm : 16 ≤ maxCap) :
    16 ≤ vmStackGrowCap curCap maxCap ∧ vmStackGrowCap curCap maxCap ≤ maxCap := by
  unfold vmStackGrowCap
  by_cases h0 : curCap = 0 <;> by_cases h1 : curCap * 2 > maxCap <;> by_cases h2 : curCap * 2 < 16 <;>
    simp [h0, h1, h2] <;> omega

theorem vmStackGrowCap_ge_cur (curCap maxCap : Int) (hc : 0 ≤ curCap) (hle : curCap ≤ maxCap) (_hm : 16 ≤ maxCap) :
    curCap ≤ vmStackGrowCap curCap maxCap := by
  unfold vmStackGrowCap
  by_cases h0 : curCap = 0 <;> by_cases h1 : curCap * 2 > maxCap <;> by_cases h2 : curCap * 2 < 16 <;>
    simp [h0, h1, h2] <;> omega

theorem vmStackGrowCap_zero_min16 (maxCap : Int) :
    vmStackGrowCap 0 maxCap = 16 := by
  simp [vmStackGrowCap]

theorem vmStackGrowCap_strict_growth (curCap maxCap : Int)
    (hc : 0 ≤ curCap) (hlt : curCap < maxCap) (_hm : 16 ≤ maxCap) :
    curCap < vmStackGrowCap curCap maxCap := by
  unfold vmStackGrowCap
  by_cases h0 : curCap = 0 <;> by_cases h1 : curCap * 2 > maxCap <;> by_cases h2 : curCap * 2 < 16 <;>
    simp [h0, h1, h2] <;> omega

theorem vmStackGrowCap_saturates_at_max (maxCap : Int) (hm : 16 ≤ maxCap) :
    vmStackGrowCap maxCap maxCap = maxCap := by
  unfold vmStackGrowCap
  have h0 : maxCap ≠ 0 := by omega
  have h1 : maxCap * 2 > maxCap := by omega
  simp [h0, h1]

theorem vmStackGrowCap_monotone (c1 c2 maxCap : Int) (h12 : c1 ≤ c2) (hc1 : 0 ≤ c1) (hm : 16 ≤ maxCap) :
    vmStackGrowCap c1 maxCap ≤ vmStackGrowCap c2 maxCap := by
  unfold vmStackGrowCap
  by_cases a0 : c1 = 0 <;> by_cases a1 : c1 * 2 > maxCap <;> by_cases a2 : c1 * 2 < 16 <;>
    by_cases b0 : c2 = 0 <;> by_cases b1 : c2 * 2 > maxCap <;> by_cases b2 : c2 * 2 < 16 <;>
    simp [a0, a1, a2, b0, b1, b2] <;> omega

theorem vmStackGrowCap_doubles_in_range (curCap maxCap : Int)
    (hlo : 8 ≤ curCap) (hhi : curCap * 2 ≤ maxCap) :
    vmStackGrowCap curCap maxCap = curCap * 2 := by
  unfold vmStackGrowCap
  have h0 : curCap ≠ 0 := by omega
  have h1 : ¬ curCap * 2 > maxCap := by omega
  have h2 : ¬ curCap * 2 < 16 := by omega
  simp [h0, h1, h2]

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_vm_unpack_ex_valid`. -/
def vmUnpackExValid (n before after : Int) : Nat :=
  if 0 ≤ n && 0 ≤ before && 0 ≤ after && before + after ≤ n then 1 else 0

theorem vmUnpackExValid_exact (n before after : Int) :
    vmUnpackExValid n before after = 1 ↔ 0 ≤ n ∧ 0 ≤ before ∧ 0 ≤ after ∧ before + after ≤ n := by
  unfold vmUnpackExValid
  by_cases h1 : 0 ≤ n <;> by_cases h2 : 0 ≤ before <;> by_cases h3 : 0 ≤ after <;>
    by_cases h4 : before + after ≤ n <;> simp [h1, h2, h3, h4]

theorem vmUnpackExValid_rejects_neg_before (n before after : Int) (h : before < 0) :
    vmUnpackExValid n before after = 0 := by
  unfold vmUnpackExValid; split <;> simp_all <;> omega

theorem vmUnpackExValid_rejects_neg_after (n before after : Int) (h : after < 0) :
    vmUnpackExValid n before after = 0 := by
  unfold vmUnpackExValid; split <;> simp_all <;> omega

theorem vmUnpackExValid_rejects_short_seq (n before after : Int) (h : n < before + after) :
    vmUnpackExValid n before after = 0 := by
  unfold vmUnpackExValid; split <;> simp_all <;> omega

theorem vmUnpackExValid_star_len_nonneg (n before after : Int)
    (hok : vmUnpackExValid n before after = 1) :
    0 ≤ n - before - after := by
  have h := (vmUnpackExValid_exact n before after).1 hok; omega

theorem vmUnpackExValid_partition_conserves (n before after : Int)
    (_hok : vmUnpackExValid n before after = 1) :
    before + (n - before - after) + after = n := by
  omega

theorem vmUnpackExValid_comm_before_after (n before after : Int) :
    vmUnpackExValid n before after = vmUnpackExValid n after before := by
  unfold vmUnpackExValid
  by_cases h1 : 0 ≤ n <;> by_cases h2 : 0 ≤ before <;> by_cases h3 : 0 ≤ after <;>
    by_cases h4 : before + after ≤ n <;> by_cases h5 : after + before ≤ n <;>
    simp [h1, h2, h3, h4, h5] <;> omega

theorem vmUnpackExValid_monotone_n (n1 n2 before after : Int) (h12 : n1 ≤ n2)
    (hok : vmUnpackExValid n1 before after = 1) :
    vmUnpackExValid n2 before after = 1 := by
  have h := (vmUnpackExValid_exact n1 before after).1 hok
  exact (vmUnpackExValid_exact n2 before after).2 ⟨by omega, h.2.1, h.2.2.1, by omega⟩

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_vm_truthy_err_pair_ok`. -/
def vmTruthyErrPairOk (truthy hasErr : Int) : Nat :=
  if truthy == 1 && hasErr == 1 then 0 else 1

theorem vmTruthyErrPairOk_exact (truthy hasErr : Int) :
    vmTruthyErrPairOk truthy hasErr = 1 ↔ ¬ (truthy = 1 ∧ hasErr = 1) := by
  unfold vmTruthyErrPairOk
  by_cases h1 : truthy = 1 <;> by_cases h2 : hasErr = 1 <;> simp [h1, h2]

theorem vmTruthyErrPairOk_rejects_both_true :
    vmTruthyErrPairOk 1 1 = 0 := by
  simp [vmTruthyErrPairOk]

theorem vmTruthyErrPairOk_ok_branch (truthy : Int) :
    vmTruthyErrPairOk truthy 0 = 1 := by
  simp [vmTruthyErrPairOk]

theorem vmTruthyErrPairOk_err_branch :
    vmTruthyErrPairOk 0 1 = 1 := by
  simp [vmTruthyErrPairOk]

theorem vmTruthyErrPairOk_symmetric (a b : Int) :
    vmTruthyErrPairOk a b = vmTruthyErrPairOk b a := by
  unfold vmTruthyErrPairOk
  by_cases h1 : a = 1 <;> by_cases h2 : b = 1 <;> simp [h1, h2]

theorem vmTruthyErrPairOk_binary (truthy hasErr : Int) :
    vmTruthyErrPairOk truthy hasErr = 0 ∨ vmTruthyErrPairOk truthy hasErr = 1 := by
  unfold vmTruthyErrPairOk
  by_cases h1 : truthy = 1 <;> by_cases h2 : hasErr = 1 <;> simp [h1, h2]

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_jit_osr_backedge_promote`. -/
def jitOsrBackedgePromote (count threshold blacklisted : Int) : Nat :=
  if blacklisted == 0 && count ≥ threshold then 1 else 0

theorem jitOsrBackedgePromote_exact (count threshold blacklisted : Int) :
    jitOsrBackedgePromote count threshold blacklisted = 1 ↔
      blacklisted = 0 ∧ threshold ≤ count := by
  unfold jitOsrBackedgePromote
  by_cases h1 : blacklisted = 0 <;> by_cases h2 : threshold ≤ count <;> simp [h1, h2]

theorem jitOsrBackedgePromote_blacklisted_never (count threshold : Int) :
    jitOsrBackedgePromote count threshold 1 = 0 := by
  simp [jitOsrBackedgePromote]

theorem jitOsrBackedgePromote_below_threshold (count threshold blacklisted : Int)
    (hlt : count < threshold) :
    jitOsrBackedgePromote count threshold blacklisted = 0 := by
  unfold jitOsrBackedgePromote; split <;> simp_all <;> omega

theorem jitOsrBackedgePromote_at_threshold (threshold : Int) :
    jitOsrBackedgePromote threshold threshold 0 = 1 := by
  simp [jitOsrBackedgePromote]

theorem jitOsrBackedgePromote_monotone_count (c1 c2 threshold blacklisted : Int)
    (h12 : c1 ≤ c2) (hok : jitOsrBackedgePromote c1 threshold blacklisted = 1) :
    jitOsrBackedgePromote c2 threshold blacklisted = 1 := by
  have h := (jitOsrBackedgePromote_exact c1 threshold blacklisted).1 hok
  exact (jitOsrBackedgePromote_exact c2 threshold blacklisted).2 ⟨h.1, by omega⟩

theorem jitOsrBackedgePromote_antitone_threshold (count t1 t2 blacklisted : Int)
    (h12 : t1 ≤ t2) (hok : jitOsrBackedgePromote count t2 blacklisted = 1) :
    jitOsrBackedgePromote count t1 blacklisted = 1 := by
  have h := (jitOsrBackedgePromote_exact count t2 blacklisted).1 hok
  exact (jitOsrBackedgePromote_exact count t1 blacklisted).2 ⟨h.1, by omega⟩

theorem jitOsrBackedgePromote_zero_count_never (threshold blacklisted : Int) (ht : 1 ≤ threshold) :
    jitOsrBackedgePromote 0 threshold blacklisted = 0 := by
  exact jitOsrBackedgePromote_below_threshold 0 threshold blacklisted (by omega)

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_jit_pic_slot_offset` (`PIC_WAY_STRIDE = 40`). -/
def jitPicSlotOffset (wayIdx maxWays : Int) : Int :=
  if 0 ≤ wayIdx && wayIdx < maxWays then wayIdx * 40 else -1

theorem jitPicSlotOffset_exact (wayIdx maxWays : Int) :
    (0 ≤ wayIdx ∧ wayIdx < maxWays → jitPicSlotOffset wayIdx maxWays = wayIdx * 40) ∧
    (wayIdx < 0 ∨ maxWays ≤ wayIdx → jitPicSlotOffset wayIdx maxWays = -1) := by
  unfold jitPicSlotOffset
  by_cases h1 : 0 ≤ wayIdx <;> by_cases h2 : wayIdx < maxWays <;> simp [h1, h2] <;> omega

theorem jitPicSlotOffset_rejects_neg (wayIdx maxWays : Int) (h : wayIdx < 0) :
    jitPicSlotOffset wayIdx maxWays = -1 := by
  exact (jitPicSlotOffset_exact wayIdx maxWays).2 (Or.inl h)

theorem jitPicSlotOffset_rejects_oob (wayIdx maxWays : Int) (h : maxWays ≤ wayIdx) :
    jitPicSlotOffset wayIdx maxWays = -1 := by
  exact (jitPicSlotOffset_exact wayIdx maxWays).2 (Or.inr h)

theorem jitPicSlotOffset_way0_zero (maxWays : Int) (hm : 1 ≤ maxWays) :
    jitPicSlotOffset 0 maxWays = 0 := by
  have hx := (jitPicSlotOffset_exact 0 maxWays).1 ⟨by omega, by omega⟩; simp [hx]

theorem jitPicSlotOffset_nonneg_when_valid (wayIdx maxWays : Int)
    (hlo : 0 ≤ wayIdx) (hhi : wayIdx < maxWays) :
    0 ≤ jitPicSlotOffset wayIdx maxWays := by
  rw [(jitPicSlotOffset_exact wayIdx maxWays).1 ⟨hlo, hhi⟩]
  omega

theorem jitPicSlotOffset_disjoint_ways (w1 w2 maxWays : Int)
    (h1 : 0 ≤ w1 ∧ w1 < maxWays) (h2 : 0 ≤ w2 ∧ w2 < maxWays) (hne : w1 ≠ w2) :
    jitPicSlotOffset w1 maxWays ≠ jitPicSlotOffset w2 maxWays := by
  rw [(jitPicSlotOffset_exact w1 maxWays).1 h1]
  rw [(jitPicSlotOffset_exact w2 maxWays).1 h2]
  omega

theorem jitPicSlotOffset_aligned (wayIdx maxWays : Int)
    (hlo : 0 ≤ wayIdx) (hhi : wayIdx < maxWays) :
    jitPicSlotOffset wayIdx maxWays % 40 = 0 := by
  rw [(jitPicSlotOffset_exact wayIdx maxWays).1 ⟨hlo, hhi⟩]
  omega

theorem jitPicSlotOffset_upper_bound (wayIdx maxWays : Int) (hm : maxWays ≤ 16) :
    jitPicSlotOffset wayIdx maxWays ≤ 600 := by
  unfold jitPicSlotOffset
  by_cases h1 : 0 ≤ wayIdx <;> by_cases h2 : wayIdx < maxWays <;> simp [h1, h2] <;> omega

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_jit_fact_pos_valid`. -/
def jitFactPosValid (pos dataLen : Int) : Nat :=
  if 0 ≤ pos && pos < dataLen then 1 else 0

theorem jitFactPosValid_exact (pos dataLen : Int) :
    jitFactPosValid pos dataLen = 1 ↔ 0 ≤ pos ∧ pos < dataLen := by
  unfold jitFactPosValid
  by_cases h1 : 0 ≤ pos <;> by_cases h2 : pos < dataLen <;> simp [h1, h2]

theorem jitFactPosValid_rejects_negative (pos dataLen : Int) (h : pos < 0) :
    jitFactPosValid pos dataLen = 0 := by
  unfold jitFactPosValid; split <;> simp_all <;> omega

theorem jitFactPosValid_rejects_empty (pos : Int) :
    jitFactPosValid pos 0 = 0 := by
  unfold jitFactPosValid
  by_cases h : 0 ≤ pos <;> simp [h] <;> omega

theorem jitFactPosValid_rejects_eof (dataLen : Int) :
    jitFactPosValid dataLen dataLen = 0 := by
  simp [jitFactPosValid]

theorem jitFactPosValid_zero_nonempty (dataLen : Int) (h : 1 ≤ dataLen) :
    jitFactPosValid 0 dataLen = 1 := by
  exact (jitFactPosValid_exact 0 dataLen).2 ⟨by omega, by omega⟩

theorem jitFactPosValid_monotone_len (pos len1 len2 : Int) (h12 : len1 ≤ len2)
    (hok : jitFactPosValid pos len1 = 1) :
    jitFactPosValid pos len2 = 1 := by
  have h := (jitFactPosValid_exact pos len1).1 hok
  exact (jitFactPosValid_exact pos len2).2 ⟨h.1, by omega⟩

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_stat_mode_type`. -/
def rtStatModeType (mode : Int) : Int :=
  (mode / 4096) * 4096

theorem rtStatModeType_exact (mode : Int) :
    rtStatModeType mode = (mode / 4096) * 4096 := rfl

theorem rtStatModeType_bounds (mode : Int) (hlo : 0 ≤ mode) (hhi : mode ≤ 65535) :
    0 ≤ rtStatModeType mode ∧ rtStatModeType mode ≤ 61440 := by
  unfold rtStatModeType; omega

theorem rtStatModeType_idempotent (mode : Int) :
    rtStatModeType (rtStatModeType mode) = rtStatModeType mode := by
  unfold rtStatModeType; omega

theorem rtStatModeType_ignores_perm_bits (ft perm : Int) (hp0 : 0 ≤ perm) (hp1 : perm < 4096) :
    rtStatModeType (ft * 4096 + perm) = ft * 4096 := by
  unfold rtStatModeType; omega

theorem rtStatModeType_dir_mode :
    rtStatModeType (16384 + 493) = 16384 := by
  decide

theorem rtStatModeType_reg_mode :
    rtStatModeType (32768 + 420) = 32768 := by
  decide

theorem rtStatModeType_lnk_mode :
    rtStatModeType (40960 + 511) = 40960 := by
  decide

theorem rtStatModeType_multiple_of_4096 (mode : Int) :
    rtStatModeType mode % 4096 = 0 := by
  unfold rtStatModeType; omega

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_bytearray_grow_cap`. -/
def rtBytearrayGrowCap (curCap reqSz maxCap : Int) : Int :=
  if reqSz ≤ curCap then curCap
  else if reqSz > maxCap then maxCap
  else if curCap < 16 then
    if reqSz < 16 then 16 else reqSz
  else if curCap > maxCap / 2 then maxCap
  else if curCap * 2 ≥ reqSz then curCap * 2
  else reqSz

theorem rtBytearrayGrowCap_exact (curCap reqSz maxCap : Int)
    (hc : 0 ≤ curCap) (hr : 0 ≤ reqSz) (hm : 16 ≤ maxCap)
    (hcle : curCap ≤ maxCap) (hrle : reqSz ≤ maxCap) :
    reqSz ≤ rtBytearrayGrowCap curCap reqSz maxCap ∧
    curCap ≤ rtBytearrayGrowCap curCap reqSz maxCap ∧
    rtBytearrayGrowCap curCap reqSz maxCap ≤ maxCap := by
  unfold rtBytearrayGrowCap
  by_cases h1 : reqSz ≤ curCap <;> by_cases h2 : reqSz > maxCap <;>
    by_cases h3 : curCap < 16 <;> by_cases h4 : reqSz < 16 <;>
    by_cases h5 : curCap > maxCap / 2 <;> by_cases h6 : curCap * 2 ≥ reqSz <;>
    simp [h1, h2, h3, h4, h5, h6] <;> omega

theorem rtBytearrayGrowCap_noop_when_fits (curCap reqSz maxCap : Int) (h : reqSz ≤ curCap) :
    rtBytearrayGrowCap curCap reqSz maxCap = curCap := by
  simp [rtBytearrayGrowCap, h]

theorem rtBytearrayGrowCap_clamps_to_max (curCap reqSz maxCap : Int)
    (h1 : curCap < reqSz) (h2 : maxCap < reqSz) :
    rtBytearrayGrowCap curCap reqSz maxCap = maxCap := by
  unfold rtBytearrayGrowCap
  have ha : ¬ reqSz ≤ curCap := by omega
  have hb : reqSz > maxCap := by omega
  simp [ha, hb]

theorem rtBytearrayGrowCap_min16_small_grow (curCap reqSz maxCap : Int)
    (hc : curCap < 16) (hr1 : curCap < reqSz) (hr2 : reqSz < 16) (hm : 16 ≤ maxCap) :
    rtBytearrayGrowCap curCap reqSz maxCap = 16 := by
  unfold rtBytearrayGrowCap
  have h1 : ¬ reqSz ≤ curCap := by omega
  have h2 : ¬ reqSz > maxCap := by omega
  simp [h1, h2, hc, hr2]

theorem rtBytearrayGrowCap_doubles_steady (curCap reqSz maxCap : Int)
    (hlo : 16 ≤ curCap) (hhi : curCap ≤ maxCap / 2)
    (hr1 : curCap < reqSz) (hr2 : reqSz ≤ curCap * 2) :
    rtBytearrayGrowCap curCap reqSz maxCap = curCap * 2 := by
  unfold rtBytearrayGrowCap
  have h1 : ¬ reqSz ≤ curCap := by omega
  have h2 : ¬ reqSz > maxCap := by omega
  have h3 : ¬ curCap < 16 := by omega
  have h5 : ¬ curCap > maxCap / 2 := by omega
  have h6 : curCap * 2 ≥ reqSz := by omega
  simp [h1, h2, h3, h5, h6]

theorem rtBytearrayGrowCap_idempotent_at_cap (curCap reqSz maxCap : Int)
    (hc : 0 ≤ curCap) (hcle : curCap ≤ maxCap) (hr : 0 ≤ reqSz) (hrle : reqSz ≤ maxCap) (hm : 16 ≤ maxCap) :
    let cap1 := rtBytearrayGrowCap curCap reqSz maxCap
    rtBytearrayGrowCap cap1 reqSz maxCap = cap1 := by
  dsimp only
  have h := rtBytearrayGrowCap_exact curCap reqSz maxCap hc hr hm hcle hrle
  exact rtBytearrayGrowCap_noop_when_fits _ reqSz maxCap h.1

theorem rtBytearrayGrowCap_nonneg (curCap reqSz maxCap : Int)
    (hc : 0 ≤ curCap) (hr : 0 ≤ reqSz) (hm : 16 ≤ maxCap) :
    0 ≤ rtBytearrayGrowCap curCap reqSz maxCap := by
  unfold rtBytearrayGrowCap
  by_cases h1 : reqSz ≤ curCap <;> by_cases h2 : reqSz > maxCap <;>
    by_cases h3 : curCap < 16 <;> by_cases h4 : reqSz < 16 <;>
    by_cases h5 : curCap > maxCap / 2 <;> by_cases h6 : curCap * 2 ≥ reqSz <;>
    simp [h1, h2, h3, h4, h5, h6] <;> omega

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_utf8_lead_len`. -/
def rtUtf8LeadLen (b : Int) : Nat :=
  if b < 128 then 1
  else if 194 ≤ b && b ≤ 223 then 2
  else if 224 ≤ b && b ≤ 239 then 3
  else if 240 ≤ b && b ≤ 244 then 4
  else 0

theorem rtUtf8LeadLen_exact (b : Int) :
    (b < 128 → rtUtf8LeadLen b = 1) ∧
    (194 ≤ b ∧ b ≤ 223 → rtUtf8LeadLen b = 2) ∧
    (224 ≤ b ∧ b ≤ 239 → rtUtf8LeadLen b = 3) ∧
    (240 ≤ b ∧ b ≤ 244 → rtUtf8LeadLen b = 4) ∧
    ((128 ≤ b ∧ b ≤ 193) ∨ 245 ≤ b → rtUtf8LeadLen b = 0) := by
  unfold rtUtf8LeadLen
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨h1, h2⟩; split <;> simp_all <;> omega
  · intro ⟨h1, h2⟩; split <;> (try split) <;> simp_all <;> omega
  · intro ⟨h1, h2⟩; split <;> (try split) <;> (try split) <;> simp_all <;> omega
  · intro h; split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem rtUtf8LeadLen_bounds (b : Int) :
    rtUtf8LeadLen b ≤ 4 := by
  unfold rtUtf8LeadLen
  by_cases h1 : b < 128 <;> by_cases h2 : 194 ≤ b ∧ b ≤ 223 <;>
    by_cases h3 : 224 ≤ b ∧ b ≤ 239 <;> by_cases h4 : 240 ≤ b ∧ b ≤ 244 <;>
    simp [h1, h2, h3, h4]

theorem rtUtf8LeadLen_rejects_continuation (b : Int) (hlo : 128 ≤ b) (hhi : b ≤ 191) :
    rtUtf8LeadLen b = 0 := by
  exact (rtUtf8LeadLen_exact b).2.2.2.2 (Or.inl ⟨hlo, by omega⟩)

theorem rtUtf8LeadLen_rejects_overlong_c0_c1 :
    rtUtf8LeadLen 192 = 0 ∧ rtUtf8LeadLen 193 = 0 := by
  decide

theorem rtUtf8LeadLen_rejects_above_max_unicode (b : Int) (h : 245 ≤ b) :
    rtUtf8LeadLen b = 0 := by
  exact (rtUtf8LeadLen_exact b).2.2.2.2 (Or.inr h)

theorem rtUtf8LeadLen_ascii_is_one (b : Int) (hlo : 0 ≤ b) (hhi : b ≤ 127) :
    rtUtf8LeadLen b = 1 := by
  exact (rtUtf8LeadLen_exact b).1 (by omega)

theorem rtUtf8LeadLen_valid_iff_pos (b : Int) (hlo : 0 ≤ b) (hhi : b ≤ 255) :
    rtUtf8LeadLen b > 0 ↔ b < 128 ∨ (194 ≤ b ∧ b ≤ 244) := by
  have h := rtUtf8LeadLen_exact b
  constructor
  · intro hp
    by_cases hc : b < 128 ∨ (194 ≤ b ∧ b ≤ 244)
    · exact hc
    · have h0 : rtUtf8LeadLen b = 0 := h.2.2.2.2 (by omega)
      omega
  · intro hv
    rcases hv with ha | ⟨hb1, hb2⟩
    · rw [h.1 ha]; decide
    · by_cases h2 : b ≤ 223
      · rw [h.2.1 ⟨hb1, h2⟩]; decide
      · by_cases h3 : b ≤ 239
        · rw [h.2.2.1 ⟨by omega, h3⟩]; decide
        · rw [h.2.2.2.1 ⟨by omega, hb2⟩]; decide

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_hex_nibble_val`. -/
def rtHexNibbleVal (b : Int) : Int :=
  if 48 ≤ b && b ≤ 57 then b - 48
  else if 65 ≤ b && b ≤ 70 then b - 55
  else if 97 ≤ b && b ≤ 102 then b - 87
  else -1

theorem rtHexNibbleVal_exact (b : Int) :
    (48 ≤ b ∧ b ≤ 57 → rtHexNibbleVal b = b - 48) ∧
    (65 ≤ b ∧ b ≤ 70 → rtHexNibbleVal b = b - 55) ∧
    (97 ≤ b ∧ b ≤ 102 → rtHexNibbleVal b = b - 87) ∧
    ((b < 48 ∨ 57 < b) ∧ (b < 65 ∨ 70 < b) ∧ (b < 97 ∨ 102 < b) → rtHexNibbleVal b = -1) := by
  unfold rtHexNibbleVal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩; simp [h1, h2]
  · intro ⟨h1, h2⟩; split <;> (try split) <;> simp_all <;> omega
  · intro ⟨h1, h2⟩; split <;> (try split) <;> (try split) <;> simp_all <;> omega
  · intro ⟨ha, hb, hc⟩; split <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem rtHexNibbleVal_bounds (b : Int) :
    -1 ≤ rtHexNibbleVal b ∧ rtHexNibbleVal b ≤ 15 := by
  unfold rtHexNibbleVal
  by_cases p1 : 48 ≤ b ∧ b ≤ 57 <;> by_cases p2 : 65 ≤ b ∧ b ≤ 70 <;> by_cases p3 : 97 ≤ b ∧ b ≤ 102 <;>
    simp [p1, p2, p3] <;> omega

theorem rtHexNibbleVal_case_insensitive (c : Int) (hlo : 65 ≤ c) (hhi : c ≤ 70) :
    rtHexNibbleVal c = rtHexNibbleVal (c + 32) := by
  rw [(rtHexNibbleVal_exact c).2.1 ⟨hlo, hhi⟩]
  rw [(rtHexNibbleVal_exact (c + 32)).2.2.1 ⟨by omega, by omega⟩]
  omega

theorem rtHexNibbleVal_digit_roundtrip (d : Int) (hlo : 0 ≤ d) (hhi : d ≤ 9) :
    rtHexNibbleVal (48 + d) = d := by
  rw [(rtHexNibbleVal_exact (48 + d)).1 ⟨by omega, by omega⟩]; omega

theorem rtHexNibbleVal_upper_roundtrip (d : Int) (hlo : 10 ≤ d) (hhi : d ≤ 15) :
    rtHexNibbleVal (55 + d) = d := by
  rw [(rtHexNibbleVal_exact (55 + d)).2.1 ⟨by omega, by omega⟩]; omega

theorem rtHexNibbleVal_lower_roundtrip (d : Int) (hlo : 10 ≤ d) (hhi : d ≤ 15) :
    rtHexNibbleVal (87 + d) = d := by
  rw [(rtHexNibbleVal_exact (87 + d)).2.2.1 ⟨by omega, by omega⟩]; omega

theorem rtHexNibbleVal_pair_byte_range (hi lo : Int)
    (h1 : 0 ≤ rtHexNibbleVal hi) (h2 : 0 ≤ rtHexNibbleVal lo) :
    0 ≤ rtHexNibbleVal hi * 16 + rtHexNibbleVal lo ∧
    rtHexNibbleVal hi * 16 + rtHexNibbleVal lo ≤ 255 := by
  have b1 := rtHexNibbleVal_bounds hi
  have b2 := rtHexNibbleVal_bounds lo
  omega

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_url_unreserved_ok`. -/
def rtUrlUnreservedOk (b : Int) : Nat :=
  if (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57)
     || b == 45 || b == 46 || b == 95 || b == 126 then 1 else 0

theorem rtUrlUnreservedOk_exact (b : Int) :
    rtUrlUnreservedOk b = 1 ↔
      (65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122) ∨ (48 ≤ b ∧ b ≤ 57)
      ∨ b = 45 ∨ b = 46 ∨ b = 95 ∨ b = 126 := by
  unfold rtUrlUnreservedOk
  by_cases h1 : 65 ≤ b ∧ b ≤ 90 <;> by_cases h2 : 97 ≤ b ∧ b ≤ 122 <;>
    by_cases h3 : 48 ≤ b ∧ b ≤ 57 <;> by_cases h4 : b = 45 <;>
    by_cases h5 : b = 46 <;> by_cases h6 : b = 95 <;> by_cases h7 : b = 126 <;>
    simp [h1, h2, h3, h4, h5, h6, h7]

theorem rtUrlUnreservedOk_within_ascii_band (b : Int) (hok : rtUrlUnreservedOk b = 1) :
    45 ≤ b ∧ b ≤ 126 := by
  have h := (rtUrlUnreservedOk_exact b).1 hok; omega

theorem rtUrlUnreservedOk_rejects_non_ascii (b : Int) (h : 128 ≤ b) :
    rtUrlUnreservedOk b = 0 := by
  have hn : ¬ (rtUrlUnreservedOk b = 1) := by
    intro hok; have := rtUrlUnreservedOk_within_ascii_band b hok; omega
  unfold rtUrlUnreservedOk at *; split at hn <;> simp_all

theorem rtUrlUnreservedOk_rejects_control (b : Int) (h : b < 32) :
    rtUrlUnreservedOk b = 0 := by
  have hn : ¬ (rtUrlUnreservedOk b = 1) := by
    intro hok; have := rtUrlUnreservedOk_within_ascii_band b hok; omega
  unfold rtUrlUnreservedOk at *; split at hn <;> simp_all

theorem rtUrlUnreservedOk_rejects_space_and_percent :
    rtUrlUnreservedOk 32 = 0 ∧ rtUrlUnreservedOk 37 = 0 ∧ rtUrlUnreservedOk 47 = 0 := by
  decide

theorem rtUrlUnreservedOk_accepts_rfc3986_punct :
    rtUrlUnreservedOk 45 = 1 ∧ rtUrlUnreservedOk 46 = 1 ∧
    rtUrlUnreservedOk 95 = 1 ∧ rtUrlUnreservedOk 126 = 1 := by
  decide

theorem rtUrlUnreservedOk_accepts_alnum (b : Int)
    (h : (65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122) ∨ (48 ≤ b ∧ b ≤ 57)) :
    rtUrlUnreservedOk b = 1 := by
  apply (rtUrlUnreservedOk_exact b).2
  rcases h with ha | hb | hc
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hc))

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_abc_token_advance`. -/
def rtAbcTokenAdvance (curTok maxTok : Int) : Int :=
  if curTok < maxTok then curTok + 1 else maxTok

theorem rtAbcTokenAdvance_exact (curTok maxTok : Int) :
    (curTok < maxTok → rtAbcTokenAdvance curTok maxTok = curTok + 1) ∧
    (maxTok ≤ curTok → rtAbcTokenAdvance curTok maxTok = maxTok) := by
  unfold rtAbcTokenAdvance
  by_cases h : curTok < maxTok <;> simp [h] <;> omega

theorem rtAbcTokenAdvance_monotone (curTok maxTok : Int) (hle : curTok ≤ maxTok) :
    curTok ≤ rtAbcTokenAdvance curTok maxTok ∧ rtAbcTokenAdvance curTok maxTok ≤ maxTok := by
  unfold rtAbcTokenAdvance
  by_cases h : curTok < maxTok <;> simp [h] <;> omega

theorem rtAbcTokenAdvance_strict_below_max (curTok maxTok : Int) (hlt : curTok < maxTok) :
    curTok < rtAbcTokenAdvance curTok maxTok := by
  rw [(rtAbcTokenAdvance_exact curTok maxTok).1 hlt]; omega

theorem rtAbcTokenAdvance_saturates (maxTok : Int) :
    rtAbcTokenAdvance maxTok maxTok = maxTok := by
  exact (rtAbcTokenAdvance_exact maxTok maxTok).2 (by omega)

theorem rtAbcTokenAdvance_order_preserving (t1 t2 maxTok : Int) (h12 : t1 ≤ t2) :
    rtAbcTokenAdvance t1 maxTok ≤ rtAbcTokenAdvance t2 maxTok := by
  unfold rtAbcTokenAdvance
  by_cases h1 : t1 < maxTok <;> by_cases h2 : t2 < maxTok <;> simp [h1, h2] <;> omega

theorem rtAbcTokenAdvance_nonneg (curTok maxTok : Int) (hc : 0 ≤ curTok) (hm : 1 ≤ maxTok) :
    0 ≤ rtAbcTokenAdvance curTok maxTok := by
  unfold rtAbcTokenAdvance
  by_cases h : curTok < maxTok <;> simp [h] <;> omega

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_ctx_token_reset_ok`. -/
def rtCtxTokenResetOk (isValidTok alreadyUsed : Int) : Nat :=
  if isValidTok == 1 && alreadyUsed == 0 then 1 else 0

theorem rtCtxTokenResetOk_exact (isValidTok alreadyUsed : Int) :
    rtCtxTokenResetOk isValidTok alreadyUsed = 1 ↔ isValidTok = 1 ∧ alreadyUsed = 0 := by
  unfold rtCtxTokenResetOk
  by_cases h1 : isValidTok = 1 <;> by_cases h2 : alreadyUsed = 0 <;> simp [h1, h2]

theorem rtCtxTokenResetOk_rejects_reuse (isValidTok : Int) :
    rtCtxTokenResetOk isValidTok 1 = 0 := by
  simp [rtCtxTokenResetOk]

theorem rtCtxTokenResetOk_rejects_invalid (alreadyUsed : Int) :
    rtCtxTokenResetOk 0 alreadyUsed = 0 := by
  simp [rtCtxTokenResetOk]

theorem rtCtxTokenResetOk_fresh_valid :
    rtCtxTokenResetOk 1 0 = 1 := by
  decide

theorem rtCtxTokenResetOk_oneshot_linearity (isValidTok : Int)
    (_h1 : rtCtxTokenResetOk isValidTok 0 = 1) :
    rtCtxTokenResetOk isValidTok 1 = 0 := by
  exact rtCtxTokenResetOk_rejects_reuse isValidTok

theorem rtCtxTokenResetOk_binary (isValidTok alreadyUsed : Int) :
    rtCtxTokenResetOk isValidTok alreadyUsed = 0 ∨ rtCtxTokenResetOk isValidTok alreadyUsed = 1 := by
  unfold rtCtxTokenResetOk
  by_cases h1 : isValidTok = 1 <;> by_cases h2 : alreadyUsed = 0 <;> simp [h1, h2]

/-- Production mirror of `abi/wave2_vm_rt_spec.taut::abi_rt_deque_ring_idx`. -/
def rtDequeRingIdx (head offset cap : Int) : Int :=
  if head + offset < cap then head + offset else head + offset - cap

theorem rtDequeRingIdx_exact (head offset cap : Int)
    (hh0 : 0 ≤ head) (hh1 : head < cap) (ho0 : 0 ≤ offset) (ho1 : offset < cap) :
    0 ≤ rtDequeRingIdx head offset cap ∧ rtDequeRingIdx head offset cap < cap := by
  unfold rtDequeRingIdx
  by_cases h : head + offset < cap <;> simp [h] <;> omega

theorem rtDequeRingIdx_eq_emod (head offset cap : Int)
    (hh0 : 0 ≤ head) (hh1 : head < cap) (ho0 : 0 ≤ offset) (ho1 : offset < cap) :
    rtDequeRingIdx head offset cap = (head + offset) % cap := by
  unfold rtDequeRingIdx
  by_cases h : head + offset < cap
  · simp [h]
    exact (Int.emod_eq_of_lt (by omega) h).symm
  · simp [h]
    have hsub : (head + offset) % cap = ((head + offset - cap) + cap) % cap := by
      have heq : head + offset = (head + offset - cap) + cap := by omega
      rw [← heq]
    rw [hsub, Int.add_emod_right]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

theorem rtDequeRingIdx_zero_offset (head cap : Int) (hh1 : head < cap) :
    rtDequeRingIdx head 0 cap = head := by
  unfold rtDequeRingIdx; simp [hh1]

theorem rtDequeRingIdx_zero_head (offset cap : Int) (ho1 : offset < cap) :
    rtDequeRingIdx 0 offset cap = offset := by
  unfold rtDequeRingIdx; simp [ho1]

theorem rtDequeRingIdx_comm (head offset cap : Int) :
    rtDequeRingIdx head offset cap = rtDequeRingIdx offset head cap := by
  unfold rtDequeRingIdx
  have heq : head + offset = offset + head := by omega
  rw [heq]

theorem rtDequeRingIdx_injective_offset (head o1 o2 cap : Int)
    (_hh0 : 0 ≤ head) (_hh1 : head < cap)
    (h10 : 0 ≤ o1) (h11 : o1 < cap) (h20 : 0 ≤ o2) (h21 : o2 < cap)
    (heq : rtDequeRingIdx head o1 cap = rtDequeRingIdx head o2 cap) :
    o1 = o2 := by
  unfold rtDequeRingIdx at heq
  by_cases a : head + o1 < cap <;> by_cases b : head + o2 < cap <;> simp [a, b] at heq <;> omega

theorem rtDequeRingIdx_step_wrap (head offset cap : Int)
    (_hh0 : 0 ≤ head) (hh1 : head < cap)
    (_ho0 : 0 ≤ offset) (ho1 : offset + 1 < cap) :
    rtDequeRingIdx head (offset + 1) cap =
      rtDequeRingIdx (rtDequeRingIdx head offset cap) 1 cap := by
  unfold rtDequeRingIdx
  by_cases a : head + offset < cap <;> by_cases b : head + (offset + 1) < cap <;>
    simp [a, b] <;> by_cases c : head + offset + 1 < cap <;>
    by_cases d : head + offset - cap + 1 < cap <;> simp [c, d] <;> omega

theorem rtDequeRingIdx_cap_one :
    rtDequeRingIdx 0 0 1 = 0 := by
  decide

#print axioms vmStackSubscrSp_exact
#print axioms vmStackSubscrSp_nonneg
#print axioms vmStackSubscrSp_err_preserves
#print axioms vmStackSubscrSp_underflow_preserves
#print axioms vmStackSubscrSp_load_subscr_decrements
#print axioms vmStackSubscrSp_store_subscr_drops_three
#print axioms vmStackSubscrSp_upper_bound
#print axioms vmStackGrowCap_exact
#print axioms vmStackGrowCap_ge_cur
#print axioms vmStackGrowCap_zero_min16
#print axioms vmStackGrowCap_strict_growth
#print axioms vmStackGrowCap_saturates_at_max
#print axioms vmStackGrowCap_monotone
#print axioms vmStackGrowCap_doubles_in_range
#print axioms vmUnpackExValid_exact
#print axioms vmUnpackExValid_rejects_neg_before
#print axioms vmUnpackExValid_rejects_neg_after
#print axioms vmUnpackExValid_rejects_short_seq
#print axioms vmUnpackExValid_star_len_nonneg
#print axioms vmUnpackExValid_partition_conserves
#print axioms vmUnpackExValid_comm_before_after
#print axioms vmUnpackExValid_monotone_n
#print axioms vmTruthyErrPairOk_exact
#print axioms vmTruthyErrPairOk_rejects_both_true
#print axioms vmTruthyErrPairOk_ok_branch
#print axioms vmTruthyErrPairOk_err_branch
#print axioms vmTruthyErrPairOk_symmetric
#print axioms vmTruthyErrPairOk_binary
#print axioms jitOsrBackedgePromote_exact
#print axioms jitOsrBackedgePromote_blacklisted_never
#print axioms jitOsrBackedgePromote_below_threshold
#print axioms jitOsrBackedgePromote_at_threshold
#print axioms jitOsrBackedgePromote_monotone_count
#print axioms jitOsrBackedgePromote_antitone_threshold
#print axioms jitOsrBackedgePromote_zero_count_never
#print axioms jitPicSlotOffset_exact
#print axioms jitPicSlotOffset_rejects_neg
#print axioms jitPicSlotOffset_rejects_oob
#print axioms jitPicSlotOffset_way0_zero
#print axioms jitPicSlotOffset_nonneg_when_valid
#print axioms jitPicSlotOffset_disjoint_ways
#print axioms jitPicSlotOffset_aligned
#print axioms jitPicSlotOffset_upper_bound
#print axioms jitFactPosValid_exact
#print axioms jitFactPosValid_rejects_negative
#print axioms jitFactPosValid_rejects_empty
#print axioms jitFactPosValid_rejects_eof
#print axioms jitFactPosValid_zero_nonempty
#print axioms jitFactPosValid_monotone_len
#print axioms rtStatModeType_exact
#print axioms rtStatModeType_bounds
#print axioms rtStatModeType_idempotent
#print axioms rtStatModeType_ignores_perm_bits
#print axioms rtStatModeType_dir_mode
#print axioms rtStatModeType_reg_mode
#print axioms rtStatModeType_lnk_mode
#print axioms rtStatModeType_multiple_of_4096
#print axioms rtBytearrayGrowCap_exact
#print axioms rtBytearrayGrowCap_noop_when_fits
#print axioms rtBytearrayGrowCap_clamps_to_max
#print axioms rtBytearrayGrowCap_min16_small_grow
#print axioms rtBytearrayGrowCap_doubles_steady
#print axioms rtBytearrayGrowCap_idempotent_at_cap
#print axioms rtBytearrayGrowCap_nonneg
#print axioms rtUtf8LeadLen_exact
#print axioms rtUtf8LeadLen_bounds
#print axioms rtUtf8LeadLen_rejects_continuation
#print axioms rtUtf8LeadLen_rejects_overlong_c0_c1
#print axioms rtUtf8LeadLen_rejects_above_max_unicode
#print axioms rtUtf8LeadLen_ascii_is_one
#print axioms rtUtf8LeadLen_valid_iff_pos
#print axioms rtHexNibbleVal_exact
#print axioms rtHexNibbleVal_bounds
#print axioms rtHexNibbleVal_case_insensitive
#print axioms rtHexNibbleVal_digit_roundtrip
#print axioms rtHexNibbleVal_upper_roundtrip
#print axioms rtHexNibbleVal_lower_roundtrip
#print axioms rtHexNibbleVal_pair_byte_range
#print axioms rtUrlUnreservedOk_exact
#print axioms rtUrlUnreservedOk_within_ascii_band
#print axioms rtUrlUnreservedOk_rejects_non_ascii
#print axioms rtUrlUnreservedOk_rejects_control
#print axioms rtUrlUnreservedOk_rejects_space_and_percent
#print axioms rtUrlUnreservedOk_accepts_rfc3986_punct
#print axioms rtUrlUnreservedOk_accepts_alnum
#print axioms rtAbcTokenAdvance_exact
#print axioms rtAbcTokenAdvance_monotone
#print axioms rtAbcTokenAdvance_strict_below_max
#print axioms rtAbcTokenAdvance_saturates
#print axioms rtAbcTokenAdvance_order_preserving
#print axioms rtAbcTokenAdvance_nonneg
#print axioms rtCtxTokenResetOk_exact
#print axioms rtCtxTokenResetOk_rejects_reuse
#print axioms rtCtxTokenResetOk_rejects_invalid
#print axioms rtCtxTokenResetOk_fresh_valid
#print axioms rtCtxTokenResetOk_oneshot_linearity
#print axioms rtCtxTokenResetOk_binary
#print axioms rtDequeRingIdx_exact
#print axioms rtDequeRingIdx_eq_emod
#print axioms rtDequeRingIdx_zero_offset
#print axioms rtDequeRingIdx_zero_head
#print axioms rtDequeRingIdx_comm
#print axioms rtDequeRingIdx_injective_offset
#print axioms rtDequeRingIdx_step_wrap
#print axioms rtDequeRingIdx_cap_one

-- =========================================================================
-- Wave 3 Tier-1 Proof Coverage (`abi/wave3_jit_vm_rt_spec.taut`):
-- 30 VM, JIT, and Runtime Boundary/Overflow Safety Kernels (180 theorems)
-- =========================================================================

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_const_byte_off`. -/
def vmConstByteOff (arg nconsts : Int) : Int :=
  if arg < nconsts then arg * 8 else -1

theorem vmConstByteOff_exact (arg nconsts : Int) :
    (arg < nconsts → vmConstByteOff arg nconsts = arg * 8) ∧
    (nconsts ≤ arg → vmConstByteOff arg nconsts = -1) := by
  unfold vmConstByteOff; by_cases h : arg < nconsts <;> simp [h] <;> omega

theorem vmConstByteOff_oob_neg1 (arg nconsts : Int) (h : nconsts ≤ arg) :
    vmConstByteOff arg nconsts = -1 :=
  (vmConstByteOff_exact arg nconsts).2 h

theorem vmConstByteOff_zero_nconsts (arg : Int) (h : 0 ≤ arg) :
    vmConstByteOff arg 0 = -1 :=
  vmConstByteOff_oob_neg1 arg 0 h

theorem vmConstByteOff_aligned8 (arg nconsts : Int) (h : arg < nconsts) :
    vmConstByteOff arg nconsts % 8 = 0 := by
  rw [(vmConstByteOff_exact arg nconsts).1 h]; omega

theorem vmConstByteOff_injective (a1 a2 nconsts : Int)
    (h1 : a1 < nconsts) (h2 : a2 < nconsts)
    (heq : vmConstByteOff a1 nconsts = vmConstByteOff a2 nconsts) : a1 = a2 := by
  rw [(vmConstByteOff_exact a1 nconsts).1 h1, (vmConstByteOff_exact a2 nconsts).1 h2] at heq; omega

theorem vmConstByteOff_bounds (arg nconsts : Int) (h0 : 0 ≤ arg) (hm : nconsts ≤ 1048576) :
    -1 ≤ vmConstByteOff arg nconsts ∧ vmConstByteOff arg nconsts ≤ 8388608 := by
  unfold vmConstByteOff; by_cases h : arg < nconsts <;> simp [h] <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_exc_copy_bytes`. -/
def vmExcCopyBytes (copyN maxN : Int) : Int :=
  if 0 ≤ copyN ∧ copyN ≤ maxN then copyN * 8 else -1

theorem vmExcCopyBytes_exact (copyN maxN : Int) :
    (0 ≤ copyN ∧ copyN ≤ maxN → vmExcCopyBytes copyN maxN = copyN * 8) ∧
    (copyN < 0 ∨ maxN < copyN → vmExcCopyBytes copyN maxN = -1) := by
  unfold vmExcCopyBytes; by_cases h : 0 ≤ copyN ∧ copyN ≤ maxN <;> simp [h] <;> omega

theorem vmExcCopyBytes_rejects_neg (copyN maxN : Int) (h : copyN < 0) :
    vmExcCopyBytes copyN maxN = -1 :=
  (vmExcCopyBytes_exact copyN maxN).2 (Or.inl h)

theorem vmExcCopyBytes_rejects_over_max (copyN maxN : Int) (h : maxN < copyN) :
    vmExcCopyBytes copyN maxN = -1 :=
  (vmExcCopyBytes_exact copyN maxN).2 (Or.inr h)

theorem vmExcCopyBytes_zero (maxN : Int) (h : 0 ≤ maxN) :
    vmExcCopyBytes 0 maxN = 0 := by
  rw [(vmExcCopyBytes_exact 0 maxN).1 ⟨by omega, h⟩]; rfl

theorem vmExcCopyBytes_aligned8 (copyN maxN : Int) (h0 : 0 ≤ copyN) (h1 : copyN ≤ maxN) :
    vmExcCopyBytes copyN maxN % 8 = 0 := by
  rw [(vmExcCopyBytes_exact copyN maxN).1 ⟨h0, h1⟩]; omega

theorem vmExcCopyBytes_monotone (c1 c2 maxN : Int)
    (h0 : 0 ≤ c1) (h12 : c1 ≤ c2) (h2 : c2 ≤ maxN) :
    vmExcCopyBytes c1 maxN ≤ vmExcCopyBytes c2 maxN := by
  rw [(vmExcCopyBytes_exact c1 maxN).1 ⟨h0, by omega⟩,
      (vmExcCopyBytes_exact c2 maxN).1 ⟨by omega, h2⟩]; omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_exc_pc_off`. -/
def vmExcPcOff (errPc codeLen : Int) : Int :=
  if 0 ≤ errPc ∧ errPc < codeLen then errPc * 8 else -1

theorem vmExcPcOff_exact (errPc codeLen : Int) :
    (0 ≤ errPc ∧ errPc < codeLen → vmExcPcOff errPc codeLen = errPc * 8) ∧
    (errPc < 0 ∨ codeLen ≤ errPc → vmExcPcOff errPc codeLen = -1) := by
  unfold vmExcPcOff; by_cases h : 0 ≤ errPc ∧ errPc < codeLen <;> simp [h] <;> omega

theorem vmExcPcOff_rejects_neg (errPc codeLen : Int) (h : errPc < 0) :
    vmExcPcOff errPc codeLen = -1 :=
  (vmExcPcOff_exact errPc codeLen).2 (Or.inl h)

theorem vmExcPcOff_rejects_oob (errPc codeLen : Int) (h : codeLen ≤ errPc) :
    vmExcPcOff errPc codeLen = -1 :=
  (vmExcPcOff_exact errPc codeLen).2 (Or.inr h)

theorem vmExcPcOff_empty_code (errPc : Int) :
    vmExcPcOff errPc 0 = -1 := by
  unfold vmExcPcOff; split <;> omega

theorem vmExcPcOff_aligned8 (errPc codeLen : Int) (h0 : 0 ≤ errPc) (h1 : errPc < codeLen) :
    vmExcPcOff errPc codeLen % 8 = 0 := by
  rw [(vmExcPcOff_exact errPc codeLen).1 ⟨h0, h1⟩]; omega

theorem vmExcPcOff_injective (p1 p2 codeLen : Int)
    (h1 : 0 ≤ p1 ∧ p1 < codeLen) (h2 : 0 ≤ p2 ∧ p2 < codeLen)
    (heq : vmExcPcOff p1 codeLen = vmExcPcOff p2 codeLen) : p1 = p2 := by
  rw [(vmExcPcOff_exact p1 codeLen).1 h1, (vmExcPcOff_exact p2 codeLen).1 h2] at heq; omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_range_contains_ok`. -/
def vmRangeContainsOk (x start stop step rem_zero : Int) : Nat :=
  if step = 0 then 0
  else if step > 0 then
    if start ≤ x ∧ x < stop ∧ rem_zero = 1 then 1 else 0
  else
    if stop < x ∧ x ≤ start ∧ rem_zero = 1 then 1 else 0

theorem vmRangeContainsOk_exact (x start stop step rem_zero : Int) :
    (step = 0 → vmRangeContainsOk x start stop step rem_zero = 0) ∧
    (step > 0 → (vmRangeContainsOk x start stop step rem_zero = 1 ↔ start ≤ x ∧ x < stop ∧ rem_zero = 1)) ∧
    (step < 0 → (vmRangeContainsOk x start stop step rem_zero = 1 ↔ stop < x ∧ x ≤ start ∧ rem_zero = 1)) := by
  unfold vmRangeContainsOk
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    have h0 : step ≠ 0 := by omega
    simp [h0, h]
  · intro h
    have h0 : step ≠ 0 := by omega
    have h1 : ¬ step > 0 := by omega
    simp [h0, h1]

theorem vmRangeContainsOk_step_zero (x start stop rem_zero : Int) :
    vmRangeContainsOk x start stop 0 rem_zero = 0 :=
  (vmRangeContainsOk_exact x start stop 0 rem_zero).1 rfl

theorem vmRangeContainsOk_pos_start (start stop step : Int) (hs : step > 0) (hlt : start < stop) :
    vmRangeContainsOk start start stop step 1 = 1 := by
  rw [(vmRangeContainsOk_exact start start stop step 1).2.1 hs]
  exact ⟨by omega, hlt, rfl⟩

theorem vmRangeContainsOk_pos_stop_excluded (start stop step rem_zero : Int) (hs : step > 0) :
    vmRangeContainsOk stop start stop step rem_zero = 0 := by
  unfold vmRangeContainsOk
  have h0 : step ≠ 0 := by omega
  simp [h0, hs]

theorem vmRangeContainsOk_neg_start (start stop step : Int) (hs : step < 0) (hlt : stop < start) :
    vmRangeContainsOk start start stop step 1 = 1 := by
  rw [(vmRangeContainsOk_exact start start stop step 1).2.2 hs]
  exact ⟨hlt, by omega, rfl⟩

theorem vmRangeContainsOk_neg_stop_excluded (start stop step rem_zero : Int) (hs : step < 0) :
    vmRangeContainsOk stop start stop step rem_zero = 0 := by
  unfold vmRangeContainsOk
  have h0 : step ≠ 0 := by omega
  have h1 : ¬ step > 0 := by omega
  simp [h0, h1]

theorem vmRangeContainsOk_binary (x start stop step rem_zero : Int) :
    vmRangeContainsOk x start stop step rem_zero = 0 ∨
      vmRangeContainsOk x start stop step rem_zero = 1 := by
  unfold vmRangeContainsOk
  split
  · left; rfl
  · split
    · split <;> simp
    · split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_ext_slice_step_ok`. -/
def vmExtSliceStepOk (idx seqLen step : Int) : Nat :=
  if step ≠ 0 ∧ 0 ≤ idx ∧ idx < seqLen then 1 else 0

theorem vmExtSliceStepOk_exact (idx seqLen step : Int) :
    vmExtSliceStepOk idx seqLen step = 1 ↔ step ≠ 0 ∧ 0 ≤ idx ∧ idx < seqLen := by
  unfold vmExtSliceStepOk; by_cases h : step ≠ 0 ∧ 0 ≤ idx ∧ idx < seqLen <;> simp [h]

theorem vmExtSliceStepOk_rejects_step0 (idx seqLen : Int) :
    vmExtSliceStepOk idx seqLen 0 = 0 := by
  simp [vmExtSliceStepOk]

theorem vmExtSliceStepOk_rejects_neg_idx (idx seqLen step : Int) (h : idx < 0) :
    vmExtSliceStepOk idx seqLen step = 0 := by
  unfold vmExtSliceStepOk; split <;> omega

theorem vmExtSliceStepOk_rejects_oob (idx seqLen step : Int) (h : seqLen ≤ idx) :
    vmExtSliceStepOk idx seqLen step = 0 := by
  unfold vmExtSliceStepOk; split <;> omega

theorem vmExtSliceStepOk_empty_seq (idx step : Int) :
    vmExtSliceStepOk idx 0 step = 0 := by
  unfold vmExtSliceStepOk; split <;> omega

theorem vmExtSliceStepOk_binary (idx seqLen step : Int) :
    vmExtSliceStepOk idx seqLen step = 0 ∨ vmExtSliceStepOk idx seqLen step = 1 := by
  unfold vmExtSliceStepOk; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_call_slot_byte_off`. -/
def vmCallSlotByteOff (slot limit : Int) : Int :=
  if 0 ≤ slot ∧ slot < limit then slot * 8 else -1

theorem vmCallSlotByteOff_exact (slot limit : Int) :
    (0 ≤ slot ∧ slot < limit → vmCallSlotByteOff slot limit = slot * 8) ∧
    (slot < 0 ∨ limit ≤ slot → vmCallSlotByteOff slot limit = -1) := by
  unfold vmCallSlotByteOff; by_cases h : 0 ≤ slot ∧ slot < limit <;> simp [h] <;> omega

theorem vmCallSlotByteOff_rejects_neg (slot limit : Int) (h : slot < 0) :
    vmCallSlotByteOff slot limit = -1 :=
  (vmCallSlotByteOff_exact slot limit).2 (Or.inl h)

theorem vmCallSlotByteOff_rejects_oob (slot limit : Int) (h : limit ≤ slot) :
    vmCallSlotByteOff slot limit = -1 :=
  (vmCallSlotByteOff_exact slot limit).2 (Or.inr h)

theorem vmCallSlotByteOff_aligned8 (slot limit : Int) (h0 : 0 ≤ slot) (h1 : slot < limit) :
    vmCallSlotByteOff slot limit % 8 = 0 := by
  rw [(vmCallSlotByteOff_exact slot limit).1 ⟨h0, h1⟩]; omega

theorem vmCallSlotByteOff_slot0 (limit : Int) (h : 0 < limit) :
    vmCallSlotByteOff 0 limit = 0 := by
  rw [(vmCallSlotByteOff_exact 0 limit).1 ⟨by omega, h⟩]; rfl

theorem vmCallSlotByteOff_injective (s1 s2 limit : Int)
    (h1 : 0 ≤ s1 ∧ s1 < limit) (h2 : 0 ≤ s2 ∧ s2 < limit)
    (heq : vmCallSlotByteOff s1 limit = vmCallSlotByteOff s2 limit) : s1 = s2 := by
  rw [(vmCallSlotByteOff_exact s1 limit).1 h1, (vmCallSlotByteOff_exact s2 limit).1 h2] at heq; omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_pic_table_off`. -/
def vmPicTableOff (aux picCap : Int) : Int :=
  if 0 ≤ aux ∧ aux < picCap then aux * 160 else -1

theorem vmPicTableOff_exact (aux picCap : Int) :
    (0 ≤ aux ∧ aux < picCap → vmPicTableOff aux picCap = aux * 160) ∧
    (aux < 0 ∨ picCap ≤ aux → vmPicTableOff aux picCap = -1) := by
  unfold vmPicTableOff; by_cases h : 0 ≤ aux ∧ aux < picCap <;> simp [h] <;> omega

theorem vmPicTableOff_rejects_neg (aux picCap : Int) (h : aux < 0) :
    vmPicTableOff aux picCap = -1 :=
  (vmPicTableOff_exact aux picCap).2 (Or.inl h)

theorem vmPicTableOff_rejects_oob (aux picCap : Int) (h : picCap ≤ aux) :
    vmPicTableOff aux picCap = -1 :=
  (vmPicTableOff_exact aux picCap).2 (Or.inr h)

theorem vmPicTableOff_aligned160 (aux picCap : Int) (h0 : 0 ≤ aux) (h1 : aux < picCap) :
    vmPicTableOff aux picCap % 160 = 0 := by
  rw [(vmPicTableOff_exact aux picCap).1 ⟨h0, h1⟩]; omega

theorem vmPicTableOff_disjoint (a1 a2 picCap : Int)
    (h1 : 0 ≤ a1 ∧ a1 < picCap) (h2 : 0 ≤ a2 ∧ a2 < picCap) (hlt : a1 < a2) :
    vmPicTableOff a1 picCap + 160 ≤ vmPicTableOff a2 picCap := by
  rw [(vmPicTableOff_exact a1 picCap).1 h1, (vmPicTableOff_exact a2 picCap).1 h2]; omega

theorem vmPicTableOff_aux0 (picCap : Int) (h : 0 < picCap) :
    vmPicTableOff 0 picCap = 0 := by
  rw [(vmPicTableOff_exact 0 picCap).1 ⟨by omega, h⟩]; rfl

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_vm_cls_field_total_ok`. -/
def vmClsFieldTotalOk (ownN nf maxFields : Int) : Int :=
  if ownN + nf ≤ maxFields then ownN + nf else -1

theorem vmClsFieldTotalOk_exact (ownN nf maxFields : Int) :
    (ownN + nf ≤ maxFields → vmClsFieldTotalOk ownN nf maxFields = ownN + nf) ∧
    (maxFields < ownN + nf → vmClsFieldTotalOk ownN nf maxFields = -1) := by
  unfold vmClsFieldTotalOk; by_cases h : ownN + nf ≤ maxFields <;> simp [h] <;> omega

theorem vmClsFieldTotalOk_rejects_overflow (ownN nf maxFields : Int) (h : maxFields < ownN + nf) :
    vmClsFieldTotalOk ownN nf maxFields = -1 :=
  (vmClsFieldTotalOk_exact ownN nf maxFields).2 h

theorem vmClsFieldTotalOk_zero_fields (maxFields : Int) (h : 0 ≤ maxFields) :
    vmClsFieldTotalOk 0 0 maxFields = 0 := by
  rw [(vmClsFieldTotalOk_exact 0 0 maxFields).1 (by omega)]; rfl

theorem vmClsFieldTotalOk_comm (ownN nf maxFields : Int) :
    vmClsFieldTotalOk ownN nf maxFields = vmClsFieldTotalOk nf ownN maxFields := by
  unfold vmClsFieldTotalOk
  have h : ownN + nf = nf + ownN := by omega
  rw [h]

theorem vmClsFieldTotalOk_bounds (ownN nf maxFields : Int) (h0 : 0 ≤ ownN) (h1 : 0 ≤ nf) (hm : 0 ≤ maxFields) :
    -1 ≤ vmClsFieldTotalOk ownN nf maxFields ∧ vmClsFieldTotalOk ownN nf maxFields ≤ maxFields := by
  unfold vmClsFieldTotalOk; by_cases h : ownN + nf ≤ maxFields <;> simp [h] <;> omega

theorem vmClsFieldTotalOk_monotone_cap (ownN nf m1 m2 : Int)
    (h12 : m1 ≤ m2) (hok : 0 ≤ vmClsFieldTotalOk ownN nf m1) :
    vmClsFieldTotalOk ownN nf m2 = vmClsFieldTotalOk ownN nf m1 := by
  unfold vmClsFieldTotalOk at *
  by_cases h1 : ownN + nf ≤ m1
  · have h2 : ownN + nf ≤ m2 := by omega
    simp [h1, h2]
  · simp [h1] at hok

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_op_count_bump`. -/
def jitOpCountBump (cur : Int) : Int :=
  if 0 ≤ cur ∧ cur < 1073741823 then cur + 1 else 1

theorem jitOpCountBump_exact (cur : Int) :
    (0 ≤ cur ∧ cur < 1073741823 → jitOpCountBump cur = cur + 1) ∧
    (cur < 0 ∨ 1073741823 ≤ cur → jitOpCountBump cur = 1) := by
  unfold jitOpCountBump; by_cases h : 0 ≤ cur ∧ cur < 1073741823 <;> simp [h] <;> omega

theorem jitOpCountBump_positive (cur : Int) :
    1 ≤ jitOpCountBump cur := by
  unfold jitOpCountBump; by_cases h : 0 ≤ cur ∧ cur < 1073741823 <;> simp [h] <;> omega

theorem jitOpCountBump_upper_bound (cur : Int) :
    jitOpCountBump cur ≤ 1073741823 := by
  unfold jitOpCountBump; by_cases h : 0 ≤ cur ∧ cur < 1073741823 <;> simp [h] <;> omega

theorem jitOpCountBump_neg_resets (cur : Int) (h : cur < 0) :
    jitOpCountBump cur = 1 :=
  (jitOpCountBump_exact cur).2 (Or.inl h)

theorem jitOpCountBump_saturates_reset :
    jitOpCountBump 1073741823 = 1 := by
  decide

theorem jitOpCountBump_strict_inc_in_range (cur : Int) (h0 : 0 ≤ cur) (h1 : cur < 1073741823) :
    cur < jitOpCountBump cur := by
  rw [(jitOpCountBump_exact cur).1 ⟨h0, h1⟩]; omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_kbc_v2_flag_norm`. -/
def jitKbcV2FlagNorm (flag : Int) : Nat :=
  if flag ≠ 0 then 1 else 0

theorem jitKbcV2FlagNorm_exact (flag : Int) :
    jitKbcV2FlagNorm flag = 1 ↔ flag ≠ 0 := by
  unfold jitKbcV2FlagNorm; by_cases h : flag ≠ 0 <;> simp [h]

theorem jitKbcV2FlagNorm_zero :
    jitKbcV2FlagNorm 0 = 0 := by
  decide

theorem jitKbcV2FlagNorm_nonzero (flag : Int) (h : flag ≠ 0) :
    jitKbcV2FlagNorm flag = 1 :=
  (jitKbcV2FlagNorm_exact flag).2 h

theorem jitKbcV2FlagNorm_idempotent (flag : Int) :
    jitKbcV2FlagNorm (jitKbcV2FlagNorm flag) = jitKbcV2FlagNorm flag := by
  unfold jitKbcV2FlagNorm; by_cases h : flag ≠ 0 <;> simp [h]

theorem jitKbcV2FlagNorm_binary (flag : Int) :
    jitKbcV2FlagNorm flag = 0 ∨ jitKbcV2FlagNorm flag = 1 := by
  unfold jitKbcV2FlagNorm; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_block_last_inst_idx`. -/
def jitBlockLastInstIdx (start count total : Int) : Int :=
  if 1 ≤ count ∧ start + count ≤ total then start + (count - 1) else -1

theorem jitBlockLastInstIdx_exact (start count total : Int) :
    (1 ≤ count ∧ start + count ≤ total → jitBlockLastInstIdx start count total = start + (count - 1)) ∧
    (count < 1 ∨ total < start + count → jitBlockLastInstIdx start count total = -1) := by
  unfold jitBlockLastInstIdx; by_cases h : 1 ≤ count ∧ start + count ≤ total <;> simp [h] <;> omega

theorem jitBlockLastInstIdx_empty_block (start total : Int) :
    jitBlockLastInstIdx start 0 total = -1 :=
  (jitBlockLastInstIdx_exact start 0 total).2 (Or.inl (by omega))

theorem jitBlockLastInstIdx_rejects_oob (start count total : Int) (h : total < start + count) :
    jitBlockLastInstIdx start count total = -1 :=
  (jitBlockLastInstIdx_exact start count total).2 (Or.inr h)

theorem jitBlockLastInstIdx_in_bounds (start count total : Int)
    (hs : 0 ≤ start) (hc : 1 ≤ count) (hle : start + count ≤ total) :
    0 ≤ jitBlockLastInstIdx start count total ∧
      start ≤ jitBlockLastInstIdx start count total ∧
      jitBlockLastInstIdx start count total < total := by
  rw [(jitBlockLastInstIdx_exact start count total).1 ⟨hc, hle⟩]; omega

theorem jitBlockLastInstIdx_singleton (start total : Int) (h : start + 1 ≤ total) :
    jitBlockLastInstIdx start 1 total = start := by
  rw [(jitBlockLastInstIdx_exact start 1 total).1 ⟨by omega, h⟩]; omega

theorem jitBlockLastInstIdx_no_overflow (start count total : Int)
    (hs0 : 0 ≤ start) (hs1 : start ≤ 1048576) (hc0 : 0 ≤ count) (hc1 : count ≤ 1048576) :
    -1 ≤ jitBlockLastInstIdx start count total ∧ jitBlockLastInstIdx start count total ≤ 2097151 := by
  unfold jitBlockLastInstIdx; by_cases h : 1 ≤ count ∧ start + count ≤ total <;> simp [h] <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_ir_cfg_iter_budget`. -/
def jitIrCfgIterBudget (nb : Int) : Int :=
  if 0 < nb ∧ nb ≤ 65536 then nb * 4 + 8 else 8

theorem jitIrCfgIterBudget_exact (nb : Int) :
    (0 < nb ∧ nb ≤ 65536 → jitIrCfgIterBudget nb = nb * 4 + 8) ∧
    (nb ≤ 0 ∨ 65536 < nb → jitIrCfgIterBudget nb = 8) := by
  unfold jitIrCfgIterBudget; by_cases h : 0 < nb ∧ nb ≤ 65536 <;> simp [h] <;> omega

theorem jitIrCfgIterBudget_ge_8 (nb : Int) :
    8 ≤ jitIrCfgIterBudget nb := by
  unfold jitIrCfgIterBudget; by_cases h : 0 < nb ∧ nb ≤ 65536 <;> simp [h] <;> omega

theorem jitIrCfgIterBudget_upper_bound (nb : Int) :
    jitIrCfgIterBudget nb ≤ 262152 := by
  unfold jitIrCfgIterBudget; by_cases h : 0 < nb ∧ nb ≤ 65536 <;> simp [h] <;> omega

theorem jitIrCfgIterBudget_zero_fallback :
    jitIrCfgIterBudget 0 = 8 := by
  decide

theorem jitIrCfgIterBudget_over_cap_fallback (nb : Int) (h : 65536 < nb) :
    jitIrCfgIterBudget nb = 8 :=
  (jitIrCfgIterBudget_exact nb).2 (Or.inr h)

theorem jitIrCfgIterBudget_monotone_in_range (n1 n2 : Int)
    (h0 : 0 < n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 65536) :
    jitIrCfgIterBudget n1 ≤ jitIrCfgIterBudget n2 := by
  rw [(jitIrCfgIterBudget_exact n1).1 ⟨h0, by omega⟩,
      (jitIrCfgIterBudget_exact n2).1 ⟨by omega, h2⟩]; omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_osr_trip_count`. -/
def jitOsrTripCount (start stop step : Int) : Int :=
  if step = 0 then 0
  else if step > 0 then
    if stop > start then stop - start else 0
  else
    if start > stop then start - stop else 0

theorem jitOsrTripCount_exact (start stop step : Int) :
    (step = 0 → jitOsrTripCount start stop step = 0) ∧
    (step > 0 ∧ stop > start → jitOsrTripCount start stop step = stop - start) ∧
    (step > 0 ∧ stop ≤ start → jitOsrTripCount start stop step = 0) ∧
    (step < 0 ∧ start > stop → jitOsrTripCount start stop step = start - stop) ∧
    (step < 0 ∧ start ≤ stop → jitOsrTripCount start stop step = 0) := by
  unfold jitOsrTripCount
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨h1, h2⟩; have h0 : step ≠ 0 := by omega
    simp [h0, h1, h2]
  · intro ⟨h1, h2⟩; have h0 : step ≠ 0 := by omega
    have hlt : ¬ stop > start := by omega
    simp [h0, h1, hlt]
  · intro ⟨h1, h2⟩; have h0 : step ≠ 0 := by omega
    have hng : ¬ step > 0 := by omega
    simp [h0, hng, h2]
  · intro ⟨h1, h2⟩; have h0 : step ≠ 0 := by omega
    have hng : ¬ step > 0 := by omega
    have hlt : ¬ start > stop := by omega
    simp [h0, hng, hlt]

theorem jitOsrTripCount_step_zero (start stop : Int) :
    jitOsrTripCount start stop 0 = 0 :=
  (jitOsrTripCount_exact start stop 0).1 rfl

theorem jitOsrTripCount_nonneg (start stop step : Int) :
    0 ≤ jitOsrTripCount start stop step := by
  unfold jitOsrTripCount
  split
  · omega
  · split
    · split <;> omega
    · split <;> omega

theorem jitOsrTripCount_empty_pos (start stop step : Int) (hs : step > 0) (hle : stop ≤ start) :
    jitOsrTripCount start stop step = 0 :=
  (jitOsrTripCount_exact start stop step).2.2.1 ⟨hs, hle⟩

theorem jitOsrTripCount_empty_neg (start stop step : Int) (hs : step < 0) (hle : start ≤ stop) :
    jitOsrTripCount start stop step = 0 :=
  (jitOsrTripCount_exact start stop step).2.2.2.2 ⟨hs, hle⟩

theorem jitOsrTripCount_unit_step_pos (start stop : Int) (hlt : start < stop) :
    jitOsrTripCount start stop 1 = stop - start :=
  (jitOsrTripCount_exact start stop 1).2.1 ⟨by omega, hlt⟩

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_class_field_byte_off`. -/
def jitClassFieldByteOff (slot nf : Int) : Int :=
  if 0 ≤ slot ∧ slot < nf then slot * 8 else -1

theorem jitClassFieldByteOff_exact (slot nf : Int) :
    (0 ≤ slot ∧ slot < nf → jitClassFieldByteOff slot nf = slot * 8) ∧
    (slot < 0 ∨ nf ≤ slot → jitClassFieldByteOff slot nf = -1) := by
  unfold jitClassFieldByteOff; by_cases h : 0 ≤ slot ∧ slot < nf <;> simp [h] <;> omega

theorem jitClassFieldByteOff_rejects_neg (slot nf : Int) (h : slot < 0) :
    jitClassFieldByteOff slot nf = -1 :=
  (jitClassFieldByteOff_exact slot nf).2 (Or.inl h)

theorem jitClassFieldByteOff_rejects_oob (slot nf : Int) (h : nf ≤ slot) :
    jitClassFieldByteOff slot nf = -1 :=
  (jitClassFieldByteOff_exact slot nf).2 (Or.inr h)

theorem jitClassFieldByteOff_aligned8 (slot nf : Int) (h0 : 0 ≤ slot) (h1 : slot < nf) :
    jitClassFieldByteOff slot nf % 8 = 0 := by
  rw [(jitClassFieldByteOff_exact slot nf).1 ⟨h0, h1⟩]; omega

theorem jitClassFieldByteOff_injective (s1 s2 nf : Int)
    (h1 : 0 ≤ s1 ∧ s1 < nf) (h2 : 0 ≤ s2 ∧ s2 < nf)
    (heq : jitClassFieldByteOff s1 nf = jitClassFieldByteOff s2 nf) : s1 = s2 := by
  rw [(jitClassFieldByteOff_exact s1 nf).1 h1, (jitClassFieldByteOff_exact s2 nf).1 h2] at heq; omega

theorem jitClassFieldByteOff_slot0 (nf : Int) (h : 0 < nf) :
    jitClassFieldByteOff 0 nf = 0 := by
  rw [(jitClassFieldByteOff_exact 0 nf).1 ⟨by omega, h⟩]; rfl

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_method_arg_budget`. -/
def jitMethodArgBudget (nargs maxArgs : Int) : Nat :=
  if 0 ≤ nargs ∧ nargs ≤ maxArgs then 1 else 0

theorem jitMethodArgBudget_exact (nargs maxArgs : Int) :
    jitMethodArgBudget nargs maxArgs = 1 ↔ 0 ≤ nargs ∧ nargs ≤ maxArgs := by
  unfold jitMethodArgBudget; by_cases h : 0 ≤ nargs ∧ nargs ≤ maxArgs <;> simp [h]

theorem jitMethodArgBudget_rejects_neg (nargs maxArgs : Int) (h : nargs < 0) :
    jitMethodArgBudget nargs maxArgs = 0 := by
  unfold jitMethodArgBudget; split <;> omega

theorem jitMethodArgBudget_rejects_over (nargs maxArgs : Int) (h : maxArgs < nargs) :
    jitMethodArgBudget nargs maxArgs = 0 := by
  unfold jitMethodArgBudget; split <;> omega

theorem jitMethodArgBudget_zero_allowed (maxArgs : Int) (h : 0 ≤ maxArgs) :
    jitMethodArgBudget 0 maxArgs = 1 :=
  (jitMethodArgBudget_exact 0 maxArgs).2 ⟨by omega, h⟩

theorem jitMethodArgBudget_monotone_max (nargs m1 m2 : Int)
    (h12 : m1 ≤ m2) (hok : jitMethodArgBudget nargs m1 = 1) :
    jitMethodArgBudget nargs m2 = 1 := by
  have ⟨a, b⟩ := (jitMethodArgBudget_exact nargs m1).1 hok
  exact (jitMethodArgBudget_exact nargs m2).2 ⟨a, by omega⟩

theorem jitMethodArgBudget_binary (nargs maxArgs : Int) :
    jitMethodArgBudget nargs maxArgs = 0 ∨ jitMethodArgBudget nargs maxArgs = 1 := by
  unfold jitMethodArgBudget; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_vreg_in_bounds`. -/
def jitVregInBounds (vid vsz : Int) : Nat :=
  if 0 ≤ vid ∧ vid < vsz then 1 else 0

theorem jitVregInBounds_exact (vid vsz : Int) :
    jitVregInBounds vid vsz = 1 ↔ 0 ≤ vid ∧ vid < vsz := by
  unfold jitVregInBounds; by_cases h : 0 ≤ vid ∧ vid < vsz <;> simp [h]

theorem jitVregInBounds_rejects_neg (vid vsz : Int) (h : vid < 0) :
    jitVregInBounds vid vsz = 0 := by
  unfold jitVregInBounds; split <;> omega

theorem jitVregInBounds_rejects_oob (vid vsz : Int) (h : vsz ≤ vid) :
    jitVregInBounds vid vsz = 0 := by
  unfold jitVregInBounds; split <;> omega

theorem jitVregInBounds_empty (vid : Int) :
    jitVregInBounds vid 0 = 0 := by
  unfold jitVregInBounds; split <;> omega

theorem jitVregInBounds_monotone_vsz (vid s1 s2 : Int)
    (h12 : s1 ≤ s2) (hok : jitVregInBounds vid s1 = 1) :
    jitVregInBounds vid s2 = 1 := by
  have ⟨a, b⟩ := (jitVregInBounds_exact vid s1).1 hok
  exact (jitVregInBounds_exact vid s2).2 ⟨a, by omega⟩

theorem jitVregInBounds_binary (vid vsz : Int) :
    jitVregInBounds vid vsz = 0 ∨ jitVregInBounds vid vsz = 1 := by
  unfold jitVregInBounds; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_saxpy_alias_guard_ok`. -/
def jitSaxpyAliasGuardOk (srcId dstId lenOk : Int) : Nat :=
  if lenOk = 1 ∧ 0 ≤ srcId ∧ 0 ≤ dstId ∧ srcId ≠ dstId then 1 else 0

theorem jitSaxpyAliasGuardOk_exact (srcId dstId lenOk : Int) :
    jitSaxpyAliasGuardOk srcId dstId lenOk = 1 ↔
      lenOk = 1 ∧ 0 ≤ srcId ∧ 0 ≤ dstId ∧ srcId ≠ dstId := by
  unfold jitSaxpyAliasGuardOk
  by_cases h : lenOk = 1 ∧ 0 ≤ srcId ∧ 0 ≤ dstId ∧ srcId ≠ dstId <;> simp [h]

theorem jitSaxpyAliasGuardOk_rejects_alias (id lenOk : Int) :
    jitSaxpyAliasGuardOk id id lenOk = 0 := by
  simp [jitSaxpyAliasGuardOk]

theorem jitSaxpyAliasGuardOk_rejects_bad_len (srcId dstId : Int) :
    jitSaxpyAliasGuardOk srcId dstId 0 = 0 := by
  simp [jitSaxpyAliasGuardOk]

theorem jitSaxpyAliasGuardOk_rejects_neg_src (srcId dstId lenOk : Int) (h : srcId < 0) :
    jitSaxpyAliasGuardOk srcId dstId lenOk = 0 := by
  unfold jitSaxpyAliasGuardOk; split <;> omega

theorem jitSaxpyAliasGuardOk_rejects_neg_dst (srcId dstId lenOk : Int) (h : dstId < 0) :
    jitSaxpyAliasGuardOk srcId dstId lenOk = 0 := by
  unfold jitSaxpyAliasGuardOk; split <;> omega

theorem jitSaxpyAliasGuardOk_symmetric (srcId dstId lenOk : Int) :
    jitSaxpyAliasGuardOk srcId dstId lenOk = jitSaxpyAliasGuardOk dstId srcId lenOk := by
  unfold jitSaxpyAliasGuardOk
  by_cases h1 : lenOk = 1 ∧ 0 ≤ srcId ∧ 0 ≤ dstId ∧ srcId ≠ dstId
  · have h2 : lenOk = 1 ∧ 0 ≤ dstId ∧ 0 ≤ srcId ∧ dstId ≠ srcId := ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2.symm⟩
    simp [h1, h2]
  · have h2 : ¬ (lenOk = 1 ∧ 0 ≤ dstId ∧ 0 ≤ srcId ∧ dstId ≠ srcId) := by
      intro ⟨a, b, c, d⟩; exact h1 ⟨a, c, b, d.symm⟩
    simp [h1, h2]

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_jit_fact_kind_valid`. -/
def jitFactKindValid (ktag : Int) : Nat :=
  if 0 ≤ ktag ∧ ktag ≤ 7 then 1 else 0

theorem jitFactKindValid_exact (ktag : Int) :
    jitFactKindValid ktag = 1 ↔ 0 ≤ ktag ∧ ktag ≤ 7 := by
  unfold jitFactKindValid; by_cases h : 0 ≤ ktag ∧ ktag ≤ 7 <;> simp [h]

theorem jitFactKindValid_rejects_neg (ktag : Int) (h : ktag < 0) :
    jitFactKindValid ktag = 0 := by
  unfold jitFactKindValid; split <;> omega

theorem jitFactKindValid_rejects_ge8 (ktag : Int) (h : 8 ≤ ktag) :
    jitFactKindValid ktag = 0 := by
  unfold jitFactKindValid; split <;> omega

theorem jitFactKindValid_accepts_endpoints :
    jitFactKindValid 0 = 1 ∧ jitFactKindValid 7 = 1 ∧ jitFactKindValid 8 = 0 := by
  decide

theorem jitFactKindValid_binary (ktag : Int) :
    jitFactKindValid ktag = 0 ∨ jitFactKindValid ktag = 1 := by
  unfold jitFactKindValid; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_int_max_digits_status`. -/
def rtIntMaxDigitsStatus (lim : Int) : Int :=
  if lim < 0 ∨ (lim ≠ 0 ∧ lim < 640) then -1
  else if lim > 2147483647 then -2
  else 0

theorem rtIntMaxDigitsStatus_exact (lim : Int) :
    (lim < 0 ∨ (lim ≠ 0 ∧ lim < 640) → rtIntMaxDigitsStatus lim = -1) ∧
    (lim > 2147483647 → rtIntMaxDigitsStatus lim = -2) ∧
    (lim = 0 ∨ (640 ≤ lim ∧ lim ≤ 2147483647) → rtIntMaxDigitsStatus lim = 0) := by
  unfold rtIntMaxDigitsStatus
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    have h1 : ¬ (lim < 0 ∨ (lim ≠ 0 ∧ lim < 640)) := by omega
    simp [h1, h]
  · intro h
    have h1 : ¬ (lim < 0 ∨ (lim ≠ 0 ∧ lim < 640)) := by omega
    have h2 : ¬ lim > 2147483647 := by omega
    simp [h1, h2]

theorem rtIntMaxDigitsStatus_zero_unlimited :
    rtIntMaxDigitsStatus 0 = 0 := by
  decide

theorem rtIntMaxDigitsStatus_rejects_below_640 (lim : Int) (h0 : 1 ≤ lim) (h1 : lim < 640) :
    rtIntMaxDigitsStatus lim = -1 :=
  (rtIntMaxDigitsStatus_exact lim).1 (Or.inr ⟨by omega, h1⟩)

theorem rtIntMaxDigitsStatus_rejects_neg (lim : Int) (h : lim < 0) :
    rtIntMaxDigitsStatus lim = -1 :=
  (rtIntMaxDigitsStatus_exact lim).1 (Or.inl h)

theorem rtIntMaxDigitsStatus_rejects_over_intmax (lim : Int) (h : 2147483647 < lim) :
    rtIntMaxDigitsStatus lim = -2 :=
  (rtIntMaxDigitsStatus_exact lim).2.1 h

theorem rtIntMaxDigitsStatus_accepts_default_4300 :
    rtIntMaxDigitsStatus 4300 = 0 := by
  decide

theorem rtIntMaxDigitsStatus_plus1_no_overflow (lim : Int) (hok : rtIntMaxDigitsStatus lim = 0) :
    1 ≤ lim + 1 ∧ lim + 1 ≤ 2147483648 := by
  unfold rtIntMaxDigitsStatus at hok
  split at hok
  · omega
  · split at hok <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_bigint_bytes_len_status`. -/
def rtBigintBytesLenStatus (length : Int) : Int :=
  if length < 0 then -1
  else if length > 134217728 then -2
  else 0

theorem rtBigintBytesLenStatus_exact (length : Int) :
    (length < 0 → rtBigintBytesLenStatus length = -1) ∧
    (length > 134217728 → rtBigintBytesLenStatus length = -2) ∧
    (0 ≤ length ∧ length ≤ 134217728 → rtBigintBytesLenStatus length = 0) := by
  unfold rtBigintBytesLenStatus
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    have h1 : ¬ length < 0 := by omega
    simp [h1, h]
  · intro ⟨h1, h2⟩
    have ha : ¬ length < 0 := by omega
    have hb : ¬ length > 134217728 := by omega
    simp [ha, hb]

theorem rtBigintBytesLenStatus_rejects_neg (length : Int) (h : length < 0) :
    rtBigintBytesLenStatus length = -1 :=
  (rtBigintBytesLenStatus_exact length).1 h

theorem rtBigintBytesLenStatus_rejects_over_cap (length : Int) (h : 134217728 < length) :
    rtBigintBytesLenStatus length = -2 :=
  (rtBigintBytesLenStatus_exact length).2.1 h

theorem rtBigintBytesLenStatus_zero_ok :
    rtBigintBytesLenStatus 0 = 0 := by
  decide

theorem rtBigintBytesLenStatus_cap_ok :
    rtBigintBytesLenStatus 134217728 = 0 := by
  decide

theorem rtBigintBytesLenStatus_range (length : Int) :
    -2 ≤ rtBigintBytesLenStatus length ∧ rtBigintBytesLenStatus length ≤ 0 := by
  unfold rtBigintBytesLenStatus; split <;> (try split) <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_list_move_idx_ok`. -/
def rtListMoveIdxOk (idx n hasItems : Int) : Int :=
  if hasItems = 1 ∧ 0 ≤ idx ∧ idx < n then idx * 8 else -1

theorem rtListMoveIdxOk_exact (idx n hasItems : Int) :
    (hasItems = 1 ∧ 0 ≤ idx ∧ idx < n → rtListMoveIdxOk idx n hasItems = idx * 8) ∧
    (hasItems ≠ 1 ∨ idx < 0 ∨ n ≤ idx → rtListMoveIdxOk idx n hasItems = -1) := by
  unfold rtListMoveIdxOk; by_cases h : hasItems = 1 ∧ 0 ≤ idx ∧ idx < n <;> simp [h] <;> omega

theorem rtListMoveIdxOk_rejects_null_items (idx n : Int) :
    rtListMoveIdxOk idx n 0 = -1 :=
  (rtListMoveIdxOk_exact idx n 0).2 (Or.inl (by omega))

theorem rtListMoveIdxOk_rejects_neg_idx (idx n hasItems : Int) (h : idx < 0) :
    rtListMoveIdxOk idx n hasItems = -1 :=
  (rtListMoveIdxOk_exact idx n hasItems).2 (Or.inr (Or.inl h))

theorem rtListMoveIdxOk_rejects_oob (idx n hasItems : Int) (h : n ≤ idx) :
    rtListMoveIdxOk idx n hasItems = -1 :=
  (rtListMoveIdxOk_exact idx n hasItems).2 (Or.inr (Or.inr h))

theorem rtListMoveIdxOk_aligned8 (idx n : Int) (h0 : 0 ≤ idx) (h1 : idx < n) :
    rtListMoveIdxOk idx n 1 % 8 = 0 := by
  rw [(rtListMoveIdxOk_exact idx n 1).1 ⟨rfl, h0, h1⟩]; omega

theorem rtListMoveIdxOk_injective (i1 i2 n : Int)
    (h1 : 0 ≤ i1 ∧ i1 < n) (h2 : 0 ≤ i2 ∧ i2 < n)
    (heq : rtListMoveIdxOk i1 n 1 = rtListMoveIdxOk i2 n 1) : i1 = i2 := by
  rw [(rtListMoveIdxOk_exact i1 n 1).1 ⟨rfl, h1.1, h1.2⟩,
      (rtListMoveIdxOk_exact i2 n 1).1 ⟨rfl, h2.1, h2.2⟩] at heq; omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_shaped_slot_valid`. -/
def rtShapedSlotValid (slot nf : Int) : Nat :=
  if 0 ≤ slot ∧ slot < 5 ∧ nf ≤ 5 then 1 else 0

theorem rtShapedSlotValid_exact (slot nf : Int) :
    rtShapedSlotValid slot nf = 1 ↔ 0 ≤ slot ∧ slot < 5 ∧ nf ≤ 5 := by
  unfold rtShapedSlotValid; by_cases h : 0 ≤ slot ∧ slot < 5 ∧ nf ≤ 5 <;> simp [h]

theorem rtShapedSlotValid_rejects_neg (slot nf : Int) (h : slot < 0) :
    rtShapedSlotValid slot nf = 0 := by
  unfold rtShapedSlotValid; split <;> omega

theorem rtShapedSlotValid_rejects_ge5 (slot nf : Int) (h : 5 ≤ slot) :
    rtShapedSlotValid slot nf = 0 := by
  unfold rtShapedSlotValid; split <;> omega

theorem rtShapedSlotValid_rejects_over_nf (slot nf : Int) (h : 5 < nf) :
    rtShapedSlotValid slot nf = 0 := by
  unfold rtShapedSlotValid; split <;> omega

theorem rtShapedSlotValid_accepts_0_to_4 :
    rtShapedSlotValid 0 5 = 1 ∧ rtShapedSlotValid 4 5 = 1 ∧ rtShapedSlotValid 5 5 = 0 := by
  decide

theorem rtShapedSlotValid_binary (slot nf : Int) :
    rtShapedSlotValid slot nf = 0 ∨ rtShapedSlotValid slot nf = 1 := by
  unfold rtShapedSlotValid; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_pivot_nf_clamp`. -/
def rtPivotNfClamp (nf : Int) : Int :=
  if nf < 1 then 1 else if nf > 4096 then 4096 else nf

theorem rtPivotNfClamp_exact (nf : Int) :
    (nf < 1 → rtPivotNfClamp nf = 1) ∧
    (4096 < nf → rtPivotNfClamp nf = 4096) ∧
    (1 ≤ nf ∧ nf ≤ 4096 → rtPivotNfClamp nf = nf) := by
  unfold rtPivotNfClamp
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    have h1 : ¬ nf < 1 := by omega
    simp [h1, h]
  · intro ⟨h1, h2⟩
    have ha : ¬ nf < 1 := by omega
    have hb : ¬ nf > 4096 := by omega
    simp [ha, hb]

theorem rtPivotNfClamp_bounds (nf : Int) :
    1 ≤ rtPivotNfClamp nf ∧ rtPivotNfClamp nf ≤ 4096 := by
  unfold rtPivotNfClamp; split <;> (try split) <;> omega

theorem rtPivotNfClamp_idempotent (nf : Int) :
    rtPivotNfClamp (rtPivotNfClamp nf) = rtPivotNfClamp nf := by
  have hb := rtPivotNfClamp_bounds nf
  exact (rtPivotNfClamp_exact (rtPivotNfClamp nf)).2.2 hb

theorem rtPivotNfClamp_monotone (a b : Int) (hab : a ≤ b) :
    rtPivotNfClamp a ≤ rtPivotNfClamp b := by
  unfold rtPivotNfClamp; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtPivotNfClamp_floor1 (nf : Int) (h : nf ≤ 0) :
    rtPivotNfClamp nf = 1 :=
  (rtPivotNfClamp_exact nf).1 (by omega)

theorem rtPivotNfClamp_ceil4096 (nf : Int) (h : 4096 ≤ nf) :
    rtPivotNfClamp nf = 4096 := by
  unfold rtPivotNfClamp; split <;> (try split) <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_bz2_concat_safe`. -/
def rtBz2ConcatSafe (remLen blen cap : Int) : Int :=
  if 0 ≤ remLen ∧ 0 ≤ blen ∧ remLen + blen ≤ cap then remLen + blen else -1

theorem rtBz2ConcatSafe_exact (remLen blen cap : Int) :
    (0 ≤ remLen ∧ 0 ≤ blen ∧ remLen + blen ≤ cap → rtBz2ConcatSafe remLen blen cap = remLen + blen) ∧
    (remLen < 0 ∨ blen < 0 ∨ cap < remLen + blen → rtBz2ConcatSafe remLen blen cap = -1) := by
  unfold rtBz2ConcatSafe; by_cases h : 0 ≤ remLen ∧ 0 ≤ blen ∧ remLen + blen ≤ cap <;> simp [h] <;> omega

theorem rtBz2ConcatSafe_rejects_neg_rem (remLen blen cap : Int) (h : remLen < 0) :
    rtBz2ConcatSafe remLen blen cap = -1 :=
  (rtBz2ConcatSafe_exact remLen blen cap).2 (Or.inl h)

theorem rtBz2ConcatSafe_rejects_neg_blen (remLen blen cap : Int) (h : blen < 0) :
    rtBz2ConcatSafe remLen blen cap = -1 :=
  (rtBz2ConcatSafe_exact remLen blen cap).2 (Or.inr (Or.inl h))

theorem rtBz2ConcatSafe_rejects_over_cap (remLen blen cap : Int) (h : cap < remLen + blen) :
    rtBz2ConcatSafe remLen blen cap = -1 :=
  (rtBz2ConcatSafe_exact remLen blen cap).2 (Or.inr (Or.inr h))

theorem rtBz2ConcatSafe_comm (a b cap : Int) :
    rtBz2ConcatSafe a b cap = rtBz2ConcatSafe b a cap := by
  unfold rtBz2ConcatSafe
  by_cases h1 : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ cap
  · have h2 : 0 ≤ b ∧ 0 ≤ a ∧ b + a ≤ cap := ⟨h1.2.1, h1.1, by omega⟩
    simp [h1, h2]; omega
  · have h2 : ¬ (0 ≤ b ∧ 0 ≤ a ∧ b + a ≤ cap) := by
      intro ⟨x, y, z⟩; exact h1 ⟨y, x, by omega⟩
    simp [h1, h2]

theorem rtBz2ConcatSafe_bounds (remLen blen cap : Int) (hcap : 0 ≤ cap) :
    -1 ≤ rtBz2ConcatSafe remLen blen cap ∧ rtBz2ConcatSafe remLen blen cap ≤ cap := by
  unfold rtBz2ConcatSafe; split <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_json_depth_ok`. -/
def rtJsonDepthOk (depth maxDepth : Int) : Nat :=
  if 0 ≤ depth ∧ depth ≤ maxDepth then 1 else 0

theorem rtJsonDepthOk_exact (depth maxDepth : Int) :
    rtJsonDepthOk depth maxDepth = 1 ↔ 0 ≤ depth ∧ depth ≤ maxDepth := by
  unfold rtJsonDepthOk; by_cases h : 0 ≤ depth ∧ depth ≤ maxDepth <;> simp [h]

theorem rtJsonDepthOk_rejects_neg (depth maxDepth : Int) (h : depth < 0) :
    rtJsonDepthOk depth maxDepth = 0 := by
  unfold rtJsonDepthOk; split <;> omega

theorem rtJsonDepthOk_rejects_over_max (depth maxDepth : Int) (h : maxDepth < depth) :
    rtJsonDepthOk depth maxDepth = 0 := by
  unfold rtJsonDepthOk; split <;> omega

theorem rtJsonDepthOk_zero_ok (maxDepth : Int) (h : 0 ≤ maxDepth) :
    rtJsonDepthOk 0 maxDepth = 1 :=
  (rtJsonDepthOk_exact 0 maxDepth).2 ⟨by omega, h⟩

theorem rtJsonDepthOk_monotone_max (depth m1 m2 : Int)
    (h12 : m1 ≤ m2) (hok : rtJsonDepthOk depth m1 = 1) :
    rtJsonDepthOk depth m2 = 1 := by
  have ⟨a, b⟩ := (rtJsonDepthOk_exact depth m1).1 hok
  exact (rtJsonDepthOk_exact depth m2).2 ⟨a, by omega⟩

theorem rtJsonDepthOk_binary (depth maxDepth : Int) :
    rtJsonDepthOk depth maxDepth = 0 ∨ rtJsonDepthOk depth maxDepth = 1 := by
  unfold rtJsonDepthOk; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_mt_index_clamp`. -/
def rtMtIndexClamp (idx : Int) : Int :=
  if idx < 0 then 0 else if idx > 624 then 624 else idx

theorem rtMtIndexClamp_exact (idx : Int) :
    (idx < 0 → rtMtIndexClamp idx = 0) ∧
    (624 < idx → rtMtIndexClamp idx = 624) ∧
    (0 ≤ idx ∧ idx ≤ 624 → rtMtIndexClamp idx = idx) := by
  unfold rtMtIndexClamp
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    have h1 : ¬ idx < 0 := by omega
    simp [h1, h]
  · intro ⟨h1, h2⟩
    have ha : ¬ idx < 0 := by omega
    have hb : ¬ idx > 624 := by omega
    simp [ha, hb]

theorem rtMtIndexClamp_bounds (idx : Int) :
    0 ≤ rtMtIndexClamp idx ∧ rtMtIndexClamp idx ≤ 624 := by
  unfold rtMtIndexClamp; split <;> (try split) <;> omega

theorem rtMtIndexClamp_idempotent (idx : Int) :
    rtMtIndexClamp (rtMtIndexClamp idx) = rtMtIndexClamp idx :=
  (rtMtIndexClamp_exact (rtMtIndexClamp idx)).2.2 (rtMtIndexClamp_bounds idx)

theorem rtMtIndexClamp_monotone (a b : Int) (hab : a ≤ b) :
    rtMtIndexClamp a ≤ rtMtIndexClamp b := by
  unfold rtMtIndexClamp; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtMtIndexClamp_neg_zero (idx : Int) (h : idx < 0) :
    rtMtIndexClamp idx = 0 :=
  (rtMtIndexClamp_exact idx).1 h

theorem rtMtIndexClamp_over_624 (idx : Int) (h : 624 ≤ idx) :
    rtMtIndexClamp idx = 624 := by
  unfold rtMtIndexClamp; split <;> (try split) <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_io_read_avail`. -/
def rtIoReadAvail (pos curLen : Int) : Int :=
  if pos < curLen then curLen - pos else 0

theorem rtIoReadAvail_exact (pos curLen : Int) :
    (pos < curLen → rtIoReadAvail pos curLen = curLen - pos) ∧
    (curLen ≤ pos → rtIoReadAvail pos curLen = 0) := by
  unfold rtIoReadAvail; by_cases h : pos < curLen <;> simp [h] <;> omega

theorem rtIoReadAvail_nonneg (pos curLen : Int) :
    0 ≤ rtIoReadAvail pos curLen := by
  unfold rtIoReadAvail; split <;> omega

theorem rtIoReadAvail_past_eof_zero (pos curLen : Int) (h : curLen ≤ pos) :
    rtIoReadAvail pos curLen = 0 :=
  (rtIoReadAvail_exact pos curLen).2 h

theorem rtIoReadAvail_at_zero (curLen : Int) (h : 0 ≤ curLen) :
    rtIoReadAvail 0 curLen = curLen := by
  unfold rtIoReadAvail; split <;> omega

theorem rtIoReadAvail_conservation (pos curLen : Int) (h : pos ≤ curLen) :
    pos + rtIoReadAvail pos curLen = curLen := by
  unfold rtIoReadAvail; split <;> omega

theorem rtIoReadAvail_antitone_pos (p1 p2 curLen : Int) (h12 : p1 ≤ p2) :
    rtIoReadAvail p2 curLen ≤ rtIoReadAvail p1 curLen := by
  unfold rtIoReadAvail; split <;> (try split) <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_fmt_pad_clamp`. -/
def rtFmtPadClamp (pad : Int) : Int :=
  if pad < 0 then 0 else if pad > 10000000 then 10000000 else pad

theorem rtFmtPadClamp_exact (pad : Int) :
    (pad < 0 → rtFmtPadClamp pad = 0) ∧
    (10000000 < pad → rtFmtPadClamp pad = 10000000) ∧
    (0 ≤ pad ∧ pad ≤ 10000000 → rtFmtPadClamp pad = pad) := by
  unfold rtFmtPadClamp
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    have h1 : ¬ pad < 0 := by omega
    simp [h1, h]
  · intro ⟨h1, h2⟩
    have ha : ¬ pad < 0 := by omega
    have hb : ¬ pad > 10000000 := by omega
    simp [ha, hb]

theorem rtFmtPadClamp_bounds (pad : Int) :
    0 ≤ rtFmtPadClamp pad ∧ rtFmtPadClamp pad ≤ 10000000 := by
  unfold rtFmtPadClamp; split <;> (try split) <;> omega

theorem rtFmtPadClamp_idempotent (pad : Int) :
    rtFmtPadClamp (rtFmtPadClamp pad) = rtFmtPadClamp pad :=
  (rtFmtPadClamp_exact (rtFmtPadClamp pad)).2.2 (rtFmtPadClamp_bounds pad)

theorem rtFmtPadClamp_monotone (a b : Int) (hab : a ≤ b) :
    rtFmtPadClamp a ≤ rtFmtPadClamp b := by
  unfold rtFmtPadClamp; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtFmtPadClamp_neg_zero (pad : Int) (h : pad < 0) :
    rtFmtPadClamp pad = 0 :=
  (rtFmtPadClamp_exact pad).1 h

theorem rtFmtPadClamp_ceil (pad : Int) (h : 10000000 ≤ pad) :
    rtFmtPadClamp pad = 10000000 := by
  unfold rtFmtPadClamp; split <;> (try split) <;> omega

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_gc_trial_cap_ok`. -/
def rtGcTrialCapOk (n maxN : Int) : Nat :=
  if 0 ≤ n ∧ n ≤ maxN then 1 else 0

theorem rtGcTrialCapOk_exact (n maxN : Int) :
    rtGcTrialCapOk n maxN = 1 ↔ 0 ≤ n ∧ n ≤ maxN := by
  unfold rtGcTrialCapOk; by_cases h : 0 ≤ n ∧ n ≤ maxN <;> simp [h]

theorem rtGcTrialCapOk_rejects_neg (n maxN : Int) (h : n < 0) :
    rtGcTrialCapOk n maxN = 0 := by
  unfold rtGcTrialCapOk; split <;> omega

theorem rtGcTrialCapOk_rejects_over_max (n maxN : Int) (h : maxN < n) :
    rtGcTrialCapOk n maxN = 0 := by
  unfold rtGcTrialCapOk; split <;> omega

theorem rtGcTrialCapOk_zero_ok (maxN : Int) (h : 0 ≤ maxN) :
    rtGcTrialCapOk 0 maxN = 1 :=
  (rtGcTrialCapOk_exact 0 maxN).2 ⟨by omega, h⟩

theorem rtGcTrialCapOk_monotone_max (n m1 m2 : Int)
    (h12 : m1 ≤ m2) (hok : rtGcTrialCapOk n m1 = 1) :
    rtGcTrialCapOk n m2 = 1 := by
  have ⟨a, b⟩ := (rtGcTrialCapOk_exact n m1).1 hok
  exact (rtGcTrialCapOk_exact n m2).2 ⟨a, by omega⟩

theorem rtGcTrialCapOk_binary (n maxN : Int) :
    rtGcTrialCapOk n maxN = 0 ∨ rtGcTrialCapOk n maxN = 1 := by
  unfold rtGcTrialCapOk; split <;> simp

/-- Production mirror of `abi/wave3_jit_vm_rt_spec.taut::abi_rt_os_pad_width_clamp`. -/
def rtOsPadWidthClamp (w : Int) : Int :=
  if w < 0 then 0 else if w > 65536 then 65536 else w

theorem rtOsPadWidthClamp_exact (w : Int) :
    (w < 0 → rtOsPadWidthClamp w = 0) ∧
    (65536 < w → rtOsPadWidthClamp w = 65536) ∧
    (0 ≤ w ∧ w ≤ 65536 → rtOsPadWidthClamp w = w) := by
  unfold rtOsPadWidthClamp
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h
    have h1 : ¬ w < 0 := by omega
    simp [h1, h]
  · intro ⟨h1, h2⟩
    have ha : ¬ w < 0 := by omega
    have hb : ¬ w > 65536 := by omega
    simp [ha, hb]

theorem rtOsPadWidthClamp_bounds (w : Int) :
    0 ≤ rtOsPadWidthClamp w ∧ rtOsPadWidthClamp w ≤ 65536 := by
  unfold rtOsPadWidthClamp; split <;> (try split) <;> omega

theorem rtOsPadWidthClamp_idempotent (w : Int) :
    rtOsPadWidthClamp (rtOsPadWidthClamp w) = rtOsPadWidthClamp w :=
  (rtOsPadWidthClamp_exact (rtOsPadWidthClamp w)).2.2 (rtOsPadWidthClamp_bounds w)

theorem rtOsPadWidthClamp_monotone (a b : Int) (hab : a ≤ b) :
    rtOsPadWidthClamp a ≤ rtOsPadWidthClamp b := by
  unfold rtOsPadWidthClamp; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtOsPadWidthClamp_neg_zero (w : Int) (h : w < 0) :
    rtOsPadWidthClamp w = 0 :=
  (rtOsPadWidthClamp_exact w).1 h

theorem rtOsPadWidthClamp_ceil (w : Int) (h : 65536 ≤ w) :
    rtOsPadWidthClamp w = 65536 := by
  unfold rtOsPadWidthClamp; split <;> (try split) <;> omega

#print axioms vmConstByteOff_exact
#print axioms vmConstByteOff_oob_neg1
#print axioms vmConstByteOff_zero_nconsts
#print axioms vmConstByteOff_aligned8
#print axioms vmConstByteOff_injective
#print axioms vmConstByteOff_bounds
#print axioms vmExcCopyBytes_exact
#print axioms vmExcCopyBytes_rejects_neg
#print axioms vmExcCopyBytes_rejects_over_max
#print axioms vmExcCopyBytes_zero
#print axioms vmExcCopyBytes_aligned8
#print axioms vmExcCopyBytes_monotone
#print axioms vmExcPcOff_exact
#print axioms vmExcPcOff_rejects_neg
#print axioms vmExcPcOff_rejects_oob
#print axioms vmExcPcOff_empty_code
#print axioms vmExcPcOff_aligned8
#print axioms vmExcPcOff_injective
#print axioms vmRangeContainsOk_exact
#print axioms vmRangeContainsOk_step_zero
#print axioms vmRangeContainsOk_pos_start
#print axioms vmRangeContainsOk_pos_stop_excluded
#print axioms vmRangeContainsOk_neg_start
#print axioms vmRangeContainsOk_neg_stop_excluded
#print axioms vmRangeContainsOk_binary
#print axioms vmExtSliceStepOk_exact
#print axioms vmExtSliceStepOk_rejects_step0
#print axioms vmExtSliceStepOk_rejects_neg_idx
#print axioms vmExtSliceStepOk_rejects_oob
#print axioms vmExtSliceStepOk_empty_seq
#print axioms vmExtSliceStepOk_binary
#print axioms vmCallSlotByteOff_exact
#print axioms vmCallSlotByteOff_rejects_neg
#print axioms vmCallSlotByteOff_rejects_oob
#print axioms vmCallSlotByteOff_aligned8
#print axioms vmCallSlotByteOff_slot0
#print axioms vmCallSlotByteOff_injective
#print axioms vmPicTableOff_exact
#print axioms vmPicTableOff_rejects_neg
#print axioms vmPicTableOff_rejects_oob
#print axioms vmPicTableOff_aligned160
#print axioms vmPicTableOff_disjoint
#print axioms vmPicTableOff_aux0
#print axioms vmClsFieldTotalOk_exact
#print axioms vmClsFieldTotalOk_rejects_overflow
#print axioms vmClsFieldTotalOk_zero_fields
#print axioms vmClsFieldTotalOk_comm
#print axioms vmClsFieldTotalOk_bounds
#print axioms vmClsFieldTotalOk_monotone_cap
#print axioms jitOpCountBump_exact
#print axioms jitOpCountBump_positive
#print axioms jitOpCountBump_upper_bound
#print axioms jitOpCountBump_neg_resets
#print axioms jitOpCountBump_saturates_reset
#print axioms jitOpCountBump_strict_inc_in_range
#print axioms jitKbcV2FlagNorm_exact
#print axioms jitKbcV2FlagNorm_zero
#print axioms jitKbcV2FlagNorm_nonzero
#print axioms jitKbcV2FlagNorm_idempotent
#print axioms jitKbcV2FlagNorm_binary
#print axioms jitBlockLastInstIdx_exact
#print axioms jitBlockLastInstIdx_empty_block
#print axioms jitBlockLastInstIdx_rejects_oob
#print axioms jitBlockLastInstIdx_in_bounds
#print axioms jitBlockLastInstIdx_singleton
#print axioms jitBlockLastInstIdx_no_overflow
#print axioms jitIrCfgIterBudget_exact
#print axioms jitIrCfgIterBudget_ge_8
#print axioms jitIrCfgIterBudget_upper_bound
#print axioms jitIrCfgIterBudget_zero_fallback
#print axioms jitIrCfgIterBudget_over_cap_fallback
#print axioms jitIrCfgIterBudget_monotone_in_range
#print axioms jitOsrTripCount_exact
#print axioms jitOsrTripCount_step_zero
#print axioms jitOsrTripCount_nonneg
#print axioms jitOsrTripCount_empty_pos
#print axioms jitOsrTripCount_empty_neg
#print axioms jitOsrTripCount_unit_step_pos
#print axioms jitClassFieldByteOff_exact
#print axioms jitClassFieldByteOff_rejects_neg
#print axioms jitClassFieldByteOff_rejects_oob
#print axioms jitClassFieldByteOff_aligned8
#print axioms jitClassFieldByteOff_injective
#print axioms jitClassFieldByteOff_slot0
#print axioms jitMethodArgBudget_exact
#print axioms jitMethodArgBudget_rejects_neg
#print axioms jitMethodArgBudget_rejects_over
#print axioms jitMethodArgBudget_zero_allowed
#print axioms jitMethodArgBudget_monotone_max
#print axioms jitMethodArgBudget_binary
#print axioms jitVregInBounds_exact
#print axioms jitVregInBounds_rejects_neg
#print axioms jitVregInBounds_rejects_oob
#print axioms jitVregInBounds_empty
#print axioms jitVregInBounds_monotone_vsz
#print axioms jitVregInBounds_binary
#print axioms jitSaxpyAliasGuardOk_exact
#print axioms jitSaxpyAliasGuardOk_rejects_alias
#print axioms jitSaxpyAliasGuardOk_rejects_bad_len
#print axioms jitSaxpyAliasGuardOk_rejects_neg_src
#print axioms jitSaxpyAliasGuardOk_rejects_neg_dst
#print axioms jitSaxpyAliasGuardOk_symmetric
#print axioms jitFactKindValid_exact
#print axioms jitFactKindValid_rejects_neg
#print axioms jitFactKindValid_rejects_ge8
#print axioms jitFactKindValid_accepts_endpoints
#print axioms jitFactKindValid_binary
#print axioms rtIntMaxDigitsStatus_exact
#print axioms rtIntMaxDigitsStatus_zero_unlimited
#print axioms rtIntMaxDigitsStatus_rejects_below_640
#print axioms rtIntMaxDigitsStatus_rejects_neg
#print axioms rtIntMaxDigitsStatus_rejects_over_intmax
#print axioms rtIntMaxDigitsStatus_accepts_default_4300
#print axioms rtIntMaxDigitsStatus_plus1_no_overflow
#print axioms rtBigintBytesLenStatus_exact
#print axioms rtBigintBytesLenStatus_rejects_neg
#print axioms rtBigintBytesLenStatus_rejects_over_cap
#print axioms rtBigintBytesLenStatus_zero_ok
#print axioms rtBigintBytesLenStatus_cap_ok
#print axioms rtBigintBytesLenStatus_range
#print axioms rtListMoveIdxOk_exact
#print axioms rtListMoveIdxOk_rejects_null_items
#print axioms rtListMoveIdxOk_rejects_neg_idx
#print axioms rtListMoveIdxOk_rejects_oob
#print axioms rtListMoveIdxOk_aligned8
#print axioms rtListMoveIdxOk_injective
#print axioms rtShapedSlotValid_exact
#print axioms rtShapedSlotValid_rejects_neg
#print axioms rtShapedSlotValid_rejects_ge5
#print axioms rtShapedSlotValid_rejects_over_nf
#print axioms rtShapedSlotValid_accepts_0_to_4
#print axioms rtShapedSlotValid_binary
#print axioms rtPivotNfClamp_exact
#print axioms rtPivotNfClamp_bounds
#print axioms rtPivotNfClamp_idempotent
#print axioms rtPivotNfClamp_monotone
#print axioms rtPivotNfClamp_floor1
#print axioms rtPivotNfClamp_ceil4096
#print axioms rtBz2ConcatSafe_exact
#print axioms rtBz2ConcatSafe_rejects_neg_rem
#print axioms rtBz2ConcatSafe_rejects_neg_blen
#print axioms rtBz2ConcatSafe_rejects_over_cap
#print axioms rtBz2ConcatSafe_comm
#print axioms rtBz2ConcatSafe_bounds
#print axioms rtJsonDepthOk_exact
#print axioms rtJsonDepthOk_rejects_neg
#print axioms rtJsonDepthOk_rejects_over_max
#print axioms rtJsonDepthOk_zero_ok
#print axioms rtJsonDepthOk_monotone_max
#print axioms rtJsonDepthOk_binary
#print axioms rtMtIndexClamp_exact
#print axioms rtMtIndexClamp_bounds
#print axioms rtMtIndexClamp_idempotent
#print axioms rtMtIndexClamp_monotone
#print axioms rtMtIndexClamp_neg_zero
#print axioms rtMtIndexClamp_over_624
#print axioms rtIoReadAvail_exact
#print axioms rtIoReadAvail_nonneg
#print axioms rtIoReadAvail_past_eof_zero
#print axioms rtIoReadAvail_at_zero
#print axioms rtIoReadAvail_conservation
#print axioms rtIoReadAvail_antitone_pos
#print axioms rtFmtPadClamp_exact
#print axioms rtFmtPadClamp_bounds
#print axioms rtFmtPadClamp_idempotent
#print axioms rtFmtPadClamp_monotone
#print axioms rtFmtPadClamp_neg_zero
#print axioms rtFmtPadClamp_ceil
#print axioms rtGcTrialCapOk_exact
#print axioms rtGcTrialCapOk_rejects_neg
#print axioms rtGcTrialCapOk_rejects_over_max
#print axioms rtGcTrialCapOk_zero_ok
#print axioms rtGcTrialCapOk_monotone_max
#print axioms rtGcTrialCapOk_binary
#print axioms rtOsPadWidthClamp_exact
#print axioms rtOsPadWidthClamp_bounds
#print axioms rtOsPadWidthClamp_idempotent
#print axioms rtOsPadWidthClamp_monotone
#print axioms rtOsPadWidthClamp_neg_zero
#print axioms rtOsPadWidthClamp_ceil


-- =========================================================================
-- Section 44: Wave 4 Runtime Boundary, Codec, Collection, GC & GPU Kernels
-- (30 formally verified pure kernels wired 1:1 into `runtime/*.taut`)
-- =========================================================================

-- 44.1 Socket `recv`/`recvfrom` buffer cap clamp
def rtSockRecvCap (reqSz maxCap : Int) : Int :=
  if reqSz ≤ 0 then 0 else if reqSz > maxCap then maxCap else reqSz

theorem rtSockRecvCap_exact (reqSz maxCap : Int) (hm : 0 ≤ maxCap) :
    (reqSz ≤ 0 → rtSockRecvCap reqSz maxCap = 0) ∧
    (reqSz > maxCap → rtSockRecvCap reqSz maxCap = maxCap) ∧
    (0 < reqSz ∧ reqSz ≤ maxCap → rtSockRecvCap reqSz maxCap = reqSz) := by
  unfold rtSockRecvCap
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> omega

theorem rtSockRecvCap_bounds (reqSz maxCap : Int) (hm : 0 ≤ maxCap) :
    0 ≤ rtSockRecvCap reqSz maxCap ∧ rtSockRecvCap reqSz maxCap ≤ maxCap := by
  unfold rtSockRecvCap; split <;> (try split) <;> omega

theorem rtSockRecvCap_zero_cap (reqSz : Int) :
    rtSockRecvCap reqSz 0 = 0 := by
  unfold rtSockRecvCap; split <;> (try split) <;> omega

theorem rtSockRecvCap_neg_zero (reqSz maxCap : Int) (hn : reqSz ≤ 0) :
    rtSockRecvCap reqSz maxCap = 0 := by
  unfold rtSockRecvCap; split <;> omega

theorem rtSockRecvCap_monotone_req (a b maxCap : Int) (hm : 0 ≤ maxCap) (hab : a ≤ b) :
    rtSockRecvCap a maxCap ≤ rtSockRecvCap b maxCap := by
  unfold rtSockRecvCap; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtSockRecvCap_monotone_cap (reqSz c1 c2 : Int) (_h1 : 0 ≤ c1) (h12 : c1 ≤ c2) :
    rtSockRecvCap reqSz c1 ≤ rtSockRecvCap reqSz c2 := by
  unfold rtSockRecvCap; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtSockRecvCap_idempotent (reqSz maxCap : Int) (hm : 0 ≤ maxCap) :
    rtSockRecvCap (rtSockRecvCap reqSz maxCap) maxCap = rtSockRecvCap reqSz maxCap := by
  unfold rtSockRecvCap; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtSockRecvCap_no_heap_overflow (reqSz maxCap : Int) (hm : 0 ≤ maxCap) :
    rtSockRecvCap reqSz maxCap ≤ maxCap ∧ (reqSz > 0 → rtSockRecvCap reqSz maxCap ≤ reqSz) := by
  unfold rtSockRecvCap; split <;> (try split) <;> omega

-- 44.2 Socket `sendall` progress step guard
def rtSockSendStepOk (off sent total : Int) : Int :=
  if sent > 0 ∧ off ≤ total - sent then 1 else 0

theorem rtSockSendStepOk_exact (off sent total : Int) :
    (sent > 0 ∧ off ≤ total - sent → rtSockSendStepOk off sent total = 1) ∧
    (sent ≤ 0 ∨ off > total - sent → rtSockSendStepOk off sent total = 0) := by
  unfold rtSockSendStepOk
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtSockSendStepOk_binary (off sent total : Int) :
    rtSockSendStepOk off sent total = 0 ∨ rtSockSendStepOk off sent total = 1 := by
  unfold rtSockSendStepOk; split <;> omega

theorem rtSockSendStepOk_rejects_nonpos (off sent total : Int) (hs : sent ≤ 0) :
    rtSockSendStepOk off sent total = 0 := by
  unfold rtSockSendStepOk; split <;> omega

theorem rtSockSendStepOk_rejects_overshoot (off sent total : Int) (ho : off + sent > total) :
    rtSockSendStepOk off sent total = 0 := by
  unfold rtSockSendStepOk; split <;> omega

theorem rtSockSendStepOk_preserves_bound (off sent total : Int)
    (hok : rtSockSendStepOk off sent total = 1) :
    off < off + sent ∧ off + sent ≤ total := by
  unfold rtSockSendStepOk at hok; split at hok <;> omega

theorem rtSockSendStepOk_strict_progress (off sent total : Int)
    (hok : rtSockSendStepOk off sent total = 1) :
    total - (off + sent) < total - off := by
  unfold rtSockSendStepOk at hok; split at hok <;> omega

theorem rtSockSendStepOk_monotone_total (off sent t1 t2 : Int) (h12 : t1 ≤ t2) :
    rtSockSendStepOk off sent t1 ≤ rtSockSendStepOk off sent t2 := by
  unfold rtSockSendStepOk; split <;> (try split) <;> omega

-- 44.3 Streaming file/socket `read` cumulative byte counter overflow guard
def rtIoReadTotalCap (total got maxBytes : Int) : Int :=
  if got > 0 ∧ total ≤ maxBytes - got then total + got else -1

theorem rtIoReadTotalCap_exact (total got maxBytes : Int) :
    (got > 0 ∧ total ≤ maxBytes - got → rtIoReadTotalCap total got maxBytes = total + got) ∧
    (got ≤ 0 ∨ total > maxBytes - got → rtIoReadTotalCap total got maxBytes = -1) := by
  unfold rtIoReadTotalCap
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtIoReadTotalCap_bounds (total got maxBytes : Int) (ht : 0 ≤ total) (hm : 0 ≤ maxBytes) :
    -1 ≤ rtIoReadTotalCap total got maxBytes ∧ rtIoReadTotalCap total got maxBytes ≤ maxBytes := by
  unfold rtIoReadTotalCap; split <;> omega

theorem rtIoReadTotalCap_rejects_nonpos_got (total got maxBytes : Int) (hg : got ≤ 0) :
    rtIoReadTotalCap total got maxBytes = -1 := by
  unfold rtIoReadTotalCap; split <;> omega

theorem rtIoReadTotalCap_rejects_overflow (total got maxBytes : Int) (ho : total + got > maxBytes) :
    rtIoReadTotalCap total got maxBytes = -1 := by
  unfold rtIoReadTotalCap; split <;> omega

theorem rtIoReadTotalCap_strict_inc (total got maxBytes : Int)
    (hok : rtIoReadTotalCap total got maxBytes ≠ -1) :
    total < rtIoReadTotalCap total got maxBytes ∧ rtIoReadTotalCap total got maxBytes ≤ maxBytes := by
  unfold rtIoReadTotalCap at hok ⊢; split at hok <;> simp_all <;> omega

theorem rtIoReadTotalCap_at_zero (got maxBytes : Int) (hg : 0 < got) (hm : got ≤ maxBytes) :
    rtIoReadTotalCap 0 got maxBytes = got := by
  unfold rtIoReadTotalCap; split <;> omega

theorem rtIoReadTotalCap_full_rejects (maxBytes got : Int) (hg : 0 < got) :
    rtIoReadTotalCap maxBytes got maxBytes = -1 := by
  unfold rtIoReadTotalCap; split <;> omega

-- 44.4 IPv4 dotted-quad octet validator
def rtIpv4OctetValid (v : Int) : Int :=
  if 0 ≤ v ∧ v ≤ 255 then 1 else 0

theorem rtIpv4OctetValid_exact (v : Int) :
    (0 ≤ v ∧ v ≤ 255 → rtIpv4OctetValid v = 1) ∧
    (v < 0 ∨ v > 255 → rtIpv4OctetValid v = 0) := by
  unfold rtIpv4OctetValid
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtIpv4OctetValid_binary (v : Int) :
    rtIpv4OctetValid v = 0 ∨ rtIpv4OctetValid v = 1 := by
  unfold rtIpv4OctetValid; split <;> omega

theorem rtIpv4OctetValid_rejects_neg (v : Int) (hn : v < 0) :
    rtIpv4OctetValid v = 0 := by
  unfold rtIpv4OctetValid; split <;> omega

theorem rtIpv4OctetValid_rejects_256 (v : Int) (hb : 256 ≤ v) :
    rtIpv4OctetValid v = 0 := by
  unfold rtIpv4OctetValid; split <;> omega

theorem rtIpv4OctetValid_accepts_zero : rtIpv4OctetValid 0 = 1 := by
  unfold rtIpv4OctetValid; decide

theorem rtIpv4OctetValid_accepts_255 : rtIpv4OctetValid 255 = 1 := by
  unfold rtIpv4OctetValid; decide

theorem rtIpv4OctetValid_iff_u8 (v : Int) :
    rtIpv4OctetValid v = 1 ↔ (0 ≤ v ∧ v < 256) := by
  unfold rtIpv4OctetValid; split <;> omega

-- 44.5 TCP/UDP 16-bit port validator
def rtPortValid (port : Int) : Int :=
  if 0 ≤ port ∧ port ≤ 65535 then 1 else 0

theorem rtPortValid_exact (port : Int) :
    (0 ≤ port ∧ port ≤ 65535 → rtPortValid port = 1) ∧
    (port < 0 ∨ port > 65535 → rtPortValid port = 0) := by
  unfold rtPortValid
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtPortValid_binary (port : Int) :
    rtPortValid port = 0 ∨ rtPortValid port = 1 := by
  unfold rtPortValid; split <;> omega

theorem rtPortValid_rejects_neg (port : Int) (hn : port < 0) :
    rtPortValid port = 0 := by
  unfold rtPortValid; split <;> omega

theorem rtPortValid_rejects_65536 (port : Int) (hb : 65536 ≤ port) :
    rtPortValid port = 0 := by
  unfold rtPortValid; split <;> omega

theorem rtPortValid_accepts_zero : rtPortValid 0 = 1 := by
  unfold rtPortValid; decide

theorem rtPortValid_accepts_65535 : rtPortValid 65535 = 1 := by
  unfold rtPortValid; decide

theorem rtPortValid_iff_u16 (port : Int) :
    rtPortValid port = 1 ↔ (0 ≤ port ∧ port < 65536) := by
  unfold rtPortValid; split <;> omega

-- 44.6 `bytes.{ljust,rjust,center,zfill}` padding length planner
def rtBytesPadLen (width curLen maxPad : Int) : Int :=
  if width ≤ curLen then 0
  else if width - curLen > maxPad then -1
  else width - curLen

theorem rtBytesPadLen_exact (width curLen maxPad : Int) :
    (width ≤ curLen → rtBytesPadLen width curLen maxPad = 0) ∧
    (width > curLen ∧ width - curLen > maxPad → rtBytesPadLen width curLen maxPad = -1) ∧
    (width > curLen ∧ width - curLen ≤ maxPad → rtBytesPadLen width curLen maxPad = width - curLen) := by
  unfold rtBytesPadLen
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> omega

theorem rtBytesPadLen_bounds (width curLen maxPad : Int) (hm : 0 ≤ maxPad) :
    -1 ≤ rtBytesPadLen width curLen maxPad ∧ rtBytesPadLen width curLen maxPad ≤ maxPad := by
  unfold rtBytesPadLen; split <;> (try split) <;> omega

theorem rtBytesPadLen_narrow_zero (width curLen maxPad : Int) (hw : width ≤ curLen) :
    rtBytesPadLen width curLen maxPad = 0 := by
  unfold rtBytesPadLen; split <;> omega

theorem rtBytesPadLen_overflow_neg1 (width curLen maxPad : Int) (hm : 0 ≤ maxPad) (ho : width > curLen + maxPad) :
    rtBytesPadLen width curLen maxPad = -1 := by
  unfold rtBytesPadLen; split <;> (try split) <;> omega

theorem rtBytesPadLen_exact_sum (width curLen maxPad : Int)
    (h1 : curLen < width) (h2 : width - curLen ≤ maxPad) :
    curLen + rtBytesPadLen width curLen maxPad = width := by
  unfold rtBytesPadLen; split <;> (try split) <;> omega

theorem rtBytesPadLen_zero_cur (width maxPad : Int) (hw : 0 ≤ width) (hm : width ≤ maxPad) :
    rtBytesPadLen width 0 maxPad = width := by
  unfold rtBytesPadLen; split <;> (try split) <;> omega

theorem rtBytesPadLen_eq_cur_zero (curLen maxPad : Int) :
    rtBytesPadLen curLen curLen maxPad = 0 := by
  unfold rtBytesPadLen; split <;> omega

-- 44.7 `bytes.center`/`str.center` CPython left-pad parity split
def rtBytesCenterLeft (pad widthOdd : Int) : Int :=
  let half := pad / 2
  if widthOdd = 1 ∧ pad ≠ half * 2 then half + 1 else half

theorem rtBytesCenterLeft_exact (pad widthOdd : Int) :
    (widthOdd = 1 ∧ pad ≠ (pad / 2) * 2 → rtBytesCenterLeft pad widthOdd = pad / 2 + 1) ∧
    (widthOdd ≠ 1 ∨ pad = (pad / 2) * 2 → rtBytesCenterLeft pad widthOdd = pad / 2) := by
  unfold rtBytesCenterLeft; dsimp only
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtBytesCenterLeft_bounds (pad widthOdd : Int) (hp : 0 ≤ pad) :
    0 ≤ rtBytesCenterLeft pad widthOdd ∧ rtBytesCenterLeft pad widthOdd ≤ pad := by
  unfold rtBytesCenterLeft; dsimp only; split <;> omega

theorem rtBytesCenterLeft_balanced (pad widthOdd : Int) (_hp : 0 ≤ pad) :
    -1 ≤ rtBytesCenterLeft pad widthOdd - (pad - rtBytesCenterLeft pad widthOdd) ∧
    rtBytesCenterLeft pad widthOdd - (pad - rtBytesCenterLeft pad widthOdd) ≤ 1 := by
  unfold rtBytesCenterLeft; dsimp only; split <;> omega

theorem rtBytesCenterLeft_even_half (pad widthOdd : Int) (he : pad = (pad / 2) * 2) :
    rtBytesCenterLeft pad widthOdd = pad / 2 := by
  unfold rtBytesCenterLeft; dsimp only; split <;> omega

theorem rtBytesCenterLeft_zero (widthOdd : Int) :
    rtBytesCenterLeft 0 widthOdd = 0 := by
  unfold rtBytesCenterLeft; dsimp only; split <;> omega

theorem rtBytesCenterLeft_one_odd : rtBytesCenterLeft 1 1 = 1 := by
  unfold rtBytesCenterLeft; decide

theorem rtBytesCenterLeft_one_even : rtBytesCenterLeft 1 0 = 0 := by
  unfold rtBytesCenterLeft; decide

theorem rtBytesCenterLeft_right_nonneg (pad widthOdd : Int) (hp : 0 ≤ pad) :
    0 ≤ pad - rtBytesCenterLeft pad widthOdd := by
  unfold rtBytesCenterLeft; dsimp only; split <;> omega

-- 44.8 RFC 3629 UTF-8 leading-byte sequence length classifier
def rtUtf8SeqLen (b0 : Int) : Int :=
  if b0 < 192 then 1 else if b0 < 224 then 2 else if b0 < 240 then 3 else 4

theorem rtUtf8SeqLen_exact (b0 : Int) :
    (b0 < 192 → rtUtf8SeqLen b0 = 1) ∧
    (192 ≤ b0 ∧ b0 < 224 → rtUtf8SeqLen b0 = 2) ∧
    (224 ≤ b0 ∧ b0 < 240 → rtUtf8SeqLen b0 = 3) ∧
    (240 ≤ b0 → rtUtf8SeqLen b0 = 4) := by
  unfold rtUtf8SeqLen
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtUtf8SeqLen_bounds (b0 : Int) :
    1 ≤ rtUtf8SeqLen b0 ∧ rtUtf8SeqLen b0 ≤ 4 := by
  unfold rtUtf8SeqLen; split <;> (try split) <;> (try split) <;> omega

theorem rtUtf8SeqLen_ascii_is_1 (b0 : Int) (ha : b0 < 128) :
    rtUtf8SeqLen b0 = 1 := by
  unfold rtUtf8SeqLen; split <;> omega

theorem rtUtf8SeqLen_monotone (a b : Int) (hab : a ≤ b) :
    rtUtf8SeqLen a ≤ rtUtf8SeqLen b := by
  unfold rtUtf8SeqLen
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtUtf8SeqLen_pos (b0 : Int) :
    0 < rtUtf8SeqLen b0 := by
  unfold rtUtf8SeqLen; split <;> (try split) <;> (try split) <;> omega

theorem rtUtf8SeqLen_cont_is_1 (b0 : Int) (h1 : 128 ≤ b0) (h2 : b0 < 192) :
    rtUtf8SeqLen b0 = 1 := by
  unfold rtUtf8SeqLen; split <;> omega

theorem rtUtf8SeqLen_4byte_max (b0 : Int) (h : 240 ≤ b0) :
    rtUtf8SeqLen b0 = 4 := by
  unfold rtUtf8SeqLen; split <;> (try split) <;> (try split) <;> omega

-- 44.9 Python slice endpoint normalization
def rtSliceBoundClamp (v n : Int) : Int :=
  if v < 0 - n then 0
  else if v < 0 then n + v
  else if v > n then n
  else v

theorem rtSliceBoundClamp_exact (v n : Int) (hn : 0 ≤ n) :
    (v < 0 - n → rtSliceBoundClamp v n = 0) ∧
    (0 - n ≤ v ∧ v < 0 → rtSliceBoundClamp v n = n + v) ∧
    (0 ≤ v ∧ v ≤ n → rtSliceBoundClamp v n = v) ∧
    (v > n → rtSliceBoundClamp v n = n) := by
  unfold rtSliceBoundClamp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtSliceBoundClamp_bounds (v n : Int) (hn : 0 ≤ n) :
    0 ≤ rtSliceBoundClamp v n ∧ rtSliceBoundClamp v n ≤ n := by
  unfold rtSliceBoundClamp; split <;> (try split) <;> (try split) <;> omega

theorem rtSliceBoundClamp_zero_len (v : Int) :
    rtSliceBoundClamp v 0 = 0 := by
  unfold rtSliceBoundClamp; split <;> (try split) <;> (try split) <;> omega

theorem rtSliceBoundClamp_idempotent (v n : Int) (hn : 0 ≤ n) :
    rtSliceBoundClamp (rtSliceBoundClamp v n) n = rtSliceBoundClamp v n := by
  unfold rtSliceBoundClamp
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtSliceBoundClamp_neg_one (n : Int) (hn : 1 ≤ n) :
    rtSliceBoundClamp (-1) n = n - 1 := by
  unfold rtSliceBoundClamp; split <;> (try split) <;> omega

theorem rtSliceBoundClamp_monotone_nonneg (a b n : Int) (hn : 0 ≤ n) (ha : 0 ≤ a) (hab : a ≤ b) :
    rtSliceBoundClamp a n ≤ rtSliceBoundClamp b n := by
  unfold rtSliceBoundClamp
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtSliceBoundClamp_monotone_neg (a b n : Int) (hn : 0 ≤ n) (hb : b < 0) (hab : a ≤ b) :
    rtSliceBoundClamp a n ≤ rtSliceBoundClamp b n := by
  unfold rtSliceBoundClamp
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

-- 44.10 Bounded regex fast-search local window length
def rtReWindowLen (bn pos maxWin : Int) : Int :=
  if pos ≥ bn then 0
  else if bn - pos > maxWin then maxWin
  else bn - pos

theorem rtReWindowLen_exact (bn pos maxWin : Int) :
    (pos ≥ bn → rtReWindowLen bn pos maxWin = 0) ∧
    (pos < bn ∧ bn - pos > maxWin → rtReWindowLen bn pos maxWin = maxWin) ∧
    (pos < bn ∧ bn - pos ≤ maxWin → rtReWindowLen bn pos maxWin = bn - pos) := by
  unfold rtReWindowLen
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> omega

theorem rtReWindowLen_bounds (bn pos maxWin : Int) (hm : 1 ≤ maxWin) :
    0 ≤ rtReWindowLen bn pos maxWin ∧ rtReWindowLen bn pos maxWin ≤ maxWin := by
  unfold rtReWindowLen; split <;> (try split) <;> omega

theorem rtReWindowLen_fits_in_buf (bn pos maxWin : Int) (_hm : 1 ≤ maxWin) (hp : pos ≤ bn) :
    pos + rtReWindowLen bn pos maxWin ≤ bn := by
  unfold rtReWindowLen; split <;> (try split) <;> omega

theorem rtReWindowLen_pos_before_eof (bn pos maxWin : Int) (hm : 1 ≤ maxWin) (hp : pos < bn) :
    1 ≤ rtReWindowLen bn pos maxWin := by
  unfold rtReWindowLen; split <;> (try split) <;> omega

theorem rtReWindowLen_eof_zero (bn pos maxWin : Int) (hp : bn ≤ pos) :
    rtReWindowLen bn pos maxWin = 0 := by
  unfold rtReWindowLen; split <;> omega

theorem rtReWindowLen_antitone_pos (bn p1 p2 maxWin : Int) (hm : 1 ≤ maxWin) (h12 : p1 ≤ p2) :
    rtReWindowLen bn p2 maxWin ≤ rtReWindowLen bn p1 maxWin := by
  unfold rtReWindowLen; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtReWindowLen_monotone_cap (bn pos w1 w2 : Int) (_h1 : 1 ≤ w1) (h12 : w1 ≤ w2) :
    rtReWindowLen bn pos w1 ≤ rtReWindowLen bn pos w2 := by
  unfold rtReWindowLen; split <;> (try split) <;> (try split) <;> (try split) <;> omega

-- 44.11 Regex NFA/AST node index bounds predicate
def rtReNodeValid (nid nNodes : Int) : Int :=
  if 0 ≤ nid ∧ nid < nNodes then 1 else 0

theorem rtReNodeValid_exact (nid nNodes : Int) :
    (0 ≤ nid ∧ nid < nNodes → rtReNodeValid nid nNodes = 1) ∧
    (nid < 0 ∨ nid ≥ nNodes → rtReNodeValid nid nNodes = 0) := by
  unfold rtReNodeValid
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtReNodeValid_binary (nid nNodes : Int) :
    rtReNodeValid nid nNodes = 0 ∨ rtReNodeValid nid nNodes = 1 := by
  unfold rtReNodeValid; split <;> omega

theorem rtReNodeValid_rejects_neg (nid nNodes : Int) (hn : nid < 0) :
    rtReNodeValid nid nNodes = 0 := by
  unfold rtReNodeValid; split <;> omega

theorem rtReNodeValid_rejects_oob (nid nNodes : Int) (ho : nNodes ≤ nid) :
    rtReNodeValid nid nNodes = 0 := by
  unfold rtReNodeValid; split <;> omega

theorem rtReNodeValid_empty_prog (nid : Int) :
    rtReNodeValid nid 0 = 0 := by
  unfold rtReNodeValid; split <;> omega

theorem rtReNodeValid_monotone_len (nid n1 n2 : Int) (h12 : n1 ≤ n2) :
    rtReNodeValid nid n1 ≤ rtReNodeValid nid n2 := by
  unfold rtReNodeValid; split <;> (try split) <;> omega

theorem rtReNodeValid_root_ok (nNodes : Int) (hn : 1 ≤ nNodes) :
    rtReNodeValid 0 nNodes = 1 := by
  unfold rtReNodeValid; split <;> omega

-- 44.12 Expat XML DOCTYPE header end-offset clamp
def rtExpatHdrLimit (subSt dtE maxN : Int) : Int :=
  let raw := if subSt > 0 then subSt - 1 else if dtE > 0 then dtE - 1 else 0
  if raw > maxN then maxN else raw

theorem rtExpatHdrLimit_exact (subSt dtE maxN : Int) (hm : 0 ≤ maxN) :
    (subSt > 0 ∧ subSt - 1 ≤ maxN → rtExpatHdrLimit subSt dtE maxN = subSt - 1) ∧
    (subSt > 0 ∧ subSt - 1 > maxN → rtExpatHdrLimit subSt dtE maxN = maxN) ∧
    (subSt ≤ 0 ∧ dtE > 0 ∧ dtE - 1 ≤ maxN → rtExpatHdrLimit subSt dtE maxN = dtE - 1) ∧
    (subSt ≤ 0 ∧ dtE > 0 ∧ dtE - 1 > maxN → rtExpatHdrLimit subSt dtE maxN = maxN) ∧
    (subSt ≤ 0 ∧ dtE ≤ 0 → rtExpatHdrLimit subSt dtE maxN = 0) := by
  unfold rtExpatHdrLimit; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtExpatHdrLimit_bounds (subSt dtE maxN : Int) (hm : 0 ≤ maxN) :
    0 ≤ rtExpatHdrLimit subSt dtE maxN ∧ rtExpatHdrLimit subSt dtE maxN ≤ maxN := by
  unfold rtExpatHdrLimit; dsimp only; split <;> (try split) <;> (try split) <;> omega

theorem rtExpatHdrLimit_zero_max (subSt dtE : Int) :
    rtExpatHdrLimit subSt dtE 0 = 0 := by
  unfold rtExpatHdrLimit; dsimp only; split <;> (try split) <;> (try split) <;> omega

theorem rtExpatHdrLimit_no_sub_uses_dtE (dtE maxN : Int) (hd : 0 < dtE) (hm : dtE - 1 ≤ maxN) :
    rtExpatHdrLimit (-1) dtE maxN = dtE - 1 := by
  unfold rtExpatHdrLimit; dsimp only; split <;> (try split) <;> (try split) <;> omega

theorem rtExpatHdrLimit_sub_strictly_before (subSt dtE maxN : Int) (hs : 0 < subSt) (_hm : 0 ≤ maxN) :
    rtExpatHdrLimit subSt dtE maxN < subSt := by
  unfold rtExpatHdrLimit; dsimp only; split <;> (try split) <;> omega

theorem rtExpatHdrLimit_monotone_max (subSt dtE m1 m2 : Int) (h1 : 0 ≤ m1) (h12 : m1 ≤ m2) :
    rtExpatHdrLimit subSt dtE m1 ≤ rtExpatHdrLimit subSt dtE m2 := by
  unfold rtExpatHdrLimit; dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtExpatHdrLimit_empty_doc : rtExpatHdrLimit 0 0 0 = 0 := by
  unfold rtExpatHdrLimit; decide

-- 44.13 CSV single-byte ASCII delimiter validator
def rtCsvDelimValid (b : Int) : Int :=
  if 1 ≤ b ∧ b ≤ 127 ∧ b ≠ 10 ∧ b ≠ 13 then 1 else 0

theorem rtCsvDelimValid_exact (b : Int) :
    (1 ≤ b ∧ b ≤ 127 ∧ b ≠ 10 ∧ b ≠ 13 → rtCsvDelimValid b = 1) ∧
    (b < 1 ∨ b > 127 ∨ b = 10 ∨ b = 13 → rtCsvDelimValid b = 0) := by
  unfold rtCsvDelimValid
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtCsvDelimValid_binary (b : Int) :
    rtCsvDelimValid b = 0 ∨ rtCsvDelimValid b = 1 := by
  unfold rtCsvDelimValid; split <;> omega

theorem rtCsvDelimValid_rejects_nul : rtCsvDelimValid 0 = 0 := by
  unfold rtCsvDelimValid; decide

theorem rtCsvDelimValid_rejects_lf : rtCsvDelimValid 10 = 0 := by
  unfold rtCsvDelimValid; decide

theorem rtCsvDelimValid_rejects_cr : rtCsvDelimValid 13 = 0 := by
  unfold rtCsvDelimValid; decide

theorem rtCsvDelimValid_rejects_non_ascii (b : Int) (h : 128 ≤ b) :
    rtCsvDelimValid b = 0 := by
  unfold rtCsvDelimValid; split <;> omega

theorem rtCsvDelimValid_accepts_comma_tab :
    rtCsvDelimValid 44 = 1 ∧ rtCsvDelimValid 9 = 1 := by
  unfold rtCsvDelimValid; decide

-- 44.14 Python `int(s, base)` radix validator
def rtIntBaseValid (base : Int) : Int :=
  if base = 0 ∨ (2 ≤ base ∧ base ≤ 36) then 1 else 0

theorem rtIntBaseValid_exact (base : Int) :
    (base = 0 ∨ (2 ≤ base ∧ base ≤ 36) → rtIntBaseValid base = 1) ∧
    (base ≠ 0 ∧ (base < 2 ∨ base > 36) → rtIntBaseValid base = 0) := by
  unfold rtIntBaseValid
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtIntBaseValid_binary (base : Int) :
    rtIntBaseValid base = 0 ∨ rtIntBaseValid base = 1 := by
  unfold rtIntBaseValid; split <;> omega

theorem rtIntBaseValid_rejects_one : rtIntBaseValid 1 = 0 := by
  unfold rtIntBaseValid; decide

theorem rtIntBaseValid_rejects_neg (base : Int) (hn : base < 0) :
    rtIntBaseValid base = 0 := by
  unfold rtIntBaseValid; split <;> omega

theorem rtIntBaseValid_rejects_37 (base : Int) (hb : 37 ≤ base) :
    rtIntBaseValid base = 0 := by
  unfold rtIntBaseValid; split <;> omega

theorem rtIntBaseValid_accepts_std_radices :
    rtIntBaseValid 0 = 1 ∧ rtIntBaseValid 2 = 1 ∧ rtIntBaseValid 8 = 1 ∧
    rtIntBaseValid 10 = 1 ∧ rtIntBaseValid 16 = 1 ∧ rtIntBaseValid 36 = 1 := by
  unfold rtIntBaseValid; decide

theorem rtIntBaseValid_nonzero_ge2 (base : Int) (h1 : rtIntBaseValid base = 1) (h2 : base ≠ 0) :
    2 ≤ base ∧ base ≤ 36 := by
  unfold rtIntBaseValid at h1; split at h1 <;> omega

-- 44.15 `binascii.hexlify` bounded `|bps|`
def rtBinasciiBpsAbs (bps : Int) : Int :=
  if bps < 0 then 0 - bps else bps

theorem rtBinasciiBpsAbs_exact (bps : Int) :
    (bps < 0 → rtBinasciiBpsAbs bps = 0 - bps) ∧
    (bps ≥ 0 → rtBinasciiBpsAbs bps = bps) := by
  unfold rtBinasciiBpsAbs
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtBinasciiBpsAbs_nonneg (bps : Int) :
    0 ≤ rtBinasciiBpsAbs bps := by
  unfold rtBinasciiBpsAbs; split <;> omega

theorem rtBinasciiBpsAbs_even (bps : Int) :
    rtBinasciiBpsAbs (-bps) = rtBinasciiBpsAbs bps := by
  unfold rtBinasciiBpsAbs; split <;> (try split) <;> omega

theorem rtBinasciiBpsAbs_idempotent (bps : Int) :
    rtBinasciiBpsAbs (rtBinasciiBpsAbs bps) = rtBinasciiBpsAbs bps := by
  unfold rtBinasciiBpsAbs; split <;> (try split) <;> omega

theorem rtBinasciiBpsAbs_zero_iff (bps : Int) :
    rtBinasciiBpsAbs bps = 0 ↔ bps = 0 := by
  unfold rtBinasciiBpsAbs; split <;> omega

theorem rtBinasciiBpsAbs_bounded (bps : Int) (h1 : -1073741824 ≤ bps) (h2 : bps ≤ 1073741824) :
    0 ≤ rtBinasciiBpsAbs bps ∧ rtBinasciiBpsAbs bps ≤ 1073741824 := by
  unfold rtBinasciiBpsAbs; split <;> omega

theorem rtBinasciiBpsAbs_triangle (a b : Int) :
    rtBinasciiBpsAbs (a + b) ≤ rtBinasciiBpsAbs a + rtBinasciiBpsAbs b := by
  unfold rtBinasciiBpsAbs; split <;> (try split) <;> (try split) <;> omega

-- 44.16 `time.strftime` bounded `|year|`
def rtTimeYearAbs (y : Int) : Int :=
  if y < 0 then 0 - y else y

theorem rtTimeYearAbs_exact (y : Int) :
    (y < 0 → rtTimeYearAbs y = 0 - y) ∧
    (y ≥ 0 → rtTimeYearAbs y = y) := by
  unfold rtTimeYearAbs
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtTimeYearAbs_nonneg (y : Int) :
    0 ≤ rtTimeYearAbs y := by
  unfold rtTimeYearAbs; split <;> omega

theorem rtTimeYearAbs_even (y : Int) :
    rtTimeYearAbs (-y) = rtTimeYearAbs y := by
  unfold rtTimeYearAbs; split <;> (try split) <;> omega

theorem rtTimeYearAbs_idempotent (y : Int) :
    rtTimeYearAbs (rtTimeYearAbs y) = rtTimeYearAbs y := by
  unfold rtTimeYearAbs; split <;> (try split) <;> omega

theorem rtTimeYearAbs_zero_iff (y : Int) :
    rtTimeYearAbs y = 0 ↔ y = 0 := by
  unfold rtTimeYearAbs; split <;> omega

theorem rtTimeYearAbs_bounded (y : Int) (h1 : -1000000000 ≤ y) (h2 : y ≤ 1000000000) :
    0 ≤ rtTimeYearAbs y ∧ rtTimeYearAbs y ≤ 1000000000 := by
  unfold rtTimeYearAbs; split <;> omega

theorem rtTimeYearAbs_pos_nonzero (y : Int) (h : y ≠ 0) :
    1 ≤ rtTimeYearAbs y := by
  unfold rtTimeYearAbs; split <;> omega

-- 44.17 `BigInt / BigInt -> Float64` IEEE-754 biased exponent classifier
def rtBigintF64ExpBiased (exp2 : Int) : Int :=
  if exp2 < -1022 then 0 else if exp2 > 1023 then 2047 else exp2 + 1023

theorem rtBigintF64ExpBiased_exact (exp2 : Int) :
    (exp2 < -1022 → rtBigintF64ExpBiased exp2 = 0) ∧
    (exp2 > 1023 → rtBigintF64ExpBiased exp2 = 2047) ∧
    (-1022 ≤ exp2 ∧ exp2 ≤ 1023 → rtBigintF64ExpBiased exp2 = exp2 + 1023) := by
  unfold rtBigintF64ExpBiased
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> omega

theorem rtBigintF64ExpBiased_bounds (exp2 : Int) :
    0 ≤ rtBigintF64ExpBiased exp2 ∧ rtBigintF64ExpBiased exp2 ≤ 2047 := by
  unfold rtBigintF64ExpBiased; split <;> (try split) <;> omega

theorem rtBigintF64ExpBiased_normal_range (exp2 : Int) (h1 : -1022 ≤ exp2) (h2 : exp2 ≤ 1023) :
    1 ≤ rtBigintF64ExpBiased exp2 ∧ rtBigintF64ExpBiased exp2 ≤ 2046 := by
  unfold rtBigintF64ExpBiased; split <;> (try split) <;> omega

theorem rtBigintF64ExpBiased_subnormal_zero (exp2 : Int) (h : exp2 < -1022) :
    rtBigintF64ExpBiased exp2 = 0 := by
  unfold rtBigintF64ExpBiased; split <;> omega

theorem rtBigintF64ExpBiased_overflow_2047 (exp2 : Int) (h : 1023 < exp2) :
    rtBigintF64ExpBiased exp2 = 2047 := by
  unfold rtBigintF64ExpBiased; split <;> (try split) <;> omega

theorem rtBigintF64ExpBiased_monotone (a b : Int) (hab : a ≤ b) :
    rtBigintF64ExpBiased a ≤ rtBigintF64ExpBiased b := by
  unfold rtBigintF64ExpBiased; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtBigintF64ExpBiased_injective_normal (a b : Int)
    (ha1 : -1022 ≤ a) (ha2 : a ≤ 1023) (hb1 : -1022 ≤ b) (hb2 : b ≤ 1023)
    (heq : rtBigintF64ExpBiased a = rtBigintF64ExpBiased b) : a = b := by
  unfold rtBigintF64ExpBiased at heq; split at heq <;> (try split at heq) <;> omega

theorem rtBigintF64ExpBiased_unit : rtBigintF64ExpBiased 0 = 1023 := by
  unfold rtBigintF64ExpBiased; decide

-- 44.18 `hashlib` cryptographic digest byte-size table
def rtHashDigestBytes (alg : Int) : Int :=
  if alg = 1 then 16
  else if alg = 2 then 20
  else if alg = 3 then 28
  else if alg = 4 then 64
  else if alg = 5 then 48
  else 32

theorem rtHashDigestBytes_exact (alg : Int) :
    (alg = 1 → rtHashDigestBytes alg = 16) ∧
    (alg = 2 → rtHashDigestBytes alg = 20) ∧
    (alg = 3 → rtHashDigestBytes alg = 28) ∧
    (alg = 4 → rtHashDigestBytes alg = 64) ∧
    (alg = 5 → rtHashDigestBytes alg = 48) ∧
    (alg ≠ 1 ∧ alg ≠ 2 ∧ alg ≠ 3 ∧ alg ≠ 4 ∧ alg ≠ 5 → rtHashDigestBytes alg = 32) := by
  unfold rtHashDigestBytes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtHashDigestBytes_bounds (alg : Int) :
    16 ≤ rtHashDigestBytes alg ∧ rtHashDigestBytes alg ≤ 64 := by
  unfold rtHashDigestBytes
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtHashDigestBytes_aligned4 (alg : Int) :
    rtHashDigestBytes alg % 4 = 0 := by
  unfold rtHashDigestBytes
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtHashDigestBytes_sha256_default : rtHashDigestBytes 0 = 32 := by
  unfold rtHashDigestBytes; decide

theorem rtHashDigestBytes_md5 : rtHashDigestBytes 1 = 16 := by
  unfold rtHashDigestBytes; decide

theorem rtHashDigestBytes_sha512_max : rtHashDigestBytes 4 = 64 := by
  unfold rtHashDigestBytes; decide

theorem rtHashDigestBytes_hex_len_bounds (alg : Int) :
    32 ≤ rtHashDigestBytes alg * 2 ∧ rtHashDigestBytes alg * 2 ≤ 128 := by
  unfold rtHashDigestBytes
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

-- 44.19 RFC 1950 Adler-32 single-byte modulo-65521 step
def rtZlibAdlerStep (s1 b : Int) : Int :=
  if s1 + b ≥ 65521 then s1 + b - 65521 else s1 + b

theorem rtZlibAdlerStep_exact (s1 b : Int) :
    (s1 + b ≥ 65521 → rtZlibAdlerStep s1 b = s1 + b - 65521) ∧
    (s1 + b < 65521 → rtZlibAdlerStep s1 b = s1 + b) := by
  unfold rtZlibAdlerStep
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtZlibAdlerStep_bounds (s1 b : Int) (hs1 : 0 ≤ s1) (hs2 : s1 ≤ 65520)
    (hb1 : 0 ≤ b) (hb2 : b ≤ 255) :
    0 ≤ rtZlibAdlerStep s1 b ∧ rtZlibAdlerStep s1 b ≤ 65520 := by
  unfold rtZlibAdlerStep; split <;> omega

theorem rtZlibAdlerStep_eq_emod (s1 b : Int) (hs1 : 0 ≤ s1) (hs2 : s1 ≤ 65520)
    (hb1 : 0 ≤ b) (hb2 : b ≤ 255) :
    rtZlibAdlerStep s1 b = (s1 + b) % 65521 := by
  unfold rtZlibAdlerStep; split <;> omega

theorem rtZlibAdlerStep_zero_byte (s1 : Int) (hs1 : 0 ≤ s1) (hs2 : s1 ≤ 65520) :
    rtZlibAdlerStep s1 0 = s1 := by
  unfold rtZlibAdlerStep; split <;> omega

theorem rtZlibAdlerStep_wrap_max : rtZlibAdlerStep 65520 1 = 0 := by
  unfold rtZlibAdlerStep; decide

theorem rtZlibAdlerStep_wrap_255 : rtZlibAdlerStep 65520 255 = 254 := by
  unfold rtZlibAdlerStep; decide

theorem rtZlibAdlerStep_injective_in_b (s1 b1 b2 : Int)
    (_hs1 : 0 ≤ s1) (_hs2 : s1 ≤ 65520)
    (h1a : 0 ≤ b1) (h1b : b1 ≤ 255) (h2a : 0 ≤ b2) (h2b : b2 ≤ 255)
    (heq : rtZlibAdlerStep s1 b1 = rtZlibAdlerStep s1 b2) : b1 = b2 := by
  unfold rtZlibAdlerStep at heq; split at heq <;> (try split at heq) <;> omega

-- 44.20 Base64 decoded output buffer upper bound
def rtB64MaxDecoded (n : Int) : Int :=
  (n * 3) / 4 + 4

theorem rtB64MaxDecoded_exact (n : Int) :
    rtB64MaxDecoded n = (n * 3) / 4 + 4 := rfl

theorem rtB64MaxDecoded_bounds (n : Int) (h1 : 0 ≤ n) (h2 : n ≤ 134217728) :
    4 ≤ rtB64MaxDecoded n ∧ rtB64MaxDecoded n ≤ 100663300 := by
  unfold rtB64MaxDecoded; omega

theorem rtB64MaxDecoded_zero : rtB64MaxDecoded 0 = 4 := by
  unfold rtB64MaxDecoded; decide

theorem rtB64MaxDecoded_monotone (a b : Int) (_ha : 0 ≤ a) (hab : a ≤ b) :
    rtB64MaxDecoded a ≤ rtB64MaxDecoded b := by
  unfold rtB64MaxDecoded; omega

theorem rtB64MaxDecoded_quad_exact (k : Int) (_hk : 0 ≤ k) :
    rtB64MaxDecoded (4 * k) = 3 * k + 4 := by
  unfold rtB64MaxDecoded; omega

theorem rtB64MaxDecoded_covers_3_per_4 (n : Int) (_hn : 0 ≤ n) :
    (n / 4) * 3 + 3 < rtB64MaxDecoded n := by
  unfold rtB64MaxDecoded; omega

theorem rtB64MaxDecoded_le_n_plus_4 (n : Int) (hn : 0 ≤ n) :
    rtB64MaxDecoded n ≤ n + 4 := by
  unfold rtB64MaxDecoded; omega

-- 44.21 Asyncio event-loop ring-buffer capacity growth planner
def rtEvloopGrowCap (curCap maxCap : Int) : Int :=
  if curCap < 8 then 8
  else if curCap ≥ maxCap then -1
  else if curCap > maxCap / 2 then maxCap
  else curCap * 2

theorem rtEvloopGrowCap_exact (curCap maxCap : Int) :
    (curCap < 8 → rtEvloopGrowCap curCap maxCap = 8) ∧
    (8 ≤ curCap ∧ curCap ≥ maxCap → rtEvloopGrowCap curCap maxCap = -1) ∧
    (8 ≤ curCap ∧ curCap < maxCap ∧ curCap > maxCap / 2 → rtEvloopGrowCap curCap maxCap = maxCap) ∧
    (8 ≤ curCap ∧ curCap < maxCap ∧ curCap ≤ maxCap / 2 → rtEvloopGrowCap curCap maxCap = curCap * 2) := by
  unfold rtEvloopGrowCap
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtEvloopGrowCap_bounds (curCap maxCap : Int) (_hc : 0 ≤ curCap) (hm : 8 ≤ maxCap) :
    -1 ≤ rtEvloopGrowCap curCap maxCap ∧ rtEvloopGrowCap curCap maxCap ≤ maxCap := by
  unfold rtEvloopGrowCap; split <;> (try split) <;> (try split) <;> omega

theorem rtEvloopGrowCap_strict_growth (curCap maxCap : Int) (_hc : 0 ≤ curCap) (hm : 8 ≤ maxCap)
    (hok : rtEvloopGrowCap curCap maxCap ≠ -1) :
    curCap < rtEvloopGrowCap curCap maxCap ∧ rtEvloopGrowCap curCap maxCap ≤ maxCap := by
  unfold rtEvloopGrowCap at hok ⊢; split at hok <;> (try split at hok) <;> (try split at hok) <;> simp_all <;> omega

theorem rtEvloopGrowCap_init_8 (maxCap : Int) :
    rtEvloopGrowCap 0 maxCap = 8 := by
  unfold rtEvloopGrowCap; simp

theorem rtEvloopGrowCap_at_cap_neg1 (maxCap : Int) (hm : 8 ≤ maxCap) :
    rtEvloopGrowCap maxCap maxCap = -1 := by
  unfold rtEvloopGrowCap; split <;> (try split) <;> omega

theorem rtEvloopGrowCap_doubles_small (curCap maxCap : Int)
    (h1 : 8 ≤ curCap) (h2 : curCap * 2 ≤ maxCap) :
    rtEvloopGrowCap curCap maxCap = curCap * 2 := by
  unfold rtEvloopGrowCap; split <;> (try split) <;> (try split) <;> omega

theorem rtEvloopGrowCap_clamps_near_max (curCap maxCap : Int)
    (h1 : 8 ≤ curCap) (h2 : curCap < maxCap) (h3 : maxCap / 2 < curCap) :
    rtEvloopGrowCap curCap maxCap = maxCap := by
  unfold rtEvloopGrowCap; split <;> (try split) <;> (try split) <;> omega

-- 44.22 `itertools.tee(iterable, n)` output-count bounds predicate
def rtTeeCountValid (n maxN : Int) : Int :=
  if 0 ≤ n ∧ n ≤ maxN then 1 else 0

theorem rtTeeCountValid_exact (n maxN : Int) :
    (0 ≤ n ∧ n ≤ maxN → rtTeeCountValid n maxN = 1) ∧
    (n < 0 ∨ n > maxN → rtTeeCountValid n maxN = 0) := by
  unfold rtTeeCountValid
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtTeeCountValid_binary (n maxN : Int) :
    rtTeeCountValid n maxN = 0 ∨ rtTeeCountValid n maxN = 1 := by
  unfold rtTeeCountValid; split <;> omega

theorem rtTeeCountValid_rejects_neg (n maxN : Int) (hn : n < 0) :
    rtTeeCountValid n maxN = 0 := by
  unfold rtTeeCountValid; split <;> omega

theorem rtTeeCountValid_rejects_over (n maxN : Int) (ho : maxN < n) :
    rtTeeCountValid n maxN = 0 := by
  unfold rtTeeCountValid; split <;> omega

theorem rtTeeCountValid_zero_ok (maxN : Int) (hm : 0 ≤ maxN) :
    rtTeeCountValid 0 maxN = 1 := by
  unfold rtTeeCountValid; split <;> omega

theorem rtTeeCountValid_default_two (maxN : Int) (hm : 2 ≤ maxN) :
    rtTeeCountValid 2 maxN = 1 := by
  unfold rtTeeCountValid; split <;> omega

theorem rtTeeCountValid_monotone_max (n m1 m2 : Int) (h12 : m1 ≤ m2) :
    rtTeeCountValid n m1 ≤ rtTeeCountValid n m2 := by
  unfold rtTeeCountValid; split <;> (try split) <;> omega

-- 44.23 `collections.deque` teardown ring-buffer slot index
def rtDequeDestroySlot (head offset cap : Int) : Int :=
  if head + offset ≥ cap then head + offset - cap else head + offset

theorem rtDequeDestroySlot_exact (head offset cap : Int) :
    (head + offset ≥ cap → rtDequeDestroySlot head offset cap = head + offset - cap) ∧
    (head + offset < cap → rtDequeDestroySlot head offset cap = head + offset) := by
  unfold rtDequeDestroySlot
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtDequeDestroySlot_bounds (head offset cap : Int)
    (hh1 : 0 ≤ head) (hh2 : head < cap) (ho1 : 0 ≤ offset) (ho2 : offset < cap) :
    0 ≤ rtDequeDestroySlot head offset cap ∧ rtDequeDestroySlot head offset cap < cap := by
  unfold rtDequeDestroySlot; split <;> omega

theorem rtDequeDestroySlot_eq_emod (head offset cap : Int)
    (hh1 : 0 ≤ head) (hh2 : head < cap) (ho1 : 0 ≤ offset) (ho2 : offset < cap) :
    rtDequeDestroySlot head offset cap = (head + offset) % cap := by
  unfold rtDequeDestroySlot
  split
  · rename_i hge
    have h1 : (head + offset - cap) % cap = head + offset - cap :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (head + offset) % cap = ((head + offset - cap) + cap) % cap := by
      congr 1; omega
    rw [h2, Int.add_emod_right, h1]
  · rename_i hlt
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

theorem rtDequeDestroySlot_comm (head offset cap : Int) :
    rtDequeDestroySlot head offset cap = rtDequeDestroySlot offset head cap := by
  unfold rtDequeDestroySlot; split <;> (try split) <;> omega

theorem rtDequeDestroySlot_zero_offset (head cap : Int) (_hh1 : 0 ≤ head) (hh2 : head < cap) :
    rtDequeDestroySlot head 0 cap = head := by
  unfold rtDequeDestroySlot; split <;> omega

theorem rtDequeDestroySlot_zero_head (offset cap : Int) (_ho1 : 0 ≤ offset) (ho2 : offset < cap) :
    rtDequeDestroySlot 0 offset cap = offset := by
  unfold rtDequeDestroySlot; split <;> omega

theorem rtDequeDestroySlot_injective_offset (head o1 o2 cap : Int)
    (_hh1 : 0 ≤ head) (_hh2 : head < cap)
    (h1a : 0 ≤ o1) (h1b : o1 < cap) (h2a : 0 ≤ o2) (h2b : o2 < cap)
    (heq : rtDequeDestroySlot head o1 cap = rtDequeDestroySlot head o2 cap) : o1 = o2 := by
  unfold rtDequeDestroySlot at heq; split at heq <;> (try split at heq) <;> omega

-- 44.24 `collections.Counter.most_common(n)` take-limit clamp
def rtCounterTakeLimit (lim total : Int) : Int :=
  if lim < 0 then 0 else if lim > total then total else lim

theorem rtCounterTakeLimit_exact (lim total : Int) (ht : 0 ≤ total) :
    (lim < 0 → rtCounterTakeLimit lim total = 0) ∧
    (lim > total → rtCounterTakeLimit lim total = total) ∧
    (0 ≤ lim ∧ lim ≤ total → rtCounterTakeLimit lim total = lim) := by
  unfold rtCounterTakeLimit
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> omega

theorem rtCounterTakeLimit_bounds (lim total : Int) (ht : 0 ≤ total) :
    0 ≤ rtCounterTakeLimit lim total ∧ rtCounterTakeLimit lim total ≤ total := by
  unfold rtCounterTakeLimit; split <;> (try split) <;> omega

theorem rtCounterTakeLimit_neg_zero (lim total : Int) (hn : lim < 0) :
    rtCounterTakeLimit lim total = 0 := by
  unfold rtCounterTakeLimit; split <;> omega

theorem rtCounterTakeLimit_empty (lim : Int) :
    rtCounterTakeLimit lim 0 = 0 := by
  unfold rtCounterTakeLimit; split <;> (try split) <;> omega

theorem rtCounterTakeLimit_idempotent (lim total : Int) (ht : 0 ≤ total) :
    rtCounterTakeLimit (rtCounterTakeLimit lim total) total = rtCounterTakeLimit lim total := by
  unfold rtCounterTakeLimit; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtCounterTakeLimit_monotone_lim (a b total : Int) (ht : 0 ≤ total) (hab : a ≤ b) :
    rtCounterTakeLimit a total ≤ rtCounterTakeLimit b total := by
  unfold rtCounterTakeLimit; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtCounterTakeLimit_monotone_total (lim t1 t2 : Int) (_h1 : 0 ≤ t1) (h12 : t1 ≤ t2) :
    rtCounterTakeLimit lim t1 ≤ rtCounterTakeLimit lim t2 := by
  unfold rtCounterTakeLimit; split <;> (try split) <;> (try split) <;> (try split) <;> omega

-- 44.25 Object teardown trashcan recursion-depth deferral predicate
def rtTrashDepthDefer (depth limit : Int) : Int :=
  if depth ≥ limit then 1 else 0

theorem rtTrashDepthDefer_exact (depth limit : Int) :
    (depth ≥ limit → rtTrashDepthDefer depth limit = 1) ∧
    (depth < limit → rtTrashDepthDefer depth limit = 0) := by
  unfold rtTrashDepthDefer
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtTrashDepthDefer_binary (depth limit : Int) :
    rtTrashDepthDefer depth limit = 0 ∨ rtTrashDepthDefer depth limit = 1 := by
  unfold rtTrashDepthDefer; split <;> omega

theorem rtTrashDepthDefer_zero_executes (limit : Int) (hl : 1 ≤ limit) :
    rtTrashDepthDefer 0 limit = 0 := by
  unfold rtTrashDepthDefer; split <;> omega

theorem rtTrashDepthDefer_at_limit_defers (limit : Int) :
    rtTrashDepthDefer limit limit = 1 := by
  unfold rtTrashDepthDefer; split <;> omega

theorem rtTrashDepthDefer_monotone_depth (d1 d2 limit : Int) (h12 : d1 ≤ d2) :
    rtTrashDepthDefer d1 limit ≤ rtTrashDepthDefer d2 limit := by
  unfold rtTrashDepthDefer; split <;> (try split) <;> omega

theorem rtTrashDepthDefer_antitone_limit (depth l1 l2 : Int) (h12 : l1 ≤ l2) :
    rtTrashDepthDefer depth l2 ≤ rtTrashDepthDefer depth l1 := by
  unfold rtTrashDepthDefer; split <;> (try split) <;> omega

theorem rtTrashDepthDefer_bounds_stack (depth limit : Int) (h : rtTrashDepthDefer depth limit = 0) :
    depth + 1 ≤ limit := by
  unfold rtTrashDepthDefer at h; split at h <;> omega

-- 44.26 Cycle-GC generation index validator
def rtGcGenValid (gen : Int) : Int :=
  if 0 ≤ gen ∧ gen ≤ 2 then 1 else 0

theorem rtGcGenValid_exact (gen : Int) :
    (0 ≤ gen ∧ gen ≤ 2 → rtGcGenValid gen = 1) ∧
    (gen < 0 ∨ gen > 2 → rtGcGenValid gen = 0) := by
  unfold rtGcGenValid
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtGcGenValid_binary (gen : Int) :
    rtGcGenValid gen = 0 ∨ rtGcGenValid gen = 1 := by
  unfold rtGcGenValid; split <;> omega

theorem rtGcGenValid_rejects_neg (gen : Int) (hn : gen < 0) :
    rtGcGenValid gen = 0 := by
  unfold rtGcGenValid; split <;> omega

theorem rtGcGenValid_rejects_ge3 (gen : Int) (hb : 3 ≤ gen) :
    rtGcGenValid gen = 0 := by
  unfold rtGcGenValid; split <;> omega

theorem rtGcGenValid_accepts_012 :
    rtGcGenValid 0 = 1 ∧ rtGcGenValid 1 = 1 ∧ rtGcGenValid 2 = 1 := by
  unfold rtGcGenValid; decide

theorem rtGcGenValid_iff_three (gen : Int) :
    rtGcGenValid gen = 1 ↔ (gen = 0 ∨ gen = 1 ∨ gen = 2) := by
  unfold rtGcGenValid; split <;> omega

-- 44.27 Weakref callback/slot index bounds predicate
def rtWeakrefSlotOk (idx cap : Int) : Int :=
  if 0 ≤ idx ∧ idx < cap then 1 else 0

theorem rtWeakrefSlotOk_exact (idx cap : Int) :
    (0 ≤ idx ∧ idx < cap → rtWeakrefSlotOk idx cap = 1) ∧
    (idx < 0 ∨ idx ≥ cap → rtWeakrefSlotOk idx cap = 0) := by
  unfold rtWeakrefSlotOk
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem rtWeakrefSlotOk_binary (idx cap : Int) :
    rtWeakrefSlotOk idx cap = 0 ∨ rtWeakrefSlotOk idx cap = 1 := by
  unfold rtWeakrefSlotOk; split <;> omega

theorem rtWeakrefSlotOk_rejects_neg (idx cap : Int) (hn : idx < 0) :
    rtWeakrefSlotOk idx cap = 0 := by
  unfold rtWeakrefSlotOk; split <;> omega

theorem rtWeakrefSlotOk_rejects_oob (idx cap : Int) (ho : cap ≤ idx) :
    rtWeakrefSlotOk idx cap = 0 := by
  unfold rtWeakrefSlotOk; split <;> omega

theorem rtWeakrefSlotOk_empty (idx : Int) :
    rtWeakrefSlotOk idx 0 = 0 := by
  unfold rtWeakrefSlotOk; split <;> omega

theorem rtWeakrefSlotOk_monotone_cap (idx c1 c2 : Int) (h12 : c1 ≤ c2) :
    rtWeakrefSlotOk idx c1 ≤ rtWeakrefSlotOk idx c2 := by
  unfold rtWeakrefSlotOk; split <;> (try split) <;> omega

theorem rtWeakrefSlotOk_first_ok (cap : Int) (hc : 1 ≤ cap) :
    rtWeakrefSlotOk 0 cap = 1 := by
  unfold rtWeakrefSlotOk; split <;> omega

-- 44.28 DLPack v1.0 element-size-to-kind classifier
def rtDlpackElemKind (itemsize : Int) : Int :=
  if itemsize = 8 then 3 else if itemsize = 4 then 2 else if itemsize = 2 then 1 else 0

theorem rtDlpackElemKind_exact (itemsize : Int) :
    (itemsize = 8 → rtDlpackElemKind itemsize = 3) ∧
    (itemsize = 4 → rtDlpackElemKind itemsize = 2) ∧
    (itemsize = 2 → rtDlpackElemKind itemsize = 1) ∧
    (itemsize ≠ 8 ∧ itemsize ≠ 4 ∧ itemsize ≠ 2 → rtDlpackElemKind itemsize = 0) := by
  unfold rtDlpackElemKind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtDlpackElemKind_bounds (itemsize : Int) :
    0 ≤ rtDlpackElemKind itemsize ∧ rtDlpackElemKind itemsize ≤ 3 := by
  unfold rtDlpackElemKind; split <;> (try split) <;> (try split) <;> omega

theorem rtDlpackElemKind_f64_i64 : rtDlpackElemKind 8 = 3 := by
  unfold rtDlpackElemKind; decide

theorem rtDlpackElemKind_f32_i32 : rtDlpackElemKind 4 = 2 := by
  unfold rtDlpackElemKind; decide

theorem rtDlpackElemKind_i16 : rtDlpackElemKind 2 = 1 := by
  unfold rtDlpackElemKind; decide

theorem rtDlpackElemKind_u8_default : rtDlpackElemKind 1 = 0 := by
  unfold rtDlpackElemKind; decide

theorem rtDlpackElemKind_nonzero_implies_pow2 (itemsize : Int) (h : rtDlpackElemKind itemsize ≠ 0) :
    itemsize = 2 ∨ itemsize = 4 ∨ itemsize = 8 := by
  unfold rtDlpackElemKind at h; split at h <;> (try split at h) <;> (try split at h) <;> omega

-- 44.29 Metal GPU staged buffer byte-length planner
def rtMetalGpuBufBytes (elen esz maxBytes : Int) : Int :=
  if elen ≤ 0 then -1
  else if esz = 8 then (if elen * 8 ≤ maxBytes then elen * 8 else -1)
  else if esz = 4 then (if elen * 4 ≤ maxBytes then elen * 4 else -1)
  else if esz = 1 then (if elen ≤ maxBytes then elen else -1)
  else -1

theorem rtMetalGpuBufBytes_exact (elen esz maxBytes : Int) :
    (elen ≤ 0 → rtMetalGpuBufBytes elen esz maxBytes = -1) ∧
    (elen > 0 ∧ esz = 8 ∧ elen * 8 ≤ maxBytes → rtMetalGpuBufBytes elen esz maxBytes = elen * 8) ∧
    (elen > 0 ∧ esz = 8 ∧ elen * 8 > maxBytes → rtMetalGpuBufBytes elen esz maxBytes = -1) ∧
    (elen > 0 ∧ esz = 4 ∧ elen * 4 ≤ maxBytes → rtMetalGpuBufBytes elen esz maxBytes = elen * 4) ∧
    (elen > 0 ∧ esz = 4 ∧ elen * 4 > maxBytes → rtMetalGpuBufBytes elen esz maxBytes = -1) ∧
    (elen > 0 ∧ esz = 1 ∧ elen ≤ maxBytes → rtMetalGpuBufBytes elen esz maxBytes = elen) ∧
    (elen > 0 ∧ esz = 1 ∧ elen > maxBytes → rtMetalGpuBufBytes elen esz maxBytes = -1) ∧
    (elen > 0 ∧ esz ≠ 8 ∧ esz ≠ 4 ∧ esz ≠ 1 → rtMetalGpuBufBytes elen esz maxBytes = -1) := by
  unfold rtMetalGpuBufBytes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtMetalGpuBufBytes_bounds (elen esz maxBytes : Int) (hm : 0 ≤ maxBytes) :
    -1 ≤ rtMetalGpuBufBytes elen esz maxBytes ∧ rtMetalGpuBufBytes elen esz maxBytes ≤ maxBytes := by
  unfold rtMetalGpuBufBytes
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtMetalGpuBufBytes_rejects_nonpos (elen esz maxBytes : Int) (hn : elen ≤ 0) :
    rtMetalGpuBufBytes elen esz maxBytes = -1 := by
  unfold rtMetalGpuBufBytes; split <;> omega

theorem rtMetalGpuBufBytes_rejects_bad_esz (elen esz maxBytes : Int)
    (h1 : esz ≠ 8) (h2 : esz ≠ 4) (h3 : esz ≠ 1) :
    rtMetalGpuBufBytes elen esz maxBytes = -1 := by
  unfold rtMetalGpuBufBytes; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtMetalGpuBufBytes_aligned8 (elen maxBytes : Int)
    (hok : rtMetalGpuBufBytes elen 8 maxBytes ≠ -1) :
    rtMetalGpuBufBytes elen 8 maxBytes % 8 = 0 := by
  unfold rtMetalGpuBufBytes at hok ⊢; split at hok <;> (try split at hok) <;> simp_all <;> omega

theorem rtMetalGpuBufBytes_aligned4 (elen maxBytes : Int)
    (hok : rtMetalGpuBufBytes elen 4 maxBytes ≠ -1) :
    rtMetalGpuBufBytes elen 4 maxBytes % 4 = 0 := by
  unfold rtMetalGpuBufBytes at hok ⊢; split at hok <;> (try split at hok) <;> simp_all <;> omega

theorem rtMetalGpuBufBytes_positive_when_ok (elen esz maxBytes : Int)
    (hok : rtMetalGpuBufBytes elen esz maxBytes ≠ -1) :
    1 ≤ rtMetalGpuBufBytes elen esz maxBytes := by
  unfold rtMetalGpuBufBytes at hok ⊢
  split at hok <;> (try split at hok) <;> (try split at hok) <;> (try split at hok) <;> (try split at hok) <;> simp_all <;> omega

-- 44.30 Metal GPU 1D dispatch effective threadgroup size
def rtMetalTgEff (n maxTg : Int) : Int :=
  let tg := if maxTg ≥ 256 then 256 else if maxTg ≥ 32 then maxTg else 32
  if n < tg then n else tg

theorem rtMetalTgEff_exact (n maxTg : Int) :
    (maxTg ≥ 256 ∧ n ≥ 256 → rtMetalTgEff n maxTg = 256) ∧
    (maxTg ≥ 256 ∧ n < 256 → rtMetalTgEff n maxTg = n) ∧
    (32 ≤ maxTg ∧ maxTg < 256 ∧ n ≥ maxTg → rtMetalTgEff n maxTg = maxTg) ∧
    (32 ≤ maxTg ∧ maxTg < 256 ∧ n < maxTg → rtMetalTgEff n maxTg = n) ∧
    (maxTg < 32 ∧ n ≥ 32 → rtMetalTgEff n maxTg = 32) ∧
    (maxTg < 32 ∧ n < 32 → rtMetalTgEff n maxTg = n) := by
  unfold rtMetalTgEff; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtMetalTgEff_bounds (n maxTg : Int) (hn : 1 ≤ n) :
    1 ≤ rtMetalTgEff n maxTg ∧ rtMetalTgEff n maxTg ≤ 256 ∧ rtMetalTgEff n maxTg ≤ n := by
  unfold rtMetalTgEff; dsimp only; split <;> (try split) <;> (try split) <;> omega

theorem rtMetalTgEff_small_n_exact (n maxTg : Int) (h1 : 1 ≤ n) (h2 : n ≤ 32) :
    rtMetalTgEff n maxTg = n := by
  unfold rtMetalTgEff; dsimp only; split <;> (try split) <;> (try split) <;> omega

theorem rtMetalTgEff_large_cap_256 (n maxTg : Int) (hn : 256 ≤ n) (hm : 256 ≤ maxTg) :
    rtMetalTgEff n maxTg = 256 := by
  unfold rtMetalTgEff; dsimp only; split <;> (try split) <;> omega

theorem rtMetalTgEff_monotone_n (n1 n2 maxTg : Int) (h12 : n1 ≤ n2) :
    rtMetalTgEff n1 maxTg ≤ rtMetalTgEff n2 maxTg := by
  unfold rtMetalTgEff; dsimp only; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtMetalTgEff_monotone_maxTg (n m1 m2 : Int) (h12 : m1 ≤ m2) :
    rtMetalTgEff n m1 ≤ rtMetalTgEff n m2 := by
  unfold rtMetalTgEff; dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rtMetalTgEff_one (maxTg : Int) :
    rtMetalTgEff 1 maxTg = 1 := by
  unfold rtMetalTgEff; dsimp only; split <;> (try split) <;> (try split) <;> omega

#print axioms rtSockRecvCap_exact
#print axioms rtSockRecvCap_bounds
#print axioms rtSockRecvCap_zero_cap
#print axioms rtSockRecvCap_neg_zero
#print axioms rtSockRecvCap_monotone_req
#print axioms rtSockRecvCap_monotone_cap
#print axioms rtSockRecvCap_idempotent
#print axioms rtSockRecvCap_no_heap_overflow
#print axioms rtSockSendStepOk_exact
#print axioms rtSockSendStepOk_binary
#print axioms rtSockSendStepOk_rejects_nonpos
#print axioms rtSockSendStepOk_rejects_overshoot
#print axioms rtSockSendStepOk_preserves_bound
#print axioms rtSockSendStepOk_strict_progress
#print axioms rtSockSendStepOk_monotone_total
#print axioms rtIoReadTotalCap_exact
#print axioms rtIoReadTotalCap_bounds
#print axioms rtIoReadTotalCap_rejects_nonpos_got
#print axioms rtIoReadTotalCap_rejects_overflow
#print axioms rtIoReadTotalCap_strict_inc
#print axioms rtIoReadTotalCap_at_zero
#print axioms rtIoReadTotalCap_full_rejects
#print axioms rtIpv4OctetValid_exact
#print axioms rtIpv4OctetValid_binary
#print axioms rtIpv4OctetValid_rejects_neg
#print axioms rtIpv4OctetValid_rejects_256
#print axioms rtIpv4OctetValid_accepts_zero
#print axioms rtIpv4OctetValid_accepts_255
#print axioms rtIpv4OctetValid_iff_u8
#print axioms rtPortValid_exact
#print axioms rtPortValid_binary
#print axioms rtPortValid_rejects_neg
#print axioms rtPortValid_rejects_65536
#print axioms rtPortValid_accepts_zero
#print axioms rtPortValid_accepts_65535
#print axioms rtPortValid_iff_u16
#print axioms rtBytesPadLen_exact
#print axioms rtBytesPadLen_bounds
#print axioms rtBytesPadLen_narrow_zero
#print axioms rtBytesPadLen_overflow_neg1
#print axioms rtBytesPadLen_exact_sum
#print axioms rtBytesPadLen_zero_cur
#print axioms rtBytesPadLen_eq_cur_zero
#print axioms rtBytesCenterLeft_exact
#print axioms rtBytesCenterLeft_bounds
#print axioms rtBytesCenterLeft_balanced
#print axioms rtBytesCenterLeft_even_half
#print axioms rtBytesCenterLeft_zero
#print axioms rtBytesCenterLeft_one_odd
#print axioms rtBytesCenterLeft_one_even
#print axioms rtBytesCenterLeft_right_nonneg
#print axioms rtUtf8SeqLen_exact
#print axioms rtUtf8SeqLen_bounds
#print axioms rtUtf8SeqLen_ascii_is_1
#print axioms rtUtf8SeqLen_monotone
#print axioms rtUtf8SeqLen_pos
#print axioms rtUtf8SeqLen_cont_is_1
#print axioms rtUtf8SeqLen_4byte_max
#print axioms rtSliceBoundClamp_exact
#print axioms rtSliceBoundClamp_bounds
#print axioms rtSliceBoundClamp_zero_len
#print axioms rtSliceBoundClamp_idempotent
#print axioms rtSliceBoundClamp_neg_one
#print axioms rtSliceBoundClamp_monotone_nonneg
#print axioms rtSliceBoundClamp_monotone_neg
#print axioms rtReWindowLen_exact
#print axioms rtReWindowLen_bounds
#print axioms rtReWindowLen_fits_in_buf
#print axioms rtReWindowLen_pos_before_eof
#print axioms rtReWindowLen_eof_zero
#print axioms rtReWindowLen_antitone_pos
#print axioms rtReWindowLen_monotone_cap
#print axioms rtReNodeValid_exact
#print axioms rtReNodeValid_binary
#print axioms rtReNodeValid_rejects_neg
#print axioms rtReNodeValid_rejects_oob
#print axioms rtReNodeValid_empty_prog
#print axioms rtReNodeValid_monotone_len
#print axioms rtReNodeValid_root_ok
#print axioms rtExpatHdrLimit_exact
#print axioms rtExpatHdrLimit_bounds
#print axioms rtExpatHdrLimit_zero_max
#print axioms rtExpatHdrLimit_no_sub_uses_dtE
#print axioms rtExpatHdrLimit_sub_strictly_before
#print axioms rtExpatHdrLimit_monotone_max
#print axioms rtExpatHdrLimit_empty_doc
#print axioms rtCsvDelimValid_exact
#print axioms rtCsvDelimValid_binary
#print axioms rtCsvDelimValid_rejects_nul
#print axioms rtCsvDelimValid_rejects_lf
#print axioms rtCsvDelimValid_rejects_cr
#print axioms rtCsvDelimValid_rejects_non_ascii
#print axioms rtCsvDelimValid_accepts_comma_tab
#print axioms rtIntBaseValid_exact
#print axioms rtIntBaseValid_binary
#print axioms rtIntBaseValid_rejects_one
#print axioms rtIntBaseValid_rejects_neg
#print axioms rtIntBaseValid_rejects_37
#print axioms rtIntBaseValid_accepts_std_radices
#print axioms rtIntBaseValid_nonzero_ge2
#print axioms rtBinasciiBpsAbs_exact
#print axioms rtBinasciiBpsAbs_nonneg
#print axioms rtBinasciiBpsAbs_even
#print axioms rtBinasciiBpsAbs_idempotent
#print axioms rtBinasciiBpsAbs_zero_iff
#print axioms rtBinasciiBpsAbs_bounded
#print axioms rtBinasciiBpsAbs_triangle
#print axioms rtTimeYearAbs_exact
#print axioms rtTimeYearAbs_nonneg
#print axioms rtTimeYearAbs_even
#print axioms rtTimeYearAbs_idempotent
#print axioms rtTimeYearAbs_zero_iff
#print axioms rtTimeYearAbs_bounded
#print axioms rtTimeYearAbs_pos_nonzero
#print axioms rtBigintF64ExpBiased_exact
#print axioms rtBigintF64ExpBiased_bounds
#print axioms rtBigintF64ExpBiased_normal_range
#print axioms rtBigintF64ExpBiased_subnormal_zero
#print axioms rtBigintF64ExpBiased_overflow_2047
#print axioms rtBigintF64ExpBiased_monotone
#print axioms rtBigintF64ExpBiased_injective_normal
#print axioms rtBigintF64ExpBiased_unit
#print axioms rtHashDigestBytes_exact
#print axioms rtHashDigestBytes_bounds
#print axioms rtHashDigestBytes_aligned4
#print axioms rtHashDigestBytes_sha256_default
#print axioms rtHashDigestBytes_md5
#print axioms rtHashDigestBytes_sha512_max
#print axioms rtHashDigestBytes_hex_len_bounds
#print axioms rtZlibAdlerStep_exact
#print axioms rtZlibAdlerStep_bounds
#print axioms rtZlibAdlerStep_eq_emod
#print axioms rtZlibAdlerStep_zero_byte
#print axioms rtZlibAdlerStep_wrap_max
#print axioms rtZlibAdlerStep_wrap_255
#print axioms rtZlibAdlerStep_injective_in_b
#print axioms rtB64MaxDecoded_exact
#print axioms rtB64MaxDecoded_bounds
#print axioms rtB64MaxDecoded_zero
#print axioms rtB64MaxDecoded_monotone
#print axioms rtB64MaxDecoded_quad_exact
#print axioms rtB64MaxDecoded_covers_3_per_4
#print axioms rtB64MaxDecoded_le_n_plus_4
#print axioms rtEvloopGrowCap_exact
#print axioms rtEvloopGrowCap_bounds
#print axioms rtEvloopGrowCap_strict_growth
#print axioms rtEvloopGrowCap_init_8
#print axioms rtEvloopGrowCap_at_cap_neg1
#print axioms rtEvloopGrowCap_doubles_small
#print axioms rtEvloopGrowCap_clamps_near_max
#print axioms rtTeeCountValid_exact
#print axioms rtTeeCountValid_binary
#print axioms rtTeeCountValid_rejects_neg
#print axioms rtTeeCountValid_rejects_over
#print axioms rtTeeCountValid_zero_ok
#print axioms rtTeeCountValid_default_two
#print axioms rtTeeCountValid_monotone_max
#print axioms rtDequeDestroySlot_exact
#print axioms rtDequeDestroySlot_bounds
#print axioms rtDequeDestroySlot_eq_emod
#print axioms rtDequeDestroySlot_comm
#print axioms rtDequeDestroySlot_zero_offset
#print axioms rtDequeDestroySlot_zero_head
#print axioms rtDequeDestroySlot_injective_offset
#print axioms rtCounterTakeLimit_exact
#print axioms rtCounterTakeLimit_bounds
#print axioms rtCounterTakeLimit_neg_zero
#print axioms rtCounterTakeLimit_empty
#print axioms rtCounterTakeLimit_idempotent
#print axioms rtCounterTakeLimit_monotone_lim
#print axioms rtCounterTakeLimit_monotone_total
#print axioms rtTrashDepthDefer_exact
#print axioms rtTrashDepthDefer_binary
#print axioms rtTrashDepthDefer_zero_executes
#print axioms rtTrashDepthDefer_at_limit_defers
#print axioms rtTrashDepthDefer_monotone_depth
#print axioms rtTrashDepthDefer_antitone_limit
#print axioms rtTrashDepthDefer_bounds_stack
#print axioms rtGcGenValid_exact
#print axioms rtGcGenValid_binary
#print axioms rtGcGenValid_rejects_neg
#print axioms rtGcGenValid_rejects_ge3
#print axioms rtGcGenValid_accepts_012
#print axioms rtGcGenValid_iff_three
#print axioms rtWeakrefSlotOk_exact
#print axioms rtWeakrefSlotOk_binary
#print axioms rtWeakrefSlotOk_rejects_neg
#print axioms rtWeakrefSlotOk_rejects_oob
#print axioms rtWeakrefSlotOk_empty
#print axioms rtWeakrefSlotOk_monotone_cap
#print axioms rtWeakrefSlotOk_first_ok
#print axioms rtDlpackElemKind_exact
#print axioms rtDlpackElemKind_bounds
#print axioms rtDlpackElemKind_f64_i64
#print axioms rtDlpackElemKind_f32_i32
#print axioms rtDlpackElemKind_i16
#print axioms rtDlpackElemKind_u8_default
#print axioms rtDlpackElemKind_nonzero_implies_pow2
#print axioms rtMetalGpuBufBytes_exact
#print axioms rtMetalGpuBufBytes_bounds
#print axioms rtMetalGpuBufBytes_rejects_nonpos
#print axioms rtMetalGpuBufBytes_rejects_bad_esz
#print axioms rtMetalGpuBufBytes_aligned8
#print axioms rtMetalGpuBufBytes_aligned4
#print axioms rtMetalGpuBufBytes_positive_when_ok
#print axioms rtMetalTgEff_exact
#print axioms rtMetalTgEff_bounds
#print axioms rtMetalTgEff_small_n_exact
#print axioms rtMetalTgEff_large_cap_256
#print axioms rtMetalTgEff_monotone_n
#print axioms rtMetalTgEff_monotone_maxTg
#print axioms rtMetalTgEff_one


-- =========================================================================
-- Section 45: Tier-3 Borrow-Free 64-Bit SWAR Algebra, Compact Inline `__slots__`,
-- Zero-Copy VM Register-Hot Stack & Tier-2 Scalar Merge / Poly-OOP Coalescing
-- (14 production ABI kernels + full 2^64 8-lane borrow-free SWAR independence proofs)
-- =========================================================================

-- 45.0 Full 64-bit 8-Lane Borrow-Free SWAR Independence Across All 2^64 Words
def swarLane (w : Nat) (k : Nat) : Nat := (w / (256 ^ k)) % 256

def swarPack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

theorem swarPack8_lane0 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h0 : b0 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_lane1 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_lane2 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_lane3 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_lane4 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_lane5 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_lane6 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_lane7 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    swarLane (swarPack8 b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  unfold swarLane swarPack8; omega

theorem swarPack8_u64_decomp (w : Nat) (hw : w < 2 ^ 64) :
    swarPack8 (swarLane w 0) (swarLane w 1) (swarLane w 2) (swarLane w 3)
              (swarLane w 4) (swarLane w 5) (swarLane w 6) (swarLane w 7) = w := by
  unfold swarPack8 swarLane; omega

theorem swar64_add_no_carry_u64
    (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (ha0 : a0 ≤ 127) (ha1 : a1 ≤ 127) (ha2 : a2 ≤ 127) (ha3 : a3 ≤ 127)
    (ha4 : a4 ≤ 127) (ha5 : a5 ≤ 127) (ha6 : a6 ≤ 127) (ha7 : a7 ≤ 127)
    (hc0 : c0 ≤ 127) (hc1 : c1 ≤ 127) (hc2 : c2 ≤ 127) (hc3 : c3 ≤ 127)
    (hc4 : c4 ≤ 127) (hc5 : c5 ≤ 127) (hc6 : c6 ≤ 127) (hc7 : c7 ≤ 127) :
    swarPack8 a0 a1 a2 a3 a4 a5 a6 a7 + swarPack8 c0 c1 c2 c3 c4 c5 c6 c7 =
      swarPack8 (a0 + c0) (a1 + c1) (a2 + c2) (a3 + c3)
                (a4 + c4) (a5 + c5) (a6 + c6) (a7 + c7) ∧
    swarPack8 (a0 + c0) (a1 + c1) (a2 + c2) (a3 + c3)
              (a4 + c4) (a5 + c5) (a6 + c6) (a7 + c7) < 2 ^ 64 := by
  unfold swarPack8; omega

theorem swar64_add_lane_independent
    (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (ha0 : a0 ≤ 127) (ha1 : a1 ≤ 127) (ha2 : a2 ≤ 127) (ha3 : a3 ≤ 127)
    (ha4 : a4 ≤ 127) (ha5 : a5 ≤ 127) (ha6 : a6 ≤ 127) (ha7 : a7 ≤ 127)
    (hc0 : c0 ≤ 127) (hc1 : c1 ≤ 127) (hc2 : c2 ≤ 127) (hc3 : c3 ≤ 127)
    (hc4 : c4 ≤ 127) (hc5 : c5 ≤ 127) (hc6 : c6 ≤ 127) (hc7 : c7 ≤ 127) :
    let s := swarPack8 a0 a1 a2 a3 a4 a5 a6 a7 + swarPack8 c0 c1 c2 c3 c4 c5 c6 c7
    swarLane s 0 = a0 + c0 ∧ swarLane s 1 = a1 + c1 ∧
    swarLane s 2 = a2 + c2 ∧ swarLane s 3 = a3 + c3 ∧
    swarLane s 4 = a4 + c4 ∧ swarLane s 5 = a5 + c5 ∧
    swarLane s 6 = a6 + c6 ∧ swarLane s 7 = a7 + c7 := by
  dsimp only; unfold swarLane swarPack8; omega

theorem swar64_ascii_all_lanes_lt128 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    (b0 / 128 = 0 ∧ b1 / 128 = 0 ∧ b2 / 128 = 0 ∧ b3 / 128 = 0 ∧
     b4 / 128 = 0 ∧ b5 / 128 = 0 ∧ b6 / 128 = 0 ∧ b7 / 128 = 0) ↔
    (b0 < 128 ∧ b1 < 128 ∧ b2 < 128 ∧ b3 < 128 ∧
     b4 < 128 ∧ b5 < 128 ∧ b6 < 128 ∧ b7 < 128) := by
  omega

-- 45.1 Borrow-free SWAR lane carry-freedom (`abi_swar_lane_no_carry`)
def swarLaneNoCarry (lo7 addend : Int) : Int := lo7 + addend

theorem swarLaneNoCarry_exact (lo7 addend : Int)
    (h1 : 0 ≤ lo7 ∧ lo7 ≤ 127) (h2 : 0 ≤ addend ∧ addend ≤ 127) :
    0 ≤ swarLaneNoCarry lo7 addend ∧ swarLaneNoCarry lo7 addend ≤ 254 ∧
    swarLaneNoCarry lo7 addend = lo7 + addend := by
  unfold swarLaneNoCarry; omega

theorem swarLaneNoCarry_lt_256 (lo7 addend : Int)
    (h1 : 0 ≤ lo7 ∧ lo7 ≤ 127) (h2 : 0 ≤ addend ∧ addend ≤ 127) :
    swarLaneNoCarry lo7 addend < 256 := by
  unfold swarLaneNoCarry; omega

theorem swarLaneNoCarry_comm (lo7 addend : Int) :
    swarLaneNoCarry lo7 addend = swarLaneNoCarry addend lo7 := by
  unfold swarLaneNoCarry; omega

theorem swarLaneNoCarry_monotone (a b c d : Int) (hab : a ≤ b) (hcd : c ≤ d) :
    swarLaneNoCarry a c ≤ swarLaneNoCarry b d := by
  unfold swarLaneNoCarry; omega

-- 45.2 Borrow-free zero-byte lane detector (`abi_swar_lane_is_zero`)
def swarLaneIsZero (b : Int) : Int :=
  let lo7 := if b ≥ 128 then b - 128 else b
  let sumHi := if lo7 + 127 ≥ 128 then 1 else 0
  let bHi := if b ≥ 128 then 1 else 0
  if sumHi = 0 ∧ bHi = 0 then 1 else 0

theorem swarLaneIsZero_exact (b : Int) (hb : 0 ≤ b ∧ b ≤ 255) :
    (b = 0 → swarLaneIsZero b = 1) ∧
    (b ≠ 0 → swarLaneIsZero b = 0) := by
  refine ⟨?_, ?_⟩ <;> intro h
  · subst h; unfold swarLaneIsZero; decide
  · unfold swarLaneIsZero; dsimp only
    by_cases h1 : b ≥ 128
    · simp only [h1, ↓reduceIte]; split <;> omega
    · simp only [h1, ↓reduceIte]
      have h2 : b + 127 ≥ 128 := by omega
      simp only [h2, ↓reduceIte]; decide

theorem swarLaneIsZero_binary (b : Int) :
    swarLaneIsZero b = 0 ∨ swarLaneIsZero b = 1 := by
  unfold swarLaneIsZero; dsimp only; split <;> omega

theorem swarLaneIsZero_high_bit_zero (b : Int) (hb : 128 ≤ b) :
    swarLaneIsZero b = 0 := by
  unfold swarLaneIsZero; dsimp only
  have h1 : b ≥ 128 := by omega
  simp only [h1, ↓reduceIte]; split <;> omega

theorem swarLaneIsZero_iff (b : Int) (hb : 0 ≤ b ∧ b ≤ 255) :
    swarLaneIsZero b = 1 ↔ b = 0 := by
  have he := swarLaneIsZero_exact b hb
  constructor
  · intro h1; by_cases h0 : b = 0
    · exact h0
    · have := he.2 h0; omega
  · intro h0; exact he.1 h0

-- 45.3 Borrow-free byte-equality classifier (`abi_swar_lane_eq_byte`)
def swarLaneEqByte (b target : Int) : Int :=
  if b = target then 1 else 0

theorem swarLaneEqByte_exact (b target : Int) :
    (b = target → swarLaneEqByte b target = 1) ∧
    (b ≠ target → swarLaneEqByte b target = 0) := by
  unfold swarLaneEqByte
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem swarLaneEqByte_binary (b target : Int) :
    swarLaneEqByte b target = 0 ∨ swarLaneEqByte b target = 1 := by
  unfold swarLaneEqByte; split <;> omega

theorem swarLaneEqByte_refl (b : Int) :
    swarLaneEqByte b b = 1 := by
  unfold swarLaneEqByte; split <;> omega

theorem swarLaneEqByte_symm (a b : Int) :
    swarLaneEqByte a b = swarLaneEqByte b a := by
  unfold swarLaneEqByte; split <;> (try split) <;> omega

-- 45.4 Borrow-free strict `< bound` detector (`abi_swar_lane_lt_bound`)
def swarLaneLtBound (b bound : Int) : Int :=
  let lo7 := if b ≥ 128 then b - 128 else b
  let addend := 128 - bound
  let sumHi := if lo7 + addend ≥ 128 then 1 else 0
  let bHi := if b ≥ 128 then 1 else 0
  if sumHi = 0 ∧ bHi = 0 then 1 else 0

theorem swarLaneLtBound_exact (b bound : Int)
    (hb : 0 ≤ b ∧ b ≤ 255) (hbd : 1 ≤ bound ∧ bound ≤ 128) :
    (b < bound → swarLaneLtBound b bound = 1) ∧
    (b ≥ bound → swarLaneLtBound b bound = 0) := by
  refine ⟨?_, ?_⟩ <;> intro h <;> unfold swarLaneLtBound <;> dsimp only
  · have h1 : ¬ (b ≥ 128) := by omega
    have h2 : ¬ (b + (128 - bound) ≥ 128) := by omega
    simp only [h1, h2, ↓reduceIte]; decide
  · by_cases h1 : b ≥ 128
    · simp only [h1, ↓reduceIte]; split <;> omega
    · have h2 : b + (128 - bound) ≥ 128 := by omega
      simp only [h1, h2, ↓reduceIte]; decide

theorem swarLaneLtBound_binary (b bound : Int) :
    swarLaneLtBound b bound = 0 ∨ swarLaneLtBound b bound = 1 := by
  unfold swarLaneLtBound; dsimp only; split <;> omega

theorem swarLaneLtBound_ctrl32 (b : Int) (hb : 0 ≤ b ∧ b ≤ 255) :
    swarLaneLtBound b 32 = 1 ↔ b < 32 := by
  have he := swarLaneLtBound_exact b 32 hb (by omega)
  constructor
  · intro h1; by_cases hlt : b < 32
    · exact hlt
    · have := he.2 (by omega); omega
  · intro hlt; exact he.1 hlt

theorem swarLaneLtBound_ascii128 (b : Int) (hb : 0 ≤ b ∧ b ≤ 255) :
    swarLaneLtBound b 128 = 1 ↔ b < 128 := by
  have he := swarLaneLtBound_exact b 128 hb (by omega)
  constructor
  · intro h1; by_cases hlt : b < 128
    · exact hlt
    · have := he.2 (by omega); omega
  · intro hlt; exact he.1 hlt

theorem swarLaneLtBound_monotone_bound (b k1 k2 : Int)
    (hb : 0 ≤ b ∧ b ≤ 255) (h1 : 1 ≤ k1) (h12 : k1 ≤ k2) (h2 : k2 ≤ 128) :
    swarLaneLtBound b k1 ≤ swarLaneLtBound b k2 := by
  have he1 := swarLaneLtBound_exact b k1 hb (by omega)
  have he2 := swarLaneLtBound_exact b k2 hb (by omega)
  by_cases hlt : b < k1
  · rw [he1.1 hlt, he2.1 (by omega)]; omega
  · rw [he1.2 (by omega)]; have := swarLaneLtBound_binary b k2; omega

-- 45.5 Borrow-free ASCII letter classifier (`abi_swar_lane_ascii_alpha`)
def swarLaneAsciiAlpha (b : Int) : Int :=
  if (b ≥ 65 ∧ b ≤ 90) ∨ (b ≥ 97 ∧ b ≤ 122) then 1 else 0

theorem swarLaneAsciiAlpha_exact (b : Int) :
    (((b ≥ 65 ∧ b ≤ 90) ∨ (b ≥ 97 ∧ b ≤ 122)) → swarLaneAsciiAlpha b = 1) ∧
    (((b < 65 ∨ b > 90) ∧ (b < 97 ∨ b > 122)) → swarLaneAsciiAlpha b = 0) := by
  unfold swarLaneAsciiAlpha
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem swarLaneAsciiAlpha_binary (b : Int) :
    swarLaneAsciiAlpha b = 0 ∨ swarLaneAsciiAlpha b = 1 := by
  unfold swarLaneAsciiAlpha; split <;> omega

theorem swarLaneAsciiAlpha_case_fold (b : Int) (hb : 65 ≤ b ∧ b ≤ 90) :
    swarLaneAsciiAlpha (b + 32) = 1 := by
  unfold swarLaneAsciiAlpha; split <;> omega

theorem swarLaneAsciiAlpha_rejects_digits (b : Int) (hd : 48 ≤ b ∧ b ≤ 57) :
    swarLaneAsciiAlpha b = 0 := by
  unfold swarLaneAsciiAlpha; split <;> omega

theorem swarLaneAsciiAlpha_rejects_non_ascii (b : Int) (hn : 128 ≤ b) :
    swarLaneAsciiAlpha b = 0 := by
  unfold swarLaneAsciiAlpha; split <;> omega

-- 45.6 RFC 8259 JSON plain-string byte classifier (`abi_swar_lane_json_plain`)
def swarLaneJsonPlain (b asciiOnly : Int) : Int :=
  if b < 32 ∨ b = 34 ∨ b = 92 ∨ (asciiOnly = 1 ∧ b ≥ 127) then 0 else 1

theorem swarLaneJsonPlain_exact (b asciiOnly : Int) (_ha : asciiOnly = 0 ∨ asciiOnly = 1) :
    ((b < 32 ∨ b = 34 ∨ b = 92 ∨ (asciiOnly = 1 ∧ b ≥ 127)) → swarLaneJsonPlain b asciiOnly = 0) ∧
    ((b ≥ 32 ∧ b ≠ 34 ∧ b ≠ 92 ∧ (asciiOnly = 0 ∨ b < 127)) → swarLaneJsonPlain b asciiOnly = 1) := by
  unfold swarLaneJsonPlain
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem swarLaneJsonPlain_binary (b asciiOnly : Int) :
    swarLaneJsonPlain b asciiOnly = 0 ∨ swarLaneJsonPlain b asciiOnly = 1 := by
  unfold swarLaneJsonPlain; split <;> omega

theorem swarLaneJsonPlain_rejects_quote (asciiOnly : Int) :
    swarLaneJsonPlain 34 asciiOnly = 0 := by
  unfold swarLaneJsonPlain; split <;> omega

theorem swarLaneJsonPlain_rejects_backslash (asciiOnly : Int) :
    swarLaneJsonPlain 92 asciiOnly = 0 := by
  unfold swarLaneJsonPlain; split <;> omega

theorem swarLaneJsonPlain_rejects_ctrl (b asciiOnly : Int) (hc : b < 32) :
    swarLaneJsonPlain b asciiOnly = 0 := by
  unfold swarLaneJsonPlain; split <;> omega

theorem swarLaneJsonPlain_ascii_stricter (b : Int) :
    swarLaneJsonPlain b 1 ≤ swarLaneJsonPlain b 0 := by
  unfold swarLaneJsonPlain; split <;> (try split) <;> omega

-- 45.7 8-byte SWAR chunk bounds guard (`abi_swar_chunk_step`)
def swarChunkStep (pos total : Int) : Int :=
  if pos ≤ total - 8 then 1 else 0

theorem swarChunkStep_exact (pos total : Int) :
    (pos ≤ total - 8 → swarChunkStep pos total = 1) ∧
    (pos > total - 8 → swarChunkStep pos total = 0) := by
  unfold swarChunkStep
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem swarChunkStep_binary (pos total : Int) :
    swarChunkStep pos total = 0 ∨ swarChunkStep pos total = 1 := by
  unfold swarChunkStep; split <;> omega

theorem swarChunkStep_in_bounds (pos total : Int) (hok : swarChunkStep pos total = 1) :
    pos + 8 ≤ total := by
  unfold swarChunkStep at hok; split at hok <;> omega

theorem swarChunkStep_tail_rejects (pos total : Int) (ht : total - pos < 8) :
    swarChunkStep pos total = 0 := by
  unfold swarChunkStep; split <;> omega

theorem swarChunkStep_monotone_total (pos t1 t2 : Int) (h12 : t1 ≤ t2) :
    swarChunkStep pos t1 ≤ swarChunkStep pos t2 := by
  unfold swarChunkStep; split <;> (try split) <;> omega

-- 45.8 SWAR first-matching-lane offset clamp (`abi_swar_mask_first_lane`)
def swarMaskFirstLane (lane : Int) : Int :=
  if 0 ≤ lane ∧ lane ≤ 7 then lane else 8

theorem swarMaskFirstLane_exact (lane : Int) :
    (0 ≤ lane ∧ lane ≤ 7 → swarMaskFirstLane lane = lane) ∧
    (lane < 0 ∨ lane > 7 → swarMaskFirstLane lane = 8) := by
  unfold swarMaskFirstLane
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem swarMaskFirstLane_bounds (lane : Int) :
    0 ≤ swarMaskFirstLane lane ∧ swarMaskFirstLane lane ≤ 8 := by
  unfold swarMaskFirstLane; split <;> omega

theorem swarMaskFirstLane_none_is_8 : swarMaskFirstLane (-1) = 8 := by
  unfold swarMaskFirstLane; decide

theorem swarMaskFirstLane_idempotent (lane : Int) :
    swarMaskFirstLane (swarMaskFirstLane lane) = swarMaskFirstLane lane := by
  unfold swarMaskFirstLane; split <;> (try split) <;> omega

-- 45.9 Compact inline `__slots__` field byte offset (`abi_compact_slot_byte_off`)
def compactSlotByteOff (slotIdx nSlots : Int) : Int :=
  if 0 ≤ slotIdx ∧ slotIdx < nSlots ∧ nSlots ≤ 16 then 80 + slotIdx * 8 else -1

theorem compactSlotByteOff_exact (slotIdx nSlots : Int) :
    (0 ≤ slotIdx ∧ slotIdx < nSlots ∧ nSlots ≤ 16 → compactSlotByteOff slotIdx nSlots = 80 + slotIdx * 8) ∧
    (slotIdx < 0 ∨ slotIdx ≥ nSlots ∨ nSlots > 16 → compactSlotByteOff slotIdx nSlots = -1) := by
  unfold compactSlotByteOff
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem compactSlotByteOff_bounds (slotIdx nSlots : Int) :
    compactSlotByteOff slotIdx nSlots = -1 ∨
    (80 ≤ compactSlotByteOff slotIdx nSlots ∧ compactSlotByteOff slotIdx nSlots ≤ 200) := by
  unfold compactSlotByteOff; split <;> omega

theorem compactSlotByteOff_aligned8 (slotIdx nSlots : Int)
    (hok : compactSlotByteOff slotIdx nSlots ≠ -1) :
    compactSlotByteOff slotIdx nSlots % 8 = 0 := by
  unfold compactSlotByteOff at hok ⊢; split at hok <;> simp_all <;> omega

theorem compactSlotByteOff_disjoint_hdr (slotIdx nSlots : Int)
    (hok : compactSlotByteOff slotIdx nSlots ≠ -1) :
    80 ≤ compactSlotByteOff slotIdx nSlots := by
  unfold compactSlotByteOff at hok ⊢; split at hok <;> simp_all <;> omega

theorem compactSlotByteOff_injective (i j nSlots : Int)
    (hi : 0 ≤ i ∧ i < nSlots) (hj : 0 ≤ j ∧ j < nSlots) (hn : nSlots ≤ 16)
    (heq : compactSlotByteOff i nSlots = compactSlotByteOff j nSlots) :
    i = j := by
  unfold compactSlotByteOff at heq; split at heq <;> (try split at heq) <;> omega

-- 45.10 Compact inline `__slots__` allocation size (`abi_compact_inst_alloc_bytes`)
def compactInstAllocBytes (nSlots : Int) : Int :=
  if 1 ≤ nSlots ∧ nSlots ≤ 16 then 80 + nSlots * 8 else -1

theorem compactInstAllocBytes_exact (nSlots : Int) :
    (1 ≤ nSlots ∧ nSlots ≤ 16 → compactInstAllocBytes nSlots = 80 + nSlots * 8) ∧
    (nSlots < 1 ∨ nSlots > 16 → compactInstAllocBytes nSlots = -1) := by
  unfold compactInstAllocBytes
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem compactInstAllocBytes_bounds (nSlots : Int) :
    compactInstAllocBytes nSlots = -1 ∨
    (88 ≤ compactInstAllocBytes nSlots ∧ compactInstAllocBytes nSlots ≤ 208) := by
  unfold compactInstAllocBytes; split <;> omega

theorem compactInstAllocBytes_strictly_smaller_than_legacy (nSlots : Int)
    (hn : 1 ≤ nSlots ∧ nSlots ≤ 16) :
    compactInstAllocBytes nSlots < 360 := by
  unfold compactInstAllocBytes; split <;> omega

theorem compactInstAllocBytes_covers_all_slots (slotIdx nSlots : Int)
    (hs : 0 ≤ slotIdx ∧ slotIdx < nSlots) (hn : nSlots ≤ 16) :
    compactSlotByteOff slotIdx nSlots + 8 ≤ compactInstAllocBytes nSlots := by
  unfold compactSlotByteOff compactInstAllocBytes; split <;> (try split) <;> omega

-- 45.11 Zero-copy VM register-hot stack bounds guard (`abi_vm_fast_stack_ok`)
def vmFastStackOk (sp popN pushN stkCap : Int) : Int :=
  if sp ≥ popN ∧ sp - popN ≤ stkCap - pushN then 1 else 0

theorem vmFastStackOk_exact (sp popN pushN stkCap : Int) :
    (sp ≥ popN ∧ sp - popN ≤ stkCap - pushN → vmFastStackOk sp popN pushN stkCap = 1) ∧
    (sp < popN ∨ sp - popN > stkCap - pushN → vmFastStackOk sp popN pushN stkCap = 0) := by
  unfold vmFastStackOk
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem vmFastStackOk_binary (sp popN pushN stkCap : Int) :
    vmFastStackOk sp popN pushN stkCap = 0 ∨ vmFastStackOk sp popN pushN stkCap = 1 := by
  unfold vmFastStackOk; split <;> omega

theorem vmFastStackOk_no_underflow_or_overflow (sp popN pushN stkCap : Int)
    (_hp : 0 ≤ popN) (_hq : 0 ≤ pushN) (hok : vmFastStackOk sp popN pushN stkCap = 1) :
    0 ≤ sp - popN ∧ sp - popN + pushN ≤ stkCap := by
  unfold vmFastStackOk at hok; split at hok <;> omega

theorem vmFastStackOk_monotone_cap (sp popN pushN c1 c2 : Int) (h12 : c1 ≤ c2) :
    vmFastStackOk sp popN pushN c1 ≤ vmFastStackOk sp popN pushN c2 := by
  unfold vmFastStackOk; split <;> (try split) <;> omega

-- 45.12 Tier-2 scalar stack-merge lattice (`abi_jty_scalar_merge`)
def jtyScalarMerge (cur incoming : Int) : Int :=
  if incoming ≠ 1 ∧ incoming ≠ 2 ∧ incoming ≠ 16 ∧ incoming ≠ 17 then -99
  else if cur = 0 then incoming
  else if cur ≠ 1 ∧ cur ≠ 2 ∧ cur ≠ 16 ∧ cur ≠ 17 then -99
  else if cur = incoming then cur
  else if (cur = 1 ∨ cur = 2) ∧ (incoming = 1 ∨ incoming = 2) then 2
  else if (cur = 17 ∧ incoming = 1) ∨ (cur = 1 ∧ incoming = 17) then 1
  else -99

theorem jtyScalarMerge_exact (cur incoming : Int) :
    (jtyScalarMerge cur incoming = -99 ∨ jtyScalarMerge cur incoming = 1 ∨
     jtyScalarMerge cur incoming = 2 ∨ jtyScalarMerge cur incoming = 16 ∨
     jtyScalarMerge cur incoming = 17) ∧
    (incoming ≠ 1 ∧ incoming ≠ 2 ∧ incoming ≠ 16 ∧ incoming ≠ 17 → jtyScalarMerge cur incoming = -99) ∧
    ((incoming = 1 ∨ incoming = 2 ∨ incoming = 16 ∨ incoming = 17) ∧ cur = 0 →
      jtyScalarMerge cur incoming = incoming) ∧
    ((cur = 1 ∧ incoming = 2) ∨ (cur = 2 ∧ incoming = 1) → jtyScalarMerge cur incoming = 2) ∧
    ((cur = 17 ∧ incoming = 1) ∨ (cur = 1 ∧ incoming = 17) → jtyScalarMerge cur incoming = 1) := by
  unfold jtyScalarMerge
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · (repeat split) <;> omega
  · intro h; (repeat split) <;> omega
  · intro h; (repeat split) <;> omega
  · intro h; (repeat split) <;> omega
  · intro h; (repeat split) <;> omega

theorem jtyScalarMerge_idempotent (t : Int)
    (ht : t = 1 ∨ t = 2 ∨ t = 16 ∨ t = 17) :
    jtyScalarMerge t t = t := by
  unfold jtyScalarMerge; (repeat split) <;> omega

theorem jtyScalarMerge_comm_valid (a b : Int)
    (ha : a = 1 ∨ a = 2 ∨ a = 16 ∨ a = 17)
    (hb : b = 1 ∨ b = 2 ∨ b = 16 ∨ b = 17) :
    jtyScalarMerge a b = jtyScalarMerge b a := by
  unfold jtyScalarMerge; (repeat split) <;> omega

theorem jtyScalarMerge_rejects_stale_10_12 :
    jtyScalarMerge 0 10 = -99 ∧ jtyScalarMerge 0 12 = -99 ∧
    jtyScalarMerge 1 10 = -99 ∧ jtyScalarMerge 1 12 = -99 := by
  unfold jtyScalarMerge; decide

theorem jtyScalarMerge_bool_none_canonical :
    jtyScalarMerge 0 17 = 17 ∧ jtyScalarMerge 0 16 = 16 ∧
    jtyScalarMerge 17 17 = 17 ∧ jtyScalarMerge 16 16 = 16 ∧
    jtyScalarMerge 17 1 = 1 ∧ jtyScalarMerge 1 17 = 1 ∧
    jtyScalarMerge 16 1 = -99 ∧ jtyScalarMerge 17 2 = -99 := by
  unfold jtyScalarMerge; decide

-- 45.13 Polymorphic OOP 4-way PIC shared-slot coalescing guard (`abi_poly_pic_slot_group_ok`)
def polyPicSlotGroupOk (slotA slotB maxSlots : Int) : Int :=
  if 0 ≤ slotA ∧ slotA < maxSlots ∧ slotA = slotB then 1 else 0

theorem polyPicSlotGroupOk_exact (slotA slotB maxSlots : Int) :
    (0 ≤ slotA ∧ slotA < maxSlots ∧ slotA = slotB → polyPicSlotGroupOk slotA slotB maxSlots = 1) ∧
    (slotA < 0 ∨ slotA ≥ maxSlots ∨ slotA ≠ slotB → polyPicSlotGroupOk slotA slotB maxSlots = 0) := by
  unfold polyPicSlotGroupOk
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem polyPicSlotGroupOk_binary (slotA slotB maxSlots : Int) :
    polyPicSlotGroupOk slotA slotB maxSlots = 0 ∨ polyPicSlotGroupOk slotA slotB maxSlots = 1 := by
  unfold polyPicSlotGroupOk; split <;> omega

theorem polyPicSlotGroupOk_symm (slotA slotB maxSlots : Int) :
    polyPicSlotGroupOk slotA slotB maxSlots = polyPicSlotGroupOk slotB slotA maxSlots := by
  unfold polyPicSlotGroupOk; split <;> (try split) <;> omega

theorem polyPicSlotGroupOk_trans (a b c maxSlots : Int)
    (hab : polyPicSlotGroupOk a b maxSlots = 1)
    (hbc : polyPicSlotGroupOk b c maxSlots = 1) :
    polyPicSlotGroupOk a c maxSlots = 1 := by
  unfold polyPicSlotGroupOk at hab hbc ⊢; split at hab <;> (try split at hbc) <;> (try split) <;> omega

theorem polyPicSlotGroupOk_preserves_offset (a b maxSlots : Int)
    (hok : polyPicSlotGroupOk a b maxSlots = 1) :
    a * 24 + 16 = b * 24 + 16 ∧ 0 ≤ a ∧ a < maxSlots := by
  unfold polyPicSlotGroupOk at hok; split at hok <;> omega

-- 45.14 Polymorphic OOP Tier-2 leaf-method inline eligibility (`abi_poly_oop_inline_eligible`)
def polyOopInlineEligible (insLen hasCall hasBackedge maxIns : Int) : Int :=
  if 1 ≤ insLen ∧ insLen ≤ maxIns ∧ hasCall = 0 ∧ hasBackedge = 0 then 1 else 0

theorem polyOopInlineEligible_exact (insLen hasCall hasBackedge maxIns : Int) :
    (1 ≤ insLen ∧ insLen ≤ maxIns ∧ hasCall = 0 ∧ hasBackedge = 0 →
      polyOopInlineEligible insLen hasCall hasBackedge maxIns = 1) ∧
    (insLen < 1 ∨ insLen > maxIns ∨ hasCall ≠ 0 ∨ hasBackedge ≠ 0 →
      polyOopInlineEligible insLen hasCall hasBackedge maxIns = 0) := by
  unfold polyOopInlineEligible
  refine ⟨?_, ?_⟩ <;> intro h <;> split <;> omega

theorem polyOopInlineEligible_binary (insLen hasCall hasBackedge maxIns : Int) :
    polyOopInlineEligible insLen hasCall hasBackedge maxIns = 0 ∨
    polyOopInlineEligible insLen hasCall hasBackedge maxIns = 1 := by
  unfold polyOopInlineEligible; split <;> omega

theorem polyOopInlineEligible_rejects_calls (insLen hasBackedge maxIns : Int) :
    polyOopInlineEligible insLen 1 hasBackedge maxIns = 0 := by
  unfold polyOopInlineEligible; split <;> omega

theorem polyOopInlineEligible_rejects_cycles (insLen hasCall maxIns : Int) :
    polyOopInlineEligible insLen hasCall 1 maxIns = 0 := by
  unfold polyOopInlineEligible; split <;> omega

theorem polyOopInlineEligible_monotone_max (insLen hasCall hasBackedge m1 m2 : Int) (h12 : m1 ≤ m2) :
    polyOopInlineEligible insLen hasCall hasBackedge m1 ≤
    polyOopInlineEligible insLen hasCall hasBackedge m2 := by
  unfold polyOopInlineEligible; split <;> (try split) <;> omega

-- Axiom Audits for Section 45 (74 theorems — standard Lean 4 kernel axioms only!)
#print axioms swarPack8_lane0
#print axioms swarPack8_lane1
#print axioms swarPack8_lane2
#print axioms swarPack8_lane3
#print axioms swarPack8_lane4
#print axioms swarPack8_lane5
#print axioms swarPack8_lane6
#print axioms swarPack8_lane7
#print axioms swarPack8_u64_decomp
#print axioms swar64_add_no_carry_u64
#print axioms swar64_add_lane_independent
#print axioms swar64_ascii_all_lanes_lt128
#print axioms swarLaneNoCarry_exact
#print axioms swarLaneNoCarry_lt_256
#print axioms swarLaneNoCarry_comm
#print axioms swarLaneNoCarry_monotone
#print axioms swarLaneIsZero_exact
#print axioms swarLaneIsZero_binary
#print axioms swarLaneIsZero_high_bit_zero
#print axioms swarLaneIsZero_iff
#print axioms swarLaneEqByte_exact
#print axioms swarLaneEqByte_binary
#print axioms swarLaneEqByte_refl
#print axioms swarLaneEqByte_symm
#print axioms swarLaneLtBound_exact
#print axioms swarLaneLtBound_binary
#print axioms swarLaneLtBound_ctrl32
#print axioms swarLaneLtBound_ascii128
#print axioms swarLaneLtBound_monotone_bound
#print axioms swarLaneAsciiAlpha_exact
#print axioms swarLaneAsciiAlpha_binary
#print axioms swarLaneAsciiAlpha_case_fold
#print axioms swarLaneAsciiAlpha_rejects_digits
#print axioms swarLaneAsciiAlpha_rejects_non_ascii
#print axioms swarLaneJsonPlain_exact
#print axioms swarLaneJsonPlain_binary
#print axioms swarLaneJsonPlain_rejects_quote
#print axioms swarLaneJsonPlain_rejects_backslash
#print axioms swarLaneJsonPlain_rejects_ctrl
#print axioms swarLaneJsonPlain_ascii_stricter
#print axioms swarChunkStep_exact
#print axioms swarChunkStep_binary
#print axioms swarChunkStep_in_bounds
#print axioms swarChunkStep_tail_rejects
#print axioms swarChunkStep_monotone_total
#print axioms swarMaskFirstLane_exact
#print axioms swarMaskFirstLane_bounds
#print axioms swarMaskFirstLane_none_is_8
#print axioms swarMaskFirstLane_idempotent
#print axioms compactSlotByteOff_exact
#print axioms compactSlotByteOff_bounds
#print axioms compactSlotByteOff_aligned8
#print axioms compactSlotByteOff_disjoint_hdr
#print axioms compactSlotByteOff_injective
#print axioms compactInstAllocBytes_exact
#print axioms compactInstAllocBytes_bounds
#print axioms compactInstAllocBytes_strictly_smaller_than_legacy
#print axioms compactInstAllocBytes_covers_all_slots
#print axioms vmFastStackOk_exact
#print axioms vmFastStackOk_binary
#print axioms vmFastStackOk_no_underflow_or_overflow
#print axioms vmFastStackOk_monotone_cap
#print axioms jtyScalarMerge_exact
#print axioms jtyScalarMerge_idempotent
#print axioms jtyScalarMerge_comm_valid
#print axioms jtyScalarMerge_rejects_stale_10_12
#print axioms jtyScalarMerge_bool_none_canonical
#print axioms polyPicSlotGroupOk_exact
#print axioms polyPicSlotGroupOk_binary
#print axioms polyPicSlotGroupOk_symm
#print axioms polyPicSlotGroupOk_trans
#print axioms polyPicSlotGroupOk_preserves_offset
#print axioms polyOopInlineEligible_exact
#print axioms polyOopInlineEligible_binary
#print axioms polyOopInlineEligible_rejects_calls
#print axioms polyOopInlineEligible_rejects_cycles
#print axioms polyOopInlineEligible_monotone_max

end PivotMetatheory
