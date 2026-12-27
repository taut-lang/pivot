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

end PivotMetatheory
