import Shared.Complexity.PolyTime.Calculus.MoreNumbers
import Shared.Complexity.PolyTime.Tactic

/-! Natural numbers in binary: digits, shifts, addition, comparison and subtraction. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {m n k : α → ℕ}

private theorem log2_le_iff {n j : ℕ} : n.log2 ≤ j ↔ n < 2 ^ (j + 1) := by
  obtain rfl | h := eq_or_ne n 0
  · simp
  · rw [← Nat.log2_lt h, Nat.lt_succ_iff]

/-- The list of digits. -/
theorem BTime.digits (h : BTime e n) : PTime e fun a => (List.range ((n a).log2 + 1)).map (n a).testBit := h

@[polytime] protected theorem BTime.log2 (h : BTime e n) : PTime e fun a => (n a).log2 :=
  h.digits.length.pred.congr fun _ => by simp

/-- A number that is computed in binary has polynomially many digits. -/
theorem BTime.exists_length (h : BTime e n) : ∃ k : α → ℕ, PTime e k ∧ ∀ a, n a < 2 ^ k a :=
  ⟨_, h.log2.succ, fun _ => Nat.lt_log2_self⟩

@[polytime] protected theorem BTime.testBit (h : BTime e n) (hk : PTime e k) : PTime e fun a => (n a).testBit (k a) := by
  refine (h.digits.getD hk (.const false)).congr fun a => ?_
  by_cases small : k a < (n a).log2 + 1
  · simp [small]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using small), Nat.testBit_lt_two_pow
      (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt small)))]
    rfl

/-- A number is computed in binary if it is short and each of its digits is computed. -/
theorem BTime.of_testBit (hk : PTime e k) (lt : ∀ a, n a < 2 ^ k a)
    (h : PTime (ext e fun _ => ℕ) fun p => (n p.1).testBit p.2) : BTime e n := by
  have log : PTime e fun a => (n a).log2 := by
    refine .of_pdec_le (PDec.congr (p := fun x => ∀ i < k x.1, x.2 < i → (n x.1).testBit i = false) (by polytime)
      fun x => log2_le_iff.trans ⟨fun le i _ hi => ?_, fun zero => Nat.lt_pow_two_of_testBit _ fun i hi => ?_⟩)
      (hk.pbound.of_le fun a => log2_le_iff.2 ((lt a).trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _))))
    · exact Nat.testBit_lt_two_pow (le.trans_le (Nat.pow_le_pow_right Nat.two_pos hi))
    · rcases Nat.lt_or_ge i (k x.1) with small | large
      exacts [zero i small hi, Nat.testBit_lt_two_pow ((lt _).trans_le (Nat.pow_le_pow_right Nat.two_pos large))]
  exact log.succ.range.map (f := fun a => (n a).testBit) h

/-- From unary to binary. -/
@[polytime] theorem PTime.btime (h : PTime e n) : BTime e n := .of_testBit h (fun _ => Nat.lt_two_pow_self) (by ptime)

/-- Numbers with polynomially many digits have short codes. -/
theorem SmallIf.lt_two_pow (hk : PBound e k) : SmallIf e fun a (x : Binary ℕ) => x.val < 2 ^ k a :=
  let ⟨b, hb, le⟩ := SmallIf.length_le (hk.add (.const 1)) (Bounded.const (e := e) Bool)
  ⟨b, hb, fun a x h => le a ((List.range (x.val.log2 + 1)).map x.val.testBit) <| by
    simpa using log2_le_iff.2 (h.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)))⟩

theorem SmallIf.le_binary (hn : BTime e n) : SmallIf e fun a (x : Binary ℕ) => x.val ≤ n a :=
  let ⟨_, hk, lt⟩ := hn.exists_length
  (SmallIf.lt_two_pow hk.pbound).mono fun a _ h => h.trans_lt (lt a)

/-- A recursively defined sequence of numbers with polynomially many digits. -/
theorem BTime.recurrence {σ : α → ℕ → ℕ} (f : α → ℕ → ℕ → ℕ) (h : ∀ a, ∀ i < n a, σ a (i + 1) = f a i (σ a i))
    (hk : PBound e k) (small : ∀ a, ∀ i ≤ n a, σ a i < 2 ^ k a) (hn : PTime e n) (start : BTime e fun a => σ a 0)
    (hf : BTime (ext (ext e fun _ => ℕ) fun _ => Binary ℕ) fun p => f p.1.1 p.1.2 p.2.val) :
    BTime e fun a => σ a (n a) :=
  let ⟨_, hb, le⟩ := SmallIf.lt_two_pow hk
  PTime.recurrence_of_small (σ := fun a i => Binary.mk (σ a i)) (f := fun a i x => ⟨f a i x.val⟩)
    (fun a i hi => congrArg _ (h a i hi)) hn start hf hb fun a i hi => le a _ (small a i hi)

/-! ## Shifts and bitwise operations -/

@[ptime] theorem BTime.shiftRight (hn : BTime e n) (hk : PTime e k) : BTime e fun a => n a >>> k a :=
  let ⟨_, hl, lt⟩ := hn.exists_length
  .of_testBit hl (fun a => (Nat.shiftRight_le ..).trans_lt (lt a)) (by simp only [Nat.testBit_shiftRight]; polytime)
@[ptime] theorem BTime.shiftLeft (hn : BTime e n) (hk : PTime e k) : BTime e fun a => n a <<< k a :=
  let ⟨_, hl, lt⟩ := hn.exists_length
  .of_testBit (hl.addNat hk)
    (fun a => by rw [Nat.shiftLeft_eq, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right (lt a) (Nat.two_pow_pos _))
    (by simp only [Nat.testBit_shiftLeft]; polytime)
theorem BTime.div_two_pow (hn : BTime e n) (hk : PTime e k) : BTime e fun a => n a / 2 ^ k a :=
  (hn.shiftRight hk).congr fun _ => (Nat.shiftRight_eq_div_pow ..).symm
theorem BTime.mul_two_pow (hn : BTime e n) (hk : PTime e k) : BTime e fun a => n a * 2 ^ k a :=
  (hn.shiftLeft hk).congr fun _ => (Nat.shiftLeft_eq ..).symm
theorem BTime.mod_two_pow (hn : BTime e n) (hk : PTime e k) : BTime e fun a => n a % 2 ^ k a :=
  .of_testBit hk (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (by simp only [Nat.testBit_mod_two_pow]; polytime)

theorem BTime.exists_length₂ (hm : BTime e m) (hn : BTime e n) :
    ∃ k : α → ℕ, PTime e k ∧ ∀ a, m a < 2 ^ k a ∧ n a < 2 ^ k a :=
  let ⟨_, hk, lt⟩ := hm.exists_length
  let ⟨_, hl, lt'⟩ := hn.exists_length
  ⟨_, hk.addNat hl, fun a => ⟨(lt a).trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right ..)),
    (lt' a).trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left ..))⟩⟩

@[ptime] protected theorem BTime.xor (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a ^^^ n a :=
  let ⟨_, hk, lt⟩ := hm.exists_length₂ hn
  .of_testBit hk (fun a => Nat.xor_lt_two_pow (lt a).1 (lt a).2) (by simp only [Nat.testBit_xor]; polytime)
@[ptime] protected theorem BTime.or (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a ||| n a :=
  let ⟨_, hk, lt⟩ := hm.exists_length₂ hn
  .of_testBit hk (fun a => Nat.or_lt_two_pow (lt a).1 (lt a).2) (by simp only [Nat.testBit_or]; polytime)
@[ptime] protected theorem BTime.and (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a &&& n a :=
  let ⟨_, hk, lt⟩ := hm.exists_length
  .of_testBit hk (fun a => Nat.and_le_left.trans_lt (lt a)) (by simp only [Nat.testBit_and]; polytime)

/-! ## Addition, comparison and subtraction -/

/-- The carry into the position `i` when `m` and `n` are added. -/
private def carry (m n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ((m.testBit i).toNat + (n.testBit i).toNat + carry m n i) / 2

private theorem carry_spec (m n i : ℕ) : carry m n i ≤ 1 ∧ (m + n) / 2 ^ i = m / 2 ^ i + n / 2 ^ i + carry m n i := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    simp only [carry, Nat.toNat_testBit, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    omega

@[ptime] theorem BTime.addNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a + n a := by
  obtain ⟨k, hk, lt⟩ := hm.exists_length₂ hn
  have hc : PTime (ext e fun _ => ℕ) fun p => carry (m p.1) (n p.1) p.2 :=
    .natRecurrence (σ := fun (p : Σ _, ℕ) => carry (m p.1) (n p.1))
      (f := fun p i c => (((m p.1).testBit i).toNat + ((n p.1).testBit i).toNat + c) / 2) (fun _ _ _ => rfl) .var (.const 0)
      (by polytime) (.const 1) fun _ _ _ => (carry_spec ..).1
  refine .of_testBit hk.succ (fun a => by have := lt a; rw [Nat.pow_succ]; omega) (PTime.congr
    (f := fun p => Decidable.decide
      ((((m p.1).testBit p.2).toNat + ((n p.1).testBit p.2).toNat + carry (m p.1) (n p.1) p.2) % 2 = 1))
    (by polytime) fun p => ?_)
  rw [Nat.toNat_testBit, Nat.toNat_testBit, Nat.testBit_eq_decide_div_mod_eq, (carry_spec ..).2, decide_eq_decide]
  omega

private theorem BTime.complement (hn : BTime e n) (hk : PTime e k) (lt : ∀ a, n a < 2 ^ k a) :
    BTime e fun a => 2 ^ k a - (n a + 1) :=
  .of_testBit hk (fun a => by have := lt a; omega) (by simp only [Nat.testBit_two_pow_sub_succ (lt _)]; polytime)

@[polytime] theorem PDec.leBinary (hm : BTime e m) (hn : BTime e n) : PDec e fun a => m a ≤ n a := by
  obtain ⟨k, hk, lt⟩ := hn.exists_length
  refine (PDec.eqBinary ((hm.addNat (hn.complement hk lt)).div_two_pow hk) (.const 0)).congr fun a => ?_
  have := lt a
  rw [Nat.div_eq_zero_iff]
  omega
@[polytime] theorem PDec.ltBinary (hm : BTime e m) (hn : BTime e n) : PDec e fun a => m a < n a :=
  (PDec.leBinary hn hm).not.congr fun _ => not_le.symm

@[ptime] theorem BTime.subNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => m a - n a := by
  obtain ⟨k, hk, lt⟩ := hm.exists_length₂ hn
  refine (BTime.ite (.leBinary hm hn) (.const 0)
    (((hm.addNat (hn.complement hk fun a => (lt a).2)).addNat (.const 1)).mod_two_pow hk)).congr fun a => ?_
  have := lt a
  split_ifs with h
  · omega
  · rw [show m a + (2 ^ k a - (n a + 1)) + 1 = m a - n a + 2 ^ k a by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
@[ptime] theorem BTime.maxNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => max (m a) (n a) :=
  (BTime.ite (.leBinary hm hn) hn hm).congr fun _ => max_def ..
@[ptime] theorem BTime.minNat (hm : BTime e m) (hn : BTime e n) : BTime e fun a => min (m a) (n a) :=
  (BTime.ite (.leBinary hm hn) hm hn).congr fun _ => min_def ..

/-- From binary to unary, for a number of polynomial size. -/
theorem BTime.ptime (h : BTime e n) (small : PBound e n) : PTime e n :=
  .of_pdec_le (.leBinary h.weaken PTime.var.btime) small
@[polytime] theorem PTime.minBinary (hm : BTime e m) (hn : PTime e n) : PTime e fun a => min (m a) (n a) :=
  (hm.minNat hn.btime).ptime (hn.pbound.of_le fun _ => min_le_right ..)

end Complexity
