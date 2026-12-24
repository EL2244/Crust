import ThresholdCircuits.Definitions
import ThresholdCircuits.LowerBounds.LowRank
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-!
# The Walsh–Hadamard matrix

Strings are added bit by bit, modulo 2, and the rows of the matrix are the characters of this group. This gives a random
self-reduction: an approximation that is right on average can be turned into a random approximation that is equally
likely to be right at every entry.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

variable {F : Type} [CommRing F] {n : ℕ}

theorem hadamard_apply (x y : Bits n) : walshHadamard F n x y = if innerProduct x y then -1 else 1 := rfl

theorem hadamard_eq_prod (x y : Bits n) : walshHadamard F n x y = ∏ i, if x i && y i then (-1 : F) else 1 := by
  rw [← prod_filter, prod_const, hadamard_apply, innerProduct, neg_one_pow_eq_ite]
  simp only [decide_eq_true_eq, ← Nat.not_even_iff, ite_not]

theorem hadamard_comm (x y : Bits n) : walshHadamard F n x y = walshHadamard F n y x := by
  simp only [hadamard_eq_prod, Bool.and_comm]

theorem hadamard_add_left (x x' y : Bits n) :
    walshHadamard F n (x + x') y = walshHadamard F n x y * walshHadamard F n x' y := by
  simp only [hadamard_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : x i <;> cases h' : x' i <;> cases y i <;> simp [Bool.add_eq_xor, h, h']

theorem hadamard_eq (x y : Bits n) : walshHadamard F n x y = 1 ∨ walshHadamard F n x y = -1 := by
  rw [hadamard_apply]; split_ifs <;> simp

theorem map_hadamard {F' : Type} [CommRing F'] (φ : F →+* F') (x y : Bits n) :
    φ (walshHadamard F n x y) = walshHadamard F' n x y := by
  simp only [hadamard_apply]; split_ifs <;> simp

/-- The rows are orthogonal. -/
theorem sum_hadamard_mul (x x' : Bits n) :
    ∑ y, walshHadamard F n x y * walshHadamard F n x' y = if x = x' then 2 ^ n else 0 := by
  simp only [hadamard_eq_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (b : Bool) => (if x i && b then (-1 : F) else 1) * if x' i && b then -1 else 1]
  have (a a' : Bool) :
      ∑ b : Bool, (if a && b then (-1 : F) else 1) * (if a' && b then -1 else 1) = if a = a' then 2 else 0 := by
    cases a <;> cases a' <;> simp [one_add_one_eq_two]
  simp only [this, Fintype.prod_ite_zero]
  simp [funext_iff]

/-! ## Fractions of the entries -/

variable {P Q : Bits n → Bits n → Prop}

theorem fraction_mono (h : ∀ x y, P x y → Q x y) : fraction P ≤ fraction Q := Law.pr_mono _ fun _ => h _ _

theorem fraction_le_one (P : Bits n → Bits n → Prop) : fraction P ≤ 1 := Law.pr_le_one _ _

theorem fraction_eq (P : Bits n → Bits n → Prop) [∀ x y, Decidable (P x y)] :
    fraction P = #{p : Bits n × Bits n | P p.1 p.2} / (2 ^ n * 2 ^ n) := by
  rw [fraction, pr_unif]; simp

/-- If each entry is rarely bad, then for some outcome few entries are bad. -/
theorem exists_fraction_le {Ω : Type} (μ : Law Ω) (bad : Ω → Bits n → Bits n → Prop) {ε : ℝ}
    (h : ∀ x y, (μ.pr fun ω => bad ω x y) ≤ ε) : ∃ ω ∈ μ.support, fraction (bad ω) ≤ ε := by
  classical
  obtain ⟨ω, mem, le⟩ := μ.exists_mem_le_ex fun ω => fraction (bad ω)
  refine ⟨ω, mem, le.trans ?_⟩
  simp only [fraction, Law.pr_eq] at h ⊢
  rw [Law.ex_comm]
  exact Law.ex_le_const _ fun p => h p.1 p.2

/-- A fixed list of samples estimates a probability on most of the entries at once. -/
theorem exists_samples {Ω : Type} (μ : Law Ω) (E : Ω → Bits n → Bits n → Prop) [∀ ω x y, Decidable (E ω x y)]
    {γ ε : ℝ} {m : ℕ} (hγ : 0 < γ) (hε : 0 < ε) (large : 1 ≤ ε * (m * γ ^ 2)) :
    ∃ ω : Fin m → Ω, (∀ i, ω i ∈ μ.support) ∧
      fraction (fun x y => γ ≤ |(#{i | E (ω i) x y} : ℝ) / m - μ.pr fun a => E a x y|) ≤ ε := by
  refine (exists_fraction_le (μ.iid (Fin m)) _ fun x y => ?_).imp fun ω => And.imp_left Law.mem_support_pi.1
  have hoeffding := Law.hoeffding_frequency (Fin m) μ (fun a => E a x y) hγ.le
  rw [Fintype.card_fin] at hoeffding
  refine hoeffding.trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (2 * m * γ ^ 2)]

/-- An odd length can be made even by fixing one bit of each string. -/
theorem exists_even_restriction (n : ℕ) : ∃ (n' : ℕ) (e : Bits n' → Bits n), Even n' ∧ n ≤ n' + 1 ∧
    (∀ x y, innerProduct (e x) (e y) = innerProduct x y) ∧
    ∀ P : Bits n → Bits n → Prop, (fraction fun x y => P (e x) (e y)) ≤ 4 * fraction P := by
  classical
  rcases Nat.even_or_odd n with h | ⟨m, rfl⟩
  · exact ⟨n, id, h, by omega, fun _ _ => rfl, fun P => le_mul_of_one_le_left (Law.pr_nonneg _ _) (by norm_num)⟩
  refine ⟨2 * m, fun x => Fin.cons false x, ⟨m, by ring⟩, le_rfl, fun x y => ?_, fun P => ?_⟩
  · simp only [innerProduct, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp
  have le : #{p : Bits (2 * m) × Bits (2 * m) | P (Fin.cons false p.1) (Fin.cons false p.2)} ≤
      #{p : Bits (2 * m + 1) × Bits (2 * m + 1) | P p.1 p.2} :=
    card_le_card_of_injOn (fun p => (Fin.cons false p.1, Fin.cons false p.2)) (fun p hp => by simpa using hp)
      fun p _ q _ h => by simpa [Prod.ext_iff] using h
  rw [fraction_eq, fraction_eq]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 le) (by positivity)).trans_eq ?_
  field_simp; ring

/-! ## The random self-reduction -/

/-- The factor by which an entry changes when the strings are shifted by `s`. -/
def shiftSign (F : Type) [CommRing F] (s : Bits n × Bits n) (x y : Bits n) : F :=
  walshHadamard F n s.2 (x + s.1) * walshHadamard F n s.1 y

/-- Shift the rows and columns of `L`, and correct their signs. -/
def shifted (L : Bits n → Bits n → F) (s : Bits n × Bits n) (x y : Bits n) : F :=
  shiftSign F s x y * L (x + s.1) (y + s.2)

theorem shiftSign_eq (s : Bits n × Bits n) (x y : Bits n) : shiftSign F s x y = 1 ∨ shiftSign F s x y = -1 := by
  simp only [shiftSign, hadamard_apply]; split_ifs <;> simp

/-- The Walsh–Hadamard matrix is equal to all its shifts. -/
theorem shiftSign_mul_hadamard (s : Bits n × Bits n) (x y : Bits n) :
    shiftSign F s x y * walshHadamard F n (x + s.1) (y + s.2) = walshHadamard F n x y := by
  rw [shiftSign, hadamard_comm _ (y + _), hadamard_add_left, hadamard_comm y, hadamard_add_left]
  rcases hadamard_eq (F := F) s.2 (x + s.1) with h | h <;> rcases hadamard_eq (F := F) s.1 y with h' | h' <;>
    simp [h, h']

theorem LowRank.shifted {L : Bits n → Bits n → F} {R : ℕ} (h : LowRank F L R) (s : Bits n × Bits n) :
    LowRank F (shifted L s) R :=
  (((LowRank.left fun x => walshHadamard F n s.2 (x + s.1)).mul (.right fun y => walshHadamard F n s.1 y)).mul
    (h.comp (· + s.1) (· + s.2))).mono (by simp)

/-- A random shift takes any entry to a uniformly random one. -/
theorem pr_shift (P : Bits n → Bits n → Prop) (x y : Bits n) :
    ((unif (Bits n × Bits n)).pr fun s => P (x + s.1) (y + s.2)) = fraction P :=
  pr_unif_equiv (Equiv.addLeft (x, y)) fun p => P p.1 p.2

end ThresholdCircuits.LowerBounds
