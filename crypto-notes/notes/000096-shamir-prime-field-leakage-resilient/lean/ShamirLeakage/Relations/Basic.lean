import ShamirLeakage.Background.Weyl
import ShamirLeakage.Relations.Orthogonal

/-!
# Relations are nearly equal or far apart, and their sums are nearly constant
-/

noncomputable section

namespace ShamirLeakage

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k : ℕ}

/-- With `n` parties, `9 n / k` steps of the induction are enough. -/
theorem IsConfiguration.of_steps {n : ℕ} (card : #I = n) (large : 72 ≤ k) (le : k ≤ n) (steps : 9 * n ≤ d * k)
    (hp : n < p) : IsConfiguration I d k := by
  have := Nat.mul_le_mul_left d (by omega : k ≤ 9 * (k / 8))
  rw [mul_left_comm] at this
  constructor <;> omega

theorem IsConfiguration.card_le_mul (h : IsConfiguration I d k) : #I ≤ (d + 1) * k :=
  h.card_le.trans (by nlinarith [Nat.mul_le_mul_left d (Nat.div_le_self k 8)])

/-- **Lemma 11.7.** The sum `∑ R_z(f(z))` does not change when a multiple of the modulus, of degree less than `k - ν`,
is added to `f`. -/
theorem sum_eval_add_eq {R : ZMod p → (ZMod p)[X]} {q f w : (ZMod p)[X]} {ν : ℕ}
    (hR : ∀ j, Orthogonal I (fun z => (R z).coeff j) q (j * k - ν)) (hf : f ∈ degreeLT (ZMod p) k) (dvd : q ∣ w)
    (hw : w ∈ degreeLT (ZMod p) (k - ν)) :
    ∑ z ∈ I, (R z).eval ((f + w).eval z) = ∑ z ∈ I, (R z).eval (f.eval z) := by
  obtain rfl | ne := eq_or_ne w 0
  · rw [add_zero]
  have degw := natDegree_lt_of_mem_degreeLT hw ne
  have degf := natDegree_le_of_mem_degreeLT hf
  have low (j : ℕ) : ((f + w) ^ (j + 1) - f ^ (j + 1)).natDegree ≤ j * k + w.natDegree := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (f + w) ^ (j + 1 + 1) - f ^ (j + 1 + 1) =
        (f + w) ^ (j + 1) * w + f * ((f + w) ^ (j + 1) - f ^ (j + 1)) by ring]
      have := natDegree_pow_le_of_le (j + 1) ((natDegree_add_le f w).trans (max_le degf (by omega)))
      exact (natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by linarith)))
  have expand (g : (ZMod p)[X]) : ∑ z ∈ I, (R z).eval (g.eval z) =
      ∑ j ∈ range (I.sup (fun z => (R z).natDegree) + 1), ∑ z ∈ I, (R z).coeff j * g.eval z ^ j := by
    rw [sum_comm]
    exact sum_congr rfl fun z hz => eval_eq_sum_range' (Nat.lt_succ_of_le (le_sup (f := fun z => (R z).natDegree) hz)) _
  rw [expand, expand]
  refine sum_congr rfl fun j _ => ?_
  obtain _ | j := j
  · simp
  have := hR (j + 1) _ (dvd.trans (by simpa using sub_dvd_pow_sub_pow (f + w) f (j + 1)))
    ((low j).trans_lt (by rw [add_mul]; omega))
  simpa [mul_sub, sum_sub_distrib, sub_eq_zero] using this

namespace Relation

/-- The trivial relation. -/
@[simps] def trivial (I : Finset (ZMod p)) (d k : ℕ) : Relation I d k where
  poly _ := 0
  modulus := 1
  isPhase _ := .zero
  modulus_ne_zero := one_ne_zero
  modulus_le := by simp
  orthogonal _ := by simpa using Orthogonal.zero

/-- **Definition 11.8.** The relation is `ν`-admissible: it is still a relation with `ν` in the place of `k / 100`. -/
structure IsAdmissible (R : Relation I d k) (ν : ℕ) : Prop where
  modulus_le : R.modulus.natDegree ≤ ν
  orthogonal : ∀ j, Orthogonal I (fun z => (R.poly z).coeff j) R.modulus (j * k - ν)

variable {R R' R'' : Relation I d k}

theorem nearlyDual (R : Relation I d k) (j : ℕ) : NearlyDual I k (fun z => (R.poly z).coeff j) R.modulus := by
  refine ⟨R.modulus_ne_zero, R.modulus_le, ?_⟩
  obtain _ | j := j
  · exact Orthogonal.zero.congr fun z _ _ => (R.isPhase z).2
  · exact (R.orthogonal _).mono dvd_rfl (by rw [add_mul]; omega)

theorem card_roots_le (R : Relation I d k) : #{z ∈ I | R.modulus.eval z = 0} ≤ k / 100 :=
  (card_filter_eval_eq_zero_le R.modulus_ne_zero I).trans R.modulus_le

theorem poly_eq_of_coeff_not_far
    (near : ∀ j ≤ d, #{z ∈ I | (R.poly z).coeff j ≠ (R'.poly z).coeff j} + 3 * (k / 100) ≤ k) {z : ZMod p} (hz : z ∈ I)
    (hq : R.modulus.eval z ≠ 0) (hq' : R'.modulus.eval z ≠ 0) : R.poly z = R'.poly z := by
  ext j
  obtain le | lt := le_or_gt j d
  · exact (R.nearlyDual j).eq_of_not_far (R'.nearlyDual j) (near j le) hz hq hq'
  · rw [coeff_eq_zero_of_natDegree_lt ((R.isPhase z).1.trans_lt lt),
      coeff_eq_zero_of_natDegree_lt ((R'.isPhase z).1.trans_lt lt)]

theorem poly_eq_of_not_far (near : #{z ∈ I | R.poly z ≠ R'.poly z} + 3 * (k / 100) ≤ k) {z : ZMod p} (hz : z ∈ I) :
    R.modulus.eval z ≠ 0 → R'.modulus.eval z ≠ 0 → R.poly z = R'.poly z := by
  refine poly_eq_of_coeff_not_far (fun j _ => le_trans (Nat.add_le_add_right ?_ _) near) hz
  exact card_le_card (monotone_filter_right I fun y _ ne same => ne (by rw [same]))

/-- Two relations are equivalent just if they agree away from the roots of their moduli. -/
theorem equivalent_iff :
    R.Equivalent R' ↔ ∀ z ∈ I, R.modulus.eval z ≠ 0 → R'.modulus.eval z ≠ 0 → R.poly z = R'.poly z :=
  ⟨fun h _ => poly_eq_of_not_far (by unfold Equivalent at h; omega), fun h =>
    card_le_of_roots R.modulus_ne_zero R'.modulus_ne_zero R.modulus_le R'.modulus_le (by simpa using h)⟩

/-- **Relations are long.** Two inequivalent relations differ at more than `0.97 k` parties. -/
theorem far_of_not_equivalent (h : ¬R.Equivalent R') : k < #{z ∈ I | R.poly z ≠ R'.poly z} + 3 * (k / 100) :=
  lt_of_not_ge fun near => h (equivalent_iff.2 fun _ => poly_eq_of_not_far near)

theorem Equivalent.refl (R : Relation I d k) : R.Equivalent R := equivalent_iff.2 fun _ _ _ _ => rfl

theorem Equivalent.symm (h : R.Equivalent R') : R'.Equivalent R :=
  equivalent_iff.2 fun z hz hq hq' => (equivalent_iff.1 h z hz hq' hq).symm

theorem Equivalent.trans (h : R.Equivalent R') (h' : R'.Equivalent R'') : R.Equivalent R'' := by
  by_contra far
  have := far_of_not_equivalent far
  have : #{z ∈ I | R.poly z ≠ R''.poly z} ≤ k / 25 := card_le_of_imp_or h h' (by grind)
  omega

end Relation

end ShamirLeakage
