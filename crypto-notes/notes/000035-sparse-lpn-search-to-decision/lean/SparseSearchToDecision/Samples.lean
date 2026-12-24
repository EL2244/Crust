import Shared.Complexity.Math.F2
import Shared.Probability.Birthday
import Shared.Probability.Fourier.Cube
import SparseSearchToDecision.Background.Probability
import SparseSearchToDecision.QuantitativeDefinitions

/-!
# Samples (Section 4.1)

The statements speak of a hypergraph and its labels. The proofs speak of a sequence of independent samples, each of them
a tuple with its label. This file has the law of one tuple and of one sample, and passes between the two views.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {n m k : ℕ}

/-- A sample is a tuple with a label. -/
abbrev Sample (n k : ℕ) : Type := Tuple n k × F2

/-- A sequence of samples, as a hypergraph and its labels. -/
def unzip (Z : Fin m → Sample n k) : Samples n m k := (fun i => (Z i).1, fun i => (Z i).2)

/-- A hypergraph and its labels, as a sequence of samples. -/
def zip (seen : Samples n m k) (i : Fin m) : Sample n k := (seen.1 i, seen.2 i)

@[simp] theorem zip_unzip (Z : Fin m → Sample n k) : zip (unzip Z) = Z := rfl

/-- The joint law of the samples and the key, with the key drawn first. -/
theorem plantedLocal_eq (A : Law (Tuples n m k)) (P : Predicate k) :
    plantedLocal A P = (unif (Str n)).bind fun x => (withKey A P x).map fun seen => (seen, x) :=
  Law.bind_comm _ _ _

theorem planted_eq (A : Law (Tuples n m k)) (P : Predicate k) : planted A P = (unif (Str n)).bind (withKey A P) := by
  rw [planted, plantedLocal_eq]
  rfl

namespace Positions

/-! ## A random tuple -/

/-- The tuples of the model. -/
def Allows (model : Positions) (a : Tuple n k) : Prop := model = distinct → Injective a

theorem allows_comp {N : ℕ} {model : Positions} {f : Fin n → Fin N} (inj : Injective f) {a : Tuple n k} :
    model.Allows (f ∘ a) ↔ model.Allows a :=
  imp_congr_right fun _ => inj.of_comp_iff a

/-- A random tuple is uniform among the tuples of the model. -/
def tuple (model : Positions) (n k : ℕ) [NeZero n] : Law (Tuple n k) := (unif (Tuple n k)).cond model.Allows

variable (model : Positions) [NeZero n]

theorem tuple_repetitions : repetitions.tuple n k = unif (Tuple n k) := Law.cond_eq_self fun _ _ => nofun

theorem tuple_distinct : distinct.tuple n k = (unif (Tuple n k)).cond Injective :=
  congrArg _ (funext fun a => by simp [Allows])

theorem hypergraph_eq : model.hypergraph n m k = (model.tuple n k).iid (Fin m) := by
  cases model
  · rw [tuple_distinct]
    rfl
  · rw [tuple_repetitions]
    exact unif_fun _ _

theorem half_le_pr_allows (large : 2 * k ^ 2 ≤ n) : 1 / 2 ≤ (unif (Tuple n k)).pr model.Allows := by
  have birthday := pr_not_injective (ι := Fin k) (α := Fin n)
  have rare : (k : ℝ) ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]
    linarith [show 2 * (k : ℝ) ^ 2 ≤ n from mod_cast large]
  rw [Law.pr_not, Fintype.card_fin, Fintype.card_fin] at birthday
  exact le_trans (by linarith) (Law.pr_mono _ (E := fun a => Injective a) fun a inj _ => inj)

theorem mass_tuple (large : 2 * k ^ 2 ≤ n) (a : Tuple n k) :
    (model.tuple n k).mass a = ind (model.Allows a) / (unif (Tuple n k)).pr model.Allows / n ^ k := by
  classical
  rw [tuple, Law.mass_cond (by linarith [model.half_le_pr_allows large]), mass_unif]
  by_cases allowed : model.Allows a <;> simp [allowed, div_eq_mul_inv, mul_comm]

theorem mem_support_tuple (large : 2 * k ^ 2 ≤ n) {a : Tuple n k} : a ∈ (model.tuple n k).support ↔ model.Allows a := by
  rw [tuple, Law.mem_support_cond (by linarith [model.half_le_pr_allows large])]
  simp

/-- In either model, no tuple is more than twice as likely as when positions may repeat. -/
theorem mass_tuple_le (large : 2 * k ^ 2 ≤ n) (a : Tuple n k) : (model.tuple n k).mass a ≤ 2 / n ^ k := by
  have half := model.half_le_pr_allows large
  rw [model.mass_tuple large]
  gcongr
  rw [div_le_iff₀ (by linarith)]
  linarith [ind_le_one (model.Allows a)]

theorem le_mass_tuple (large : 2 * k ^ 2 ≤ n) {a : Tuple n k} (allowed : model.Allows a) :
    1 / n ^ k ≤ (model.tuple n k).mass a := by
  rw [model.mass_tuple large, ind_pos allowed]
  gcongr
  exact one_le_one_div (by linarith [model.half_le_pr_allows large]) (Law.pr_le_one _ _)

/-- Renaming the positions does not change the law of a tuple. -/
theorem tuple_map_perm (π : Equiv.Perm (Fin n)) : (model.tuple n k).map (π ∘ ·) = model.tuple n k := by
  have uniform : (unif (Tuple n k)).map (π ∘ ·) = unif (Tuple n k) := law_bijective π.bijective.comp_left
  conv_rhs => rw [tuple, ← uniform, Law.cond_map]
  simp only [allows_comp π.injective, tuple]

/-! ## A random sample -/

/-- The planted distribution `μ_x`. -/
def sample (P : Predicate k) (x : Str n) : Law (Sample n k) :=
  (model.tuple n k).bind fun a => (P (x ∘ a)).map fun y => (a, y)

/-- The null distribution `ν`. -/
def nullSample (P : Predicate k) (n : ℕ) [NeZero n] : Law (Sample n k) := (model.tuple n k).prod (nullLabel P)

variable (P : Predicate k)

theorem sample_map_fst (x : Str n) : (model.sample P x).map Prod.fst = model.tuple n k := by simp [sample]

theorem nullSample_map_fst : (model.nullSample P n).map Prod.fst = model.tuple n k := Law.prod_map_fst _ _

/-- Given the key, the samples are independent. -/
theorem withKey_hypergraph (x : Str n) :
    withKey (model.hypergraph n m k) P x = ((model.sample P x).iid (Fin m)).map unzip := by
  simp only [hypergraph_eq, sample, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

theorem hypergraph_prod_null :
    (model.hypergraph n m k).prod ((nullLabel P).iid (Fin m)) = ((model.nullSample P n).iid (Fin m)).map unzip := by
  simp only [hypergraph_eq, nullSample, Law.iid, Law.pi_prod]
  rfl

end Positions

theorem distinctTuples_eq [NeZero n] : distinctTuples n m k = (Positions.distinct.tuple n k).iid (Fin m) :=
  Positions.distinct.hypergraph_eq

theorem injective_of_possible [NeZero n] (large : 2 * k ^ 2 ≤ n) {A : Tuples n m k}
    (possible : A ∈ (distinctTuples n m k).support) (i : Fin m) : Injective (A i) := by
  rw [distinctTuples_eq] at possible
  exact (Positions.distinct.mem_support_tuple large).1 (Law.mem_support_pi.1 possible i) rfl

/-! ## Predicates -/

/-- The paper's `P(z) - p`: how much more likely the label 1 is on the bits `z` than on average. -/
def excess (P : Predicate k) (z : Str k) : ℝ := (P z).pr (· = 1) - (nullLabel P).pr (· = 1)

theorem abs_excess_le (P : Predicate k) (z : Str k) : |excess P z| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

/-- A mean over a random bit. -/
theorem ex_bit (μ : Law F2) (g : F2 → ℝ) : μ.ex g = g 0 + μ.pr (· = 1) * (g 1 - g 0) := by
  rw [← ex_ind, ← Law.ex_mul_const, ← μ.ex_const (g 0), ← Law.ex_add]
  exact μ.ex_congr fun c => by obtain rfl | rfl := F2.eq_zero_or_one c <;> simp

/-- For a balanced predicate, the null labels are uniform. -/
theorem labelAdvantage_eq {P : Predicate k} (balanced : nullLabel P = unif F2) (A : Law (Tuples n m k))
    (D : Samples n m k → Law F2) : labelAdvantage A P D = nullAdvantage A P D := by
  rw [labelAdvantage, nullAdvantage, balanced, unif_fun]

/-- The noisy parity is balanced. -/
theorem nullLabel_noisyXor (pos : 0 < k) (η : ℝ) : nullLabel (noisyXor η : Predicate k) = unif F2 := by
  have parity : (law fun z : Str k => ∑ j, z j) = unif F2 :=
    law_of_surjective (AddMonoidHom.mk' (fun z : Str k => ∑ j, z j) fun _ _ => sum_add_distrib)
      fun c => ⟨Pi.single ⟨0, pos⟩ c, by simp⟩
  calc nullLabel (noisyXor η : Predicate k)
      = (bernoulliBit η).bind fun e => law fun z : Str k => ∑ j, z j + e := Law.bind_comm _ _ _
    _ = (bernoulliBit η).bind fun _ => unif F2 :=
        Law.bind_congr _ fun e => (law_comp parity (· + e)).trans (law_add_right e)
    _ = unif F2 := Law.bind_const _ _

theorem excess_noisyXor (pos : 0 < k) {η : ℝ} (nonneg : 0 ≤ η) (le_one : η ≤ 1) (z : Str k) :
    excess (noisyXor η) z = -(1 - 2 * η) / 2 * bitSign (∑ j, z j) := by
  rw [excess, nullLabel_noisyXor pos, pr_unif_eq, noisyXor, Law.pr_map, ← ex_ind, ex_bernoulliBit nonneg le_one]
  obtain h | h := F2.eq_zero_or_one (∑ j, z j) <;> simp [h] <;> ring

/-! ## The range of the parameters -/

namespace InRange
variable {C C' t b L : ℕ}

theorem mono (h : InRange C t n m b L) (le : C' ≤ C) : InRange C' t n m b L :=
  { h with large := le.trans h.large, sparse := le_trans (by gcongr) h.sparse }

theorem two_le (h : InRange C t n m b L) : 2 ≤ n := h.two_le_b.trans h.b_le

theorem pow_L_le (h : InRange C t n m b L) (pos : 0 < C) : L ^ (t + 2) ≤ n ^ t :=
  ((Nat.le_mul_of_pos_left _ pos).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.m_pos))).trans h.sparse

theorem L_le (h : InRange C t n m b L) (pos : 0 < C) : L ≤ n :=
  le_of_pow_le_pow_left₀ (n := t + 2) (by omega) n.zero_le
    ((h.pow_L_le pos).trans (Nat.pow_le_pow_right (by linarith [h.two_le]) (by omega)))

theorem m_le (h : InRange C t n m b L) (pos : 0 < C) : m ≤ n ^ t :=
  ((Nat.le_self_pow two_ne_zero m).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos (Nat.pow_pos h.L_pos)))).trans
    h.sparse

end InRange
end SparseSearchToDecision
