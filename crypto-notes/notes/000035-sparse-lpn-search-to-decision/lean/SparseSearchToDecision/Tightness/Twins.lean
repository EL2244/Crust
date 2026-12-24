import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Coupling
import SparseSearchToDecision.Background.Powers
import SparseSearchToDecision.Samples
import SparseSearchToDecision.Tightness.Pairs

/-!
# Twins

Two tuples are twins if they agree in the entries indexed by a set `I`, and share no other position. Two random tuples
are twins with probability `Θ(n ^ -#I)`, and so `n ^ σ` tuples contain twins with probability `Ω(n ^ (2σ - #I))` if
`σ < #I / 2`. From that exponent on, the probability is at least a constant.
-/

noncomputable section
namespace SparseSearchToDecision
open Cryptography Filter Finset Function

variable {n m k : ℕ} {I : Finset (Fin k)} {a a' : Tuple n k}

theorem Twins.agree (h : Twins I a a') {e : Fin k} (mem : e ∈ I) : a e = a' e := (h e e).2 ⟨rfl, mem⟩

theorem Twins.symm (h : Twins I a a') : Twins I a' a := fun e e' => by
  rw [eq_comm, h]
  constructor <;> rintro ⟨rfl, mem⟩ <;> exact ⟨rfl, mem⟩

theorem Twins.card_le (h : Twins I a a') (distinct : Injective a) : #I ≤ #(univ.image a ∩ univ.image a') := by
  rw [← card_image_of_injective I distinct]
  exact card_le_card (image_subset_iff.2 fun e mem =>
    mem_inter.2 ⟨mem_image_of_mem a (mem_univ e), mem_image.2 ⟨e, mem_univ e, (h.agree mem).symm⟩⟩)

namespace Tightness

/-- Two of the tuples of the hypergraph are twins. -/
def HasTwins (I : Finset (Fin k)) (A : Tuples n m k) : Prop := ∃ i j, i ≠ j ∧ Twins I (A i) (A j)

/-- The tuple `a'` has distinct positions, none of which occurs in `a`. -/
def Avoids (a a' : Tuple n k) : Prop := Injective a' ∧ ∀ e e', a e ≠ a' e'

/-- Replacing the entries outside `I` by new positions gives a twin. -/
theorem Avoids.twin (h : Avoids a a') (distinct : Injective a) (I : Finset (Fin k)) :
    Injective (I.piecewise a a') ∧ Twins I a (I.piecewise a a') := by
  have apart (e e' : Fin k) : a' e' ≠ a e := (h.2 e e').symm
  refine ⟨fun e e' => ?_, fun e e' => ?_⟩
  · by_cases he : e ∈ I <;> by_cases he' : e' ∈ I <;> simp [he, he', distinct.eq_iff, h.1.eq_iff, h.2, apart]
  · by_cases he' : e' ∈ I
    · rw [piecewise_eq_of_mem _ _ _ he', distinct.eq_iff]
      exact ⟨fun same => ⟨same, same ▸ he'⟩, And.left⟩
    · rw [piecewise_eq_of_notMem _ _ _ he']
      exact iff_of_false (h.2 e e') fun ⟨same, he⟩ => he' (same ▸ he)

variable [NeZero n]

theorem pr_agree (I : Finset (Fin k)) (a : Tuple n k) :
    ((unif (Tuple n k)).pr fun a' => ∀ e ∈ I, a' e = a e) = 1 / n ^ #I := by
  rw [unif_fun, Law.pr_pi_forall_mem _ I fun e (v : Fin n) => v = a e]
  simp [pr_unif_eq]

theorem half_le_pr_avoids (large : 4 * k ^ 2 ≤ n) (a : Tuple n k) : 1 / 2 ≤ (unif (Tuple n k)).pr (Avoids a) := by
  have repeats : ((unif (Tuple n k)).pr fun a' => ¬Injective a') ≤ k ^ 2 / n := by
    simpa using pr_not_injective (ι := Fin k) (α := Fin n)
  have meets : ((unif (Tuple n k)).pr fun a' => ∃ e : Fin k × Fin k, a' e.2 = a e.1) ≤ k ^ 2 / n := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / n) fun e => ?_).trans_eq (by simp [sq, div_eq_mul_inv])
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Fin n)) e.2 (· = a e.1), pr_unif_eq, Fintype.card_fin]
  have rare : (k : ℝ) ^ 2 / n ≤ 1 / 4 := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]
    linarith [show 4 * (k : ℝ) ^ 2 ≤ n from mod_cast large]
  have fails := (unif (Tuple n k)).pr_le_add (E := fun a' => ¬Avoids a a') (F := fun a' => ¬Injective a')
    (G := fun a' => ∃ e : Fin k × Fin k, a' e.2 = a e.1) fun a' h => by
      by_contra neither
      exact h ⟨not_not.1 (not_or.1 neither).1, fun e e' same => neither (.inr ⟨(e, e'), same.symm⟩)⟩
  rw [Law.pr_not _ (Avoids a)] at fails
  linarith

theorem pr_twin_le (large : 2 * k ^ 2 ≤ n) (I : Finset (Fin k)) (a : Tuple n k) :
    (Positions.distinct.tuple n k).pr (Twins I a) ≤ 2 / n ^ #I :=
  calc _ ≤ (Positions.distinct.tuple n k).pr fun a' => ∀ e ∈ I, a' e = a e :=
        Law.pr_mono _ fun a' twins e mem => (twins.agree mem).symm
    _ ≤ 2 * (unif (Tuple n k)).pr fun a' => ∀ e ∈ I, a' e = a e :=
        Law.pr_le_mul_pr_of_mass_le
          (fun a' => by simpa [mass_unif, div_eq_mul_inv] using Positions.distinct.mass_tuple_le large a') _
    _ = 2 / n ^ #I := by rw [pr_agree, mul_one_div]

theorem le_pr_twin (large : 4 * k ^ 2 ≤ n) (I : Finset (Fin k)) (distinct : Injective a) :
    1 / 2 * (1 / n ^ #I) ≤ (Positions.distinct.tuple n k).pr (Twins I a) :=
  calc _ ≤ (unif (Tuple n k)).pr (Avoids a) * (unif (Tuple n k)).pr fun shared => ∀ e ∈ I, shared e = a e := by
        rw [← pr_agree I a]
        exact mul_le_mul_of_nonneg_right (half_le_pr_avoids large a) (Law.pr_nonneg _ _)
    _ ≤ ((unif (Tuple n k)).prod (unif (Tuple n k))).pr fun w =>
          Injective (I.piecewise w.2 w.1) ∧ Twins I a (I.piecewise w.2 w.1) := by
        rw [← Law.pr_prod_and]
        refine Law.pr_mono _ fun w ⟨avoids, agrees⟩ => ?_
        rw [I.piecewise_congr agrees fun _ _ => rfl]
        exact avoids.twin distinct I
    _ = (unif (Tuple n k)).pr fun a' => Injective a' ∧ Twins I a a' := by
        rw [unif_fun]
        exact (ex_resample (unif (Fin n)) I fun a' => ind (Injective a' ∧ Twins I a a')).symm
    _ = (unif (Tuple n k)).pr Injective * (Positions.distinct.tuple n k).pr (Twins I a) := by
        rw [Positions.tuple_distinct, Law.pr_mul_pr_cond]
    _ ≤ _ := mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

/-- Below `n ^ (#I / 2)` tuples, there are twins with probability `Ω(m² / n ^ #I)`. -/
theorem le_pr_hasTwins (large : 4 * k ^ 2 ≤ n) (two : 2 ≤ m) (sparse : (m : ℝ) ^ 2 / n ^ #I ≤ 1 / 2) :
    (m : ℝ) ^ 2 / n ^ #I / 16 ≤ (distinctTuples n m k).pr (HasTwins I) := by
  have large' : 2 * k ^ 2 ≤ n := by omega
  have often (a : Tuple n k) (possible : a ∈ (Positions.distinct.tuple n k).support) :=
    le_pr_twin large I ((Positions.distinct.mem_support_tuple large').1 possible rfl)
  have birthday := le_pr_exists_pair (R := Twins I) (fun _ _ => ⟨Twins.symm, Twins.symm⟩) often (pr_twin_le large' I)
    (by generalize #I = t; positivity) two (by linear_combination 2 * sparse)
  rw [distinctTuples_eq]
  exact le_of_eq_of_le (by ring) birthday

theorem eventually_le_pr_hasTwins {σ : ℝ} (one_le : 1 ≤ σ) (below : σ < #I / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      1 / 64 * (n : ℝ) ^ (2 * σ - #I) ≤ (distinctTuples n (power n σ) k).pr (HasTwins I) := by
  have sparse : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 * σ - #I) ≤ 1 / 2 := by growth
  filter_upwards [eventually_ge_atTop (4 * k ^ 2), eventually_ge_atTop 2, sparse] with n large two sparse _
  have pos := NeZero.pos n
  calc 1 / 64 * (n : ℝ) ^ (2 * σ - #I) = ((n : ℝ) ^ σ / 2) ^ 2 / n ^ #I / 16 := by rw [← rpow_sq_div pos]; ring
    _ ≤ (power n σ : ℝ) ^ 2 / n ^ #I / 16 := by
        generalize #I = t
        gcongr
        exact half_le_power pos (by linarith)
    _ ≤ _ := le_pr_hasTwins large (two.trans (le_power one_le n)) ((power_sq_div_le pos σ #I).trans sparse)

/-- More tuples are more likely to contain twins. -/
theorem pr_hasTwins_mono {m' : ℕ} (le : m ≤ m') :
    (distinctTuples n m k).pr (HasTwins I) ≤ (distinctTuples n m' k).pr (HasTwins I) := by
  rw [distinctTuples_eq, distinctTuples_eq, Law.iid,
    ← Law.pi_map_comp (fun _ => Positions.distinct.tuple n k) (Fin.castLE_injective le), Law.pr_map]
  exact Law.pr_mono _ fun A ⟨i, j, two, twins⟩ => ⟨_, _, (Fin.castLE_injective le).ne two, twins⟩

/-- The first `n ^ (#I / 2) / 2` tuples already contain twins with constant probability. -/
theorem eventually_const_le_pr_hasTwins {σ : ℝ} (pos : 0 < #I) (beyond : #I / 2 ≤ σ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], 1 / 128 ≤ (distinctTuples n (power n σ) k).pr (HasTwins I) := by
  have size (t : ℕ) (pos : (0 : ℝ) < t) : ∀ᶠ n : ℕ in atTop, 2 ≤ ⌊(n : ℝ) ^ (t / 2 : ℝ) / 2⌋₊ ∧
      1 / 8 ≤ (⌊(n : ℝ) ^ (t / 2 : ℝ) / 2⌋₊ : ℝ) ^ 2 / n ^ t ∧
      (⌊(n : ℝ) ^ (t / 2 : ℝ) / 2⌋₊ : ℝ) ^ 2 / n ^ t ≤ 1 / 2 := by growth
  filter_upwards [eventually_ge_atTop (4 * k ^ 2), size #I (Nat.cast_pos.2 pos)] with n large ⟨two, dense, sparse⟩ _
  have fewer : ⌊(n : ℝ) ^ (#I / 2 : ℝ) / 2⌋₊ ≤ power n σ := Nat.floor_mono <|
    (half_le_self (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (NeZero.pos n)) beyond)
  linarith [(le_pr_hasTwins large two sparse).trans (pr_hasTwins_mono fewer)]

end Tightness
end SparseSearchToDecision
