import LargeCoefficients.Background.Agreement
import Shared.Probability.Concentration.Chebyshev
import Shared.LinearAlgebra.Estimates
/-!
# The spread lemma (Lemma 4.4)

A random outcome `ω` wishes the column to agree with `wish ω` on the copies `dom ω`. If the wishes are spread out, then
nearly every column grants one of them. A second moment gives probability `1/e`, and a random coloring of the copies
repeats the attempt independently in every color.
-/
noncomputable section
namespace LargeCoefficients
open Finset
open Set (EqOn)
variable {Ω ι B : Type} {ν : Law Ω} {dom : Ω → Finset ι} {wish : Ω → ι → B} {d : ℕ} {δ : ℝ}

/-- A wish concerns at most `d` copies, and contains a given partial column on `T` with probability at most `δ ^ |T|`. -/
structure SpreadWishes (ν : Law Ω) (dom : Ω → Finset ι) (wish : Ω → ι → B) (d : ℕ) (δ : ℝ) : Prop where
  small : ∀ ω, #(dom ω) ≤ d
  rare : ∀ (T : Finset ι) γ, (ν.pr fun ω => T ⊆ dom ω ∧ EqOn (wish ω) γ T) ≤ δ ^ #T

/-- The column `y` grants some wish. -/
def Grants (ν : Law Ω) (dom : Ω → Finset ι) (wish : Ω → ι → B) (y : ι → B) : Prop :=
  ∃ ω ∈ ν.support, EqOn y (wish ω) (dom ω)

variable [Fintype B]

open Classical in
/-- The indicator that `y` agrees with `γ` on `D`, scaled to have mean 1. -/
def hit (D : Finset ι) (γ y : ι → B) : ℝ := Fintype.card B ^ #D * if EqOn y γ D then 1 else 0

variable [Fintype ι] [Nonempty B]

theorem ex_hit (D : Finset ι) (γ : ι → B) : (unif (ι → B)).ex (hit D γ) = 1 := by
  classical
  unfold hit
  rw [Law.ex_const_mul, ← Law.pr_eq, pr_eqOn, ← mul_pow, mul_one_div_cancel (by simp), one_pow]

open Classical in
/-- Two indicators are correlated only through the part `T` that the partial columns share. -/
theorem ex_hit_mul_hit_le (D D' : Finset ι) (γ γ' : ι → B) : ((unif (ι → B)).ex fun y => hit D γ y * hit D' γ' y) ≤
    ∑ T ∈ D.powerset, (Fintype.card B : ℝ) ^ #T * if T ⊆ D' ∧ EqOn γ' γ T then 1 else 0 := by
  have nonneg (T : Finset ι) : 0 ≤ (Fintype.card B : ℝ) ^ #T * if T ⊆ D' ∧ EqOn γ' γ T then 1 else 0 := by positivity
  by_cases compatible : ∃ z, EqOn z γ D ∧ EqOn z γ' D'
  · obtain ⟨z, hz, hz'⟩ := compatible
    have product (y) : hit D γ y * hit D' γ' y = Fintype.card B ^ #(D ∩ D') * hit (D ∪ D') z y := by
      have both : EqOn y z ↑(D ∪ D') ↔ EqOn y γ D ∧ EqOn y γ' D' := by
        rw [coe_union, Set.eqOn_union]
        exact ⟨.imp (·.trans hz) (·.trans hz'), .imp (·.trans hz.symm) (·.trans hz'.symm)⟩
      rw [hit, hit, hit, mul_mul_mul_comm, ← pow_add, ← card_inter_add_card_union, pow_add, mul_assoc]
      simp only [both, ite_zero_mul_ite_zero, mul_one]
    simp only [product, Law.ex_const_mul, ex_hit]
    refine le_of_eq_of_le ?_ (single_le_sum (fun T _ => nonneg T) (mem_powerset.2 (inter_subset_left (s₂ := D'))))
    rw [ite_eq_left ⟨inter_subset_right, fun t ht => (hz' (inter_subset_right ht)).symm.trans (hz (inter_subset_left ht))⟩]
  · refine Law.ex_le_const _ fun y => le_of_eq_of_le ?_ (sum_nonneg fun T _ => nonneg T)
    rcases not_and_or.1 (not_exists.1 compatible y) with h | h <;> simp [hit, h]

/-- By the second moment, a uniform column grants a wish with probability at least `1/e`. -/
theorem SpreadWishes.le_pr_grants (h : SpreadWishes ν dom wish d δ) (hδ : 0 ≤ δ) (sparse : d * (Fintype.card B * δ) ≤ 1) :
    1 / Real.exp 1 ≤ (unif (ι → B)).pr (Grants ν dom wish) := by
  classical
  let Z (y : ι → B) := ν.ex fun ω => hit (dom ω) (wish ω) y
  have mean : (unif (ι → B)).ex Z = 1 := by simp only [Z, Law.ex_comm _ ν, ex_hit, Law.ex_const]
  have nonneg : 0 ≤ Fintype.card B * δ := mul_nonneg (Nat.cast_nonneg _) hδ
  have square : ((unif (ι → B)).ex fun y => Z y ^ 2) ≤ Real.exp 1 := calc
    _ = ν.ex fun ω => ν.ex fun ω' => (unif (ι → B)).ex fun y => hit (dom ω) (wish ω) y * hit (dom ω') (wish ω') y := by
      simp only [Z, sq, Law.ex_comm ν (unif _), Law.ex_const_mul, Law.ex_mul_const]
    _ ≤ _ := Law.ex_le_const _ fun ω => calc
      _ ≤ _ := Law.ex_mono _ fun ω' => ex_hit_mul_hit_le (dom ω) (dom ω') (wish ω) (wish ω')
      _ ≤ ∑ T ∈ (dom ω).powerset, (Fintype.card B * δ) ^ #T := by
        simp only [Law.ex_sum, Law.ex_const_mul, ← Law.pr_eq, mul_pow]
        exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h.rare T _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 + Fintype.card B * δ) ^ #(dom ω) := by simp only [← prod_const, prod_one_add]
      _ ≤ (1 + Fintype.card B * δ) ^ d := pow_le_pow_right₀ (by linarith) (h.small ω)
      _ ≤ Real.exp 1 := (Real.one_add_pow_le_exp_mul (by linarith) d).trans (Real.exp_le_exp.2 sparse)
  have second := Law.second_moment (unif (ι → B)) Z
  have jensen := (unif (ι → B)).ex_sq_le Z
  rw [mean, one_pow] at second jensen
  refine (one_div_le_one_div_of_le (by linarith) square).trans (second.trans (Law.pr_mono _ fun y hy => ?_))
  by_contra refused
  exact hy ((ν.ex_congr_support fun ω hω => by rw [hit, ite_eq_right fun h => refused ⟨ω, hω, h⟩, mul_zero]).trans (ν.ex_const 0))

/-- **Lemma 4.4,** with any number of colors for which the second moment works. -/
theorem spread_lemma (h : SpreadWishes ν dom wish d δ) (hδ : 0 ≤ δ) (colors : ℕ) [NeZero colors]
    (sparse : d * (colors * Fintype.card B * δ) ≤ 1) :
    ((unif (ι → B)).pr fun y => ¬Grants ν dom wish y) ≤ Real.exp (-(colors / Real.exp 1)) := by
  -- Under the coloring `c`, the column `y` grants a wish all of whose copies have the color `i`.
  let InColor (c : ι → Fin colors) (i : Fin colors) (y : ι → B) :=
    Grants ν dom (fun ω t => (i, wish ω t)) fun t => (c t, y t)
  have each (i) : 1 / Real.exp 1 ≤ (unif (ι → Fin colors)).ex fun c => (unif (ι → B)).pr (InColor c i) := by
    have colored : SpreadWishes ν dom (fun ω t => (i, wish ω t)) d δ :=
      ⟨h.small, fun T γ => (Law.pr_mono _ fun ω hω => ⟨hω.1, fun t ht => congrArg Prod.snd (hω.2 ht)⟩).trans
        (h.rare T fun t => (γ t).2)⟩
    have := colored.le_pr_grants hδ (by simpa using sparse)
    rwa [← pr_unif_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin colors) fun _ => B).symm, pr_unif_prod] at this
  obtain ⟨c, good⟩ := (unif (ι → Fin colors)).exists_ex_le fun c => ∑ i, (unif (ι → B)).pr (InColor c i)
  rw [Law.ex_sum] at good
  replace good := (sum_le_sum fun i _ => each i).trans good
  -- Assemble the column from independent ones, one for each color.
  have assemble : (law fun (ys : Fin colors → ι → B) t => ys (c t) t) = unif (ι → B) :=
    (law_equiv (Equiv.curry _ _ _) _).symm.trans (law_restrict (e := fun t => (c t, t)) fun _ _ h => (Prod.mk.inj h).2)
  calc _ ≤ (unif (Fin colors → ι → B)).pr fun ys => ∀ i, ¬InColor c i (ys i) := by
        rw [← pr_unif_comp assemble]
        refine Law.pr_mono _ fun ys refused i ⟨ω, hω, agree⟩ => refused ⟨ω, hω, fun t ht => ?_⟩
        obtain ⟨rfl, granted⟩ := Prod.mk.inj (agree ht)
        exact granted
    _ = ∏ i, (1 + -(unif (ι → B)).pr (InColor c i)) := by
        rw [unif_fun (Fin colors), Law.pr_pi_forall _ fun i y => ¬InColor c i y]
        simp only [Law.pr_not, sub_eq_add_neg]
    _ ≤ Real.exp (∑ i, -(unif (ι → B)).pr (InColor c i)) :=
        Real.prod_one_add_le_exp_sum_of_neg_one_le _ fun i _ => neg_le_neg (Law.pr_le_one _ _)
    _ ≤ _ := Real.exp_le_exp.2 (by simpa [div_eq_mul_inv] using good)

end LargeCoefficients
