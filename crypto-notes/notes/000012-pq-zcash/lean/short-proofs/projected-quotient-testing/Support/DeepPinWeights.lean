import Support.DeepPinStructure
import Support.DeepPinCounting

/-! Weights of classes, candidates and error terms of the deep pin. -/
open Polynomial Finset Module
namespace PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
set_option linter.unusedSectionVars false

/-- weight of class (σ,u0) -/
def wt (n : ℕ) (Q : ℚ) (t0 σ u0 : ℕ) : ℚ := ∑ u ∈ Ico u0 (t0 - σ), (n.choose u : ℚ) / Q ^ (σ + u)
def cls (t0 : ℕ) : Finset (ℕ × ℕ) := (range t0 ×ˢ range t0).filter fun c => c.1 + c.2 < t0
def sumH (q n κ a t0 : ℕ) (Hv : ℕ → ℕ → Bool) : ℚ :=
  ∑ c ∈ cls t0, Nm q n κ a c.1 c.2 * if Hv c.1 c.2 then 1 else 0
def sumL (q n κ a t0 : ℕ) (Q : ℚ) (Hv : ℕ → ℕ → Bool) : ℚ :=
  ∑ c ∈ cls t0, Nm q n κ a c.1 c.2 * if Hv c.1 c.2 then 0 else wt n Q t0 c.1 c.2
def sumS (q n κ t0 : ℕ) (Q : ℚ) : ℚ :=
  ∑ ρ ∈ range t0, (n.choose (κ + ρ) : ℚ) * ((n : ℚ) ^ 2 / 2 * q ^ (2 * ρ) / Q ^ ρ)
def epsPin (q n κ a t0 : ℕ) (Q : ℚ) (Hv : ℕ → ℕ → Bool) (w0 al pc ps : ℚ) : ℚ :=
  sumH q n κ a t0 Hv ^ 2 / 2 * pc + (sumL q n κ a t0 Q Hv ^ 2 * pc / w0 ^ 2 + sumS q n κ t0 Q * ps / al)
def epsGam (n κ a t0 D' : ℕ) (Q w0 al : ℚ) : ℚ :=
  (n.choose κ : ℚ) * n.choose t0 / Q ^ t0 / a.choose κ + (al + (2 * w0 + wt n Q t0 0 0 / Q ^ D'))

lemma wt_nonneg (n : ℕ) {Q : ℚ} (hQ : 0 ≤ Q) (t0 σ u : ℕ) : 0 ≤ wt n Q t0 σ u :=
  sum_nonneg fun _ _ => by positivity

lemma wt_le (n : ℕ) {Q : ℚ} (hQ : 1 ≤ Q) (t0 σ u : ℕ) : wt n Q t0 σ u ≤ wt n Q t0 0 0 := by
  refine (sum_le_sum (g := fun u => (n.choose u : ℚ) / Q ^ (0 + u)) fun i _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) (by omega)) fun _ _ _ => by positivity)
  gcongr
  omega

variable {F ι R : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  (x : ι → F) (v : ι → R → F) (κ a t0 : ℕ)

open Classical in
/-- the candidates -/
noncomputable def Cand : Finset (PG F R) :=
  (fin_nrm (F := F) (R := R) κ t0).toFinset.filter fun π => Red π ∧ nrm κ π + uu x v a π < t0

lemma mem_Cand {π : PG F R} : π ∈ Cand x v κ a t0 ↔ Red π ∧ nrm κ π + uu x v a π < t0 := by
  simp only [Cand, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  omega

lemma cand_sum (ha : κ + t0 ≤ a) (f : ℕ → ℕ → ℚ) (hf : ∀ σ u, 0 ≤ f σ u) :
    ∑ π ∈ Cand x v κ a t0, f (nrm κ π) (uu x v a π) ≤
      ∑ c ∈ cls t0, Nm (Fintype.card F) (Fintype.card ι) κ a c.1 c.2 * f c.1 c.2 := by
  rw [← sum_fiberwise_of_maps_to (t := cls t0) (g := fun π => (nrm κ π, uu x v a π)) (fun π h => by
    have := ((mem_Cand x v κ a t0).1 h).2
    simp only [cls, mem_filter, mem_product, mem_range]; omega)]
  refine sum_le_sum fun c hc => ?_
  rw [sum_congr rfl (g := fun _ => f c.1 c.2) fun π h => by rw [← (mem_filter.1 h).2],
    sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (class_cardm x v (by have := (mem_filter.1 hc).2; omega) _
    fun π h => ?_) (hf _ _)
  obtain ⟨h1, rfl⟩ := mem_filter.1 h
  exact ⟨((mem_Cand x v κ a t0).1 h1).1, le_rfl, le_rfl⟩

section Gam
variable {A G : Type} [AddCommGroup A] [Module F A] [Finite A] [AddCommGroup G] [Module F G]
  [Fintype G] (W : ι → A)

def KR (S : Finset ι) (ρ : ℕ) (γ : A →ₗ[F] G) : Prop :=
  ρ ≤ finrank F (I x κ W S) ∧ ∀ b ∈ I x κ W S, γ b = 0

lemma Pr_KR (S : Finset ι) (ρ : ℕ) : Pr (KR (G := G) x κ W S ρ) ≤ 1 / (Fintype.card G : ℚ) ^ ρ := by
  by_cases h : ρ ≤ finrank F (I x κ W S)
  · exact (Pr_mono fun _ h => h.2).trans (Pr_kill _ h)
  · rw [Pr_false fun _ e => h e.1]; positivity

def One (π : PG F R) (d : ℕ) (γ : A →ₗ[F] G) : Prop :=
  ∃ U : Finset ι, uu x v a π ≤ U.card ∧ nrm κ π + U.card < t0 ∧
    KR x κ W (Ag x v π ∪ U) (nrm κ π + U.card + d) γ

lemma Pr_One (π : PG F R) (d : ℕ) : Pr (One (G := G) x v κ a t0 W π d) ≤
    wt (Fintype.card ι) (Fintype.card G) t0 (nrm κ π) (uu x v a π) / (Fintype.card G : ℚ) ^ d := by
  refine (union ((Ico (uu x v a π) (t0 - nrm κ π)).sigma fun u => powersetCard u (univ : Finset ι))
    (fun j => KR x κ W (Ag x v π ∪ j.2) (nrm κ π + j.1 + d)) _ (fun j _ => Pr_KR x κ W _ _) _ ?_).trans
    (le_of_eq ?_)
  · rintro γ ⟨U, h1, h2, h3⟩
    exact ⟨⟨U.card, U⟩, by simp [h1]; omega, h3⟩
  · rw [sum_sigma, wt, sum_div]
    refine sum_congr rfl fun u _ => ?_
    simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    rw [pow_add _ _ d, div_div, mul_one_div]

end Gam
end PinProtocolCounts
