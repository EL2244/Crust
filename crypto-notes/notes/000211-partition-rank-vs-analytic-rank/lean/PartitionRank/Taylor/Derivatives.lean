import PartitionRank.Taylor.Jets
import PartitionRank.Multilinear.Maps

/-!
# Derivatives and the defect (Section 4.1)

The derivative of a polynomial at `p` in the directions `y i`, for `i ∈ S`, is the coefficient of `e_S` in its value at
`p + ∑ e_i y_i`. There are no factorials, so the characteristic does not matter.
-/

noncomputable section

namespace PartitionRank

open Finset MvPolynomial Pointwise

variable {ι σ μ K : Type} [DecidableEq ι] [Fintype ι] [Field K]

/-- The infinitesimal motion `e₁ y₁ + … + e_d y_d`. -/
def motion (y : ι → σ → K) (a : σ) : Jet ι K := ∑ i, y i a • Jet.e i

@[simp] theorem const_motion (y : ι → σ → K) (a : σ) : Jet.const (motion y a) = 0 := by simp [motion, map_sum]

/-- `∂_S h` at the point `p`. -/
def partialDeriv (S : Finset ι) (h : MvPolynomial σ K) (p : σ → K) (y : ι → σ → K) : K :=
  Jet.coeff S (aeval (fun a => algebraMap K _ (p a) + motion y a) h)

/-- The Jacobian matrix `G'(p)`. -/
def jacobian (G : μ → MvPolynomial σ K) (p : σ → K) : Matrix μ σ K := .of fun w a => eval p (pderiv a (G w))

variable (ι) in
/-- The deformations of `p`: the zeros of `G` over `R` whose constant term is `p`. -/
def deformations (G : μ → MvPolynomial σ K) (p : σ → K) : Set (σ → Jet ι K) :=
  {z | (∀ a, Jet.const (z a) = p a) ∧ ∀ w, aeval z (G w) = 0}

variable (ι) in
/-- **Definition 4.1.** The defect is the number `t` such that there are `Q^((2^d - 1)(n - s) - t)` deformations,
where `s` is the rank of the Jacobian. -/
def defect [Fintype σ] [Fintype K] (G : μ → MvPolynomial σ K) (p : σ → K) : ℝ :=
  (2 ^ Fintype.card ι - 1) * (Fintype.card σ - (jacobian G p).rank) -
    Real.logb (Fintype.card K) (Nat.card (deformations ι G p))

omit [Fintype ι] in
theorem const_aeval {z : σ → Jet ι K} {p : σ → K} (hz : ∀ a, Jet.const (z a) = p a) (h : MvPolynomial σ K) :
    Jet.const (aeval z h) = eval p h := by
  simp [comp_aeval_apply, hz, aeval_eq_eval]

theorem partialDeriv_empty (h : MvPolynomial σ K) (p : σ → K) (y : ι → σ → K) : partialDeriv ∅ h p y = eval p h :=
  const_aeval (by simp) h

/-- Start from any point `z` of `R^n` above `p`, and add a motion. The coefficient of `e_S` in the value of `h` is then
multiaffine in the directions of the motion, and its leading part is `∂_S h`, whatever `z` is. -/
theorem hasLeadingPart_partialDeriv {z : σ → Jet ι K} {p : σ → K} (hz : ∀ a, Jet.const (z a) = p a)
    (h : MvPolynomial σ K) (S : Finset ι) :
    HasLeadingPart S (fun y => Jet.coeff S (aeval (fun a => z a + motion y a) h)) (partialDeriv S h p) := by
  have constant (c : Jet ι K) (S : Finset ι) :
      HasLeadingPart S (fun _ : ι → σ → K => Jet.coeff S c) fun _ => Jet.coeff S (algebraMap K _ (Jet.const c)) := by
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simpa [Jet.const_apply] using (IsMultilinearIn.const _).hasLeadingPart
    · simpa [hS.ne_empty] using HasLeadingPart.const hS _
  have linear (a : σ) (S : Finset ι) : IsMultilinearIn K S fun y : ι → σ → K => Jet.coeff S (motion y a) := by
    simp only [motion, map_sum, map_smul, Jet.coeff_e]
    refine .sum fun i => ?_
    by_cases hS : S = {i}
    · simpa [hS] using IsMultilinearIn.coordinate (K := K) i a
    · simpa [hS] using .zero
  unfold partialDeriv
  induction h using MvPolynomial.induction_on generalizing S with
  | C c => simpa using constant (algebraMap K _ c) S
  | add g h hg hh => simpa only [map_add] using (hg S).add (hh S)
  | mul_X h a ih =>
    simp only [map_mul, aeval_X, Jet.coeff_mul, map_add]
    refine .sum fun T hT => ?_
    have := (ih T).mul ((constant (z a) (S \ T)).add (linear a _).hasLeadingPart) disjoint_sdiff
    rwa [union_sdiff_of_subset (mem_powerset.1 hT), hz] at this

theorem isMultilinearIn_partialDeriv (S : Finset ι) (h : MvPolynomial σ K) (p : σ → K) :
    IsMultilinearIn K S (partialDeriv S h p) :=
  (hasLeadingPart_partialDeriv (z := fun a => algebraMap K _ (p a)) (by simp) h S).multilinear

variable (ι) in
/-- The `d`-th derivative `D^d G(p)` of a polynomial map, where `d` is the size of `ι`. -/
def derivative (G : μ → MvPolynomial σ K) (p : σ → K) : MultilinearMap K (fun _ : ι => σ → K) (μ → K) :=
  .pi fun w => (isMultilinearIn_partialDeriv univ (G w) p).toMultilinearMap

theorem derivative_apply (G : μ → MvPolynomial σ K) (p : σ → K) (y : ι → σ → K) (w : μ) :
    derivative ι G p y w = partialDeriv univ (G w) p y := rfl

/-- **The product rule** (4.1). If `g` vanishes at `p`, the derivative of `g · M` is a sum of `2^d - 1` products. -/
theorem prank_derivative_mul_le {g : MvPolynomial σ K} {p : σ → K} (hg : eval p g = 0) (M : μ → MvPolynomial σ K) :
    Map.prank (derivative ι (fun w => g * M w) p) ≤ 2 ^ Fintype.card ι - 1 := by
  let term (S : Finset ι) (y : ι → σ → K) : μ → K := partialDeriv S g p y • fun w => partialDeriv Sᶜ (M w) p y
  have rule : ⇑(derivative ι (fun w => g * M w) p) = ∑ S ∈ univ.erase ∅, term S := by
    rw [sum_erase _ (by ext; simp [term, partialDeriv_empty, hg])]
    ext y w
    simp [term, derivative_apply, partialDeriv, Jet.coeff_mul, compl_eq_univ_sdiff]
  refine (Map.prank_le (m := #(univ.erase (∅ : Finset ι))) (rule ▸ sum_mem_nsmul fun S hS => ?_)).trans (by simp)
  exact ⟨S, _, _, nonempty_iff_ne_empty.2 (ne_of_mem_erase hS), isMultilinearIn_partialDeriv S g p,
    .pi fun w => isMultilinearIn_partialDeriv Sᶜ (M w) p, fun _ => rfl⟩

/-- A polynomial map that often vanishes on `𝔪^n` has a derivative that vanishes at least as often. -/
theorem pr_zero_le_pr_derivative_zero [Fintype σ] [Fintype K] (κ : μ → MvPolynomial σ K) :
    ((unif (σ → Jet.maximalIdeal ι K)).pr fun u => ∀ w, aeval (fun a => (u a : Jet ι K)) (κ w) = 0) ≤
      (unif _).pr (derivative ι κ 0 · = 0) := by
  refine pr_le_of_forall_translate (unif (ι → σ → K)) (fun y a => ⟨motion y a, const_motion y a⟩) fun u => ?_
  have leading (w) := hasLeadingPart_partialDeriv (z := fun a => (u a).1) (p := 0) (fun a => (u a).2) (κ w) univ
  simp only [Pi.add_apply, Submodule.coe_add, _root_.funext_iff, derivative_apply, Pi.zero_apply]
  refine le_trans (Law.pr_mono _ fun y hy w => ?_) (pr_zero_le_pr_leadingPart_zero leading)
  rw [hy w, map_zero]

end PartitionRank
