import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.EfronStein
import SparseSearchToDecision.Vote

/-!
# Many runs from few samples: the plug-in estimator (Sections 5.2 and 5.3)

Each input `i` of a function `h` gets its own list `W i` of samples. An Efron–Stein component of `h` is estimated by the
same component for the *empirical* laws, under which the input `i` is a uniform member of its list.

Nothing in this file depends on what a sample is.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Finset Function

variable {ι K Z : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]

/-! ## The decomposition -/

/-- The Efron–Stein component `h_S`, for independent inputs drawn from `μ`. -/
abbrev component (μ : Law Z) (h : (ι → Z) → ℝ) (S : Finset ι) : (ι → Z) → ℝ := EfronStein.component (fun _ => μ) h S

/-- The weight `‖h_S‖²` of a component. -/
abbrev weight (μ : Law Z) (h : (ι → Z) → ℝ) (S : Finset ι) : ℝ := EfronStein.weight (fun _ => μ) h S

/-- The noise stability `Φ(β)`. -/
def stability (μ : Law Z) (h : (ι → Z) → ℝ) (β : ℝ) : ℝ := ∑ S : Finset ι, β ^ #S * weight μ h S

/-! ## The estimator -/

/-- One list of independent samples for each input. The members of a list are indexed by `K`. -/
def lists (μ : Law Z) (ι K : Type) [Finite ι] [Finite K] : Law (ι → K → Z) := (μ.iid K).iid ι

/-- The plug-in estimator `ĥ_S`, at the written samples `z` and on the lists `W`. -/
def plugIn (h : (ι → Z) → ℝ) (S : Finset ι) (z : ι → Z) (W : ι → K → Z) : ℝ :=
  EfronStein.component (fun i => law (W i)) h S z

/-- A uniform member of a list of samples is a sample. -/
theorem list_bind_pick (μ : Law Z) : ((μ.iid K).bind fun w => law w) = μ :=
  calc _ = (unif K).bind fun j => (μ.iid K).map fun w => w j := Law.bind_comm _ _ _
    _ = μ := by simp

omit [DecidableEq ι] in
/-- Any one run, which picks a member of each list, is distributed like a run on fresh samples. -/
theorem lists_bind_pick (μ : Law Z) : ((lists μ ι K).bind fun W => Law.pi fun i => law (W i)) = μ.iid ι :=
  (Law.pi_bind (fun _ : ι => μ.iid K) fun _ w => law w).symm.trans (by rw [list_bind_pick])

/-- The estimator is unbiased. -/
theorem ex_plugIn (μ : Law Z) (h : (ι → Z) → ℝ) (S : Finset ι) (z : ι → Z) :
    (lists μ ι K).ex (plugIn h S z) = component μ h S z := by
  have given (T : Finset ι) : ((lists μ ι K).ex fun W => EfronStein.condEx (fun i => law (W i)) h T z) =
      EfronStein.condEx (fun _ => μ) h T z :=
    congrArg (·.ex fun y => h (T.piecewise z y)) (lists_bind_pick (K := K) μ)
  unfold plugIn
  simp only [EfronStein.component, EfronStein.altSum, Law.ex_sum, Law.ex_const_mul, given]

/-! ## One run of the estimator -/

/-- One run of the estimator. Each written sample is dropped with probability 1/2, at the price of a change of sign.
Every other input is picked from its list. -/
def estimate (A : (ι → Z) → Law F2) (S : Finset ι) (z : ι → Z) (W : ι → K → Z) : Law F2 :=
  (unif (ι → F2)).bind fun drop => (unif (ι → K)).bind fun pick =>
    (A fun i => if i ∈ S ∧ drop i = 0 then z i else W i (pick i)).map (· + ∑ i ∈ S, drop i)

/-- Dropping each element at random, with a change of sign, performs inclusion and exclusion on average. -/
theorem ex_drop_eq_altSum (S : Finset ι) (g : Finset ι → ℝ) :
    ((unif (ι → F2)).ex fun drop => bitSign (∑ i ∈ S, drop i) * g {i ∈ S | drop i = 0}) =
      EfronStein.altSum S g / 2 ^ #S := by
  rw [unif_fun]
  induction S using Finset.induction_on generalizing g with
  | empty => simp [EfronStein.altSum]
  | insert j S new ih =>
    rw [EfronStein.altSum_insert new, card_insert_of_notMem new, pow_succ, ← div_div, sub_div, ← ih, ← ih,
      ← Law.ex_sub, ← Law.ex_div_const]
    refine (Law.ex_pi_update _ j _).trans (Law.ex_congr _ fun drop => ?_)
    have others (c : F2) {i : ι} (hi : i ∈ S) : update drop j c i = drop i :=
      update_of_ne (ne_of_mem_of_not_mem hi new) _ _
    have sign (c : F2) : ∑ i ∈ S, update drop j c i = ∑ i ∈ S, drop i := sum_congr rfl fun _ => others c
    have kept (c : F2) : {i ∈ S | update drop j c i = 0} = {i ∈ S | drop i = 0} :=
      filter_congr fun i hi => by rw [others c hi]
    simp only [ex_unif_F2, sum_insert new, filter_insert, update_self, sign, kept, bitSign_add, bitSign_zero,
      bitSign_one, one_ne_zero, ite_true, ite_false]
    ring

/-- **Lemma 5.4.** If `A` computes `h` in expectation, then one call to it computes `ĥ_S / 2 ^ #S` in expectation. -/
theorem meanSign_estimate (A : (ι → Z) → Law F2) (S : Finset ι) (z : ι → Z) (W : ι → K → Z) :
    meanSign (estimate A S z W) = plugIn (fun z => meanSign (A z)) S z W / 2 ^ #S := by
  rw [plugIn, EfronStein.component, ← ex_drop_eq_altSum, estimate, meanSign_bind]
  refine Law.ex_congr _ fun drop => ?_
  have input (y : ι → Z) : {i ∈ S | drop i = 0}.piecewise z y = fun i => if i ∈ S ∧ drop i = 0 then z i else y i :=
    funext fun i => by simp [piecewise]
  simp only [meanSign_bind, meanSign_map_add, Law.ex_const_mul, EfronStein.condEx, ← law_pi_eq_pi, ex_law, input]

end SparseSearchToDecision
