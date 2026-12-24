import Mathlib
import Shared.Complexity.Definitions.ProbPolynomial
import Shared.Complexity.Boolean.GateSets
import Shared.Algebra.MvPolynomial.Functions
import Shared.Probability.Basic

/-!
# The approximation of Razborov and Smolensky

Modulo a prime `p`, a gate that counts modulo `p` has degree `p - 1`, and an AND is replaced by the test whether `t` random
linear combinations of its false arguments vanish.
-/

noncomputable section

namespace Complexity

open Finset

variable {ι κ : Type} {p s d D t : ℕ} {ε : ℝ}

variable {f : (ι → Bool) → Bool}

theorem DegreeModLE.comp {G : (κ → Bool) → ι → Bool} (h : DegreeModLE p f D) (hG : ∀ i, DegreeModLE p (fun x => G x i) d) :
    DegreeModLE p (fun x => f (G x)) (D * d) := HasDegreeLEIn.comp (g := G) h hG

theorem DegreeModLE.map (h : DegreeModLE p f D) (φ : Bool → Bool) : DegreeModLE p (fun x => φ (f x)) D := by
  have top : DegreeModLE p (fun y : Unit → Bool => φ (y ())) 1 :=
    hasCubeDegreeLE_comp_apply (fun b => if φ b then (1 : ZMod p) else 0) ()
  simpa using top.comp (G := fun x _ => f x) fun _ => h

theorem HasBooleanProbPolynomial.hasProbPolynomial (h : HasBooleanProbPolynomial p f D ε) : HasProbPolynomial (ZMod p) f D ε := by
  obtain ⟨μ, degree, error⟩ := h
  refine ⟨μ.map fun g x => if g x then 1 else 0, fun P hP => ?_, fun x => le_trans ?_ (error x)⟩
  · obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hP
    exact degree g mem
  · exact μ.pr_mono fun g ne e => ne (congrArg (fun b : Bool => if b then (1 : ZMod p) else 0) e)

/-- For any distribution of the input, one of the polynomials is rarely wrong. -/
theorem HasBooleanProbPolynomial.exists_close (h : HasBooleanProbPolynomial p f D ε) (ν : Law (ι → Bool)) :
    ∃ g, DegreeModLE p g D ∧ (ν.pr fun x => g x ≠ f x) ≤ ε := by
  obtain ⟨μ, degree, error⟩ := h
  obtain ⟨g, mem, le⟩ := μ.exists_mem_le_ex fun g => ν.pr fun x => g x ≠ f x
  exact ⟨g, degree g mem, le.trans ((μ.ex_comm ν _).trans_le (ν.ex_le_const error))⟩

/-- Approximations of the gates are put together: degrees multiply along the depth, and errors add over the gates. -/
theorem MapInSizeDepth.approximate {B : GateSet} {F : (ι → Bool) → κ → Bool} (hF : MapInSizeDepth B F s d) (pos : 0 < D)
    (hε : 0 ≤ ε) (gates : ∀ g, B g → HasBooleanProbPolynomial p g.fn D ε) : ∃ μ : Law ((ι → Bool) → κ → Bool),
      (∀ G ∈ μ.support, ∀ k, DegreeModLE p (fun x => G x k) (D ^ d)) ∧ ∀ x, (μ.pr fun G => G x ≠ F x) ≤ s * ε := by
  obtain ⟨C, kinds, size, depth, rfl⟩ := hF
  choose μ degree error using fun j => gates _ (kinds j)
  let C' (ω : ∀ j, (Fin (C.gate j).arity → Bool) → Bool) : Circuit ι κ := ⟨C.size, fun j => ⟨_, ω j⟩, C.arg, C.out, C.acyclic⟩
  refine ⟨(Law.pi μ).map fun ω => (C' ω).eval, fun G hG k => ?_, fun x => ?_⟩
  · obtain ⟨ω, mem, rfl⟩ := Law.mem_support_map.1 hG
    simp only [Circuit.eval_eq]
    refine Circuit.DepthAtMost.induction (C := C' ω) depth (P := fun h w => DegreeModLE p (fun x => (C' ω).wire x w) (D ^ h))
      (fun h i => (hasCubeDegreeLE_bit i).mono (Nat.pow_pos pos)) (fun h b => HasDegreeLEIn.const (if b then 1 else 0)) (fun h j ih => ?_) _
    rw [show (fun x => (C' ω).wire x (.gate j)) = _ from funext fun x => (C' ω).value_eq x j, Nat.pow_succ']
    exact (degree j _ (Law.mem_support_pi.1 mem j)).comp ih
  · rw [Law.pr_map]
    refine le_trans (Law.pr_mono _ fun ω wrong => ?_) ((Law.pr_exists_le_card_mul_const _ fun j =>
      (Law.pr_pi_apply μ j _).trans_le (error j fun a => C.wire x (C.arg j a))).trans (by rw [Fintype.card_fin]; gcongr))
    by_contra right
    have : (C' ω).value x = C.value x :=
      (C' ω).value_unique x fun j => (C.value_eq x j).trans (not_not.1 fun h => right ⟨j, h⟩).symm
    exact wrong (funext fun k => by rw [Circuit.eval_eq, Circuit.eval_eq, Circuit.wire, this])

variable [Fact p.Prime]

/-- By Fermat's little theorem, the test whether a linear function vanishes has degree `p - 1`. -/
theorem degreeModLE_sum_eq_zero [Fintype ι] (c : ι → Bool → ZMod p) :
    DegreeModLE p (fun x => decide (∑ i, c i (x i) = 0)) (p - 1) := by
  have linear : HasCubeDegreeLE (fun x : ι → Bool => ∑ i, c i (x i)) 1 := .sum fun i _ => hasCubeDegreeLE_comp_apply (c i) i
  refine (((HasDegreeLEIn.const 1).sub (linear.pow (p - 1))).mono (Nat.mul_one _).le).congr fun x => ?_
  rw [ZMod.pow_card_sub_one]
  by_cases h : ∑ i, c i (x i) = 0 <;> simp [h]

theorem GateSet.andOrMod.hasBooleanProbPolynomial {g : Gate} (hg : GateSet.andOrMod p g) (pos : 1 ≤ t) :
    HasBooleanProbPolynomial p g.fn ((p - 1) * t) (1 / p ^ t) := by
  classical
  rcases GateSet.andOrMod_iff.1 hg with hg | ⟨s, b, eq⟩
  · obtain ⟨s, b, eq⟩ := GateSet.andOr_iff.1 hg
    let sum (x : Fin g.arity → Bool) : (Fin g.arity → ZMod p) →+ ZMod p :=
      .mk' (fun r => ∑ i, r i * if x i = s i then 0 else 1) fun _ _ => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
    refine ⟨((unif _).iid (Fin t)).map fun r x => b ^^ decide (∀ l, sum x (r l) = 0), fun G hG => ?_, fun x => ?_⟩
    · obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 hG
      refine DegreeModLE.map (((HasDegreeLEIn.prod (I := univ) fun l _ =>
        degreeModLE_sum_eq_zero fun i v => r l i * if v = s i then 0 else 1).mono (by simp [Nat.mul_comm])).congr fun x => ?_) (b ^^ ·)
      change (∏ l, if decide (sum x (r l) = 0) then (1 : ZMod p) else 0) = _
      by_cases h : ∀ l, sum x (r l) = 0
      · simp [h]
      · obtain ⟨l, hl⟩ := not_forall.1 h
        exact (prod_eq_zero (mem_univ l) (by simp [hl])).trans (by simp [h])
    rw [Law.pr_map, eq]
    by_cases all : ∀ i, x i = s i
    · exact (Law.pr_eq_zero _ fun r => by simp [sum, all]).trans_le (by positivity)
    obtain ⟨i, hi⟩ := not_forall.1 all
    have onto : Function.Surjective (sum x) := fun c => ⟨fun j => if j = i then c else 0, by
      change (∑ j, (if j = i then c else 0) * if x j = s j then 0 else 1) = c
      rw [sum_eq_single i (fun j _ ne => by simp [ne]) (by simp)]
      simp [hi]⟩
    refine (Law.pr_mono _ (E' := fun r : Fin t → _ => ∀ l, sum x (r l) = 0) fun r wrong => ?_).trans (le_of_eq ?_)
    · by_contra h
      exact wrong (by dsimp only; rw [decide_eq_false h, decide_eq_false all])
    · rw [Law.pr_iid_forall _ (sum x · = 0), ← pr_law (sum x) (· = 0), law_of_surjective _ onto, pr_unif_eq]
      simp
  · refine ⟨.pure g.fn, fun G hG => ?_, fun x => by simp [Law.pr_pure]⟩
    obtain rfl : G = g.fn := by simpa [Law.support_pure] using hG
    refine HasDegreeLEIn.congr (HasDegreeLEIn.mono ((degreeModLE_sum_eq_zero (p := p) fun i v => if v = s i then 1 else 0).map
      (b ^^ ·)) (Nat.le_mul_of_pos_right _ pos)) fun x => ?_
    simp only [eq, sum_boole, ZMod.natCast_eq_zero_iff]

/-- **The approximation lemma of Razborov and Smolensky**, for all the outputs at once. -/
theorem MapInSizeDepth.razborov_smolensky {F : (ι → Bool) → κ → Bool} (hF : MapInSizeDepth (.andOrMod p) F s d) (pos : 1 ≤ t) :
    ∃ μ : Law ((ι → Bool) → κ → Bool), (∀ G ∈ μ.support, ∀ k, DegreeModLE p (fun x => G x k) (((p - 1) * t) ^ d)) ∧
      ∀ x, (μ.pr fun G => G x ≠ F x) ≤ s / p ^ t := by
  simpa only [mul_one_div] using hF.approximate (Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) pos) (by positivity)
    fun g hg => hg.hasBooleanProbPolynomial pos

/-- **The approximation lemma of Razborov and Smolensky.** A circuit of AC⁰[p] with `s` gates and depth `d` has a
probabilistic polynomial of degree `((p - 1) t) ^ d`, with values 0 and 1, and with error `s / p ^ t`. -/
theorem InSizeDepth.razborov_smolensky (hf : InSizeDepth (.andOrMod p) f s d) (pos : 1 ≤ t) :
    HasBooleanProbPolynomial p f (((p - 1) * t) ^ d) (s / p ^ t) := by
  obtain ⟨μ, degree, error⟩ := MapInSizeDepth.razborov_smolensky hf pos
  refine ⟨μ.map fun G x => G x (), fun g hg => ?_, fun x => le_trans ?_ (error x)⟩
  · obtain ⟨G, mem, rfl⟩ := Law.mem_support_map.1 hg
    exact degree G mem ()
  · exact μ.pr_mono fun G ne e => ne (congrFun e ())

end Complexity
