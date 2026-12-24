import Shared.Quantum.Switching.Kernels
import Shared.Quantum.Switching.Reciprocals
import Shared.Quantum.Queries.PolynomialMethod

/-! # Random functions, random permutations and functions with a small range

Merge the inputs of an oracle at random into `r` classes. The acceptance probability of an algorithm with `q` queries is then a
bounded polynomial of degree 2q in 1/r, so it moves by O(q³/r). Merging turns a random injection into a random function, and
independent values into a function with a small range. (Zhandry, *How to construct quantum random functions*, 2012, and *A note
on the quantum collision and set equality problems*, 2015.) -/

noncomputable section
namespace Shared.Quantum
open Finset Function
variable {X Y R Out : Type}

/-! ## Bounded functions of low degree -/

section Degree
variable [Finite X] {f : (X → Y) → ℝ} {d : ℕ}

/-- Let the law `ν` of a table be invariant under permutations of the positions. Merging the positions by a random function to `R`
changes the mean of a bounded function of degree `d` by O(d³/|R|). -/
theorem abs_ex_collapseBy_sub_le [Finite R] [Nonempty R] {ν : Law (X → Y)} (symmetric : ∀ σ : Equiv.Perm X, ν.map (· ∘ σ) = ν)
    (degree : DegreeIn (fun H : X → Y => H) d f) (nonneg : ∀ H, 0 ≤ f H) (le_one : ∀ H, f H ≤ 1) :
    |(unif (X → R)).ex (fun g => ν.ex fun H => f (H ∘ collapseBy g)) - ν.ex f| ≤
      2 / 3 * (d * (d + 1) * (2 * d + 1)) / Nat.card R := by
  obtain ⟨p, hp, zero, value⟩ : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ p.eval 0 = ν.ex f ∧ ∀ (R : Type) [Finite R] [Nonempty R],
      (unif (X → R)).ex (fun g => ν.ex fun H => f (H ∘ collapseBy g)) = p.eval (Nat.card R : ℝ)⁻¹ := by
    clear nonneg le_one
    induction degree with
    | @reads f S hS reads =>
      obtain ⟨p, hp, h⟩ := exists_polynomial_ex_collapseBy S (F := fun c => ν.ex fun H => f (H ∘ c)) fun c c' same => by
        obtain ⟨σ, hσ⟩ := exists_perm_of_same_collisions S same
        exact (congrArg (·.ex fun H => f (H ∘ c)) (symmetric σ)).symm.trans
          (ν.ex_congr fun H => reads _ _ fun a ha => congrArg H (hσ a ha))
      exact ⟨p, hp.trans hS, h⟩
    | add _ _ ih ih' =>
      obtain ⟨p, dp, zp, hp⟩ := ih
      obtain ⟨q, dq, zq, hq⟩ := ih'
      exact ⟨p + q, Polynomial.natDegree_add_le_of_degree_le dp dq, by rw [Polynomial.eval_add, zp, zq, Law.ex_add],
        fun R _ _ => by simp only [Law.ex_add, hp R, hq R, Polynomial.eval_add]⟩
  rw [value R, ← zero]
  refine abs_eval_inv_sub_eval_zero_le hp (fun r hr => ?_) Nat.card_pos
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have at_r := value (Fin r)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at at_r
  have lower := (unif (X → Fin r)).const_le_ex fun g => ν.const_le_ex fun H => nonneg (H ∘ collapseBy g)
  have upper := (unif (X → Fin r)).ex_le_const fun g => ν.ex_le_const fun H => le_one (H ∘ collapseBy g)
  exact abs_le.2 ⟨by linarith [ν.ex_le_const le_one], by linarith [ν.const_le_ex nonneg]⟩

/-- A random function against a random injection, for a bounded function of degree `d`. -/
theorem abs_ex_function_sub_injection_le [Finite Y] [Nonempty Y] {e : X → Y} (he : Injective e)
    (degree : DegreeIn (fun H : X → Y => H) d f) (nonneg : ∀ H, 0 ≤ f H) (le_one : ∀ H, f H ≤ 1) :
    |(unif (X → Y)).ex f - (unif (Equiv.Perm Y)).ex fun π => f (π ∘ e)| ≤ 2 / 3 * (d * (d + 1) * (2 * d + 1)) / Nat.card Y := by
  have := Fintype.ofFinite X
  have same {c c' : X → Y} (h : ∀ a b, c a = c b ↔ c' a = c' b) (φ : (X → Y) → ℝ) :
      (unif (Equiv.Perm Y)).ex (fun π => φ (π ∘ c)) = (unif (Equiv.Perm Y)).ex fun π => φ (π ∘ c') := by
    obtain ⟨σ, hσ⟩ := exists_perm_of_same_collisions univ fun a _ b _ => h a b
    rw [← ex_unif_comp (law_mul_right σ)]
    exact Law.ex_congr _ fun π => congrArg φ (funext fun a => congrArg π (hσ a (mem_univ a)))
  have merged : (unif (X → Y)).ex (fun g => (unif (Equiv.Perm Y)).ex fun π => f (π ∘ e ∘ collapseBy g)) = (unif (X → Y)).ex f := by
    rw [Law.ex_congr _ fun g => same (c := e ∘ collapseBy g) (fun a b => he.eq_iff.trans (collapseBy_eq_iff g a b)) f, Law.ex_comm]
    exact (Law.ex_congr _ fun π : Equiv.Perm Y => ex_unif_equiv (Equiv.piCongrRight fun _ => π) f).trans (Law.ex_const _ _)
  rw [← merged]
  exact abs_ex_collapseBy_sub_le (R := Y) (ν := law fun π : Equiv.Perm Y => π ∘ e)
    (fun σ => Law.ext' fun φ => same (c := e ∘ σ) (c' := e) (fun a b => by simp [he.eq_iff]) φ) degree nonneg le_one

/-- A table with a small range against independent values, for a bounded function of degree `d`. -/
theorem abs_ex_smallRange_sub_iid_le [Finite R] [Nonempty R] (μ : Law Y)
    (degree : DegreeIn (fun H : X → Y => H) d f) (nonneg : ∀ H, 0 ≤ f H) (le_one : ∀ H, f H ≤ 1) :
    |(unif (X → R)).ex (fun g => (μ.iid R).ex fun h => f (h ∘ g)) - (μ.iid X).ex f| ≤
      2 / 3 * (d * (d + 1) * (2 * d + 1)) / Nat.card R := by
  -- Either way, one independent value is drawn for each point of the range of `g`.
  have same (g : X → R) : (μ.iid R).ex (fun h => f (h ∘ g)) = (μ.iid X).ex fun H => f (H ∘ collapseBy g) := by
    have inR := Law.pi_map_comp (fun _ : R => μ) (Subtype.val_injective (p := fun r => ∃ x, g x = r))
    have inX := Law.pi_map_comp (fun _ : X => μ) (e := fun r : {r // ∃ x, g x = r} => Classical.choose r.2)
      fun a b h => Subtype.ext ((Classical.choose_spec a.2).symm.trans ((congrArg g h).trans (Classical.choose_spec b.2)))
    exact congrArg (·.ex fun h => f fun x => h ⟨g x, x, rfl⟩) (inR.trans inX.symm)
  simp only [same]
  exact abs_ex_collapseBy_sub_le (fun σ => Law.pi_map_comp (fun _ : X => μ) σ.injective) degree nonneg le_one

end Degree

/-! ## Algorithms -/

namespace QueryAlgorithm
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

private theorem twenty (q n : ℕ) :
    2 / 3 * (((2 * q : ℕ) : ℝ) * ((2 * q : ℕ) + 1) * (2 * (2 * q : ℕ) + 1)) / n ≤ 20 * (q : ℝ) ^ 3 / n := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have one : (q : ℝ) ≤ q * q := by exact_mod_cast Nat.le_mul_self q
  push_cast
  linarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- `q` queries tell a random function from a random injection with advantage at most 20 q³/|Y|. The injection is any fixed one,
followed by a random permutation. -/
theorem switching_injection (A : QueryAlgorithm (X × Y) Out) {e : X → Y} (he : Injective e) (E : Out → Prop) :
    |(unif (X → Y)).ex (fun H => A.prob (standardOracle H) E) -
      (unif (Equiv.Perm Y)).ex fun π => A.prob (standardOracle (π ∘ e)) E| ≤ 20 * A.queries ^ 3 / Fintype.card Y := by
  rw [← Nat.card_eq_fintype_card]
  exact (abs_ex_function_sub_injection_le he (A.degreeIn_prob (degreeIn_standardOracle fun H => H) E)
    (fun _ => A.prob_nonneg _ _) fun H => A.prob_le_one (isUnitary_standardOracle H) _).trans (twenty _ _)

/-- **The switching lemma.** `q` forward queries tell a random function from a random permutation with advantage at most
20 q³/|Y|. -/
theorem switching (A : QueryAlgorithm (Y × Y) Out) (E : Out → Prop) :
    |(unif (Y → Y)).ex (fun H => A.prob (standardOracle H) E) -
      (unif (Equiv.Perm Y)).ex fun π => A.prob (standardOracle π) E| ≤ 20 * A.queries ^ 3 / Fintype.card Y :=
  A.switching_injection injective_id E

/-- **Small-range distributions.** Draw |R| values from `μ` and give each input one of them at random. `q` queries tell this oracle
from one with independent values with advantage at most 20 q³/|R|. -/
theorem smallRange [Fintype R] [Nonempty R] (A : QueryAlgorithm (X × Y) Out) (μ : Law Y) (E : Out → Prop) :
    |(unif (X → R)).ex (fun g => (μ.iid R).ex fun h => A.prob (standardOracle (h ∘ g)) E) -
      (μ.iid X).ex fun H => A.prob (standardOracle H) E| ≤ 20 * A.queries ^ 3 / Fintype.card R := by
  rw [← Nat.card_eq_fintype_card]
  exact (abs_ex_smallRange_sub_iid_le μ (A.degreeIn_prob (degreeIn_standardOracle fun H => H) E)
    (fun _ => A.prob_nonneg _ _) fun H => A.prob_le_one (isUnitary_standardOracle H) _).trans (twenty _ _)

end QueryAlgorithm

end Shared.Quantum
