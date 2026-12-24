import MerklePuzzles.Method.Tables
import Shared.Probability.Concentration.Jensen
import Shared.LinearAlgebra.Estimates

/-!
# Resampling (Lemmas 10.3 and 10.4)

An algorithm that finds a hyperedge in a fraction `p` of all tables may fail every time on the table that we care about.
So we keep each position with probability `1 / m`, redraw the other entries, and ask again.

The paper analyses this with Shearer's inequality. Here the positions get `m` random colours, and one colour is kept.
The `m` colour classes are disjoint, so they would give `m` independent puzzles, and Jensen's inequality shows that the
average over all colourings is at least as concentrated.
-/

noncomputable section
namespace MerklePuzzles
open Real

section
variable {E V : Type} {m : ℕ}

/-- Keep the entries of `W` that have the colour `i`, and take the others from `fresh`. -/
def keepColour (colour : E → ZMod m) (i : ZMod m) (W fresh : E → V) : E → V :=
  fun e => if colour e = i then W e else fresh e

variable [Finite E] [Finite V] [Nonempty V] (m) [NeZero m]

/-- Keep each entry with probability `1 / m`, and redraw the others. -/
def resample (W : E → V) : Law (E → V) := law fun p : (E → ZMod m) × (E → V) => keepColour p.1 0 W p.2

variable {m} in
/-- Functions of different colour classes are independent. -/
theorem ex_prod_colours (colour : E → ZMod m) (φ : ZMod m → (E → V) → ℝ)
    (depends : ∀ i, DependsOn (φ i) {e | colour e = i}) :
    ((unif (E → V)).ex fun W => ∏ i, φ i W) = ∏ i, (unif (E → V)).ex (φ i) := by
  have merge : (law fun (W : ZMod m → E → V) e => W (colour e) e) = unif (E → V) :=
    law_family_pi (A := fun _ => V) (A' := fun _ => V) (φ := fun e f => f (colour e))
      fun e => law_apply (K := fun _ => V) _
  rw [← ex_unif_comp merge, ← ex_unif_prod]
  exact Law.ex_congr _ fun W => Finset.prod_congr rfl fun i _ => depends i fun e h => congrArg (W · e) h

variable {m} (f : (E → V) → ℝ)

/-- The average success `f` on the tables that agree with `W` on the colour `i`. -/
def givenColour (colour : E → ZMod m) (i : ZMod m) (W : E → V) : ℝ :=
  (unif (E → V)).ex fun fresh => f (keepColour colour i W fresh)

/-- It makes no difference which colour is kept. -/
theorem ex_colourings (W : E → V) (i : ZMod m) :
    ((unif (E → ZMod m)).ex fun colour => givenColour f colour i W) = (resample m W).ex f := by
  rw [resample, ex_law, ex_unif_pair, ← ex_unif_comp (law_add_right fun _ : E => i)]
  refine Law.ex_congr _ fun colour => Law.ex_congr _ fun fresh => congrArg f (funext fun e => ?_)
  simp [keepColour]

omit [NeZero m] in
/-- A resampled copy of a uniform table is uniform. -/
theorem ex_givenColour (colour : E → ZMod m) (i : ZMod m) :
    (unif (E → V)).ex (givenColour f colour i) = (unif (E → V)).ex f := by
  rw [← ex_unif_comp (law_piecewise (K := fun _ => V) (colour · = i)) f, ex_unif_pair, Law.ex_comm]
  rfl

variable {f} (nonneg : ∀ W, 0 ≤ f W) (le_one : ∀ W, f W ≤ 1)
include nonneg le_one

/-- Chernoff's bound for the `m` classes of a fixed colouring. -/
theorem ex_exp_colours_le (colour : E → ZMod m) :
    ((unif (E → V)).ex fun W => exp (∑ i, -givenColour f colour i W)) ≤ exp (-(m * ((unif (E → V)).ex f / 2))) := by
  have one (i : ZMod m) : ((unif (E → V)).ex fun W => exp (-givenColour f colour i W)) ≤ 1 - (unif (E → V)).ex f / 2 :=
    calc _ ≤ (unif (E → V)).ex fun W => 1 - givenColour f colour i W / 2 := Law.ex_mono _ fun W =>
          exp_neg_le_one_sub_half (Law.ex_nonneg _ _ fun _ => nonneg _) (Law.ex_le_const _ fun _ => le_one _)
      _ = _ := by rw [Law.ex_sub, Law.ex_const, Law.ex_div_const, ex_givenColour]
  calc _ = ∏ i, (unif (E → V)).ex fun W => exp (-givenColour f colour i W) := by
        simp only [exp_sum]
        refine ex_prod_colours colour (fun i W => exp (-givenColour f colour i W)) fun i W W' same => ?_
        have : keepColour colour i W = keepColour colour i W' := funext₂ fun _ e => ite_congr rfl (same e) fun _ => rfl
        simp only [givenColour, this]
    _ ≤ ∏ _i : ZMod m, (1 - (unif (E → V)).ex f / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le) fun i _ => one i
    _ = (1 - (unif (E → V)).ex f / 2) ^ m := by simp
    _ ≤ _ := one_sub_pow_le_exp_neg_mul (by linarith [(unif (E → V)).ex_le_const le_one]) m

variable (m) in
/-- **Lemma 10.3.** For almost every `W`, a resampled copy gets a constant share of the average success. -/
theorem ex_exp_resample_le :
    ((unif (E → V)).ex fun W => exp (-(m * (resample m W).ex f))) ≤ exp (-(m * ((unif (E → V)).ex f / 2))) :=
  calc _ = (unif (E → V)).ex fun W => exp ((unif (E → ZMod m)).ex fun colour => ∑ i, -givenColour f colour i W) := by
        simp only [Law.ex_sum, Law.ex_neg, ex_colourings]
        simp
    _ ≤ (unif (E → V)).ex fun W => (unif (E → ZMod m)).ex fun colour => exp (∑ i, -givenColour f colour i W) :=
        Law.ex_mono _ fun W => Law.jensen_exp _ _
    _ ≤ _ := by
        rw [Law.ex_comm]
        exact Law.ex_le_const _ (ex_exp_colours_le nonneg le_one)

end

namespace Hypergraph
variable {J C P V : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C] [Finite P] [Finite V] [Nonempty V]
  (H : Hypergraph J C P) (m : ℕ) [NeZero m] (j : J) (a : C → V)

/-- With probability `m ^ (-K)`, all `K` positions of a hyperedge are kept. -/
theorem ex_resample_plant {f : Table C P V → ℝ} (nonneg : ∀ W, 0 ≤ f W) (W : Table C P V) :
    ((resample m W).ex fun W' => f (H.plant j a W')) ≤
      (m : ℝ) ^ Fintype.card C * (resample m (H.plant j a W)).ex f := by
  classical
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  simp only [resample, ex_law, ex_unif_pair]
  rw [← div_le_iff₀' (by positivity)]
  conv_rhs => rw [H.ex_plant j]
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => nonneg _) 0)
  have kept (colour : Table C P (ZMod m)) (fresh : Table C P V) :
      keepColour (H.plant j 0 colour) 0 (H.plant j a W) fresh = H.plant j a (keepColour colour 0 W fresh) := by
    funext e
    by_cases h : e.2 = H.place e.1 j <;> simp [keepColour, plant, h]
  simp [kept, mass_unif, div_eq_inv_mul]

/-- **Lemma 10.4.** Fix the entries on `j`, and let `A` find `j` with probability `p` when the other entries are
uniform. Then `m ^ (K + 1)` runs on resampled copies of one such table all miss `j` with probability at most
`exp (-m p / 2)`. -/
theorem resampling (A : Table C P V → Law J) {p : ℝ}
    (finds : p ≤ (unif (Table C P V)).ex fun W => (A (H.plant j a W)).pr (· = j)) :
    ((unif (Table C P V)).ex fun W => ((resample m (H.plant j a W)).bind A).pr (· ≠ j) ^ m ^ (Fintype.card C + 1)) ≤
      exp (-(m * (p / 2))) := by
  refine le_trans (Law.ex_mono _ fun W => ?_) ((ex_exp_resample_le m (f := fun W => (A (H.plant j a W)).pr (· = j))
    (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _).trans (by gcongr))
  have kept := H.ex_resample_plant m j a (f := fun W => (A W).pr (· = j)) (fun _ => Law.pr_nonneg _ _) W
  rw [Law.pr_not _ (· = j)]
  refine (one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans (exp_le_exp.2 (neg_le_neg ?_))
  rw [Law.pr_bind, Nat.cast_pow, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left kept (Nat.cast_nonneg m)

end Hypergraph
end MerklePuzzles
