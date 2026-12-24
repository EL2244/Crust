import MirrorTheory.Systems.LowerBound
import Shared.Probability.Birthday
/-!
# Gluing can only help

The mirror theorem as a birthday problem, for sets of any shapes: with forbidden values, without them, and with several classes.
-/
noncomputable section
open Finset
open Fintype (card)

namespace MirrorTheory

namespace Glued
variable {G V ι C : Type} [Group G] [Fintype G] [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  (X : Glued G V ι)

/-- Rigid sets of at most `ξ` points, all of one class, with the forbidden values `F`. -/
def oneClass [DecidableEq G] (hX : X.NonDegenerate) (F : Finset G) {ξ : ℕ} (hξ : ∀ j, #(X.points j) ≤ ξ) : Throws G V ι Unit :=
  X.throws (fun _ => ()) F hξ fun a b part _ => hX a b part

/-- The condition `s ≤ 1 / 8` is the hypothesis on the cubes. -/
theorem oneClass_small [DecidableEq G] (hX : X.NonDegenerate) {F : Finset G} {ξ : ℕ} (hξ : ∀ j, #(X.points j) ≤ ξ)
    (small : 8 * (ξ * #F ^ 2 + ∑ j with 2 ≤ #(X.points j), #(X.points j) ^ 3) ≤ card G) : (X.oneClass hX F hξ).s ≤ 1 / 8 := by
  rw [Throws.s, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), mul_comm _ (8 : ℝ)]
  simp only [oneClass, throws, Fintype.card_unit, Nat.cast_one, one_mul, ← pow_succ']
  exact_mod_cast small

/-- **Corollary 3.2** for rigid sets. -/
theorem forbidden_values (hX : X.NonDegenerate) {F : Finset G} {ξ : ℕ} (hξ : ∀ j, #(X.points j) ≤ ξ)
    (small : 8 * (ξ * #F ^ 2 + ∑ j with 2 ≤ #(X.points j), #(X.points j) ^ 3) ≤ card G) :
    (card G - #F).descFactorial (card V) / (card G : ℝ) ^ card V ≤
      (unif (ι → G)).pr fun g => (X.throw g).Injective ∧ ∀ a, X.throw g a ∉ F := by
  classical
  have small := X.oneClass_small hX hξ small
  exact ((Throws.loose_le_lowerBound _ small).trans (Throws.lowerBound_le_pr _ small)).trans
    (Law.pr_mono _ fun _ h => ⟨h.injective, h.2⟩)

/-- **The mirror theorem** for rigid sets. -/
theorem mirror (hX : X.NonDegenerate) (small : 8 * ∑ j with 2 ≤ #(X.points j), #(X.points j) ^ 3 ≤ card G) :
    (card G).descFactorial (card V) / (card G : ℝ) ^ card V ≤ X.noCollision :=
  (X.forbidden_values hX (F := ∅) (fun _ => card_le_univ _) (by simpa using small)).trans (Law.pr_mono _ fun _ h => h.1)

/-- **Corollary 6.1** for rigid sets. -/
theorem several_classes (cls : V → C) (hX : ∀ a b, X.part a = X.part b → cls a = cls b → X.offset a = X.offset b → a = b)
    {s m m' : ℝ} (hs : s = (∑ j with 2 ≤ #(X.points j), (#(X.points j) : ℝ) ^ 3) / card G)
    (hm : m = (∑ j, (#(X.points j) : ℝ) * (#(X.points j) - 1)) / card G)
    (hm' : m' = (∑ j, ∑ c, (#{a ∈ X.points j | cls a = c} : ℝ) * (#{a ∈ X.points j | cls a = c} - 1)) / card G)
    (small : s ≤ 1 / 8) :
    Real.exp (m' / 2 - 4 * s * m) * (∏ c, (card G).descFactorial #{a | cls a = c} : ℕ) / (card G : ℝ) ^ card V ≤
      (unif (ι → G)).pr fun g => ∀ a b, cls a = cls b → X.throw g a = X.throw g b → a = b := by
  classical
  let T := X.throws cls ∅ (fun _ => card_le_univ _) hX
  obtain rfl : s = T.s := by simp [hs, Throws.s, T, throws, ← pow_succ']
  subst hm hm'
  exact (T.lowerBound_le_pr small).trans (Law.pr_mono _ fun _ h => h.1)

end Glued

theorem gluing_helps : GluingHelps := by
  intro G _ _ _ k A small
  let X : Glued G (Σ j, A j) (Fin k) := ⟨Sigma.fst, fun a => a.2⟩
  have size (j : Fin k) : #(X.points j) = #(A j) := by
    rw [show X.points j = ({j} : Finset _).sigma fun _ => univ by ext; simp [X]]
    simp
  have hX : X.NonDegenerate := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (rfl : i = j) same
    rw [show x = y from Subtype.ext same]
  have bound := X.mirror hX
    (by simp only [size]; exact (Nat.mul_le_mul_left 8 (sum_le_sum_of_subset (subset_univ _))).trans small)
  simp only [← X.sum_card_points, size] at bound
  rw [pr_unif_injective, Fintype.card_fin]
  refine bound.trans (Law.pr_mono _ fun g distinct i j ne => disjoint_left.2 fun z hi hj => ?_)
  obtain ⟨x, hx, rfl⟩ := mem_smul_finset.1 hi
  obtain ⟨y, hy, collide⟩ := mem_smul_finset.1 hj
  exact ne (congrArg Sigma.fst (@distinct ⟨i, x, hx⟩ ⟨j, y, hy⟩ collide.symm))

end MirrorTheory
