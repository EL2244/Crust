import Superquadratic.Noticing.Leaves
import Superquadratic.Noticing.WholeDecoy
/-!
# One more decoy rarely changes a base value (Lemma 10.5)

As a function of the background, the base value of an atom has a De Morgan formula whose size is that of the atom times a
constant. Its leaves are the values of variables, with or without λ₀. Each level costs a constant factor, because a child
enters through its base value and its flips at the constantly many places of λ₀.
-/
namespace Superquadratic

namespace HasDeMorgan
variable {σ V : Type} [DecidableEq V] {Leaf : (σ → Prop) → Prop} {K : ℕ} {E : Expression V}

/-- Substituting formulas for the atoms of an expression. -/
theorem eval {a : σ → Atom V → Bool} (h : ∀ α ∈ E.atoms, HasDeMorgan Leaf (K * α.size) fun X => a X α = true) :
    HasDeMorgan Leaf (K * E.size) fun X => E.eval (a X) = true := by
  induction E with
  | var v => exact h (.var v) (by simp)
  | bracket E => exact h (.bracket E) (by simp)
  | const c => exact (const (c = true)).mono (Nat.zero_le _)
  | not E ih => exact (ih h).not.congr (by simp)
  | and E F ihE ihF =>
    rw [Expression.atoms, Finset.forall_mem_union] at h
    exact (((ihE h.1).and (ihF h.2)).mono (mul_add _ _ _).ge).congr (by simp)

/-- A disjunction over the atoms of an expression. -/
theorem exists_atom {f : Atom V → σ → Prop} (h : ∀ α ∈ E.atoms, HasDeMorgan Leaf (K * α.size) (f α)) :
    HasDeMorgan Leaf (K * E.size) fun X => ∃ α ∈ E.atoms, f α X :=
  (exists_mem h).mono (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left K E.sum_size_atoms_le)

theorem ne {f g : σ → Bool} {k ℓ : ℕ} (hf : HasDeMorgan Leaf k (f · = true)) (hg : HasDeMorgan Leaf ℓ (g · = true)) :
    HasDeMorgan Leaf (2 * (k + ℓ)) fun X => f X ≠ g X :=
  (hf.iff hg).not.congr fun _ => not_congr Bool.eq_iff_iff

end HasDeMorgan

variable [Parameters] (T : Tables) (l₀ : Labeling) {α : Atom Variable} {t : ℕ}
open Scene

/-- The number of leaves of the formula for each leaf of an atom of level t. -/
def leafFactor (t : ℕ) : ℕ := 4 * (8 * area + 9) ^ t

/-- **Lemma 10.5, Step 1.** The base value of an atom and its flips on λ₀ have small De Morgan formulas. -/
theorem hasDeMorgan_base_and_flips (level : α.level ≤ t) :
    (HasDeMorgan (Elementary T) (leafFactor t * α.size) fun D => base ⟨T, D, l₀⟩ α = true) ∧
      ∀ x, HasDeMorgan (Elementary T) (leafFactor t * α.size) fun D => Flips ⟨T, D, l₀⟩ α l₀ x := by
  induction α using Atom.induction generalizing t with
  | var v =>
    have four : 4 ≤ leafFactor t * 1 := by
      rw [mul_one]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    have plain : HasDeMorgan (Elementary T) 1 fun D => assignment T D v = true :=
      (HasDeMorgan.leaf (elementary_variable ∅ v)).congr fun D => by rw [Finset.union_empty]
    have withPlanted : HasDeMorgan (Elementary T) 1 fun D => assignment T (insert l₀ D) v = true :=
      (HasDeMorgan.leaf (elementary_variable {l₀} v)).congr fun D => by rw [Finset.insert_eq, Finset.union_comm]
    exact ⟨(plain.mono (le_trans (by decide) four)).congr fun D => by rw [base_var],
      fun x => (((HasDeMorgan.const (v.BelongsTo x)).and (withPlanted.ne plain)).mono four).congr fun D => flips_var⟩
  | bracket E ih =>
    obtain _ | t := t
    · simp at level
    have child (α) (hα : α ∈ E.atoms) :=
      ih α hα ((Expression.level_le_of_mem_atoms hα).trans (Nat.le_of_succ_le_succ level))
    -- The value of E with the flips of λ₀ in any region applied.
    have values (U : Site → Prop) : HasDeMorgan (Elementary T) (2 * (area + 1) * leafFactor t * E.size)
        fun D => value ⟨T, D, l₀⟩ E (plantedFlips ⟨T, D, l₀⟩ U) = true := by
      refine .eval fun α hα => ?_
      have flipped := HasDeMorgan.exists_mem (A := Finset.univ) fun y _ =>
        (HasDeMorgan.const (U y)).and ((child α hα).2 y)
      replace flipped := flipped.congr (g := fun D => α ∈ plantedFlips ⟨T, D, l₀⟩ U) (by simp [plantedFlips])
      refine (((child α hα).1.iff flipped.not).mono (le_of_eq ?_)).congr fun D => ?_
      · rw [Finset.sum_const_nat fun _ _ => rfl, Finset.card_univ, card_site]; ring
      · by_cases h : α ∈ plantedFlips ⟨T, D, l₀⟩ U <;> simp [negateOn, h]
    have low := values (·.height.val ≤ 6 * ρ E.level)
    have factor : leafFactor (t + 1) = (8 * area + 9) * leafFactor t := by simp only [leafFactor, pow_succ]; ring
    rw [factor, Atom.size]
    refine ⟨(low.mono (by gcongr; omega)).congr fun D => by rw [base_bracket]; rfl, fun x => ?_⟩
    have window := values fun y => y.height.val ≤ 6 * ρ E.level ∨ x.dist y ≤ 3 * ρ E.level
    have notices := HasDeMorgan.exists_atom fun α hα => (child α hα).2 x
    exact ((notices.and (window.ne low)).mono (le_of_eq (by ring))).congr fun D => by
      rw [flips_bracket, low_union_near_planted]; rfl

/-- η: the probability that adding a random decoy to the background changes the base value of the atom. -/
noncomputable def Scene.sensitivity (S : Scene) (α : Atom Variable) : ℝ :=
  (unif Seed).pr fun d => (S.add (decoy S.tables d)).base α ≠ S.base α

/-- **Lemma 10.5.** The mean square of η is O(μ size(α) / N²). -/
theorem mean_sq_sensitivity_le (level : α.level ≤ s) :
    ((unif (Fin (N - 1) → Seed)).ex fun seeds => sensitivity ⟨T, background T seeds, l₀⟩ α ^ 2) ≤
      leafFactor s * ((21 * μ + 2) / (N : ℝ) ^ 2) * α.size := by
  have bound := (hasDeMorgan_base_and_flips T l₀ level).1.khrapchenko (by positivity) (by positivity)
  simp only [randomBackground, addDecoy, ex_law, pr_law, ← Bool.eq_iff_iff] at bound
  exact bound.trans_eq (by push_cast; ring)

end Superquadratic
