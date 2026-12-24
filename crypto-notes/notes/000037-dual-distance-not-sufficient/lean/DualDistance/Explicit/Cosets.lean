import DualDistance.Background.ParityChecks

/-!
# The system of cosets of a group

Let `G` be a group, and for each *direction* `d` let `H_d` be a copy of a fixed group `U` inside `G`. The system of
cosets has a variable for each coset `g H_d`, and an equation for each `g`, which adds the variables of the cosets that
contain `g`. So every star is a copy of `U`.
-/

noncomputable section
namespace DualDistance
open Finset Function

variable {ι U G : Type} [Group U] [Group G]

/-- The system of the cosets of the subgroups `H_d = σ_d(U)`, with its equations and variables numbered in some way. -/
structure CosetSystem (σ : ι → U →* G) extends System where
  injective : ∀ d, Injective (σ d)
  equation : Fin M ≃ G
  coset : Fin N ≃ Σ d, G ⧸ (σ d).range
  A_eq_one : ∀ e x, A e x = 1 ↔ ∃ d, coset x = ⟨d, equation e⟩

namespace CosetSystem
variable {σ : ι → U →* G}

open Classical in
/-- Any numbering will do. -/
def ofEquiv {M N : ℕ} (hσ : ∀ d, Injective (σ d)) (equation : Fin M ≃ G) (coset : Fin N ≃ Σ d, G ⧸ (σ d).range) :
    CosetSystem σ where
  toSystem := ⟨M, N, .of fun e x => if ∃ d, coset x = ⟨d, equation e⟩ then 1 else 0⟩
  injective := hσ
  equation := equation
  coset := coset
  A_eq_one e x := by simp

variable (S : CosetSystem σ) {d d' : ι} {g g' : G} {e : Fin S.M} {x : Fin S.N}

/-! ## Variables and their stars -/

/-- The variable of the coset `g H_d`. -/
def var (d : ι) (g : G) : Fin S.N := S.coset.symm ⟨d, g⟩

theorem exists_var (x : Fin S.N) : ∃ d g, S.var d g = x := by
  obtain ⟨⟨d, c⟩, rfl⟩ := S.coset.symm.surjective x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨d, g, rfl⟩

theorem var_eq_var : S.var d g = S.var d' g' ↔ d = d' ∧ ∃ p, g * σ d p = g' := by
  rw [var, var, S.coset.symm.injective.eq_iff, Sigma.mk.injEq]
  refine and_congr_right ?_
  rintro rfl
  simp only [heq_eq_eq, QuotientGroup.eq, MonoidHom.mem_range, eq_inv_mul_iff_mul_eq]

theorem mem_vars : x ∈ S.vars e ↔ ∃ d, x = S.var d (S.equation e) := by
  simp [System.vars, S.A_eq_one, var, Equiv.eq_symm_apply]

/-- The star of a variable is its coset. -/
theorem mem_star : e ∈ S.star (S.var d g) ↔ ∃ p, g * σ d p = S.equation e := by
  simp [System.mem_star_iff, mem_vars, var_eq_var]

/-- A sum over a star is a sum over `U`. -/
theorem sum_star [Fintype U] {R : Type} [AddCommMonoid R] (d : ι) (g : G) (f : Fin S.M → R) :
    ∑ e ∈ S.star (S.var d g), f e = ∑ p, f (S.equation.symm (g * σ d p)) := by
  have : S.star (S.var d g) = univ.image fun p => S.equation.symm (g * σ d p) := by
    ext e
    simp [mem_star, Equiv.symm_apply_eq]
  rw [this, sum_image fun _ _ _ _ h => S.injective d (mul_left_cancel (S.equation.symm.injective h))]

/-! ## Counting -/

theorem M_eq : S.M = Nat.card G := by rw [← Nat.card_congr S.equation, Nat.card_fin]

theorem hasArity [Fintype ι] : S.HasArity (Fintype.card ι) := fun e => by
  have : S.vars e = univ.image fun d => S.var d (S.equation e) := by
    ext x
    simp [mem_vars, eq_comm]
  rw [this, card_image_of_injective _ fun _ _ h => (S.var_eq_var.1 h).1, card_univ]

theorem card_star [Fintype U] (x : Fin S.N) : #(S.star x) = Fintype.card U := by
  obtain ⟨d, g, rfl⟩ := S.exists_var x
  simpa using S.sum_star d g fun _ => (1 : ℕ)

/-- Count the ones in the matrix by columns and by rows. -/
theorem card_mul_N [Fintype ι] [Fintype U] : Fintype.card U * S.N = Fintype.card ι * S.M := by
  have : ∑ x, #(S.star x) = ∑ e, #(S.vars e) := by
    simp only [System.star, System.vars, card_filter]
    exact sum_comm
  simpa [S.card_star, S.hasArity _, mul_comm] using this

/-! ## The stars of one direction partition the equations -/

/-- The coset in the direction `d` that contains an equation. -/
def block (d : ι) (e : Fin S.M) : G ⧸ (σ d).range := S.equation e

theorem block_eq_iff : S.block d e = g ↔ e ∈ S.star (S.var d g) := by
  rw [eq_comm]
  simp only [block, mem_star, QuotientGroup.eq, MonoidHom.mem_range, eq_inv_mul_iff_mul_eq]

theorem card_blocks [Fintype U] (d : ι) : Nat.card (G ⧸ (σ d).range) * Fintype.card U = S.M := by
  rw [S.M_eq, (σ d).range.card_eq_card_quotient_mul_card_subgroup, ← Nat.card_eq_fintype_card]
  exact congrArg _ (Nat.card_congr (Equiv.ofInjective _ (S.injective d)))

end CosetSystem
end DualDistance
