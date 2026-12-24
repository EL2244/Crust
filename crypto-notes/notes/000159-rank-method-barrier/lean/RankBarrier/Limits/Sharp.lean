import RankBarrier.Statements
import Shared.Algebra.MvPolynomial.Functions
import Shared.LinearAlgebra.Rank

/-!
# Over a field with `q` elements the factor `1 - a/q` is best possible (Section 8.4)

Choose a set `B` of `a` elements that contains `0` but not `1`. The matrix is diagonal, with an entry `∏_{c ∈ B} (λ(f) - c)`
for every linear functional `λ` that is `1` at the target. Unless `f` is a multiple of the target, the values `λ(f)` are
equidistributed, so the fraction `a/q` of the entries vanishes.
-/

namespace RankBarrier

open Finset Matrix

variable {F : Type} [Field F] [DecidableEq F] {h : ℕ}

/-- Polynomials of degree at most `a` make a diagonal matrix, whose rank counts those that do not vanish. -/
private theorem exists_diagonal_polyMatrix {I : Type} [Fintype I] {a : ℕ} (p : I → (Fin h → F) → F)
    (degree : ∀ i, HasDegreeLE (p i) a) :
    ∃ N : PolyMatrix F (Fin h) a, N.rows = Fintype.card I ∧ ∀ f, N.rank f = #{i | p i f ≠ 0} := by
  choose P degree value using degree
  let e := (Fintype.equivFin I).symm
  refine ⟨⟨_, _, diagonal (P ∘ e), fun i j => ?_⟩, rfl, fun f => ?_⟩
  · rw [diagonal_apply]
    split
    exacts [degree _, Nat.zero_le a]
  · rw [PolyMatrix.rank, diagonal_map (map_zero _), rank_diagonal, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun i => by rw [value]; rfl)

variable [Fintype F]

/-- Among the functionals that are `1` at the target, the value at an independent vector `f` is equidistributed. -/
private theorem card_mul_card_values_mem {target f : Fin h → F} (independent : ∀ c : F, f ≠ c • target) (A : Finset F) :
    Fintype.card F * #{φ : {φ // target ⬝ᵥ φ = 1} | f ⬝ᵥ φ.1 ∈ A} = Fintype.card {φ // target ⬝ᵥ φ = 1} * #A := by
  obtain ⟨ψ, perp, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one (S := .span F {target}) (v := f)
    fun mem => (Submodule.mem_span_singleton.1 mem).elim fun c e => independent c e.symm
  have zero : target ⬝ᵥ ψ = 0 := perp _ (Submodule.mem_span_singleton_self _)
  -- Adding `t ψ` permutes the functionals and shifts their values by `t`.
  have shift (t : F) : #{φ : {φ // target ⬝ᵥ φ = 1} | f ⬝ᵥ φ.1 + t ∈ A} = #{φ : {φ // target ⬝ᵥ φ = 1} | f ⬝ᵥ φ.1 ∈ A} :=
    card_equiv ((Equiv.addRight (t • ψ)).subtypeEquiv (by simp [zero])) (by simp [one])
  have values (c : F) : #{t | c + t ∈ A} = #A := card_equiv (Equiv.addLeft c) (by simp)
  calc _ = ∑ t : F, #{φ : {φ // target ⬝ᵥ φ = 1} | f ⬝ᵥ φ.1 + t ∈ A} := by simp [shift]
    _ = ∑ φ : {φ // target ⬝ᵥ φ = 1}, #{t | f ⬝ᵥ φ.1 + t ∈ A} := by simp only [card_filter]; exact sum_comm
    _ = _ := by simp [values]

/-- **The factor `1 - a/q` in Theorem 8.5 is best possible.** -/
theorem finite_fields_sharp : Statements.FiniteFieldsSharp := by
  intro F _ _ h a target ha hq nonzero
  classical
  obtain ⟨B, zero_mem, one_notMem, card⟩ := exists_subsuperset_card_eq (s := {(0 : F)}) (t := univ.erase 1) (n := a)
    (by simp) (by simpa using ha) (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  obtain ⟨N, rows, rank⟩ := exists_diagonal_polyMatrix (a := a)
    (fun (φ : {φ // target ⬝ᵥ φ = 1}) f => ∏ c ∈ B, (f ⬝ᵥ φ.1 - c)) fun φ =>
      (HasDegreeLEIn.prod fun c _ => (HasDegreeLEIn.affine univ φ.1 (-c)).congr fun f => by
        simp [dotProduct, mul_comm, sub_eq_add_neg]).mono (by simp [card])
  have rank (f : Fin h → F) : N.rank f = #{φ : {φ // target ⬝ᵥ φ = 1} | f ⬝ᵥ φ.1 ∈ Bᶜ} := by
    simp [rank, prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨φ, -, hφ⟩ := Submodule.exists_mem_perp_dotProduct_eq_one (S := ⊥) nonzero
  refine ⟨N, rows ▸ Fintype.card_pos_iff.2 ⟨⟨φ, hφ⟩⟩, ?_, by simp [rank, singleton_subset_iff.1 zero_mem], fun f hf => ?_⟩
  · rw [rank, rows, filter_true_of_mem fun φ _ => by rw [φ.2, mem_compl]; exact (subset_erase.1 one_notMem).2, card_univ]
  · have count := congrArg (Nat.cast (R := ℝ)) (card_mul_card_values_mem hf Bᶜ)
    rw [← rank, ← rows, card_compl, card, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq.le] at count
    have pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
    rw [one_sub_div pos.ne', div_mul_eq_mul_div, le_div_iff₀ pos]
    linarith

end RankBarrier
