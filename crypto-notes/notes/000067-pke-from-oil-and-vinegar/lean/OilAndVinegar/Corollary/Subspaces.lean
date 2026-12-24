import OilAndVinegar.Forms
import Shared.LinearAlgebra.Subspaces

/-!
# Facts about subspaces

The linear algebra that Section 8 uses, and its count of the subspaces that are close to a given one.
-/

noncomputable section
namespace OilAndVinegar.Corollary
open Matrix Module Submodule
open Fintype (card)

variable {F : Type} [Field F] {n a j : ℕ} {S T W O O' : Submodule F (Fin n → F)} {x : Fin a → Fin n → F}

/-! ## Vectors that are independent modulo a subspace -/

/-- The vectors `x` are linearly independent in the quotient by `W`. -/
abbrev IndependentModulo (W : Submodule F (Fin n → F)) (x : Fin a → Fin n → F) : Prop := LinearIndependent F (W.mkQ ∘ x)

theorem independentModulo_iff : IndependentModulo W x ↔ ∀ c : Fin a → F, ∑ i, c i • x i ∈ W → ∀ i, c i = 0 := by
  simp only [Fintype.linearIndependent_iff, Function.comp_apply, ← W.mkQ.map_smul, ← map_sum, ← LinearMap.mem_ker, ker_mkQ]

theorem independentModulo_bot (h : LinearIndependent F x) : IndependentModulo ⊥ x := h.map (by simp)

theorem independentModulo_of_notMem {v : Fin n → F} (outside : v ∉ W) : IndependentModulo W fun _ : Fin 1 => v :=
  linearIndependent_unique_iff.2 (by simpa)

/-- Some linear function is 1 on `x i`, and 0 on the other vectors and on `W`. -/
theorem IndependentModulo.exists_dual (h : IndependentModulo W x) (i : Fin a) :
    ∃ α : Fin n → F, (∀ w ∈ W, w ⬝ᵥ α = 0) ∧ ∀ i', x i' ⬝ᵥ α = if i' = i then 1 else 0 := by
  obtain ⟨f, values⟩ := h.exists_linearMap_apply_eq fun i' => if i' = i then (1 : F) else 0
  obtain ⟨α, hα⟩ := (dotProductEquiv F (Fin n)).surjective (f ∘ₗ W.mkQ)
  have value (v) : v ⬝ᵥ α = f (W.mkQ v) := (dotProduct_comm v α).trans (LinearMap.congr_fun hα v)
  refine ⟨α, fun w mem => ?_, fun i' => (value _).trans (values i')⟩
  rw [value, mkQ_apply, (Quotient.mk_eq_zero W).2 mem, f.map_zero]

/-- A subspace of codimension `a` in `T` is completed to `T` by `a` vectors. -/
theorem exists_completion (le : S ≤ T) (dimension : finrank F S + a = finrank F T) :
    ∃ x : Fin a → Fin n → F, IndependentModulo S x ∧ S ⊔ span F (Set.range x) = T := by
  obtain ⟨U, -, apart, rfl⟩ := exists_disjoint_sup_eq le
  rw [finrank_sup_of_disjoint apart] at dimension
  obtain ⟨x, independent, rfl⟩ := U.exists_linearIndependent_span_eq (d := a) (by omega)
  exact ⟨x, independent.map (by simpa using apart.symm), rfl⟩

/-! ## Subspaces near a given one -/

/-- The two subspaces meet in a subspace that has codimension `j` in each. -/
def AtDistance (j : ℕ) (O O' : Submodule F (Fin n → F)) : Prop :=
  finrank F ↥(O ⊓ O') + j = finrank F O ∧ finrank F ↥(O ⊓ O') + j = finrank F O'

theorem exists_atDistance (ne : O' ≠ O) (same : finrank F O' = finrank F O) :
    ∃ j ∈ Finset.Icc 1 (finrank F O), AtDistance j O O' := by
  have smaller : finrank F ↥(O ⊓ O') < finrank F O := not_le.1 fun le =>
    ne ((eq_of_le_of_finrank_le inf_le_right (same ▸ le)).symm.trans (eq_of_le_of_finrank_le inf_le_left le))
  exact ⟨finrank F O - finrank F ↥(O ⊓ O'), Finset.mem_Icc.2 (by omega), by omega, by omega⟩

/-- One gets from `O` to `O'` by imposing `j` equations and then adding `j` vectors. -/
theorem AtDistance.exists_exchange (h : AtDistance j O O') :
    ∃ equations vectors : Fin j → Fin n → F,
      O ⊓ (span F (Set.range equations)).perp ⊔ span F (Set.range vectors) = O' := by
  obtain ⟨vectors, -, added⟩ := exists_completion inf_le_right h.2
  obtain ⟨equations, -, imposed⟩ := exists_completion (a := j) (perp_anti (inf_le_left : O ⊓ O' ≤ O)) <| by
    have := finrank_add_finrank_perp O
    have := finrank_add_finrank_perp (O ⊓ O')
    have := h.1
    omega
  have common : O ⊓ (span F (Set.range equations)).perp = O ⊓ O' := by
    simpa only [perp_sup, perp_perp] using congrArg perp imposed
  exact ⟨equations, vectors, common ▸ added⟩

variable [Fintype F]

/-- At most `q ^ (2 j n)` subspaces are at distance `j` from `O`. -/
theorem card_atDistance_le (j : ℕ) (O : Submodule F (Fin n → F)) :
    Nat.card {O' // AtDistance j O O'} ≤ card F ^ (2 * j * n) := by
  choose equations vectors describes using fun O' : {O' // AtDistance j O O'} => O'.2.exists_exchange
  have injective : Function.Injective fun O' => (equations O', vectors O') := fun O₁ O₂ same => by
    rw [Prod.mk.injEq] at same
    rw [Subtype.ext_iff, ← describes O₁, ← describes O₂, same.1, same.2]
  refine (Nat.card_le_card_of_injective _ injective).trans_eq ?_
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := F)]
  ring

/-- The chance that a uniform vector lies in a subspace. -/
theorem pr_mem_subspace (W : Submodule F (Fin n → F)) :
    (unif (Fin n → F)).pr (· ∈ W) = 1 / (card F : ℝ) ^ (n - finrank F W) := by
  have le : finrank F W ≤ n := by simpa using finrank_le_card W
  have q : (card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [pr_unif', natCard_eq_pow_finrank (K := F) (V := W), Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    pow_sub₀ _ q le]
  push_cast
  field_simp

end OilAndVinegar.Corollary
