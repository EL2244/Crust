import DenseCNF.Lines
/-!
# Pieces and gains (Section 8.2)

Any answers agree with a target on about half of its forms, so we fix a set of pieces of the targets before the answers
are drawn, and measure the prover's progress only on these.
-/
noncomputable section
namespace DenseCNF.Criterion
open ProofSystems Finset
open scoped Classical

/-- A piece is a target `B` together with a subspace of `span B`. -/
abbrev Piece (V : Type) := LinearClause V × Space (Form V)

variable {V : Type} [DecidableEq V] {pieces pieces₁ : Finset (Piece V)} {σ σ₁ : Point (Form V)} {B : LinearClause V}
  {P P' Q U W : Space (Form V)}

/-- A point where `B` is false, if there is one. On `span B` it is the paper's `¬B`. -/
def negation (B : LinearClause V) : Point (Form V) := Classical.epsilon fun x => ¬TrueAt x B

theorem agree_negation (h : ¬TrueAt σ B) : Agree (span B) (negation B) σ :=
  (not_trueAt_iff_agree (Classical.epsilon_spec (p := fun x => ¬TrueAt x B) ⟨σ, h⟩)).1 h

/-- The answers `σ` are those that the target `B` wants on its piece `Q`. -/
def Matches (σ : Point (Form V)) (B : LinearClause V) (Q : Space (Form V)) : Prop :=
  Q ≤ span B ∧ Agree Q (negation B) σ

/-- **Definition 8.4.** The gain of the target `B` from `U` to `P`: the most that a matched piece of `B` inside `P` adds
to `U`. -/
def gain (pieces : Finset (Piece V)) (σ : Point (Form V)) (B : LinearClause V) (P U : Space (Form V)) : ℕ :=
  {q ∈ pieces | q.1 = B ∧ q.2 ≤ P ∧ Matches σ B q.2}.sup fun q => dimOver q.2 U

theorem le_gain (piece : (B, Q) ∈ pieces) (inside : Q ≤ P) (matched : Matches σ B Q) :
    dimOver Q U ≤ gain pieces σ B P U :=
  le_sup_of_le (mem_filter.2 ⟨piece, rfl, inside, matched⟩) le_rfl

theorem gain_le {g : ℕ} (h : ∀ Q, (B, Q) ∈ pieces → Q ≤ P → Matches σ B Q → dimOver Q U ≤ g) :
    gain pieces σ B P U ≤ g := by
  refine Finset.sup_le fun q hq => ?_
  obtain ⟨piece, rfl, inside, matched⟩ := mem_filter.1 hq
  exact h q.2 piece inside matched

theorem gain_mono (h : P ≤ P') : gain pieces σ B P U ≤ gain pieces σ B P' U :=
  gain_le fun _ piece inside => le_gain piece (inside.trans h)

/-- The parts of the pieces that lie in `W`. -/
def cut (pieces : Finset (Piece V)) (W : Space (Form V)) : Finset (Piece V) := pieces.image fun q => (q.1, q.2 ⊓ W)

theorem card_cut_le : #(cut pieces W) ≤ #pieces := card_image_le

theorem cut_mem {𝓛 : Sublattice (Space (Form V))} (h : ∀ q ∈ pieces, q.2 ∈ 𝓛) (hW : W ∈ 𝓛) :
    ∀ q ∈ cut pieces W, q.2 ∈ 𝓛 := forall_mem_image.2 fun q hq => 𝓛.inf_mem (h q hq) hW

variable [Finite V]

theorem gain_le_dimOver : gain pieces σ B P U ≤ dimOver (span B ⊓ P) U :=
  gain_le fun _ _ inside matched => dimOver_mono (le_inf matched.1 inside) le_rfl

/-- A gain splits at any space `W`, into the gain inside `W` and the gain over it. -/
theorem gain_split (hcut : cut pieces W ⊆ pieces₁) (agree : Agree W σ₁ σ) :
    gain pieces σ B P U ≤ gain pieces₁ σ₁ B (P ⊓ W) U + gain pieces σ B P W := by
  refine gain_le fun Q piece inside matched => ?_
  have first : dimOver (Q ⊓ W) U ≤ gain pieces₁ σ₁ B (P ⊓ W) U :=
    le_gain (hcut (mem_image.2 ⟨_, piece, rfl⟩)) (inf_le_inf_right W inside)
      ⟨inf_le_left.trans matched.1, (matched.2.mono inf_le_left).trans (agree.symm.mono inf_le_right)⟩
  have second : dimOver Q W ≤ gain pieces σ B P W := le_gain piece inside matched
  have := dimOver_add_dim_inf Q U
  have := dimOver_add_dim_inf Q W
  have := dimOver_add_dim_inf (Q ⊓ W) U
  have : dim (Q ⊓ W ⊓ U) ≤ dim (Q ⊓ U) := dim_mono (inf_le_inf_right U inf_le_left)
  omega

/-- **(8.6)** An answer that survives to the end came from the first half or from the second, but not from both. -/
theorem halves_share_dimension {W₁ : Space (Form V)} (h : W ≤ W₁) (P : Space (Form V)) :
    dimOver (P ⊓ W₁) W + dimOver P W₁ = dimOver P W := by
  have := dimOver_add_dim_inf P W
  have := dimOver_add_dim_inf P W₁
  have := dimOver_add_dim_inf (P ⊓ W₁) W
  rw [inf_assoc, inf_eq_right.2 h] at this
  omega

end DenseCNF.Criterion
