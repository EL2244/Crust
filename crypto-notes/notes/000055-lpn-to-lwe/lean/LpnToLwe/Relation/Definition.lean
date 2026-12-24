import LpnToLwe.Basic.Instances

/-!
# Pads with rare noise, and matrices with a sparse relation

What Proposition 18.5 starts from and what it produces.
-/

noncomputable section
namespace LpnToLwe
open Matrix Pointwise

/-- In the pair `(G, z)`, the vector `z` is a sum of at most `W` columns of `G`, with repetitions allowed. For a set
`s`, the notation `W • s` means `s + ⋯ + s`. -/
def IsSumOfColumns {Q : ℕ} {ι κ : Type} (W : ℕ) (p : Matrix ι κ (ZMod Q) × (ι → ZMod Q)) : Prop :=
  p.2 ∈ W • insert 0 (Set.range p.1.col)

/-- Each of the `W` summands is a column or nothing. -/
theorem mem_nsmul_insert_zero_range {G κ : Type} [AddCommMonoid G] {col : κ → G} {W : ℕ} {z : G} :
    z ∈ W • insert 0 (Set.range col) ↔ ∃ pick : Fin W → Option κ, ∑ i, (pick i).elim 0 col = z := by
  simp only [← Option.range_elim, Set.mem_nsmul_iff_sum, Set.mem_range, Classical.skolem]
  exact ⟨fun ⟨_, ⟨pick, h⟩, sum⟩ => ⟨pick, by simpa only [h]⟩, fun ⟨pick, sum⟩ => ⟨_, ⟨pick, fun _ => rfl⟩, sum⟩⟩

variable (Q : ℕ) [NeZero Q] (ι : Type) [Fintype ι] (S : ℕ) (ε : ℝ)

/-- For up to `m` rows there are pads with `d` symbols of `b` bits in whose noise each entry is non-zero with
probability at most `p`. The entries need not be small. -/
def HasRarePads (m d b : ℕ) (p : ℝ) : Prop := ∀ (rows : Type) [Fintype rows], Fintype.card rows ≤ m →
  ∃ pad : Pad Q rows d b, pad.Secure S ε ∧ ∀ i, pad.noise.pr (· i ≠ 0) ≤ p

/-- There is a pseudorandom pair `(G, z)` with at most `L` columns in which, except with probability `δ`, the vector
`z` is a sum of at most `W` columns. -/
def HasRelation (L W : ℕ) (δ : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (μ : Law (Matrix ι κ (ZMod Q) × (ι → ZMod Q))), Fintype.card κ ≤ L ∧
    μ ≋[S, ε] unif _ ∧ 1 - δ ≤ μ.pr (IsSumOfColumns W)

variable {Q ι S ε} {S' m m' d b L W : ℕ} {ε' p p' δ δ' : ℝ}

theorem HasRarePads.mono (h : HasRarePads Q S ε m d b p) (hS : S' ≤ S) (hε : ε ≤ ε') (hm : m' ≤ m) (hp : p ≤ p') :
    HasRarePads Q S' ε' m' d b p' := fun rows _ few =>
  (h rows (few.trans hm)).imp fun _ h => ⟨AffIndist.mono h.1 hS hε, fun i => (h.2 i).trans hp⟩

theorem HasRelation.mono (h : HasRelation Q ι S ε L W δ) (hS : S' ≤ S) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    HasRelation Q ι S' ε' L W δ' :=
  let ⟨κ, _, μ, length, hard, often⟩ := h
  ⟨κ, _, μ, length, hard.mono hS hε, le_trans (by linarith) often⟩

end LpnToLwe
