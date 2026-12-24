import ShannonKEM.Hashing.Dependence
import ShannonKEM.Quantum.Games.Stages
/-!
# What a test adds to the rows

A key step changes the matrix. A slot step also encrypts one challenge, and changes the slot strings to
fit it.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Params
variable {P : Params}

theorem addToRows_eq (H : P.Hash) (seed Δ q) : addToRows H seed Δ q = H q + addToRows 0 seed Δ q := by
  simp only [addToRows, Pi.zero_apply, zero_add]

/-- Each bit of the table is zero, or a fixed bit of one row. -/
theorem addToRows_bit (seed : Seed) (q : Bits P.HashInput) (o : Fin 1088) :
    (∀ Δ, addToRows 0 seed Δ q o = 0) ∨ (useOf q = 1 ∧ seedOf q = seed ∧ linkOf q = 0 ∧ pointOf q = 0) ∧
      1088 * (blockOf q / 2 ^ 32) < P.k + P.ℓA ∧
      ∃ r, ∀ Δ, addToRows 0 seed Δ q o = Δ (blockOf q % 2 ^ 32) r := by
  by_cases h : useOf q = 1 ∧ seedOf q = seed ∧ linkOf q = 0 ∧ pointOf q = 0
  swap
  · exact .inl fun Δ => by rw [addToRows, ite_eq_right h, add_zero]; rfl
  simp only [addToRows, ite_eq_left h, Pi.zero_apply, zero_add, slice]
  generalize 1088 * (blockOf q / 2 ^ 32) = p
  by_cases first : p + o < P.k
  · exact .inr ⟨h, by omega, inl ⟨_, first⟩, fun _ => (ite_eq_left first).trans (bitAt_of_lt _ first)⟩
  by_cases second : p + o - P.k < P.ℓA
  · exact .inr ⟨h, by omega, inr ⟨_, second⟩, fun _ => (ite_eq_right first).trans (bitAt_of_lt _ second)⟩
  · exact .inl fun _ => (ite_eq_right first).trans (dite_eq_right second)

theorem addToRows_of_use (H : P.Hash) (seed Δ) {q} (h : useOf q ≠ 1) : addToRows H seed Δ q = H q := by
  rw [addToRows, ite_eq_right fun all => h all.1, add_zero]

theorem addToRows_add (H : P.Hash) (seed Δ Δ') :
    addToRows (addToRows H seed Δ) seed Δ' = addToRows H seed (Δ + Δ') := by
  funext q o
  rw [addToRows_eq _ seed Δ', addToRows_eq H, addToRows_eq H]
  rcases addToRows_bit seed q o with h | ⟨-, -, r, h⟩ <;> simp only [Pi.add_apply, h, add_assoc, add_zero]

/-- What is added to each row. -/
abbrev Changes (P : Params) : Type := ℕ → Bits (Fin P.k ⊕ Fin P.ℓA)

/-- The changes that `withMatrix` makes. -/
def matrixChanges (H : P.Hash) (seed : Seed) (A : Table (Fin P.k) (Fin P.k)) : Changes P :=
  fun i => if h : i < P.k then (matrix H seed ⟨i, h⟩ + A ⟨i, h⟩) ⧺ 0 else 0

/-- The changes that `plant` makes, if the ciphertext is `ct` and its message is `μ`. -/
def slotChanges (H : P.Hash) (seed : Seed) (ct : P.Ciphertext) (μ : Bits (Fin P.m))
    (v : Fin P.slots → Bits (Fin P.k ⊕ Fin P.ℓA)) : Changes P := fun i =>
  if h : P.k ≤ i ∧ i - P.k < P.slots ∧
      i - P.k ≠ P.code.selectedSlot (masks H (tagOf ct)) μ ((i - P.k) / 2 ^ P.code.b)
  then remainder H seed ct ⟨i - P.k, h.2.1⟩ + v ⟨i - P.k, h.2.1⟩ else 0

/-- The changes of a slot step: the matrix `A`, and then the vectors `v` in the slots of `x`. -/
def plantChanges (H : P.Hash) (seed : Seed) (A : Table (Fin P.k) (Fin P.k))
    (y : Bits (Fin P.ℓA × Fin P.k)) (x : P.Point) (v : Fin P.slots → Bits (Fin P.k ⊕ Fin P.ℓA)) :
    Changes P :=
  matrixChanges H seed A +
    slotChanges (withMatrix H seed A) seed (encrypt (withMatrix H seed A) (seed ⧺ y) x) (x ∘ inr) v

theorem withMatrix_eq (H : P.Hash) (seed A) :
    withMatrix H seed A = addToRows H seed (matrixChanges H seed A) := rfl

theorem plant_withMatrix (H : P.Hash) (seed A y) (x : P.Point) (v) :
    plant (withMatrix H seed A) (seed ⧺ y) x v = addToRows H seed (plantChanges H seed A y x v) := by
  have planting (H : P.Hash) (pk) : plant H pk x v =
      addToRows H (pk ∘ inl) (slotChanges H (pk ∘ inl) (encrypt H pk x) (x ∘ inr) v) := by
    unfold plant slotChanges
    with_reducible rfl
  rw [planting, Sum.elim_comp_inl, plantChanges, ← addToRows_add, ← withMatrix_eq]

end ShannonKEM.KEM.Simulation
