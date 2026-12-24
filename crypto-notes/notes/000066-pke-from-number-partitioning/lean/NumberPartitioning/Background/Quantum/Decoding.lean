import NumberPartitioning.Background.Quantum.BlockEncodings

/-!
# Reading a list of small values from measured qubits

An outcome with unclean ancillas may hold bits that stand for no value. A table turns them into some value or other.
-/

noncomputable section
namespace NumberPartitioning
open Function Shared.Quantum Complexity
open Fintype (card)

variable {X Y ι κ : Type} [Bits X] [Bits Y] [Nonempty Y] [Fintype ι] {G : Set QGate} [Sufficient G] {s : ℕ}

/-- The list of values with the given bits. -/
def decode (b : Idx (ι → Y) → Bool) (i : ι) : Y := invFun qubits fun j => b ⟨i, j⟩

@[simp] theorem decode_qubits [Faithful Y] (y : ι → Y) : decode (qubits y) = y :=
  funext fun i => leftInverse_invFun qubits_injective (y i)

theorem hasQCirc_decode [Finite κ] {g : X → Law (κ → Bool)} (h : HasQCirc G .classical g s) (w : Idx (ι → Y) ↪ κ) :
    HasQCirc G .classical (fun x => (g x).map fun b => decode (b ∘ w)) (s + card ι * (31 * (2 ^ len Y) ^ 2)) := by
  classical
  have selected := h.select (· ∘ w) (fun j => ⟨w j.1, ()⟩)
    ((positions κ).symm.injective.comp (w.injective.comp (positions _).injective)) fun _ _ => rfl
  have tables : HasCirc (decode : _ → ι → Y) _ := HasCirc.pi_const fun i =>
    (HasCirc.table (invFun (qubits (α := Y)))).comp_proj (f := fun (b : Idx (ι → Y) → Bool) j => b ⟨i, j⟩)
      (IsProj.pi fun j => IsProj.apply _)
  refine ((selected.map Sufficient.contains tables).mono ?_).congr fun x => rfl
  have linear : len Y ≤ 2 ^ len Y := Nat.le_of_lt Nat.lt_two_pow_self
  have table := Nat.mul_le_mul_left (card ι) (Nat.mul_le_mul_left (2 ^ len Y) linear)
  have bits := Nat.mul_le_mul_left (card ι) (linear.trans (Nat.le_mul_self _))
  simp only [len_fun, Fintype.card_fun, Fintype.card_bool, card_idx, len_bool]
  generalize 2 ^ len Y = D at *
  linarith

end NumberPartitioning
