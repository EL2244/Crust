import SpnFromLpn.Belt.NormalForm
import SpnFromLpn.Belt.Reorder

/-!
# Layouts (Definitions 9.1 and 9.3)

The registers stand on a cycle of `8 ℓ + 1` places. Eight consecutive places make up a station, and one place is left over.
Every round moves each register to the next station. A layout says at which position of the cycle each input of each S-box
sits. It is pipelined if station `i` applies the `i`th gate of a given circuit to its first two registers, and nothing else
touches these.
-/

noncomputable section
namespace SpnFromLpn.Belt
open Complexity Equiv

/-- The places of a cycle with `ℓ` stations. A register is named after the place at which it starts. -/
abbrev Place (ℓ : ℕ) : Type := ZMod (8 * ℓ + 1)

variable {b ℓ : ℕ} {P : Type}

theorem uses_boxGate {B : Type} {x : B} {s : B × Fin 4} : Uses (boxGate x) s ↔ s.1 = x ∧ s.2 ≠ 3 := by
  have inputs : ∀ j : Fin 4, j ≠ 3 ↔ 0 = j ∨ 1 = j ∨ 2 = j := by decide
  simp only [Uses, boxGate, Prod.ext_iff, inputs, and_or_left, eq_comm (a := x)]

/-- Move every register to the next station. -/
def advance : Perm (Place ℓ × P) := (Equiv.addRight 8).prodCongr (.refl P)

/-- The bit permutation of a layout. -/
def conveyor (seat : Fin b × Fin 4 ≃ Place ℓ × P) : Wiring b := seat.symm.permCongr advance

/-- The wire that is at the position `z` in the round `τ`. -/
def wireAt (τ : ℕ) (z : Place ℓ × P) : Place ℓ × P := (z.1 - 8 * τ, z.2)

/-- The gate of a given round and S-box. -/
def gateAt (seat : Fin b × Fin 4 ≃ Place ℓ × P) (a : ℕ × Fin b) : KeyedGate (Place ℓ × P) :=
  ((boxGate a.2).map seat).map (wireAt a.1)

theorem conveyor_pow_symm (seat : Fin b × Fin 4 ≃ Place ℓ × P) (τ : ℕ) (s : Fin b × Fin 4) :
    (conveyor seat ^ τ).symm s = seat.symm (wireAt τ (seat s)) := by
  induction τ with
  | zero => simp [wireAt, Perm.one_def]
  | succ τ ih =>
    rw [pow_succ]
    change seat.symm (advance.symm (seat ((conveyor seat ^ τ).symm s))) = _
    rw [ih, apply_symm_apply]
    exact congrArg seat.symm (Prod.ext (by simp [advance, wireAt, mul_add, ← sub_eq_add_neg, sub_sub]) rfl)

/-- The wires of the registers `r` and `r + 1`. -/
def pairAt (r : Place ℓ) : P ⊕ P → Place ℓ × P := Sum.elim (Prod.mk r) (Prod.mk (r + 1))

/-- The pipeline occupies the place `p` with its `i`th gate. -/
def Occupied (i : ℕ) (p : Place ℓ) : Prop := p.val = 8 * i ∨ p.val = 8 * i + 1

theorem occupied_pairAt {i : ℕ} (hi : i < ℓ) (u : P ⊕ P) : Occupied i (pairAt (8 * i : Place ℓ) u).1 := by
  have val (c : ℕ) (hc : c < 2) : (8 * i + c : Place ℓ).val = 8 * i + c := by
    have := ZMod.val_natCast_of_lt (n := 8 * ℓ + 1) (a := 8 * i + c) (by omega)
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  cases u
  · exact .inl (by simpa only [Nat.cast_zero, add_zero, pairAt, Sum.elim_inl] using val 0 (by omega))
  · exact .inr (by simpa only [Nat.cast_one, pairAt, Sum.elim_inr] using val 1 (by omega))

/-- The S-boxes `box i` are a pipeline for the circuit `Φ`. -/
structure Pipelined (Φ : KeyedCircuit (P ⊕ P)) (seat : Fin b × Fin 4 ≃ Place Φ.length × P) (box : Fin Φ.length → Fin b) :
    Prop where
  injective : Function.Injective box
  /-- The `i`th of them is the `i`th gate of `Φ`, on the first two registers of station `i`. -/
  gate : ∀ i, (boxGate (box i)).map seat = Φ[i.val].map (pairAt (8 * (i.val : Place Φ.length)))
  /-- Any other S-box has its gate at a single place, which the pipeline does not occupy. -/
  padding : ∀ x, (¬∃ i, box i = x) → ∃ p, (∀ i < Φ.length, ¬Occupied i p) ∧ ∀ j, j ≠ 3 → (seat (x, j)).1 = p

end SpnFromLpn.Belt
