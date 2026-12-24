import OptimalRounds.Statements
import Shared.Complexity.Circuit.Boolean

/-!
# The size of the circuit (Section 5)

A column has constant size, so its S-boxes and its matrix together are a table of constant size. The word permutation is
only wiring, and a key takes one gate for each bit.
-/

noncomputable section
namespace OptimalRounds
open Equiv AESIndependence Complexity

/-- A circuit for a round gives one for the cipher, with the keys among its inputs. -/
theorem hasCirc_keyAlternating {V : Type} [AddCommGroup V] [Bits V] [LinearBits V] {R : Perm V} {s : ℕ}
    (round : HasCirc R s) (r : ℕ) :
    HasCirc (fun p : (Fin (r + 1) → V) × V => keyAlternating (fun _ => R) r p.1 p.2) ((s + len V) * (r + 1)) := by
  have key {r : ℕ} (j : Fin (r + 1)) : HasCirc (fun p : (Fin (r + 1) → V) × V => p.1 j) 0 :=
    IsProj.hasCirc (by fun_prop)
  induction r with
  | zero => exact ((IsProj.hasCirc (s := 0) (f := Prod.snd) (by fun_prop)).add (key 0)).mono (by omega)
  | succ r ih =>
    have earlier := ih.comp_proj (f := fun p : (Fin (r + 2) → V) × V => (fun j => p.1 j.castSucc, p.2)) (by fun_prop)
    exact ((round.comp earlier).add (key (Fin.last _))).mono (le_of_eq (by ring))

/-- A round takes a constant number of gates for each column. -/
theorem hasCirc_round (a b : ℕ) : ∃ C : ℕ, ∀ (m : ℕ) (E : Cipher (Word b) m a), HasCirc E.round (m * C) := by
  refine ⟨?C, fun m E => ?circuit⟩
  case circuit =>
    have columns := HasCirc.pi_const (f := fun (x : Fin m → Fin a → Word b) c => E.mix c (layer (E.sbox c) (x c)))
      fun c => (HasCirc.table fun v => E.mix c (layer (E.sbox c) v)).comp_proj (by fun_prop)
    rw [Fintype.card_fin] at columns
    have wiring : IsProj fun (x : Fin m → Fin a → Word b) c i =>
        x (E.shuffle.symm (c, i)).1 (E.shuffle.symm (c, i)).2 := by fun_prop
    exact wiring.comp_circ columns

theorem sparse_gates : SparseGates := fun a b => by
  obtain ⟨C, round⟩ := hasCirc_round a b
  exact ⟨C + len (Fin a → Word b), fun m r E =>
    (hasCirc_keyAlternating (round m E) r).mono (le_of_eq (by rw [len_fun (ι := Fin m), Fintype.card_fin]; ring))⟩

end OptimalRounds
