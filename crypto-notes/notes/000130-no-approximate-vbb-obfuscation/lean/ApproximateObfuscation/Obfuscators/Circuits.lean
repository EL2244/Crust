import ApproximateObfuscation.Background.Attackers
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# The circuits to be obfuscated

A simulator is told the size of the circuit, so that size must not depend on the key. We take one circuit that reads both the
key and the input, and hardwire the key.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

section Hardwiring
variable {ι ι' κ : Type} {s : ℕ}

/-- A wire from one of the inputs `ι` becomes a constant. -/
def fixWire (k : ι → F2) (v : (ι ⊕ ι') ⊕ F2 ⊕ Fin s) : ι' ⊕ F2 ⊕ Fin s :=
  v.elim (fun i => i.elim (fun i => .inr (.inl (k i))) fun i => .inl i) fun v => .inr v

/-- The circuit `C` with its inputs `ι` set to `k`. -/
def hardwire (C : Gates (ι ⊕ ι') κ s) (k : ι → F2) : Gates ι' κ s :=
  ⟨C.op, fun g => fixWire k (C.left g), fun g => fixWire k (C.right g), fun j => fixWire k (C.out j)⟩

theorem run_hardwire (C : Gates (ι ⊕ ι') κ s) (k : ι → F2) (x : ι' → F2) : (hardwire C k).run x = C.run (Sum.elim k x) := by
  have carries (w : Fin s → F2) (v) : (fixWire k v).elim x (Sum.elim id w) = v.elim (Sum.elim k x) (Sum.elim id w) := by
    rcases v with (_ | _) | _ <;> rfl
  have values : (hardwire C k).value x = C.value (Sum.elim k x) := Gates.value_unique _ _ fun g =>
    (C.value_eq _ g).trans (congrArg₂ (C.op g) (carries _ _).symm (carries _ _).symm)
  funext j
  rw [Gates.run_apply, values]
  exact carries _ _

end Hardwiring

/-- Circuits for the functions of a family. They are written down in polynomial time, and their size depends only on `n`. -/
structure Family.Circuits (F : Family) where
  count : ℕ → ℕ
  gates : ∀ n, F.Key n → Gates (Fin (F.inputs n)) (Fin (F.outputs n)) (count n)
  ptime_count : PTime enc count
  efficient_gates : Efficient gates
  run_gates : ∀ n κ, (gates n κ).run = F.eval n κ

variable {F : Family}

/-- The circuit `C_κ`. -/
abbrev Family.Circuits.circuit (Γ : F.Circuits) (n : ℕ) (κ : F.Key n) : AnyCircuit :=
  ⟨F.inputs n, F.outputs n, Γ.count n, Γ.gates n κ⟩

/-- The size is polynomial in the number of inputs. -/
theorem Family.Circuits.exists_size_le (Γ : F.Circuits) (hF : F.IsEfficient) :
    ∃ k, ∀ n κ, (Γ.circuit n κ).size ≤ poly k (F.inputs n) :=
  let ⟨k, le⟩ := polyBounded_of_pbound ((hF.inputs.ptime.pbound.add Γ.ptime_count.pbound).add hF.outputs.ptime.pbound)
  ⟨k, fun n _ => (le n).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (hF.grows.id_le n) k) k)⟩

/-- Every efficient family has such circuits. -/
theorem Family.IsEfficient.circuits (hF : F.IsEfficient) : Nonempty F.Circuits := by
  have rest := hF.rest.ptime
  have inputs := hF.inputs.ptime
  have outputs := hF.outputs.ptime
  obtain ⟨U, hU, run⟩ := PTime.exists_netlist (e := enc)
    (f := fun n (z : (Fin n ⊕ Fin (F.rest n)) ⊕ Fin (F.inputs n) → F2) =>
      F.eval n (fun i => z (.inl (.inl i)), fun i => z (.inl (.inr i))) fun i => z (.inr i)) (by ptime [hF.eval.call₂])
  refine ⟨fun n => (U n).1, fun n κ => hardwire (U n).2 (Sum.elim κ.1 κ.2), by ptime, ?_,
    fun n κ => funext fun x => (run_hardwire ..).trans (congrFun (run n) _)⟩
  unfold hardwire fixWire
  efficient

end ApproximateObfuscation
