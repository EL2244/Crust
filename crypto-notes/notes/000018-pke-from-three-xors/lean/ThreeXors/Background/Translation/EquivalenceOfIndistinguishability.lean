import ThreeXors.Background.Translation.CircuitsSchemesAndMachines

/-! Every circuit in the working definition converts to a library circuit (`Notions.Circuit`) of the same size with
the same gate values, so size bounds transfer. The two definitions of indistinguishability agree for random bit
strings on fully enumerated finite spaces (`ind_iff`). -/

open scoped Classical

namespace ThreeXors.LPN
open ThreeXors ThreeXors.Bridge

/-- A working circuit is a library circuit of the same size with the same values at its gates. -/
theorem working_circuit_to_library {ι : Type} {s : Nat} (C : Circuit ι s) :
    ∃ D : Notions.Circuit ι s, ∀ x, C.gates x = D.gates x := by
  induction C with
  | nil => exact ⟨.nil, fun _ => funext nofun⟩
  | gate C op a b ih =>
    obtain ⟨D, h⟩ := ih
    refine ⟨.gate D op a b, fun x => ?_⟩
    rw [Circuit.gates, snoc_eq, wire_val_eq, wire_val_eq, h]; rfl

/-- A bound on the circuit size carries over from the working definitions to the library. -/
theorem hasCircuit_back {ι κ : Type} {f : Bits ι → Bits κ} {S : Nat} (h : HasCircuit f S) :
    Notions.HasCircuit (ι := ι) (κ := κ) f S := by
  obtain ⟨s, hs, C, out, h⟩ := h
  obtain ⟨D, e⟩ := working_circuit_to_library C
  exact ⟨s, hs, D, out,
    fun x k => (h x k).trans ((wire_val_eq _ _ _).trans (congrArg (fun g => Notions.Wire.val x g (out k)) (e x)))⟩

/-- Over full lists of coins, indistinguishability at S means the same in the working definitions and in the library's
`Notions`. -/
theorem ind_iff {Ω Ω' κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] {l : List Ω} {l' : List Ω'}
    (hl : Full l) (hl' : Full l') {X : Ω → Notions.Bits κ} {Y : Ω' → Notions.Bits κ} {S : Nat} :
    Indistinguishable (κ := κ) l X l' Y S ↔ Notions.Indistinguishable X Y S := by
  have close (A : Notions.Bits κ → Notions.Bits Unit) : Close (prob l fun ω => @Eq (Fin 2) (A (X ω) ()) 1)
      (prob l' fun ω => @Eq (Fin 2) (A (Y ω) ()) 1) S ↔
      |Notions.prob (fun ω => A (X ω) = 1) - Notions.prob fun ω => A (Y ω) = 1| ≤ 1 / (S : ℚ) := by
    rw [close_iff, prob_eq hl, prob_eq hl']
    simp only [unit_iff]
  exact ⟨fun h A hA => (close A).1 (h A (hasCircuit hA)), fun h A hA => (close A).2 (h A (hasCircuit_back hA))⟩

end ThreeXors.LPN
