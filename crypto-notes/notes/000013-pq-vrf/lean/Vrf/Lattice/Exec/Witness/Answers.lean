import Vrf.Lattice.Exec.Proof.Returns
/-! # The premises of the statements hold together: on the hash that returns zeros, no stream runs out -/
namespace Vrf.Lattice.Exec
open Common

/-- At each parameter set some served hash returns the bytes asked, its streams last, and all four algorithms return. -/
def Answers : Prop := ∀ P ∈ [cat1, cat3, cat5, tight], ∃ H g, Serves P H g ∧ (∀ x n, (H x n).size = n) ∧
  (∀ u ∈ Streams.uses P, ∀ x, Lasts (g x) u.1 u.2.1 u.2.2) ∧ (∀ seed, (expandSeed P H seed).isSome) ∧
  (∀ (k : Key P) x, (evaluate H k x).isSome) ∧ (∀ F pk x proof, (verify P H F pk x proof).isSome) ∧
  ∀ T rule (k : Key P) x rnd, (prove H T rule k x rnd).isSome

theorem answers : Answers := fun P hP => by
  have s : Serves P (fun _ n => ⟨.replicate n 0⟩) fun _ _ => 0 := fun x n i h => congrArg UInt8.toFin (Array.getElem_replicate _)
  have l : ∀ u ∈ Streams.uses P, Lasts (L := P.stream) (fun _ => 0) u.1 u.2.1 u.2.2 := fun u hu => by
    obtain ⟨h, l, -⟩ := (fits P hP).1 u hu
    rw [Lasts, take_tries _ (le_room h l), List.filter_eq_self.2]
    · simp only [List.length_map, List.length_range]; omega
    · simp [word, List.ofFn_const, Nat.ofDigits_replicate_zero, show 0 < u.2.1 by omega]
  obtain ⟨a, b, c, d⟩ := returns P hP _ _ s fun _ _ => Array.size_replicate
  refine ⟨_, _, s, fun _ _ => Array.size_replicate, fun u hu _ => l u hu, ?_⟩
  simp only [Streams.uses, List.forall_mem_cons] at l
  obtain ⟨-, -, l3, l6, l7, -, lt, -⟩ := l
  exact ⟨fun seed => a seed _ rfl ⟨fun _ _ => l3, l6, l7⟩ lt, b, fun F pk x π => c F pk x π ⟨fun _ _ => l3, l6, l7⟩, d⟩
end Vrf.Lattice.Exec
