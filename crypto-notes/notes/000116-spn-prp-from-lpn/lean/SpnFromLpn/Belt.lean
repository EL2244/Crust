import SpnFromLpn.Belt.Pipeline
import SpnFromLpn.Belt.Wiring
import SpnFromLpn.Feistel.Cheap

/-!
# The same round every time (Section 9.1)

The gates stand still and the data moves. The SPN is a circuit of keyed gates (`normal_form`), its S-boxes are laid out as a
pipeline for the round function (`layout_pipelined`), and a pipeline runs the Feistel network (`Pipelined.runs_network`). An
attacker could compute for itself whatever comes before and after the network.

The paper moves the registers one place in each round, and pairs registers that are far apart. Here they move eight places,
and the pairs are neighbors. Each gate then has its padding next to it, which makes the bit permutation easy to write down.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv Belt

variable {V W : Type} [Fintype V] [Fintype W] {k n R S S' : ℕ} {ε : ℝ} {Φ : KeyedCircuit (Register k ⊕ Register k)}

theorem Belt.card_block (b : ℕ) : Fintype.card (Fin b × Fin 4) = b * 4 := by simp

theorem Belt.cheap_rename (e : V ≃ W) : Cheap 0 (e.arrowCongr (.refl F2)) :=
  ⟨IsProj.hasCirc (f := fun (x : V → F2) w => x (e.symm w)) (by fun_prop),
    IsProj.hasCirc (f := fun (x : W → F2) v => x (e v)) (by fun_prop)⟩

theorem Belt.alwaysCheap_addKey (b : ℕ) : AlwaysCheap (b * 4) (addKey b) := fun _ h => by
  obtain ⟨k, rfl⟩ := mem_support_law.1 h
  exact card_block b ▸ cheap_addRight k

theorem Belt.alwaysCheap_rewire {b : ℕ} (L : Wiring b) : AlwaysCheap 0 (Law.pure (rewire L)) := fun _ h => by
  rw [Law.support_pure, Finset.mem_singleton] at h
  exact h ▸ cheap_rename L

/-- Security does not depend on the names of the wires. -/
theorem IsStrong.rename {c : KeyedCircuit V} (h : IsStrong (run c) S ε) (e : V ≃ W)
    (hS : S' * (7 * Fintype.card W + 1) ≤ S) : IsStrong (run (relabel e c)) S' ε := by
  have same : run (relabel e c) =
      (run c).map fun π => ((e.arrowCongr (.refl F2)).symm.trans π).trans (e.arrowCongr (.refl F2)) :=
    (run_relabel e.toEmbedding c).trans <| Law.map_congr _ fun π => Equiv.ext fun x => funext fun w =>
      (congrArg _ (e.apply_symm_apply w).symm).trans (onWires_apply e.toEmbedding π x (e.symm w))
  rw [same]
  exact h.between (cheap_rename e).symm (cheap_rename e)
    (hS.trans' (Nat.mul_le_mul_left _ (by rw [Fintype.card_congr e]; omega)))

/-- The SPN consists of `n` laps of the Feistel network, with cheap permutations before and after. -/
theorem Belt.contains_network (nonempty : Φ ≠ []) (valid : ∀ g ∈ Φ, g.Valid) (time : n * (8 * Φ.length + 1) + Φ.length ≤ R) :
    ∃ steps before after, IsLaps n steps ∧ (network Φ steps).length ≤ R * boxes Φ ∧
      AlwaysCheap (6 * (R * boxes Φ)) before ∧ AlwaysCheap (6 * (R * boxes Φ)) after ∧
      law (spn toffoli (belt Φ) R) = after * run (relabel (layout Φ).symm (network Φ steps)) * before := by
  obtain ⟨before, after, steps, laps, length, sorted⟩ := (layout_pipelined valid).runs_network time
  have once : boxes Φ ≤ R * boxes Φ := Nat.le_mul_of_pos_left _ (by have := List.length_pos_iff.2 nonempty; omega)
  have last := ((alwaysCheap_addKey _).mul (alwaysCheap_rewire (belt Φ ^ R))).mul (alwaysCheap_run after)
  refine ⟨steps, _, _, laps, by omega, (alwaysCheap_run before).mono (by omega), last.mono (by omega), ?_⟩
  rw [normal_form, show run (rounds (belt Φ) R) = _ from sorted, ← mul_assoc, ← mul_assoc]

/-- **The SPN runs the Feistel network** for twice as many laps as there are registers, and is as secure as that. -/
theorem belt_runs_network (nonempty : Φ ≠ []) (valid : ∀ g ∈ Φ, g.Valid) (rounds : (4 * boxes Φ) ^ 2 ≤ R) (large : R ≤ S) :
    ∃ steps : List (Step (8 * Φ.length + 1) (Register k)),
      IsLaps (2 * (8 * Φ.length + 1)) steps ∧ (network Φ steps).length ≤ S ^ 4 ∧
      ∀ ε, IsStrong (run (network Φ steps)) (S ^ 4) ε → StrongPRP (spn toffoli (belt Φ) R) S ε := by
  have places : 8 * Φ.length + 1 ≤ boxes Φ := Nat.le_mul_of_pos_right _ (Sum.elim id id (Φ.head nonempty).fst).1.pos
  have two : 2 ≤ boxes Φ := by have := List.length_pos_iff.2 nonempty; omega
  have wide : 32 * boxes Φ ≤ S := by linarith [Nat.mul_le_mul_right (boxes Φ) two]
  have gates : 32 * (R * boxes Φ) ≤ S * S := by linarith [Nat.mul_le_mul large wide]
  have square : 32 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have fourth : S * S ≤ S ^ 4 := (sq S).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨steps, before, after, laps, short, cheapBefore, cheapAfter, cipher⟩ :=
    contains_network (n := 2 * (8 * Φ.length + 1)) (R := R) nonempty valid
      (by linarith [Nat.mul_le_mul places places, Nat.le_mul_self (boxes Φ)])
  refine ⟨steps, laps, by omega, fun ε strong => ?_⟩
  have renamed : IsStrong (run (relabel (layout Φ).symm (network Φ steps))) (S * (S * S)) ε :=
    strong.rename _ ((Nat.mul_le_mul_left _ (show _ ≤ S by rw [card_block]; omega)).trans_eq (by ring))
  change IsStrong (law (spn toffoli (belt Φ) R)) S ε
  rw [cipher]
  exact renamed.mul_mul cheapAfter cheapBefore (Nat.mul_le_mul_left _ (by rw [card_block]; omega))

end SpnFromLpn
