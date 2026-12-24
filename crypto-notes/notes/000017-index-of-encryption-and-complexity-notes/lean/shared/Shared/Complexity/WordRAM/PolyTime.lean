import Shared.Complexity.WordRAM.Simulation
import Shared.Complexity.WordRAM.Fast.Turing
import Shared.Complexity.WordRAM.Fast.Machine
import Shared.Complexity.PolyTime.Bridge

/-! # Polynomial time is the same on the word RAM and on Turing machines -/

noncomputable section

namespace Complexity.WordRAM

theorem scale_bits (x : List Bool) : scale (x.map Bool.toNat) = x.length :=
  le_antisymm (scale_le_iff.2 ⟨by simp, List.forall_mem_map.2 fun b mem => b.toNat_le.trans (List.length_pos_of_mem mem)⟩)
    (by simpa using length_le_scale (x.map Bool.toNat))

/-- A function on bit strings is computable in polynomial time by a Turing machine exactly if it is by a word RAM, which gets
one bit in each word. -/
theorem polyTime_iff_machine {f : List Bool → List Bool} :
    PolyTime f ↔ ∃ (M : Machine) (c : ℕ), ∀ x, M.Outputs (x.map Bool.toNat) ((f x).map Bool.toNat) ((x.length + 2) ^ c) := by
  have bits (x : List Bool) : x = (x.map Bool.toNat).map fun n => decide (n = 1) := by
    rw [List.map_map]
    exact (List.map_id x).symm.trans (List.map_congr_left fun b _ => by cases b <;> rfl)
  constructor
  · intro h
    obtain ⟨N, c, outputs⟩ := polyTime_iff_outputs.1 h
    have reads (n : ℕ) : n ≤ (n + 2) ^ (c + 1) := (Nat.le_add_right ..).trans (Nat.le_self_pow c.add_one_ne_zero _)
    have more (n : ℕ) : (n + 2) ^ c ≤ (n + 2) ^ (c + 1) := Nat.pow_le_pow_right (by omega) c.le_succ
    have length : Fast (fun l : List ℕ => (l.length + 2) ^ (c + 1)) fun l => l.length := .length .self fun _ => reads _
    have input : Fast (fun l : List ℕ => (l.length + 2) ^ (c + 1)) fun l => l.map fun n => decide (n = 1) :=
      .map .self (by fast) fun _ => reads _
    have run (l : List ℕ) : N.Outputs (l.map fun n => decide (n = 1)) (f (l.map fun n => decide (n = 1))) ((l.length + 2) ^ c) := by
      simpa using outputs (l.map fun n => decide (n = 1))
    have whole : Fast (fun l : List ℕ => (l.length + 2) ^ (c + 1)) fun l => (f (l.map fun n => decide (n = 1))).map fun b => b.toNat :=
      .map (Fast.turing input ((length.addNat (.const 2)).powConst c) (fun l => (List.length_map _).trans_le (reads l.length))
        (fun _ => more _) run) (by fast)
        fun l => (run l).length_le.trans (more _)
    obtain ⟨M, d, hM⟩ := Fast.exists_machine (input := fun l => l) whole (fun _ => reads _)
      (fun l => by simpa using (run l).length_le.trans (more _))
      ⟨c + 1, fun l => Nat.pow_le_pow_left (Nat.add_le_add_right (length_le_scale l) 2) _⟩
    refine ⟨M, c + 1 + 1 + d, fun x => ?_⟩
    have out := hM (x.map Bool.toNat)
    rw [← bits, scale_bits, List.length_map] at out
    exact Program.Outputs.mono out (budget_le_pow (by omega) le_rfl d)
  · rintro ⟨M, c, outputs⟩
    have length : PTime enc fun x : List Bool => x.length := PTime.self.length
    have digit : PTime enc fun x : List Bool => 2 ^ (x.length.log2 + 1) :=
      ((PTime.const 2).powNat length.log2 (length.pbound.two_pow_of_le_log 1 (by simp))).mulNat (.const 2)
    have run := M.program.ptime_output (e := enc) (w := fun x : List Bool => M.wordLength (x.map Bool.toNat))
      (x := fun x => x.map Bool.toNat) (r := fun _ => [])
      ((digit.powConst (M.factor + 1)).congr fun x => by rw [Machine.wordLength, scale_bits, pow_mul'])
      (show PTime enc fun x : List Bool => x.map fun b => cond b 1 0 by ptime) .nil ((length.addNat (.const 2)).powConst c)
    obtain ⟨g, hg, eq⟩ : ∃ g : List Bool → List ℕ, PTime enc g ∧ ∀ x, g x = (f x).map Bool.toNat := ⟨_, run, fun x => (outputs x).2⟩
    exact (PTime.congr (show PTime enc fun x => (g x).map fun n => decide (n = 1) by ptime) fun x => eq x ▸ bits _).polyTime

end Complexity.WordRAM
