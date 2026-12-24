import Vrf.Hash.Lottery.Proof.Honest
import Vrf.Hash.Lottery.Statement.Broken
/-! # The small lotteries -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook Vrf.Hash.Bias Function Terms
theorem search_one (T : Terms) (u) : T.search u 1 0 0 = if u < T.power 0 then 1 else 0 := by simp [Terms.search]
theorem search_two (T : Terms) (u) : ∃ z, 2 ≤ z ∧ T.search u 2 0 0 = if u < T.power 1 then z else if u < T.power 0 then 1 else 0 :=
  ⟨if u < T.power 1 * T.power 0 / 2 ^ 256 then 3 else 2, by split <;> omega, by simp [Terms.search]⟩
theorem gap_one (y : Node) : (small 1 half).gap y = if bit y then 0 else 1 := by
  have := val_lt y
  have p : (small 1 half).power 0 = 2 ^ 255 := by decide +kernel
  rw [Terms.gap, show (small 1 half).bits = 1 by decide, search_one, p]
  simp only [bit, nib, Fin.le_def, decide_eq_true_eq]
  split_ifs <;> first | rfl | (simp at *; omega)
theorem gap_two (y : Node) : ((small 2 half).gap y = 0 ↔ 8 ≤ nib y) ∧ ((small 2 half).gap y = 1 ↔ 4 ≤ nib y ∧ nib y < 8) := by
  have := val_lt y
  have p : (small 2 half).power 0 = 2 ^ 255 := by decide +kernel
  have p' : (small 2 half).power 1 = 2 ^ 254 := by decide +kernel
  obtain ⟨z, hz, e⟩ := search_two (small 2 half) (val y)
  rw [Terms.gap, show (small 2 half).bits = 2 by decide, e, p, p']
  simp only [nib, Fin.le_def, Fin.lt_def]
  split_ifs <;> simp <;> omega
theorem gap_quarter (y : Node) : ((small 2 quarter).gap y = 0 ↔ 12 ≤ nib y) ∧ ((small 2 quarter).gap y = 1 ↔ 9 ≤ nib y ∧ nib y < 12) := by
  have := val_lt y
  have p : (small 2 quarter).power 0 = 12 * 2 ^ 252 := by decide +kernel
  have p' : (small 2 quarter).power 1 = 9 * 2 ^ 252 := by decide +kernel
  obtain ⟨z, hz, e⟩ := search_two (small 2 quarter) (val y)
  rw [Terms.gap, show (small 2 quarter).bits = 2 by decide, e, p, p']
  simp only [nib, Fin.le_def, Fin.lt_def]
  split_ifs <;> simp <;> omega
variable {cap : Rate} {i : 0 < cap.num ∧ cap.num < cap.den} {skip : State → ℕ} {value : State → Node}
theorem run_one : ((small 1 cap (by decide) i).runI skip value 2 ⟨0, 0⟩).find? (·.slot = 1) ≠ none ↔
    skip ⟨1, if skip ⟨0, 0⟩ = 0 then 1 else 0⟩ = 0 := by
  have n (g) : (small 1 cap (by decide) i).next ⟨0, 0⟩ g = ⟨1, if g = 0 then 1 else 0⟩ := by
    rcases g with _ | g <;> simp [next, lands, small]
  have k (n g) : ¬ ((small 1 cap (by decide) i).next ⟨1, n⟩ g).slot < 2 := by have := (small 1 cap (by decide) i).lt_next ⟨1, n⟩ g; simp at *; omega
  rw [runI_eq, n, runI_eq, runI_eq, if_neg (k _ _)]
  by_cases a : skip ⟨0, 0⟩ = 0 <;> simp [lands, small, a]
theorem run_two : ((small 2 cap (by decide) i).runI skip value 2 ⟨0, 0⟩).find? (·.slot = 1) ≠ none ↔
    skip ⟨0, 0⟩ = 1 ∨ skip ⟨0, 0⟩ = 0 ∧ skip ⟨1, 1⟩ = 0 := by
  have k (n g) : ¬ ((small 2 cap (by decide) i).next ⟨1, n⟩ g).slot < 2 := by have := (small 2 cap (by decide) i).lt_next ⟨1, n⟩ g; simp at *; omega
  rw [runI_eq]
  rcases e : skip ⟨0, 0⟩ with _ | _ | g
  · rw [show (small 2 cap (by decide) i).next ⟨0, 0⟩ 0 = ⟨1, 1⟩ by simp [next, lands, small], runI_eq, runI_eq, if_neg (k _ _)]
    simp [lands, small]
  · simp [lands, small]
  · rw [show (small 2 cap (by decide) i).next ⟨0, 0⟩ (g + 1 + 1) = ⟨2, 0⟩ by simp [next, lands, small, start], runI_eq]
    simp [lands, small]
theorem run_zero : ((small 2 cap (by decide) i).runI skip value 1 ⟨0, 0⟩).find? (·.slot = 0) ≠ none ↔ skip ⟨0, 0⟩ = 0 := by
  have := (small 2 cap (by decide) i).lt_next ⟨0, 0⟩ (skip ⟨0, 0⟩)
  rw [runI_eq, runI_eq, if_neg (show ¬ ((small 2 cap (by decide) i).next _ _).slot < 1 by simp at *; omega)]
  rcases e : skip ⟨0, 0⟩ with _ | _ | g <;> simp [lands, small]
/-- At the cap every candidate wins. -/
theorem Terms.claim_cap (T : Terms) (g : Fn) (seed pk a β t) : T.claim (M := Id) g seed pk a β t T.cap ≠ none ↔
    T.candidate (M := Id) (T.outputs (M := Id) g seed pk) a β t ≠ none := by
  refine Option.ne_none_iff_exists'.trans (Iff.trans ?_ Option.ne_none_iff_exists'.symm)
  refine ⟨fun ⟨⟨_, _⟩, h⟩ => let ⟨_, _, _, h, _⟩ := (T.claim_iff g).1 h; ⟨_, h⟩, fun ⟨⟨u, n, y⟩, h⟩ => ?_⟩
  cases (T.candidate_iff.1 h).1
  refine ⟨(y, _), (T.claim_iff g).2 ⟨by simp [allows], ?_, n, h, rfl⟩⟩
  have := val_lt y; have := Nat.mul_pos T.inside.1 T.cap.ok.2.1
  rw [admits, decide_eq_true_iff, Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (val_lt y) this
/-- In the ideal lottery slot 1 is a candidate half of the time. -/
theorem ideal_half (E : ℕ) (h : E ∣ 2) : mean (small E half h).lottery (fun L => ind (∃ y n, ⟨1, n, y⟩ ∈ L)) = .ofReal (1 / 2) := by
  have p : (small E half h).cap.real = 1 / 2 := by simp [small, half, Rate.real]
  have q : (small E half h).q = 1 / 2 := by rw [Terms.q, p]; norm_num
  have l : (small E half h).lottery = (small E half h).trial.bind fun a => (small E half h).trial.map fun b => (small E half h).pick 0 0 [a, b] := by
    rw [lottery, trials, show (small E half h).slots / (small E half h).window = 1 by simp [small], show (small E half h).window = 2 from rfl]
    simp [List.replicate, PMF.monad_map_eq_map, PMF.map_bind, bind, pure, PMF.pure_map]
    rfl
  have v (a b) : (∃ y n, ⟨1, n, y⟩ ∈ (small E half h).pick 0 0 [a, b]) ↔ b ≠ none := by
    cases a <;> cases b <;> simp [pick, small]
  simp only [l, Common.mean_bind, Common.mean_map, v, Common.mean_const]
  rw [mean_trial, p]; simp
end Vrf.Hash.Lottery
