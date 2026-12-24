import Shared.Complexity.WordRAM.Fast.Machine
import Shared.Complexity.WordRAM.Fast.Step
import Shared.Complexity.WordRAM.Random

/-!
# Random words on the word RAM

This file tests `Instr.draw`, `Program.outputLaw`, `Machine.HaltsWithin` and `Machine.OutputsLaw`. A step draws one uniform word,
independently of the others. The time bound holds for every stream, and the output law is exact, so its probabilities are
dyadic.
-/

noncomputable section

namespace Complexity.Sanity.WordRAMRandomness

open WordRAM Finset

variable {w t : ℕ} {p : Program} {M : Machine} {x r r' y : List ℕ}

/-- A draw is one uniform word. -/
theorem draw_is_uniform (w : ℕ) (x : List ℕ) :
    Program.outputLaw [.draw 0, .print 0] w x 2 = (unif (Fin (2 ^ w))).map fun u => [u.val] := by
  rw [Program.outputLaw, law_finCons]
  refine Law.bind_congr _ fun u => (congrArg law (funext fun ρ => ?_)).trans (law_const _)
  simp [Program.run, Instr.exec, Config.assign, Nat.mod_eq_of_lt u.isLt]

/-- The last bit of a draw is a fair coin. -/
theorem fair_coin (k : ℕ) (x : List ℕ) :
    Program.outputLaw [.draw 0, .const 1 1, .op .and 0 0 1, .print 0] (k + 1) x 4 = (unif (Fin 2)).map fun b => [b.val] := by
  have bit : (law fun u : Fin (2 ^ k * 2) => [u.val % 2]) = law fun b : Fin 2 => [b.val] :=
    (law_equiv finProdFinEquiv _).symm.trans ((law_congr fun u => by simp [Nat.mod_eq_of_lt u.2.isLt]).trans (law_snd _))
  rw [Program.outputLaw, law_finCons]
  refine .trans (Law.bind_congr _ fun u => (congrArg law (funext fun ρ => ?_)).trans (law_const [u.val % 2])) bit
  simp [Program.run, Instr.exec, Config.assign, Op.eval, Nat.mod_eq_of_lt u.isLt]

/-- Two draws are independent. -/
theorem draws_are_independent (w : ℕ) (x : List ℕ) : Program.outputLaw [.draw 0, .print 0, .draw 0, .print 0] w x 4 =
    ((unif (Fin (2 ^ w))).prod (unif (Fin (2 ^ w)))).map fun u => [u.1.val, u.2.val] := by
  rw [Program.outputLaw, law_finCons, unif_prod_unif, unif_map, law_prod]
  refine Law.bind_congr _ fun u => ?_
  rw [law_finCons]
  refine Law.bind_congr _ fun v => (congrArg law (funext fun ρ => ?_)).trans (law_const _)
  simp [Program.run, Instr.exec, Config.assign, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt]

/-- A run of `t` steps depends only on the first `t` words of the stream, modulo `2 ^ w`. -/
theorem run_stream_congr (h : ∀ i < t, r.getD i 0 % 2 ^ w = r'.getD i 0 % 2 ^ w) :
    (p.run w x r t).withStream [] = (p.run w x r' t).withStream [] := by
  suffices ∀ s ≤ t, ∃ k ≤ s, ∃ c : Config w, p.run w x r s = c.withStream (r.drop k) ∧ p.run w x r' s = c.withStream (r'.drop k) by
    obtain ⟨k, -, c, e, e'⟩ := this t le_rfl
    rw [e, e']
    rfl
  intro s le
  induction s with
  | zero => exact ⟨0, le_rfl, p.run w x [] 0, rfl, rfl⟩
  | succ s ih =>
    obtain ⟨k, hk, c, e, e'⟩ := ih (by omega)
    rw [Program.run_succ, Program.run_succ, e, e']
    simp only [Program.next, Config.withStream]
    rcases p[c.pc]? with _ | i
    · exact ⟨k, by omega, c, rfl, rfl⟩
    cases eq : i
    case draw d =>
      have same : BitVec.ofNat w (r'.getD k 0) = .ofNat w (r.getD k 0) := BitVec.eq_of_toNat_eq (h k (by omega)).symm
      refine ⟨k + 1, by omega, c.assign d (.ofNat w (r.getD k 0)), ?_, ?_⟩
      · simp [Instr.exec, Config.assign]
      · rw [← same]; simp [Instr.exec, Config.assign]
    all_goals exact ⟨k, by omega, i.exec x c, by rw [eq]; rfl, by rw [eq]; rfl⟩

/-- To halt on every stream is to halt on the streams that `outputLaw` draws. -/
theorem haltsWithin_iff : M.HaltsWithin x t ↔ ∀ u : Fin t → Fin (2 ^ M.wordLength x),
    M.program.length ≤ (M.program.run (M.wordLength x) x (List.ofFn fun i => (u i).val) t).pc := by
  refine ⟨fun h u => (h _).choose_spec.1, fun h r => ⟨_, ?_, rfl⟩⟩
  let u (i : Fin t) : Fin (2 ^ M.wordLength x) := ⟨r.getD i 0 % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have same := run_stream_congr (p := M.program) (w := M.wordLength x) (x := x) (r := List.ofFn fun i => (u i).val) (r' := r) (t := t)
    fun i hi => by simp [u, hi]
  exact (h u).trans_eq (congrArg Config.pc same :)

/-- The output law is certain exactly if the output is the same on every stream, the empty one included. -/
theorem outputsLaw_pure_iff : M.OutputsLaw x (.pure y) t ↔ ∀ r, M.program.Outputs (M.wordLength x) x r y t := by
  refine ⟨fun h r => ⟨(h.1 r).choose_spec.1, ?_⟩, fun h => ⟨fun r => ⟨y, h r⟩, (law_congr fun _ => (h _).2).trans (law_const y)⟩⟩
  let u (i : Fin t) : Fin (2 ^ M.wordLength x) := ⟨r.getD i 0 % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have mem : (M.program.run (M.wordLength x) x (List.ofFn fun i => (u i).val) t).output ∈ (Law.pure y).support :=
    h.2 ▸ mem_support_law.2 ⟨u, rfl⟩
  exact (congrArg Config.output (run_stream_congr (r' := List.ofFn fun i => (u i).val) fun i hi => by simp [u, hi])).trans
    (by simpa [Law.support_pure] using mem)

/-- Every probability is a multiple of `1 / 2 ^ (w t)`. -/
theorem probabilities_are_dyadic (p : Program) (w : ℕ) (x : List ℕ) (t : ℕ) (E : List ℕ → Prop) :
    ∃ k : ℕ, (p.outputLaw w x t).pr E = k / 2 ^ (w * t) :=
  ⟨_, by rw [Program.outputLaw, pr_law, pr_unif']; congr 1; simp [pow_mul]⟩

/-- No machine makes an event of probability exactly `1 / 3`. -/
theorem no_third {M : Machine} {μ : Law (List ℕ)} (h : M.OutputsLaw x μ t) (E : List ℕ → Prop) : μ.pr E ≠ 1 / 3 := fun third => by
  obtain ⟨k, eq⟩ := probabilities_are_dyadic M.program (M.wordLength x) x t E
  rw [h.2, third, div_eq_div_iff (by norm_num) (by positivity), one_mul] at eq
  have dvd : 3 ∣ 2 ^ (M.wordLength x * t) := ⟨k, by rw [Nat.mul_comm 3]; exact_mod_cast eq⟩
  exact absurd (Nat.prime_three.dvd_of_dvd_pow dvd) (by decide)

/-- The time bound is strict, not expected: drawing until the word is not zero halts within no fixed time. -/
theorem retry_not_haltsWithin (k : ℕ) : ¬ Machine.HaltsWithin ⟨[.draw 0, .jumpIfZero 0 0], k⟩ x t := fun h => by
  obtain ⟨y, halts, -⟩ := h []
  generalize Machine.wordLength _ x = w at halts
  have stays (t) : ∃ pc < 2, Program.run [.draw 0, .jumpIfZero 0 0] w x [] t = ⟨pc, fun _ => 0, fun _ => 0, [], []⟩ := by
    induction t with
    | zero => exact ⟨0, two_pos, rfl⟩
    | succ t ih =>
      obtain ⟨pc, lt, eq⟩ := ih
      rw [Program.run_succ, eq]
      interval_cases pc
      exacts [⟨1, one_lt_two, by simp [Program.next, Instr.exec, Config.assign]⟩, ⟨0, two_pos, by simp [Program.next, Instr.exec]⟩]
  obtain ⟨pc, lt, eq⟩ := stays t
  rw [eq] at halts
  exact absurd halts lt.not_ge

end Complexity.Sanity.WordRAMRandomness
