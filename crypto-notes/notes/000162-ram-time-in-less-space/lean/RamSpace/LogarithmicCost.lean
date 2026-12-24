import RamSpace.Hierarchy
import RamSpace.LogarithmicCost.Interpreter
import RamSpace.Programs
import RamSpace.Programs.Output
import RamSpace.Trials
import Shared.Complexity.WordRAM.Compile

/-!
# Section 7.3: RAMs with logarithmic cost

The paper reduces long addresses modulo a prime. Here a word RAM looks them up in a trie instead, and the same trie
holds the long numbers: a number is its node (`LogarithmicCost.Trie`). Then time `t` becomes time `O(t)` with words of `O(log t)`
bits. The trial `L` runs this word RAM for `O(2 ^ L)` steps, with words that are long enough for `2 ^ L` instructions.
-/

namespace RamSpace.LogarithmicCost

open Complexity Context

variable {p : List Instruction}

/-- The translation into a textbook program, which draws `2 ^ L` and has words of `O(L)` bits. It prints whether `p` halts
within `2 ^ L` instructions with the answer `b`. -/
theorem exists_program (p : List Instruction) (b : Bool) : ∃ (q : WordRAM.Program) (C D : ℕ), 0 < D ∧
    ∀ (x : List Bool) (L m : ℕ), x.length + 2 ≤ 2 ^ L → 0 < m →
      let c := (step p x)^[2 ^ L] start
      q.Outputs (D * L) (x.map Bool.toNat) (.replicate m (2 ^ L)) [(decide (p.length ≤ c.pc ∧ b = decide (0 < c.X 0))).toNat]
        (C * (2 ^ L + slowdown p * c.time + 1)) := by
  obtain ⟨ν, inj⟩ := Countable.exists_injective_nat Name
  obtain ⟨q, C, compiled⟩ := (simulator p b).exists_program inj
  refine ⟨q, C, (slowdown p + 1) * 6 * C + 2, Nat.succ_pos _, fun x L m enough pos => ?_⟩
  have fits : 2 ^ L < 2 ^ (((slowdown p + 1) * 6 * C + 2) * L) := Nat.pow_lt_pow_right one_lt_two <| by
    have : L ≠ 0 := by rintro rfl; omega
    rw [Nat.add_mul]
    omega
  -- The numbers that the simulator stores are below a fixed power of `2 ^ L`.
  have room (k n T : ℕ) (two : 2 ≤ n) (time : T ≤ n * (1 + 2 * (k + n))) : 2 * (n + k * T) + 4 ≤ n ^ ((k + 1) * 6) := by
    have constant : k + n ≤ n ^ (k + 1) := by rw [pow_succ]; nlinarith [Nat.lt_pow_self (n := k) (show 1 < n from two)]
    rw [pow_mul]
    generalize n ^ (k + 1) = a at constant
    have cube : 4 * a ≤ a ^ 3 := pow_succ a 2 ▸ Nat.mul_le_mul_right a (Nat.pow_le_pow_left (show 2 ≤ a by omega) 2)
    calc 2 * (n + k * T) + 4 ≤ 2 * (a + a * (a * (3 * a))) + 4 := by
          gcongr
          exacts [by omega, by omega, time.trans (Nat.mul_le_mul (by omega) (by omega))]
      _ = 6 * a ^ 3 + (2 * a + 4) := by ring
      _ ≤ 8 * a ^ 3 := by omega
      _ ≤ a ^ 3 * a ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have large := room _ _ _ (show 2 ≤ 2 ^ L by omega) (time_le (p := p) (x := x) _).2
  obtain ⟨_, outputs, rfl⟩ := compiled (B := (2 ^ L) ^ ((slowdown p + 1) * 6)) (w := ((slowdown p + 1) * 6 * C + 2) * L)
    (r := .replicate m (2 ^ L)) (Q := (· = _)) (by omega)
    (by rw [← pow_mul, ← pow_mul, mul_comm]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right L (Nat.le_add_right ..)))
    ((List.length_map _).trans_le (by omega)) (List.forall_mem_map.2 fun b _ => b.toNat_le.trans (by omega))
    (simulator_ends b x (by cases m; exacts [(nomatch pos), Nat.mod_eq_of_lt fits]) rfl large)
  exact outputs

open Classical in
/-- **Theorem 7.1**, for logarithmic cost. -/
theorem simulation : Simulation := by
  intro p K t long decides
  choose q C D pos outputs using exists_program p
  let T (b L) := (C b + 1) * (slowdown p + 3) * (2 ^ L - 1)
  have steps (b L) {n} (enough : n + 2 ≤ 2 ^ L) : 0 < T b L := Nat.mul_pos (by positivity) (by omega)
  refine mem_DSPACE_of_trials long (fun b x L => ∃ y, y.getLast? = some 1 ∧
    (q b).Outputs (D b * L) (x.map Bool.toNat) (.replicate (T b L) (2 ^ L)) y (T b L)) ?_ ?_ ?_
  · rintro b x L enough ⟨y, last, run⟩
    obtain rfl := run.unique (outputs b x L _ enough (steps b L enough))
    obtain ⟨halted, answer⟩ : _ ∧ _ := by simpa using last
    exact answer.trans (decides.answer halted).2
  · intro x L enough
    have halted := decides.halted (x := x) (n := 2 ^ L) (by omega)
    obtain ⟨time, answer⟩ := decides.answer halted
    have run := outputs (decide (x ∈ K)) x L _ ((Nat.add_le_add_right (long _) 2).trans enough) (steps (decide (x ∈ K)) L enough)
    refine ⟨_, by simp [halted, answer], run.mono ?_⟩
    obtain ⟨u, hu⟩ : ∃ u, 2 ^ L = u + 2 := Nat.exists_eq_add_of_le' (by omega)
    have := Nat.mul_le_mul_left (slowdown p) (time.trans (show t x.length ≤ u + 1 by omega))
    simp only [T, mul_assoc]
    refine Nat.mul_le_mul (Nat.le_succ _) ?_
    rw [show 2 ^ L - 1 = u + 1 by omega, Nat.add_mul]
    omega
  · intro b ι Γ x L hx hL fits enough room
    let drawn : Formula := ⟨fun {w} _ _ => .ofNat w (2 ^ (w / D b)), fun _ _ _ _ _ hw fits _ _ =>
      hw.wordOfNat fits ((hw.div (.const _)).two_pow (fits.of_le fun _ => Nat.div_le_self ..))⟩
    obtain ⟨pc, -, last⟩ := (textbookScript (q b) .bitwise drawn).computes_run (w := fun i => D b * L i) (n := fun i => T b (L i))
      hx (by space) (by space) (by unfold T; space)
      (fun i => Nat.mul_pos (pos b) (Nat.pos_of_ne_zero fun zero => by have := zero ▸ enough i; omega))
      ((room 0 ((C b + 1) * (slowdown p + 3) * D b)).of_le fun i => by
        rw [max_eq_left (steps b _ (enough i)), zero_add, mul_assoc _ (D b)]
        exact spaceBound_mul_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) ..)
    refine (last.and ((Computes.const (textbookScript (q b) .bitwise drawn).code.length).le pc)).congr fun i => ?_
    have same {y} := outputs_iff (q b) .bitwise (drawn := drawn) (w := D b * L i) (t := T b (L i)) (x := x i)
      (r := .replicate (T b (L i)) (2 ^ L i)) (y := y) fun j lt _ => by simp [drawn, lt, Nat.mul_div_cancel_left _ (pos b)]
    simp only [InputFormat.words] at same
    simp only [same]
    exact ⟨fun ⟨_, last, halted, eq⟩ => ⟨eq ▸ last, halted⟩, fun ⟨last, halted⟩ => ⟨_, last, halted, rfl⟩⟩

/-- **Its corollary**, for logarithmic cost. -/
theorem lower_bound : LowerBound :=
  ⟨diagonal, diagonal_mem, fun p _ _ => not_decides_diagonal
    (fun _ _ _ h le x => (h x).imp fun _ run => ⟨run.1, run.2.1.trans (le _), run.2.2⟩) (simulation p)⟩

end RamSpace.LogarithmicCost
