import RamLinearTime.Programming.Within

/-! # Guess and check

A nondeterministic machine draws its guesses into an array, and then runs a deterministic algorithm on the input and that array. -/

namespace RamLinearTime

open Complexity.WordRAM

namespace Guess

/-- The string of `m` numbers less than `W` that is drawn from the stream `r`. -/
def drawn (W m : ℕ) (r : List ℕ) : List ℕ := (List.range m).map fun i => r.getD i 0 % W

theorem drawn_mem {W m : ℕ} (pos : 0 < W) (r : List ℕ) : drawn W m r ∈ strings W m :=
  ⟨by simp [drawn], List.forall_mem_map.2 fun _ _ => Nat.mod_lt _ pos⟩

/-- Every string can be drawn, if words are long enough. -/
theorem drawn_eq {W m W' : ℕ} {y : List ℕ} (mem : y ∈ strings W m) (le : W ≤ W') : drawn W m (y.map (· % W')) = y := by
  refine List.ext_getElem (by simp [drawn, mem.1]) fun i _ lt => ?_
  have small := mem.2 _ (List.getElem_mem lt)
  simp [drawn, lt, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (small.trans_le le)]

/-- Array 0 holds a string of `k n` guesses. -/
def stage (k : ℕ) : Stage (Input × List ℕ) where
  names := 1
  Holds q s := s.input = q.1.entries ∧ q.2 = (List.range (k * q.1.length)).map (s.arr 0)
  stable h input same := by rwa [input, (same 0 Nat.one_pos).2]

theorem list_join (k : ℕ) : (stage k).atHand.List fun q => join q.1.1.entries q.1.2 := by
  refine .join (Stage.list_input (S := stage k) (x := (·.1.entries)) And.left) ⟨fun _ => ⟨.const k * .length, ?_⟩,
    fun _ => Stage.num_comp (S := stage k) (f := fun q => q.1.2.getD q.2 0) fun hole => ⟨hole.lt (.const k * .length) * .get 0 hole, ?_⟩⟩
  · intro q s h
    simp [h.1, h.2]
  · intro q s h
    by_cases lt : hole.eval s < k * q.1.entries.length <;> simp [h.1, h.2, lt]

def command (c k : ℕ) : Cmd ℕ :=
  .for 0 (.const k * .length) (.draw 1 ((· * .length)^[c] (.const 1)) ;; .put 0 (.var 0) (.var 1))

theorem command_ends {c k B : ℕ} (x : Input) (r : List ℕ) (fits : x.length ^ c + k * x.length ≤ B) :
    (command c k).Ends B (.init x.entries r) fun s =>
      (stage k).Ready (x, drawn (x.length ^ c) (k * x.length) r) s ∧ s.time = k * x.length := by
  have power (s : State ℕ) (c : ℕ) : ((· * Expr.length)^[c] (.const 1)).eval s = s.input.length ^ c := by
    induction c with
    | zero => rfl
    | succ c ih => rw [Function.iterate_succ_apply', Expr.eval_mul, ih, Expr.eval, pow_succ]
  have small (u : ℕ) : u % x.length ^ c ≤ B :=
    (Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_of_lt x.two_le))).le.trans (Nat.le_of_add_right_le fits)
  refine .for (fun i s => s.input = x.entries ∧ s.output = [] ∧ s.stream = r.drop i ∧ s.time = i ∧
    s.arr = fun v j => if v = 0 ∧ j < i then r.getD j 0 % x.length ^ c else 0) (k * x.length) (by omega)
    (by simp [State.init]) (fun _ _ h => by simp [h.1]) ?_ ?_
  · rintro i - s ⟨input, output, stream, time, arrays⟩ counter
    simp only [Cmd.ends_seq, Cmd.ends_draw, Cmd.ends_put, power]
    simp [input, output, stream, time, arrays, counter, small, funext_iff]
    grind
  · rintro s ⟨input, output, -, time, arrays⟩
    exact ⟨⟨⟨input, List.map_congr_left (by simp +contextual [arrays])⟩, output,
      fun v (le : 1 ≤ v) => by simp [arrays, show v ≠ 0 by omega]⟩, time⟩

/-- A command that draws, with polynomial numbers and linear time, is a nondeterministic machine. -/
theorem exists_machine (c : Cmd ℕ) {B : ℕ → ℕ} (small : (polynomial fun n => n).Num B) (K : ℕ) : ∃ (M : Machine) (K' : ℕ), ∀ x : Input,
    B x.length ≤ 2 ^ M.wordLength x.entries ∧ ∀ r y,
      c.Ends (B x.length) (.init x.entries (r.map (· % 2 ^ M.wordLength x.entries))) (fun s => s.output = y ∧ s.time ≤ K * x.length) →
        M.program.Outputs (M.wordLength x.entries) x.entries r y (K' * x.length) := by
  obtain ⟨P, C, compiled⟩ := c.exists_program Function.injective_id
  obtain ⟨e, le⟩ := ((small.add (polynomial_self _)).pow C).add small
  refine ⟨⟨P, 2 * e⟩, C * (K + 1), fun x => ?_⟩
  have two : 2 ≤ x.length := x.two_le
  have words := (le x.length).trans (x.scale_eq ▸ Machine.pow_le_two_pow ⟨P, 2 * e⟩ x.entries le_rfl)
  refine ⟨Nat.le_of_add_left_le words, fun r y ends => ?_⟩
  obtain ⟨_, out, rfl⟩ := compiled (Q := (· = y)) (Nat.le_add_left_of_le two) (Nat.le_of_add_right_le words) (Nat.le_add_left ..)
    (fun a mem => Nat.le_add_left_of_le (x.small a mem).le) (ends.of_le (Nat.le_add_right ..))
  exact out.mono ((Nat.mul_le_mul_left C (by linarith)).trans (Nat.mul_assoc ..).ge)

/-- A bound on the scale of the input together with the guesses. -/
def size (c k n : ℕ) : ℕ := n + 1 + (n + (n ^ c + k * n))

/-- Guess, then check. -/
theorem exists_command {c k : ℕ} {R : Input → List ℕ → Prop}
    (h : Decided (fun q : Input × List ℕ => join q.1.entries q.2) (fun q => q.1.length) fun q => R q.1 q.2) :
    ∃ (cmd : Cmd ℕ) (e K : ℕ), ∀ (x : Input) r, cmd.Ends (x.length ^ c + k * x.length + (size c k x.length + 2) ^ e) (.init x.entries r)
      fun s => s.output = verdict (R x (drawn (x.length ^ c) (k * x.length) r)) ∧ s.time ≤ K * x.length := by
  obtain ⟨check, K, checks⟩ := h.exists_command (stage k) (list_join k)
  have := polynomial_self fun n : ℕ => n
  obtain ⟨e, small⟩ : (polynomial fun n => n).Num (size c k) := by unfold size; const_time
  refine ⟨command c k ;; check, K, k + K * (4 * e + 2), fun x r => Cmd.ends_seq.2 ?_⟩
  have two : 2 ≤ x.length := x.two_le
  have short : scale (join x.entries (drawn (x.length ^ c) (k * x.length) r)) ≤ size c k x.length :=
    (scale_cons_le ..).trans (Nat.add_le_add_left ((scale_append_le ..).trans
      (Nat.add_le_add x.scale_eq.le (scale_le_of_mem_strings (drawn_mem (Nat.pow_pos (by omega)) r)))) _)
  have bits := (log2_le_of_le_pow (n := x.length) (short.trans (small _))).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add x.length.log2_le_self (Nat.le_of_succ_le two)))
  refine (command_ends x r (Nat.le_add_right ..)).mono fun s ⟨ready, guessing⟩ => ?_
  refine ((checks ready).of_le (Nat.le_add_left_of_le (Nat.pow_le_pow_left (Nat.add_le_add_right short 2) K))).mono
    fun s' ⟨output, checking⟩ => ⟨output, checking.trans ?_⟩
  rw [guessing, Nat.add_mul k, Nat.mul_assoc, allowance]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left K (by linarith)) _

end Guess

open Guess in
/-- **A language with witnesses of `O(n)` words that are checked in time `O(n)` is in `NTIME(n)`.** -/
theorem mem_NTIME_of_decided {c k : ℕ} {R : Input → List ℕ → Prop}
    (h : Decided (fun q : Input × List ℕ => join q.1.entries q.2) (fun q => q.1.length) fun q => R q.1 q.2) :
    {x | ∃ r ∈ strings (x.length ^ c) (k * x.length), R x r} ∈ NTIME fun n => n := by
  obtain ⟨cmd, e, K, ends⟩ := Guess.exists_command (c := c) (k := k) h
  have := polynomial_self fun n : ℕ => n
  obtain ⟨M, K', compiled⟩ := Guess.exists_machine cmd (B := fun n => n ^ c + k * n + (size c k n + 2) ^ e) (by unfold size; const_time) K
  refine ⟨M, K', fun x => ?_⟩
  obtain ⟨words, compiled⟩ := compiled x
  have outputs (r) := compiled r _ (ends x _)
  refine ⟨fun r => ⟨_, outputs r⟩, fun ⟨y, string, good⟩ => ⟨y, ?_⟩, fun ⟨r, accepts⟩ => ?_⟩
  · simpa [drawn_eq string (W' := 2 ^ M.wordLength x.entries) (by omega), verdict, good] using outputs y
  · exact ⟨_, drawn_mem (Nat.pow_pos (Nat.zero_lt_of_lt x.two_le)) _, by simpa [verdict] using (outputs r).unique accepts⟩

end RamLinearTime
