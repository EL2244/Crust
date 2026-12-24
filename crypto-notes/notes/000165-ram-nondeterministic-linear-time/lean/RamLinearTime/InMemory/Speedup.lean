import RamLinearTime.InMemory.OfLibrary

/-!
# The speedup for the machine of Definition 4.1

The tests apply to any machine that an automaton follows step by step. A program of the library's machine carries them out, and is then
compiled. It computes the length of the certificate from `t`, so it does not need to know where its input ends.
-/

namespace RamLinearTime.InMemory

open Complexity OfLibrary

/-- Without further arguments, `runOn` is `run`. -/
theorem runOn_nil (p : Program) (w : ℕ) (x : Input) (t : ℕ) : p.runOn w x [] [] t = p.run w x [] t := by
  rw [← Nat.zero_add t, run_add, Nat.zero_add]
  refine congrArg (step p)^[t] ?_
  simp only [Program.run, List.append_nil, Config.mk.injEq, true_and, and_true]
  funext r
  cases r <;> simp

open Classical OnLibrary in
/-- The computation of `M` without guesses. -/
noncomputable def follower (M : Machine) : Follower ⟨[], M.factor⟩ fun x t => M.after x [] t = .accept where
  automaton W x := (machine M.program W x fun _ => 0).automaton (W + 2)
  answer _ s := if M.program.getD (s % (M.program.length + 1)) .reject = .accept then 2 else 0
  size := M.program.length + (operands M.program).registers
  below _ _ := RegisterMachine.automaton_below (Nat.le_add_left ..)
  accepts x t := by
    rw [WordRAM.Machine.wordLength, x.scale_eq, line_nil]
    exact ⟨fun h => ite_eq_left h, fun h => by_contra fun ne => absurd ((ite_eq_right ne).symm.trans h) (by omega)⟩
  steps hW hx := machine_steps hW hx fun _ _ => ConstTime.const _ 0
  num_answer _ hs := (test_line hs (· = .accept)).ite (ConstTime.const _ 2) (ConstTime.const _ 0)

/-- One program carries out all the tests, whatever follows the certificate. -/
theorem exists_tester {M : WordRAM.Machine} {Accepts : Input → ℕ → Prop} (V : Verifier M Accepts) (C : ℕ) :
    ∃ (p : WordRAM.Program) (K : ℕ), ∀ (x : Input) (t u w : ℕ) (y rest : List ℕ), y.length = certificateLength C t →
      let z := x.length :: u :: t :: (x.entries ++ (y ++ rest))
      (WordRAM.scale z + 2) ^ K ≤ 2 ^ w → p.Outputs w z [] (verdict (V.Test x t y u)) (K * (y.length + (WordRAM.scale z).log2 + 1)) := by
  let α := {a : Input × ℕ × ℕ × List ℕ × List ℕ // a.2.2.2.1.length = certificateLength C a.2.1}
  let input (a : α) := a.1.1.length :: a.1.2.2.1 :: a.1.2.1 :: (a.1.1.entries ++ (a.1.2.2.2.1 ++ a.1.2.2.2.2))
  obtain ⟨hn, rest⟩ := (listed_input input fun a => a.1.2.2.2.1.length).uncons
  obtain ⟨hu, rest⟩ := rest.uncons
  obtain ⟨ht, rest⟩ := rest.uncons
  obtain ⟨hx, rest⟩ := rest.unappend hn
  have star := Computed.logStar (f := fun a : α => a.1.2.1) ht
  have hm : Computed input (fun a => a.1.2.2.2.1.length) fun a => (C * a.1.2.1 + logStar a.1.2.1 - 1) / logStar a.1.2.1 := by const_time
  obtain ⟨hy, -⟩ := rest.unappend (hm.congr fun q => q.1.2.trans certificateLength_eq)
  obtain ⟨p, K, h⟩ := (V.decided_test (x := (·.1.1)) (t := (·.1.2.1)) (y := (·.1.2.2.2.1)) (u := (·.1.2.2.1)) (input := input)
    hx ht hy hu fun _ => le_rfl).exists_program
  exact ⟨p, K, fun x t u w y rest length => h ⟨(x, t, u, y, rest), length⟩ w⟩

/-- Put `n`, `u` and `t` into the last three cells below `W = 2 ^ (k λ)`, and let the input have entries and a length below `2 ^ (j λ)`. -/
def loading (j k : ℕ) : List Instr :=
  [.op .or 6 1 1, .op .or 7 2 2, .const 9 1] ++ List.replicate j (.op .mul 9 9 4) ++ raising k ++
    [.op .sub 9 9 5, .const 8 3, .store 2 6, .op .sub 4 2 5, .store 4 7, .op .sub 4 4 5, .store 4 0, .op .or 0 9 9, .const 6 0, .const 7 0]

theorem getD_padded (x : Input) (y : List ℕ) {R : ℕ} (lt : x.length < R) (pad i : ℕ) :
    (x.entries ++ (y.map (· % R) ++ List.replicate pad 0)).getD i 0 = (x.entries ++ y).getD i 0 % R := by
  rcases Nat.lt_or_ge i x.entries.length with inside | beyond
  · simp [List.getElem?_append_left inside, inside, Nat.mod_eq_of_lt ((x.small _ (List.getElem_mem inside)).trans lt)]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right beyond]
    generalize i - x.entries.length = j
    rcases Nat.lt_or_ge j y.length with inside | beyond
    · simp [List.getElem?_append_left, inside]
    · rw [List.getElem?_append_right (by simpa using beyond), List.getElem?_eq_none beyond, List.getElem?_replicate]
      split_ifs <;> simp

theorem follows_loaded {j k ρ w V t u : ℕ} {x : Input} {y : List ℕ} {p : WordRAM.Program} (entry : ρ = j * (x.length.log2 + 1))
    (word : w = k * (x.length.log2 + 1)) (le : ρ ≤ w) (fits : 2 * w ≤ V) (room : x.length + y.length + 4 ≤ 2 ^ ρ) (small : t < 2 ^ ρ) :
    let z := x.length :: u % 2 ^ ρ :: t :: (x.entries ++ (y.map (· % 2 ^ ρ) ++ List.replicate (2 ^ ρ - (x.length + y.length + 4)) 0))
    let front := doubling ++ loading j k
    let c' := (compile false front p).runOn V x [t, u] y (j + k + 16 + (3 * (x.length.log2 + 1) + 1 + 1))
    Follows false z 3 ρ (p.run w z [] 0) c' ∧ c'.pc = front.length := by
  have two : 2 ≤ x.length := x.two_le
  have narrow : 2 ^ ρ ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos le
  have bits : x.length.log2 < w := (Nat.log2_lt (by omega)).2 (by omega)
  have double := double_le (show 0 < w by omega) fits
  have dvd : 2 ^ ρ ∣ 2 ^ V := pow_dvd_pow 2 (by omega)
  have value {n : ℕ} (lt : n ≤ 2 ^ w) : (BitVec.ofNat V n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have one : (1#V).toNat = 1 := value (by omega)
  have pred {a : BitVec V} {n : ℕ} (eq : a.toNat = n) (pos : 0 < n) : (a - 1#V).toNat = n - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), eq, one]
  have first := pred (value le_rfl) (by omega)
  have second := pred first (by omega)
  have third := pred second (by omega)
  have cut := pred (value narrow) (by omega)
  have three : (3 : BitVec w).toNat = 3 := Nat.mod_eq_of_lt (show 3 < 2 ^ w by omega)
  intro z front c'
  have loaded : c' = _ := iterate_front (n := x.length) (by simp [loading, raising, straight]) (by simp [loading, raising]; omega)
    (by omega) rfl (value (by simp; omega)) (by omega)
  rw [loaded]
  simp only [loading, raising, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_replicate (d := 1) (by omega),
    foldl_replicate (d := 9) (by omega)]
  simp only [Instr.exec, Config.assign, early, WordRAM.Program.run, Op.eval, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ofNat_two_pow_pow, ← word, ← entry, BitVec.one_mul, BitVec.or_self]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, fun i a eq => ?_, fun i a eq => ?_, rfl, fun _ => rfl⟩,
    by simp [front, doubling, loading, raising]; omega⟩
  · rw [show z.length = 2 ^ ρ - 1 by simp [z, Input.length] at room ⊢; omega, Nat.mod_eq_of_lt (by omega)]
    simpa using cut
  · simpa using value le_rfl
  · simpa using first
  · simp
  · simpa using one
  · simp
  · simp
  · rw [three]
    simpa using value (n := 3) (by omega)
  · simpa using cut
  · simp
  · have lt := a.isLt
    rw [BitVec.toNat_sub, three] at eq
    simp only [Function.update_apply, ← BitVec.toNat_inj, first, second, third, apply_ite BitVec.toNat, BitVec.toNat_ofNat,
      List.getD_cons_zero, List.getD_cons_succ]
    generalize a.toNat = a at lt eq
    rcases a with _ | _ | _ | a
    · rw [Nat.mod_eq_of_lt (by omega)] at eq
      rw [ite_eq_left (by omega), Nat.mod_mod_of_dvd _ dvd, Nat.mod_eq_of_lt (by omega)]
      exact (Nat.mod_eq_of_lt (show x.length < _ by omega)).symm
    · rw [Nat.mod_eq_of_lt (by omega)] at eq
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.mod_mod_of_dvd _ dvd]
      exact (Nat.mod_eq_of_lt ((Nat.mod_lt u (by omega)).trans_le narrow)).symm
    · rw [Nat.mod_eq_of_lt (by omega)] at eq
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.mod_mod_of_dvd _ dvd, Nat.mod_eq_of_lt small]
      exact (Nat.mod_eq_of_lt (small.trans_le narrow)).symm
    · rw [show 2 ^ w - 3 + (a + 1 + 1 + 1) = a + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at eq
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_mod_of_dvd _ dvd, eq]
      simp only [z, List.getD_cons_succ]
      rw [getD_padded x y (by omega)]
      exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ (by omega)).trans_le narrow)).symm
  · simp only [Function.update_apply, ← BitVec.toNat_inj, first, second, third]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      List.getD_eq_default _ _ (by rw [List.length_append]; change x.length + _ ≤ _; omega)]
    simp

/-- The machine that carries out the tests, on the remainders of `y` and `u` modulo `R = 2 ^ (j λ)`. -/
theorem exists_verifier {M : WordRAM.Machine} {Accepts : Input → ℕ → Prop} (V : Verifier M Accepts) (C j : ℕ) :
    ∃ (M' : Machine) (K : ℕ), (∀ r, .guess r ∉ M'.program) ∧ j ≤ M'.factor ∧ ∀ (x : Input) (t u : ℕ) (y : List ℕ),
      let R := 2 ^ (j * (x.length.log2 + 1))
      y.length = certificateLength C t → x.length + y.length + t + 4 ≤ R → ∀ s, K * (y.length + (x.length.log2 + 1)) ≤ s →
        M'.program.fetch (M'.program.runOn ((M'.factor + 1) * (x.length.log2 + 1)) x [t, u] y s) =
          if verdict (V.Test x t (y.map (· % R)) (u % R)) = [1] then .accept else .reject := by
  obtain ⟨p, K, tests⟩ := exists_tester V C
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = (j + 1) * (K + 1) := ⟨(j + 1) * (K + 1) - 1, Nat.sub_add_cancel (Nat.mul_pos j.succ_pos K.succ_pos)⟩
  refine ⟨⟨compile false (doubling ++ loading j (k + 1)) p, 2 * k + 1⟩, j + k + 24 + 4 * K * (j + 1),
    fun r => guess_not_mem (by simp [doubling, loading, raising]) _, by dsimp only; nlinarith, fun x t u y => ?_⟩
  intro R length room s late
  obtain ⟨l, hl⟩ : ∃ l, l = x.length.log2 + 1 := ⟨_, rfl⟩
  have narrow : j * l + 1 ≤ (j + 1) * l := by rw [Nat.add_one_mul]; omega
  have wide : (j + 1) * l * (K + 1) = (k + 1) * l := by rw [hk]; ring
  obtain ⟨follows, pc⟩ := follows_loaded (j := j) (k := k + 1) (V := (2 * k + 1 + 1) * (x.length.log2 + 1)) (t := t) (u := u) (x := x)
    (y := y) (p := p) rfl rfl (by rw [← hl, ← wide]; exact (Nat.le_of_succ_le narrow).trans (Nat.le_mul_of_pos_right _ K.succ_pos))
    (le_of_eq (by ring)) (by omega) (by omega)
  have scale : WordRAM.scale (x.length :: u % R :: t :: (x.entries ++ (y.map (· % R) ++ List.replicate (R - (x.length + y.length + 4)) 0)))
      ≤ R := by
    have entries : ∀ a ∈ x.entries, a < x.length := x.small
    have le (a : ℕ) : a % R ≤ R := (Nat.mod_lt _ (by omega)).le
    clear_value R
    refine WordRAM.scale_le_iff.2 ⟨by simp [Input.length] at room ⊢; omega, fun a mem => ?_⟩
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at mem
    rcases mem with rfl | rfl | rfl | mem | ⟨b, -, rfl⟩ | ⟨-, rfl⟩
    exacts [by omega, le _, by omega, (entries a mem).le.trans (by omega), le _, Nat.zero_le _]
  have out := tests x t (u % R) ((k + 1) * (x.length.log2 + 1)) (y.map (· % R)) (List.replicate (R - (x.length + y.length + 4)) 0)
    (by simpa using length) (by
    rw [← hl, ← wide]
    refine (Nat.pow_le_pow_left (show _ ≤ 2 ^ ((j + 1) * l) from le_trans ?_ (Nat.pow_le_pow_right Nat.two_pos narrow)) K).trans ?_
    · rw [pow_succ, hl]
      omega
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left _ K.le_succ))
  replace out := out.mono (Nat.mul_le_mul_left K (show _ ≤ y.length + (j + 1) * l by
    have := log2_le_of_le_two_pow scale
    rw [List.length_map, ← hl] at *
    omega))
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 * (K * (y.length + (j + 1) * l)) + 2 + (j + (k + 1) + 16 + (3 * l + 1 + 1)) ≤ s by
    rw [← hl] at late
    refine le_trans ?_ late
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨_, hl⟩
    ring_nf
    omega)
  have := follows.verdict (by positivity) (le_of_eq (by ring)) pc out (Nat.le_add_left _ v)
  rw [← this, ← Nat.add_assoc, hl]
  exact congrArg _ (Function.iterate_add_apply ..)

end InMemory

open InMemory in
/-- **Theorem 1.3 for the machine of Definition 4.1.** -/
theorem inMemorySpeedup : InMemorySpeedup := by
  intro M d _
  obtain ⟨V⟩ := (InMemory.follower M).nonempty_verifier
  obtain ⟨k, short⟩ := V.exists_power d
  obtain ⟨M', K, deterministic, wide, machine⟩ := exists_verifier V (V.C + 1) (2 ^ k + 2)
  refine ⟨M', V.C + 1, K * 5, deterministic, fun x t lower upper => ?_⟩
  intro m w after
  have two : 2 ≤ t := x.two_le.trans lower
  have long : (V.C + 1) * t ≤ m * logStar t := (certificateLength_le_iff two).1 le_rfl
  rw [Nat.add_one_mul] at long
  replace short := short x t m upper (certificateLength_le two)
  have word : 2 ^ ((2 ^ k + 2) * (x.length.log2 + 1)) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega))
  have room : x.length ^ 2 ^ k * 4 ≤ 2 ^ ((2 ^ k + 2) * (x.length.log2 + 1)) := by
    rw [add_mul, pow_add, pow_mul']
    exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_log2_self.le _) (Nat.pow_le_pow_right (n := 2) Nat.two_pos (show 2 ≤ _ by omega))
  replace machine := machine x t
  generalize 2 ^ ((2 ^ k + 2) * (x.length.log2 + 1)) = R, x.length ^ 2 ^ k = P at short word room machine
  have answers {y} (hy : y ∈ strings (2 ^ w) m) (u) :
      after y u = if verdict (V.Test x t (y.map (· % R)) (u % R)) = [1] then .accept else .reject := by
    refine machine u y hy.1 (by rw [hy.1]; omega) _ ?_
    have := log2_le_of_le_mul_logStar (n := x.length) (m := m) x.two_le lower (by omega)
    rw [hy.1, Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (by omega)
  have accepts {y} (hy : y ∈ strings (2 ^ w) m) (u) : after y u = .accept ↔ V.Test x t (y.map (· % R)) (u % R) := by
    rw [answers hy]
    by_cases h : V.Test x t (y.map (· % R)) (u % R) <;> simp [verdict, h]
  refine ⟨fun y hy u _ => ?_, fun accepted => ?_, fun ⟨y, hy, passes⟩ => ?_⟩
  · rw [answers hy]
    split_ifs <;> simp
  · obtain ⟨y, ⟨length, small⟩, passes⟩ := V.exists_certificate (x := x) (m := m) two (by omega) accepted
    have hy : y ∈ strings (2 ^ w) m := ⟨length, fun a mem => (small a mem).trans_le (by omega)⟩
    have same : y.map (· % R) = y := map_mod_of_lt fun a mem => (small a mem).trans (by omega)
    exact ⟨y, hy, fun u _ => (accepts hy u).2 (same.symm ▸ passes _)⟩
  · refine V.accepts_of_tests (y := y.map (· % R)) fun u lt => ?_
    simpa only [Nat.mod_eq_of_lt (show u < R by omega)] using (accepts hy u).1 (passes u (by omega))

end RamLinearTime
