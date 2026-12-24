import SatTimeSpace.Programs.OtherExamples
import Shared.LinearAlgebra.GrowthTactic
/-!
# A Turing machine that counts, and jumps to what it has counted
-/
namespace SatTimeSpace.Programs
open TM

/-! ## Numbers on a tape -/

/-- A tape that holds a number in binary. -/
noncomputable def numberTape (n : ℕ) : ℕ →₀ Fin (0 + 2) :=
  .onFinset (Finset.range n) (fun i => if n.testBit i then 1 else 0) fun i h =>
    Finset.mem_range.2 <| i.lt_two_pow_self.trans_le <| Nat.ge_two_pow_of_testBit <| by
      by_contra zero
      simp [zero] at h

theorem numberTape_apply (n i : ℕ) : numberTape n i = if n.testBit i then 1 else 0 := rfl

theorem numberTape_zero : numberTape 0 = 0 := by ext i; simp [numberTape_apply]

/-- As an address, it is that number. -/
theorem numberTape_address (n : ℕ) :
    (∑ i ∈ (numberTape n).support, if (numberTape n i : ℕ) = 1 then 2 ^ i else 0) = n := by
  have near : (numberTape n).support ⊆ Finset.range n := Finsupp.support_onFinset_subset
  rw [Finset.sum_subset near fun i _ blank => by simp [Finsupp.notMem_support_iff.1 blank]]
  trans ∑ i ∈ Finset.range n, (n.testBit i).toNat * 2 ^ i
  · exact Finset.sum_congr rfl fun i _ => by cases h : n.testBit i <;> simp [numberTape_apply, h]
  · rw [sum_digits, Nat.ofBits_testBit, Nat.mod_eq_of_lt n.lt_two_pow_self]

theorem numberTape_card {n s : ℕ} (short : n < 2 ^ s) : (numberTape n).support.card ≤ s := by
  refine (Finset.card_le_card (t := Finset.range s) fun i mem => ?_).trans (by simp)
  by_contra far
  exact Finsupp.mem_support_iff.1 mem <| by
    rw [numberTape_apply, Nat.testBit_lt_two_pow
      (short.trans_le (Nat.pow_le_pow_right two_pos (by simpa using far)))]
    rfl

theorem numberTape_digit (p v : ℕ) (b : Bool) :
    numberTape (2 ^ p * Nat.bit b v) p = if b then 1 else 0 := by
  simp [numberTape_apply, Nat.testBit_two_pow_mul]

theorem numberTape_update (p v : ℕ) (b b' : Bool) :
    (numberTape (2 ^ p * Nat.bit b v)).update p (if b' then 1 else 0) =
      numberTape (2 ^ p * Nat.bit b' v) := by
  ext i
  rcases eq_or_ne i p with rfl | other
  · simp [numberTape_digit]
  · rw [Finsupp.coe_update, Function.update_of_ne other]
    rcases lt_or_gt_of_ne other with low | high
    · simp [numberTape_apply, Nat.testBit_two_pow_mul, low.not_ge]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt high
      simp [numberTape_apply, Nat.testBit_two_pow_mul, add_assoc, Nat.testBit_bit_succ]

/-! ## The machine -/

/-- Tape 0 holds i, tape 1 holds 2 i, and tape 2 stays blank, so that a jump to it is a jump to cell 0.
In the states 0 to 3 the bits number 2 i and i are read and compared, and state 4 adds 1 to i. -/
abbrev doubler : TM.Machine where
  states := 5
  symbols := 0
  tapes := 3
  start := 0
  action
    | 0, _, seen => ⟨.inl 1, fun k => seen k, .jump 1, ![.stay, .right, .stay]⟩
    | 1, none, seen => ⟨.inr true, fun k => seen k, .stay, fun _ => .stay⟩
    | 1, some bit, seen => ⟨.inl (if bit then 3 else 2), fun k => seen k, .jump 0, fun _ => .stay⟩
    | 4, _, seen =>
      if seen 0 = 1 then ⟨.inl 4, fun _ => some 0, .stay, ![.right, .right, .stay]⟩
      else ⟨.inl 0, ![some 1, some 1, some 0], .stay, ![.jump 2, .jump 2, .stay]⟩
    | q, bit, seen =>
      ⟨if bit = some (decide (q = 3)) then .inl 4 else .inr false, fun k => seen k, .stay, fun _ => .stay⟩

/-- The state, the input head, the number on tape 0, and the heads on the tapes 0 and 1. -/
noncomputable def holding (q : Fin 5 ⊕ Bool) (head i p p' : ℕ) : Config doubler :=
  ⟨q, head, ![numberTape i, numberTape (2 * i), 0], ![p, p', 0]⟩

variable {x : List Bool} {head i p v s t : ℕ}

theorem step_zero (inside : head ≤ x.length) : step doubler x (holding (.inl 0) head i 0 0) =
    holding (.inl 1) (min (2 * i) x.length) i 0 1 := by
  simp only [step, holding, Config.target]
  congr 1
  · exact congrArg (min · _) (numberTape_address _)
  all_goals funext k; fin_cases k <;> simp [Config.target]

theorem step_end : step doubler x (holding (.inl 1) x.length i 0 1) =
    holding (.inr true) x.length i 0 1 := by
  simp only [step, holding, Config.target, List.getElem?_length]
  congr 1
  · simp
  all_goals funext k; fin_cases k <;> simp [Config.target]

theorem step_one (inside : 2 * i < x.length) : step doubler x (holding (.inl 1) (2 * i) i 0 1) =
    holding (.inl (if x[2 * i] then 3 else 2)) i i 0 1 := by
  simp only [step, holding, Config.target, List.getElem?_eq_getElem inside]
  congr 1
  · exact (congrArg (min · _) (numberTape_address i)).trans (min_eq_left (by omega))
  all_goals funext k; fin_cases k <;> simp [Config.target]

theorem step_compare (inside : i < x.length) (b : Bool) :
    step doubler x (holding (.inl (if b then 3 else 2)) i i 0 1) =
      holding (if x[i] = b then .inl 4 else .inr false) i i 0 1 := by
  cases b <;> simp only [step, holding, Config.target, List.getElem?_eq_getElem inside]
  all_goals
    congr 1
    · simp
    · simp [inside.le]
    all_goals funext k; fin_cases k <;> simp [Config.target]

theorem step_carry (inside : head ≤ x.length) :
    step doubler x (holding (.inl 4) head (2 ^ p * Nat.bit true v) p (p + 1)) =
      holding (.inl 4) head (2 ^ p * Nat.bit false v) (p + 1) (p + 1 + 1) := by
  have first := numberTape_update p v true false
  have second := numberTape_update (p + 1) v true false
  simp only [step, holding, Config.target, ← mul_assoc, ← pow_succ', Matrix.cons_val_zero,
    numberTape_digit, ite_true]
  congr 1
  · simp [inside]
  all_goals funext k; fin_cases k <;> simp_all [Config.target]

theorem step_set (inside : head ≤ x.length) :
    step doubler x (holding (.inl 4) head (2 ^ p * Nat.bit false v) p (p + 1)) =
      holding (.inl 0) head (2 ^ p * Nat.bit true v) 0 0 := by
  have first := numberTape_update p v false true
  have second := numberTape_update (p + 1) v false true
  simp only [step, holding, Config.target, ← mul_assoc, ← pow_succ', Matrix.cons_val_zero,
    numberTape_digit]
  congr 1
  · simp [inside]
  all_goals funext k; fin_cases k <;> simp_all [Config.target]

/-! ## Its runs -/

/-- The run is at the configuration `C` after `t` steps, and has kept to space `s`. -/
def RunsTo (x : List Bool) (s t : ℕ) (C : Config doubler) : Prop :=
  run doubler x t = C ∧ ∀ t' ≤ t, (run doubler x t').InSpace s

theorem RunsTo.next {C : Config doubler} {q : Fin 5 ⊕ Bool} {p' : ℕ} (h : RunsTo x s t C)
    (leads : step doubler x C = holding q head i p p') (short : 2 * i < 2 ^ s) (hp : p ≤ s)
    (hp' : p' ≤ s) : RunsTo x s (t + 1) (holding q head i p p') := by
  have now : run doubler x (t + 1) = holding q head i p p' := by rw [run, h.1, leads]
  refine ⟨now, fun t' ht => ?_⟩
  rcases Nat.of_le_succ ht with early | rfl
  · exact h.2 _ early
  · rw [now]
    intro k
    have := s.lt_two_pow_self
    fin_cases k
    · exact ⟨numberTape_card (by omega), show p < _ by omega⟩
    · exact ⟨numberTape_card short, show p' < _ by omega⟩
    · exact ⟨by simp [holding], Nat.two_pow_pos s⟩

/-- Adding 1: the lowest `p` digits were ones, and have been cleared. -/
theorem RunsTo.carry (inside : head ≤ x.length) (u : ℕ) (short : 2 * (2 ^ p * (u + 1)) < 2 ^ s)
    (h : RunsTo x s t (holding (.inl 4) head (2 ^ p * u) p (p + 1))) :
    ∃ t', t' + p ≤ t + s ∧ RunsTo x s t' (holding (.inl 0) head (2 ^ p * (u + 1)) 0 0) := by
  induction u using Nat.binaryRec' generalizing p t with
  | zero =>
    have low : p + 1 < s := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by rw [pow_succ]; omega)
    exact ⟨t + 1, by omega, h.next (step_set (v := 0) inside) short (by omega) (by omega)⟩
  | bit b v _ ih =>
    have low : p + 1 < s := (Nat.pow_lt_pow_iff_right one_lt_two).1 <| by
      have : 2 ^ p ≤ 2 ^ p * (Nat.bit b v + 1) := Nat.le_mul_of_pos_right (2 ^ p) (Nat.bit b v).zero_lt_succ
      rw [pow_succ]; omega
    cases b
    · exact ⟨t + 1, by omega, h.next (step_set inside) short (by omega) (by omega)⟩
    · have cleared : 2 ^ p * Nat.bit false v = 2 ^ (p + 1) * v := by simp [Nat.bit]; ring
      have result : 2 ^ p * (Nat.bit true v + 1) = 2 ^ (p + 1) * (v + 1) := by simp [Nat.bit]; ring
      rw [result] at short ⊢
      obtain ⟨t', soon, there⟩ := ih short
        (h.next (cleared ▸ step_carry inside) (by nlinarith [Nat.two_pow_pos p]) (by omega) (by omega))
      exact ⟨t', by omega, there⟩

/-- The rounds before number `i`, if they all find equal bits. -/
theorem runsTo_round (short : x.length + 2 < 2 ^ s) (hi : 2 * i ≤ x.length + 1)
    (equal : ∀ j < i, x[j]? = x[2 * j]?) :
    ∃ t ≤ i * (s + 3), ∃ head ≤ x.length, RunsTo x s t (holding (.inl 0) head i 0 0) := by
  have : 1 ≤ s := by rcases s with _ | s <;> omega
  induction i with
  | zero =>
    have start : run doubler x 0 = holding (.inl 0) 0 0 0 0 := by
      simp only [run, holding, mul_zero, numberTape_zero]
      congr 1 <;> funext k <;> fin_cases k <;> rfl
    refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, start, fun t ht k => ?_⟩
    obtain rfl : t = 0 := by omega
    simp [run]
  | succ i ih =>
    obtain ⟨t, soon, head, inside, there⟩ := ih (by omega) fun j hj => equal j (by omega)
    have double : 2 * i < x.length := by omega
    have same : x[i] = x[2 * i] := by
      simpa [List.getElem?_eq_getElem double, List.getElem?_eq_getElem (show i < x.length by omega)]
        using equal i (by omega)
    have first := there.next (step_zero inside) (by omega) (by omega) this
    rw [min_eq_left double.le] at first
    have second := first.next (step_one double) (by omega) (by omega) this
    have third := second.next (step_compare (by omega) _) (by omega) (by omega) this
    rw [ite_eq_left same] at third
    obtain ⟨t', soon', done⟩ := RunsTo.carry (x := x) (s := s) (p := 0) (head := i) (by omega) i
      (by omega) (by simpa using third)
    exact ⟨t', by rw [add_one_mul]; omega, i, by omega, by simpa using done⟩

/-- **Within the bounds of the theorem, a random-access Turing machine checks that bit number i equals
bit number 2 i for every i.** -/
theorem tm_counts_and_jumps {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    randomAccessTM.SolvesIn (fun x b => b = true ↔ ∀ i, 2 * i < x.length → x[i]? = x[2 * i]?) c ε := by
  obtain ⟨n₀, within⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (((n + 1) * (Nat.log 2 n + 10) : ℕ) : ℝ) ≤ (n : ℝ) ^ c ∧
      ((Nat.log 2 n + 7 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by growth
  refine ⟨doubler, n₀, fun x b correct long => ?_⟩
  obtain ⟨time, space⟩ := within _ long
  have short : x.length + 2 < 2 ^ (Nat.log 2 x.length + 7) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by decide) x.length
    rw [pow_succ] at this
    rw [pow_add]
    omega
  generalize Nat.log 2 x.length = l at *
  suffices ∃ i ≤ x.length, ∃ t ≤ i * (l + 7 + 3) + 3, ∃ C : Config doubler, C.state = .inr b ∧
      RunsTo x (l + 7) t C by
    obtain ⟨i, hi, t, ht, C, halted, there, small⟩ := this
    refine ⟨t, _, le_trans (Nat.cast_le.2 ?_) time, space, there ▸ halted, small⟩
    nlinarith
  -- The first round that does not end with equal bits.
  have stops : ∃ i, ¬ (2 * i < x.length ∧ x[i]? = x[2 * i]?) := ⟨x.length, by omega⟩
  have before := fun j => Nat.find_min stops (m := j)
  have last := Nat.find_spec stops
  generalize Nat.find stops = i at before last
  simp only [not_not] at before
  have hi : 2 * i ≤ x.length + 1 := by
    rcases i with _ | i
    · omega
    · have := (before i (by omega)).1
      omega
  obtain ⟨t, soon, head, inside, there⟩ := runsTo_round short hi fun j hj => (before j hj).2
  have first := there.next (step_zero inside) (by omega) (by omega) (by omega)
  by_cases double : 2 * i < x.length
  · rw [min_eq_left double.le] at first
    have differ : x[i]? ≠ x[2 * i]? := fun same => last ⟨double, same⟩
    have second := first.next (step_one double) (by omega) (by omega) (by omega)
    have third := second.next (step_compare (by omega) _) (by omega) (by omega) (by omega)
    rw [ite_eq_right (by simpa [List.getElem?_eq_getElem double,
      List.getElem?_eq_getElem (show i < x.length by omega)] using differ)] at third
    obtain rfl : b = false := Bool.eq_false_iff.2 fun yes => differ (correct.1 yes i double)
    exact ⟨i, by omega, _, by omega, _, rfl, third⟩
  · rw [min_eq_right (by omega)] at first
    obtain rfl : b = true := correct.2 fun j hj => (before j (by omega)).2
    exact ⟨i, by omega, _, by omega, _, rfl, first.next step_end (by omega) (by omega) (by omega)⟩

end SatTimeSpace.Programs
