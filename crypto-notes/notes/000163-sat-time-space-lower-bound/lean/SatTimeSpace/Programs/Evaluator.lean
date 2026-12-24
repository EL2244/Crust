import SatTimeSpace.Programs.Language
import SatTimeSpace.Programs.Dimacs
/-!
# The scanner as a program

`evaluate lookup` leaves the scanner's verdict in register 0, in linear time. The subroutine `lookup`
finds the value of a variable. The registers from 12 on belong to the caller, and the first of them
holds `cap`.
-/
namespace SatTimeSpace.Programs
open Function

scoped notation "rAnswer" => (0 : ℕ)
scoped notation "rPosition" => (2 : ℕ)
scoped notation "rChar" => (3 : ℕ)
scoped notation "rTemp" => (4 : ℕ)
scoped notation "rRemaining" => (5 : ℕ)
scoped notation "rStarted" => (6 : ℕ)
scoped notation "rFinished" => (7 : ℕ)
scoped notation "rNegated" => (8 : ℕ)
scoped notation "rIndex" => (9 : ℕ)
scoped notation "rClause" => (10 : ℕ)
scoped notation "rCap" => (12 : ℕ)

/-- Append the next `k` bits of the input to the character. -/
def readBits : ℕ → Stmt
  | 0 => .skip
  | k + 1 =>
    rTemp ≔ .read rPosition ;; rChar ≔ .op .add rChar rChar ;; rChar ≔ .op .add rChar rTemp ;;
    rTemp ≔ .const 1 ;; rPosition ≔ .op .add rPosition rTemp ;; readBits k

def ifCharAtMost (c : ℕ) (yes no : Stmt) : Stmt :=
  rTemp ≔ .const c ;; rTemp ≔ .op .sub rChar rTemp ;; .branch rTemp yes no

/-- This is `Scanner.step`. -/
def character (lookup : Stmt) : Stmt :=
  ifCharAtMost 10
    (rTemp ≔ .op .or rClause rFinished ;; rAnswer ≔ .op .and rAnswer rTemp ;;
      rClause ≔ .const 0 ;; rIndex ≔ .const 0) <|
  ifCharAtMost 32
    (.branch rIndex .skip
        (lookup ;; rChar ≔ .const 1 ;; rTemp ≔ .op .and rTemp rChar ;;
          rTemp ≔ .op .xor rTemp rNegated ;; rClause ≔ .op .or rClause rTemp) ;;
      rNegated ≔ .const 0 ;; rIndex ≔ .const 0) <|
  ifCharAtMost 45 (rNegated ≔ .const 1) <|
  ifCharAtMost 111
    (rTemp ≔ .const 10 ;; rIndex ≔ .op .mul rIndex rTemp ;;
      rTemp ≔ .const 48 ;; rTemp ≔ .op .sub rChar rTemp ;; rIndex ≔ .op .add rIndex rTemp ;;
      rTemp ≔ .op .sub rIndex rCap ;; rIndex ≔ .op .sub rIndex rTemp)
    (rFinished ≔ .op .or rStarted rStarted ;; rStarted ≔ .const 1 ;; rClause ≔ .const 1)

def evaluate (lookup : Stmt) : Stmt :=
  rAnswer ≔ .const 1 ;; rPosition ≔ .const 0 ;; rStarted ≔ .const 0 ;; rFinished ≔ .const 0 ;;
  rNegated ≔ .const 0 ;; rIndex ≔ .const 0 ;; rClause ≔ .const 0 ;;
  rRemaining ≔ .length ;; rTemp ≔ .const 8 ;; rRemaining ≔ .op .div rRemaining rTemp ;;
  .loop rRemaining
    (rTemp ≔ .const 1 ;; rRemaining ≔ .op .sub rRemaining rTemp ;; rChar ≔ .const 0 ;;
      readBits 8 ;; character lookup)

/-- While the caller's registers are those of `R₀`, the subroutine takes at most three steps to store
a number whose last bit is the value of the present variable. -/
def LooksUp (E : Setting) (lookup : Stmt) (R₀ : ℕ → ℕ) (v : ℕ → Bool) : Prop :=
  ∃ k ≤ 3, ∃ word : ℕ → ℕ, (∀ j, word j % 2 = (v j).toNat) ∧
    ∀ R t post, (∀ r, R (r + 12) = R₀ (r + 12)) → R rIndex ≤ R₀ rCap →
      (Runs E lookup R t post ↔ post (update R rTemp (word (R rIndex))) (t + k))

def Scanner.HeldIn (s : Scanner) (R : ℕ → ℕ) : Prop :=
  R rAnswer = s.formula.toNat ∧ R rStarted = s.started.toNat ∧ R rFinished = s.finished.toNat ∧
    R rNegated = s.negated.toNat ∧ R rIndex = s.index ∧ R rClause = s.clause.toNat ∧ s.index ≤ R rCap

variable {E : Setting} {lookup : Stmt} {R R₀ : ℕ → ℕ} {v : ℕ → Bool} {t : ℕ}

theorem toNat_or (a b : Bool) : a.toNat ||| b.toNat = (a || b).toNat := by revert a b; decide
theorem toNat_and (a b : Bool) : a.toNat &&& b.toNat = (a && b).toNat := by revert a b; decide
theorem toNat_xor (a b : Bool) : a.toNat ^^^ b.toNat = (a ^^ b).toNat := by revert a b; decide

theorem runs_readBits (registers : 12 ≤ E.registers) (bound : E.input.length + 256 ≤ E.bound) (k : ℕ)
    (inside : R rPosition + k ≤ E.input.length) (short : (R rChar + 1) * 2 ^ k ≤ 256) :
    Runs E (readBits k) R t fun R' t' =>
      R' rChar = appendBits (R rChar) ((E.input.drop (R rPosition)).take k) ∧ R' rChar < 256 ∧
      R' rPosition = R rPosition + k ∧ (∀ r, r = 0 ∨ 5 ≤ r → R' r = R r) ∧ t' = t + 5 * k := by
  induction k generalizing R t with
  | zero => exact ⟨rfl, by omega, rfl, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    have next : R rPosition < E.input.length := by omega
    have bit := E.input[R rPosition].toNat_le
    have : (R rChar + R rChar + E.input[R rPosition].toNat + 1) * 2 ^ k ≤ 256 := by
      rw [pow_succ', ← mul_assoc] at short
      exact (Nat.mul_le_mul_right _ (by omega)).trans short
    have small := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)).trans this
    simp only [readBits, runs_seq, runs_set, named, Source.eval, RAM.Operation.eval, update_apply,
      List.getElem?_eq_getElem next, Option.elim_some, Nat.reduceEqDiff, ite_true, ite_false]
    iterate 15 refine ⟨by omega, ?_⟩
    refine (ih (by simp; omega) (by simpa using this)).mono ?_
    rintro R' t' ⟨value, byte, position, same, time⟩
    refine ⟨by rw [value, List.drop_eq_getElem_cons next]; rfl, byte, by simp [position]; omega,
      fun r hr => ?_, by omega⟩
    simp [same r hr, show r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 by omega]

theorem Runs.ifCharAtMost {c : ℕ} {yes no : Stmt} {post : (ℕ → ℕ) → ℕ → Prop}
    (fits : rTemp < E.registers ∧ c ≤ E.bound ∧ R rChar ≤ E.bound)
    (low : R rChar ≤ c → Runs E yes (update R rTemp 0) (t + 3) post)
    (high : ¬ R rChar ≤ c → ∀ u, Runs E no (update R rTemp u) (t + 3) fun R t => post R (t + 1)) :
    Runs E (ifCharAtMost c yes no) R t post := by
  simp only [Programs.ifCharAtMost, runs_seq, runs_set, runs_branch, named, Source.eval,
    RAM.Operation.eval, update_apply, update_idem, Nat.reduceEqDiff, ite_true, ite_false]
  iterate 6 refine ⟨by omega, ?_⟩
  split_ifs with test
  · rw [test]; exact low (by omega)
  · exact high (by omega) _

theorem runs_character (registers : 12 ≤ E.registers) (bound : 10 * R₀ rCap + 256 ≤ E.bound)
    (looksUp : LooksUp E lookup R₀ v) {s : Scanner} (held : s.HeldIn R) (byte : R rChar < 256)
    (caller : ∀ r, R (r + 12) = R₀ (r + 12)) :
    Runs E (character lookup) R t fun R' t' => (s.step v (R₀ rCap) (R rChar)).HeldIn R' ∧
      R' rPosition = R rPosition ∧ R' rRemaining = R rRemaining ∧
      (∀ r, R' (r + 12) = R₀ (r + 12)) ∧ t' ≤ t + 30 := by
  obtain ⟨k, quick, word, last, looksUp⟩ := looksUp
  obtain ⟨formula, started, finished, negated, index, clause, capped⟩ := held
  have cap : R rCap = R₀ rCap := caller 0
  rw [cap] at capped
  have bits : ∀ b : Bool, b.toNat ≤ E.bound := fun b => b.toNat_le.trans (by omega)
  unfold Scanner.step
  refine .ifCharAtMost (by omega) (fun newline => ?_) fun other _ => ?_
  · rw [ite_eq_left newline]
    simp [Scanner.HeldIn, RAM.Operation.eval, formula, started, finished, negated, clause, caller,
      toNat_or, toNat_and, bits]
    omega
  rw [ite_eq_right other]
  refine .ifCharAtMost (by simp; omega) (fun space : R rChar ≤ 32 => ?_)
    fun (other : ¬ R rChar ≤ 32) _ => ?_
  · rw [ite_eq_left space]
    by_cases empty : s.index = 0
    · simp [Scanner.HeldIn, formula, started, finished, index, clause, caller, empty]
      omega
    · rw [runs_seq, runs_branch, ite_eq_right (by simpa [index] using empty), runs_seq,
        looksUp _ _ _ (by simpa using caller) (by simpa [index] using capped)]
      simp [Scanner.HeldIn, RAM.Operation.eval, formula, started, finished, negated, index, clause,
        caller, last, toNat_or, toNat_xor, bits, bne_iff_ne.2 empty]
      omega
  rw [ite_eq_right other]
  refine .ifCharAtMost (by simp; omega) (fun minus : R rChar ≤ 45 => ?_)
    fun (other : ¬ R rChar ≤ 45) _ => ?_
  · rw [ite_eq_left minus]
    simp [Scanner.HeldIn, formula, started, finished, index, clause, cap, caller]
    omega
  rw [ite_eq_right other]
  refine .ifCharAtMost (by simp; omega) (fun digit : R rChar ≤ 111 => ?_)
    fun (header : ¬ R rChar ≤ 111) _ => ?_
  · rw [ite_eq_left digit]
    simp [Scanner.HeldIn, RAM.Operation.eval, formula, started, finished, negated, index, clause, cap,
      caller]
    omega
  · rw [ite_eq_right header]
    simp [Scanner.HeldIn, RAM.Operation.eval, formula, started, negated, index, cap, caller, bits]
    omega

/-- **The program finds the scanner's verdict**, in linear time on every input. -/
theorem runs_evaluate (registers : 12 ≤ E.registers)
    (bound : 10 * R₀ rCap + E.input.length + 256 ≤ E.bound) (looksUp : LooksUp E lookup R₀ v) :
    Runs E (evaluate lookup) R₀ t fun R t' => R rAnswer = (verdict v (R₀ rCap) E.input).toNat ∧
      (∀ r, R (r + 12) = R₀ (r + 12)) ∧ t' ≤ t + 10 * E.input.length + 11 := by
  simp only [evaluate, runs_seq, runs_set, named, Source.eval, RAM.Operation.eval, update_apply,
    Nat.reduceEqDiff, ite_true, ite_false]
  iterate 30 refine ⟨by omega, ?_⟩
  -- After `i` characters the registers hold a scanner that will reach the same verdict on the rest.
  refine .loop (E.input.length / 8) (fun i R t' => ∃ s : Scanner, s.HeldIn R ∧
      (s.scan v (R₀ rCap) (E.input.drop (8 * i))).formula = verdict v (R₀ rCap) E.input ∧
      R rPosition = 8 * i ∧ R rRemaining = E.input.length / 8 - i ∧
      (∀ r, R (r + 12) = R₀ (r + 12)) ∧ t' ≤ t + 80 * i + 10)
    ⟨.initial, by simp [Scanner.HeldIn, Scanner.initial], rfl, by simp⟩ ?_ ?_
  · rintro i hi R t' ⟨s, held, rest, position, remaining, caller, time⟩
    simp only [runs_seq, runs_set, named, Source.eval, RAM.Operation.eval, update_apply,
      Nat.reduceEqDiff, ite_true, ite_false]
    iterate 10 refine ⟨by omega, ?_⟩
    refine (runs_readBits registers (by omega) 8 (by simp; omega) (by simp)).mono ?_
    rintro R₁ _ ⟨value, byte, position₁, same, rfl⟩
    refine (runs_character registers (by omega) looksUp (s := s)
      (by simpa [Scanner.HeldIn, same] using held) byte (by simpa [same] using caller)).mono ?_
    rintro R₂ t₂ ⟨held, position₂, remaining₂, caller, time₂⟩
    refine ⟨_, held, ?_, by simp [position₂, position₁]; omega, by simp [remaining₂, same]; omega,
      caller, by omega⟩
    rw [← rest, Scanner.scan.eq_1 v _ s, dite_eq_left (by rw [List.length_drop]; omega), value]
    simp [position, mul_add]
  · rintro R t' ⟨s, held, rest, -, remaining, caller, time⟩
    rw [Scanner.scan_short (by rw [List.length_drop]; omega)] at rest
    exact ⟨by omega, rest ▸ held.1, caller, by omega⟩

end SatTimeSpace.Programs
