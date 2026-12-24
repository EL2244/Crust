import OneWayToHiding.Walk.Blocks
import OneWayToHiding.Memory.Clock

/-! # The work at a query

We fetch the input of the query next to the clock and test it. The clock, the qubit *inactive* and the result of the test then
say what is to be done. A second test clears the result, and the input goes back. The clock may have crossed the query in the
meantime, but it is still next to the same one. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m h n : ℕ} {Q : Type}

/-! ## The registers of a query -/

def inputOf (j : Junction a b Q) : Option (Fin a ↪ Q) := j.map fun query => Embedding.inl.trans query.2

/-- The answer register, if the query is to the given oracle. -/
def answerOf (isSide : Bool) (j : Junction a b Q) : Option (Fin b ↪ Q) :=
  j.bind fun query => if query.1 = isSide then some (Embedding.inr.trans query.2) else none

theorem crucial_iff (S : Set (Bits a)) (j : Junction a b Q) (z : Q → Bool) :
    Junction.Crucial S j z ↔ content (inputOf j) z ∈ S ∧ (answerOf false j).isSome := by
  rcases j with _ | ⟨_ | _, w⟩ <;> simp [Junction.Crucial, answerOf]
  rfl

theorem content_apply (O side : Oracle a b) (j : Junction a b Q) (z : Q → Bool) :
    content (inputOf j) (Junction.apply O side j z) = content (inputOf j) z := by
  rcases j with _ | ⟨_ | _, w⟩
  exacts [rfl, input_answer w O z, input_answer w side z]

/-- The query can be answered while its input is away on the bench. -/
theorem addTo_answers (O side : Oracle a b) (j : Junction a b Q) (z : Q → Bool) :
    addTo (answerOf true j) (side (content (inputOf j) z)) (addTo (answerOf false j) (O (content (inputOf j) z))
      (addTo (inputOf j) (content (inputOf j) z) z)) = addTo (inputOf j) (content (inputOf j) z) (Junction.apply O side j z) := by
  rcases j with _ | ⟨_ | _, w⟩
  · rfl
  all_goals rw [Junction.apply, answer_eq_addInto]; exact addInto_comm ..

/-! ## The query next to the clock -/

variable {A : Attacker a b} (B : Blocks A h n) (code : ClockCode n m)

/-- The other side of the query. The two ends of the line have none. -/
def across (n : ℕ) : Clock → Clock
  | .startOf 0 => .startOf 0
  | .startOf (i + 1) => .endOf i
  | .endOf i => if i + 1 < n then .startOf (i + 1) else .endOf i

def adjacent : Clock → Junction a b A.Qubit
  | .startOf 0 => none
  | .startOf (i + 1) => B.query i
  | .endOf i => if i + 1 < n then B.query i else none

def isStart : Clock → Bool
  | .startOf 0 => true
  | _ => false

theorem pairs_across : Pairs n (across n) := by
  rintro ((_ | i) | i) hc
  · exact ⟨hc, rfl⟩
  · simp at hc; simp [across, hc]; omega
  · by_cases h : i + 1 < n <;> simp_all [across, -not_lt, -Nat.not_lt]

theorem adjacent_across {c : Clock} (hc : c ∈ clocks n) : adjacent B (across n c) = adjacent B c := by
  rcases c with (_ | i) | i
  · rfl
  · exact ite_eq_left (startOf_mem_clocks.1 hc)
  · by_cases h : i + 1 < n <;> simp [across, adjacent, h]

/-- The state meets the mirror, given the result `χ` of the test. -/
def mirrored (c : Clock) (χ : Bool) : Bool := χ && (answerOf false (adjacent B c)).isSome

/-! ## The program

Both mirrors are of one form: flip the flag of an active state if `raise` is set, then reflect the qubit *inactive* with the
slope `u`. The reflection with slope 0 changes the sign of inactive states. -/

/-- The slope of the reflection of the qubit *inactive*. -/
def slopeAt (n : ℕ) (u : ℝ) (mirrored start : Bool) : ℝ := if mirrored then u else if start then √(2 * n + 1) else 0

def reflectInactive (u : ℝ) : Program a b (A.Qubit ⊕ Work a b m) :=
  applyIf code.long (fun ((c, _), χ) => mirrored B c χ) .inactive (reflection u) ++
  applyIf code.long (fun ((c, _), χ) => !mirrored B c χ && isStart c) .inactive (reflection √(2 * n + 1)) ++
  applyIf code.long (fun ((c, _), χ) => !mirrored B c χ && !isStart c) .inactive (reflection 0)

/-- The state is active and does not meet the mirror. -/
def passes : (Clock × Bool) × Bool → Bool := fun ((c, inactive), χ) => !inactive && !mirrored B c χ

def askIfPasses (isSide : Bool) : Program a b (A.Qubit ⊕ Work a b m) :=
  ask code.long isSide fun address => if passes B address then answerOf isSide (adjacent B address.1.1) else none

def fetchAdjacent : Fetch A.Qubit (Control m) (Place a b m) (Clock × Bool) (Fin a) :=
  fetchInput code.short fun address => inputOf (adjacent B address.1)

def atQuery (u : ℝ) (raise : Bool) : Program a b (A.Qubit ⊕ Work a b m) :=
  (fetchAdjacent B code).around <|
    testInput ++ askIfPasses B code false ++ askIfPasses B code true ++
    applyIf code.long (fun ((c, inactive), χ) => mirrored B c χ && (raise && !inactive)) .flag (basisMap not) ++
    code.moveIf (passes B) (across n) ++ reflectInactive B code u ++ testInput

/-! ## What it does -/

variable (O side : Oracle a b) (S : Set (Bits a)) (u : ℝ) (raise : Bool) {c : Clock}

theorem fetchAdjacent_apply (hc : c ∈ clocks n) (x : Bool × Bool) (y : Bits b) (z : A.Qubit → Bool) :
    (fetchAdjacent B code).apply (Sum.elim z ((code.registers a c x).ancillas y)) =
      Sum.elim (addTo (inputOf (adjacent B c)) (content (inputOf (adjacent B c)) z) z)
        (Registers.ancillas ⟨code.encode c, x.1, x.2, false, content (inputOf (adjacent B c)) z⟩ y) :=
  fetchInput_apply code.short (code.registers a c x) _ rfl y z (by rw [code.read_short, code.decode_encode c hc])

theorem reflectInactive_held (hc : c ∈ clocks n) (z f χ : Bool) (x : Bits a) (ψ : Ket (A.Qubit → Bool)) :
    (reflectInactive B code u).op O side S *ᵥ held b ⟨code.encode c, z, f, χ, x⟩ ψ =
      ∑ v, reflection (slopeAt n u (mirrored B c χ) (isStart c)) v z • held b ⟨code.encode c, v, f, χ, x⟩ ψ := by
  have one (φ : Clock → Bool → Bool) (u : ℝ) (z : Bool) := applyIf_held code.long O side S ⟨code.encode c, z, f, χ, x⟩ ψ
    (φ := fun address => φ address.1.1 address.2) (t := .inactive) (isUnitary_reflection u) fun _ => rfl
  simp only [code.read_long, code.decode_encode c hc, Registers.set, Registers.control] at one
  cases hm : mirrored B c χ <;> cases hs : isStart c <;>
    simp only [reflectInactive, Program.op_append, ← mulVec_mulVec, one (mirrored B), one fun c χ => !mirrored B c χ && isStart c,
      one fun c χ => !mirrored B c χ && !isStart c, hm, hs, slopeAt, mulVec_sum, mulVec_smul, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]

open Classical in
/-- On a basis state of her qubits. -/
theorem atQuery_ket (hc : c ∈ clocks n) (x : Bool × Bool) (z : A.Qubit → Bool) :
    (atQuery B code u raise).op O side S *ᵥ held b (code.registers a c x) (ket z) =
      let meets := decide (Junction.Crucial S (adjacent B c) z)
      ∑ v, reflection (slopeAt n u meets (isStart c)) v x.1 •
        held b (code.registers a (if !x.1 && !meets then across n c else c) (v, xor x.2 (meets && (raise && !x.1))))
          (ket (if !x.1 && !meets then Junction.apply O side (adjacent B c) z else z)) := by
  extract_lets meets
  have tested : mirrored B c (decide (content (inputOf (adjacent B c)) z ∈ S)) = meets := by simp [mirrored, meets, crucial_iff]
  clear_value meets
  have fetch {c : Clock} (hc : c ∈ clocks n) (x : Bool × Bool) (z : A.Qubit → Bool) :
      basisMap (fetchAdjacent B code).apply *ᵥ held b (code.registers a c x) (ket z) =
        held b ⟨code.encode c, x.1, x.2, false, content (inputOf (adjacent B c)) z⟩
          (ket (addTo (inputOf (adjacent B c)) (content (inputOf (adjacent B c)) z) z)) :=
    mulVec_held fun y => by simp only [withAncilla, sideBySide_ket, basisMap_mulVec_ket, fetchAdjacent_apply B code hc]
  have flag (φ : (Clock × Bool) × Bool → Bool) (r : Registers a m) (ψ : Ket (A.Qubit → Bool)) :
      (applyIf code.long φ .flag (basisMap not)).op O side S *ᵥ held b r ψ =
        held b { r with flag := xor r.flag (φ (code.long.read r.control)) } ψ := by
    rw [applyIf_held code.long O side S r ψ (t := .flag) isUnitary_not fun _ => rfl]
    cases φ (code.long.read r.control) <;> rcases r with ⟨_, _, _ | _⟩ <;> simp [basisMap_apply]
  have move := code.moveIf_held (Q := A.Qubit) (φ := passes B) pairs_across hc
    (fun _ _ => by simp only [passes, mirrored, adjacent_across B hc]) O side S
  -- The new value of the clock is next to the same query.
  obtain ⟨c', new, hc', same, start⟩ : ∃ c', (if !x.1 && !meets then across n c else c) = c' ∧ c' ∈ clocks n ∧
      adjacent B c' = adjacent B c ∧ isStart c' = isStart c := by
    refine ⟨_, rfl, ?_⟩
    split_ifs
    · refine ⟨(pairs_across c hc).1, adjacent_across B hc, ?_⟩
      rcases c with (_ | i) | i
      exacts [rfl, rfl, by rw [across]; split_ifs <;> rfl]
    · exact ⟨hc, rfl, rfl⟩
  have tested' : mirrored B c' (decide (content (inputOf (adjacent B c)) z ∈ S)) = meets := by
    rw [← tested, mirrored, same, mirrored]
  refine Fetch.around_of_fetched _ ?_
  simp only [new, mulVec_sum, mulVec_smul, fetch hc, fetch hc', basisMap_mulVec_ket, same]
  simp only [Program.op_append, ← mulVec_mulVec, testInput_held, Bool.false_xor, askIfPasses, ask_held, flag, code.read_long,
    code.decode_encode c hc, basisMap_mulVec_ket, move]
  simp only [passes, tested, new, reflectInactive_held B code O side S u hc', tested', start, mulVec_sum, mulVec_smul,
    testInput_held, Bool.xor_self]
  split_ifs
  · simp only [Bool.cond_true, Bool.cond_false, addTo_answers, content_apply]
  · rfl

end OneWayToHiding.Memory
