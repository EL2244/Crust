import EvaluationWithoutOT.Definitions.Model
import Shared.Probability.Basic

/-! # Numbers as bit strings, and uniform numbers from a random tape -/

noncomputable section
namespace EvaluationWithoutOT
variable {N n x : ℕ}

/-- A uniform number below `N`. -/
def uniformBelow (N : ℕ) : Law ℕ :=
  if h : 0 < N then unifOn (Finset.range N) (Finset.nonempty_range_iff.2 h.ne') else .pure 0

theorem ex_uniformBelow (h : 0 < N) (φ : ℕ → ℝ) : (uniformBelow N).ex φ = (∑ a ∈ Finset.range N, φ a) / N := by
  rw [uniformBelow, dite_eq_left h, ex_unifOn, Finset.card_range]

theorem mem_support_uniformBelow (h : 0 < N) : x ∈ (uniformBelow N).support ↔ x < N := by
  rw [uniformBelow, dite_eq_left h, support_unifOn, Finset.mem_range]

theorem pr_uniformBelow (h : 0 < N) (E : ℕ → Prop) [DecidablePred E] :
    (uniformBelow N).pr E = ((Finset.range N).filter E).card / N := by
  rw [uniformBelow, dite_eq_left h, pr_unifOn, Finset.card_range]

theorem pr_uniformBelow_le (h : 0 < N) {E : ℕ → Prop} (s : Finset ℕ) (sub : ∀ a < N, E a → a ∈ s) :
    (uniformBelow N).pr E ≤ s.card / N := by
  classical
  rw [pr_uniformBelow h]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)) (Nat.cast_nonneg _)
  rw [Finset.mem_filter, Finset.mem_range] at ha
  exact sub a ha.1 ha.2

theorem pr_uniformBelow_eq_le (h : 0 < N) (v : ℕ) : (uniformBelow N).pr (· = v) ≤ 1 / N := by
  simpa using pr_uniformBelow_le h (E := (· = v)) {v} (by simp)

/-- The lowest `n` binary digits of `x`. -/
def writeNumber (n x : ℕ) : BitString := List.ofFn fun i : Fin n => x.testBit i

/-- The number in the first `n` bits of a string. -/
def readNumber (n : ℕ) (l : BitString) : ℕ := Nat.ofBits fun i : Fin n => l.getD i false

@[simp] theorem length_writeNumber (n x : ℕ) : (writeNumber n x).length = n := List.length_ofFn

theorem readNumber_lt (n : ℕ) (l : BitString) : readNumber n l < 2 ^ n := Nat.ofBits_lt_two_pow _

theorem readNumber_writeNumber_append (h : x < 2 ^ n) (l : BitString) : readNumber n (writeNumber n x ++ l) = x := by
  simp [readNumber, writeNumber, List.getElem?_append_left, Nat.ofBits_testBit, Nat.mod_eq_of_lt h]

theorem readNumber_writeNumber (h : x < 2 ^ n) : readNumber n (writeNumber n x) = x := by
  simpa using readNumber_writeNumber_append h []

theorem length_of_mem_randomString {r : BitString} (h : r ∈ (randomString n).support) : r.length = n := by
  obtain ⟨f, rfl⟩ := mem_support_law.1 h
  exact List.length_ofFn

theorem ex_randomString_succ (n : ℕ) (φ : BitString → ℝ) :
    (randomString (n + 1)).ex φ = (unif Bool).ex fun b => (randomString n).ex fun r => φ (b :: r) := by
  rw [randomString, law_finCons]
  simp [randomString, List.ofFn_succ]

theorem ex_randomString_add (n m : ℕ) (φ : BitString → ℝ) :
    (randomString (m + n)).ex φ = (randomString n).ex fun r => (randomString m).ex fun rest => φ (r ++ rest) := by
  induction n generalizing φ with
  | zero => simp [randomString]
  | succ n ih => simp only [← Nat.add_assoc, ex_randomString_succ, ih, List.cons_append]

/-- A random string is a uniform number, written in binary. -/
theorem uniformBelow_map_writeNumber (n : ℕ) : (uniformBelow (2 ^ n)).map (writeNumber n) = randomString n := by
  rw [uniformBelow, dite_eq_left (Nat.two_pow_pos n), ← law_eq_unifOn_of_injective (X := Nat.ofBits (n := n))]
  · simp [law_map, writeNumber, randomString]
  · exact fun r s e => funext fun i => by simpa using congrArg (·.testBit i) e
  · refine fun a => Finset.mem_range.trans ⟨fun h => ?_, fun ⟨r, e⟩ => e ▸ Nat.ofBits_lt_two_pow r⟩
    exact ⟨_, (Nat.ofBits_testBit a n).trans (Nat.mod_eq_of_lt h)⟩

/-- A random tape is a uniform number of `n` bits, followed by the rest. -/
theorem ex_randomString_split (n m : ℕ) (φ : BitString → ℝ) : (randomString (m + n)).ex φ =
    (randomString m).ex fun rest => (uniformBelow (2 ^ n)).ex fun a => φ (writeNumber n a ++ rest) := by
  rw [ex_randomString_add, ← uniformBelow_map_writeNumber n, Law.ex_map, Law.ex_comm]

/-- The first `n` bits of a random tape give a uniform number, and the rest is again a random tape. -/
theorem ex_readNumber_drop (n m : ℕ) (φ : ℕ → BitString → ℝ) :
    ((randomString (m + n)).ex fun r => φ (readNumber n r) (r.drop n)) =
      (uniformBelow (2 ^ n)).ex fun a => (randomString m).ex (φ a) := by
  rw [ex_randomString_split, Law.ex_comm]
  refine Law.ex_congr_support _ fun a ha => ?_
  simp [readNumber_writeNumber_append ((mem_support_uniformBelow (Nat.two_pow_pos n)).1 ha)]

theorem randomString_map_readNumber {m : ℕ} (le : n ≤ m) :
    (randomString m).map (readNumber n) = uniformBelow (2 ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  exact Law.ext' fun φ => by simpa using ex_readNumber_drop n k fun a _ => φ a

end EvaluationWithoutOT
