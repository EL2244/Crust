import FiveNGates.Gates.Codes
import FiveNGates.Gates.Fresh
import FiveNGates.Gates.Weights

/-!
# The code for the wires of the AND gates (first half of Lemma 9.4)

Every AND gate codes its arguments as the table says. A top gate, one whose output does not enter an AND gate, also
codes its output, by its weights. All other wires are sent as they are.
-/

noncomputable section

namespace FiveNGates

open Finset Real Classical

variable {n : ℕ} {D : Drawing n}

/-- What Lemma 9.4 says about the single wires. -/
structure Code.IsModest {C : Circuit D} (code : Code C) : Prop where
  /-- No bit costs more than four. -/
  bounded : ∀ t w, 0 ≤ code.bits t w ∧ code.bits t w ≤ 4
  /-- Only a wire between two AND gates can save more than half a bit. -/
  half : ∀ t w, ¬(C.IsAnd (D.head w) ∧ C.IsAnd (D.tail w)) → 1 / 2 ≤ code.bits t w
  /-- Only the wires of AND gates are coded. -/
  away : ∀ t w, ¬C.IsAnd (D.head w) → ¬C.IsAnd (D.tail w) → code.bits t w = 1
  /-- Fresh arguments are not coded. -/
  fresh : ∀ t w, C.IsFresh w → code.bits t w = 1

namespace Circuit

variable (C : Circuit D) {g : D.Gate} {w : D.Wire}

variable {C} in
theorem IsAnd.exists_arg (h : C.IsAnd (D.head w)) : ∃ g i, w = D.arg g i ∧ C.IsAnd (.gate g) := by
  obtain ⟨g, head, and⟩ := h.exists_gate
  exact (Drawing.head_eq_gate.1 head).elim fun i eq => ⟨g, i, eq, and⟩

variable {C} in
theorem IsAnd.exists_output (h : C.IsAnd (D.tail w)) : ∃ g, w = .gate g ∧ C.IsAnd (.gate g) :=
  h.exists_gate.imp fun _ => And.imp_left Drawing.tail_eq_gate.1

/-! ## An AND gate is a product, up to negations -/

/-- The bit that an AND gate adds to its argument number `i`. -/
def negation (g : D.Gate) (i : Bool) : F2 := C.op g 0 0 + C.opAt g i 0 1

/-- The bit that an AND gate adds to its product. -/
def offset (g : D.Gate) : F2 := C.op g (C.negation g false) (C.negation g true)

/-- The factors `y` and `z` of the product. -/
def factor (t : BitString n) (g : D.Gate) (i : Bool) : F2 := C.val t (D.arg g i) + C.negation g i

theorem val_add_offset (and : C.IsAnd (.gate g)) (t : BitString n) :
    C.val t (.gate g) + C.offset g = C.factor t g false * C.factor t g true := by
  simp only [val_gate, offset, factor, negation, opAt, IsAnd] at and ⊢
  generalize C.op g = op, C.val t (D.arg g false) = a, C.val t (D.arg g true) = b at and ⊢
  decide +kernel +revert

/-! ## Looking a gate up in the table -/

/-- The source of the factor that is the bit on a wire plus `negation`. -/
def source (negation : F2) : D.Wire → Source
  | .gate c =>
    if C.IsAnd (.gate c) then
      .child ((∃ d ∈ C.flips c, d ≠ 0) ∧ ∀ i, ¬C.IsAnd (D.tail (D.arg c i))) (negation + C.offset c)
    else .external
  | _ => .external

/-- What the table needs to know about a gate. -/
def shape (g : D.Gate) : Shape where
  flips := C.flips g
  left := C.source (C.negation g false) (D.arg g false)
  right := C.source (C.negation g true) (D.arg g true)
  top := ¬C.IsAnd (D.head (.gate g))

theorem source_shape (i : Bool) : (C.shape g).source i = C.source (C.negation g i) (D.arg g i) := by cases i <;> rfl

theorem source_eq_external {c : F2} : C.source c w = .external ↔ ¬C.IsAnd (D.tail w) := by cases w <;> simp [source]

/-- Every gate has one of the shapes that were checked. -/
theorem valid (g : D.Gate) : (C.shape g).Valid :=
  ⟨C.zero_mem_flips, fun _ h _ h' => add_mem_flips h h', fun i child _ h =>
    flip_eq_zero_of_child h (by rwa [source_shape, ne_eq, source_eq_external, not_not] at child)⟩

variable {C} in
/-- A fresh argument is a fair coin. -/
theorem IsFresh.fair {i : Bool} (fresh : C.IsFresh (D.arg g i)) : (C.shape g).fair i := by
  cases i
  exacts [decide_eq_true fresh.first, decide_eq_true fresh.second]

/-- The weight of the bit `b` on a wire: the entry of the table if the wire leaves an AND gate, and otherwise `κ`. -/
def weight (b : F2) : D.Wire → ℚ
  | .gate g => if C.IsAnd (.gate g) then (C.shape g).weight (b + C.offset g) else 1.035
  | _ => 1.035

theorem weight_gate (and : C.IsAnd (.gate g)) (b : F2) : C.weight b (.gate g) = (C.shape g).weight (b + C.offset g) :=
  ite_eq_left and

theorem weight_external (h : ¬C.IsAnd (D.tail w)) (b : F2) : C.weight b w = 1.035 := by
  cases w
  exacts [rfl, ite_eq_right h, rfl]

theorem weight_mem (b : F2) (w : D.Wire) : 1 / 8 ≤ C.weight b w ∧ C.weight b w ≤ 7 / 5 := by
  by_cases h : C.IsAnd (D.tail w)
  · obtain ⟨g, rfl, and⟩ := h.exists_output
    rw [C.weight_gate and]
    exact Shape.weight_mem _ (C.valid g) _
  · rw [C.weight_external h]
    norm_num

theorem weight_pos (b : F2) (w : D.Wire) : (0 : ℝ) < C.weight b w :=
  Rat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (C.weight_mem b w).1)

/-- A gate receives the weights that its children pass on. -/
theorem weight_source (head : C.IsAnd (D.head w)) (b c : F2) : (C.source c w).weight (b + c) = C.weight b w := by
  by_cases h : C.IsAnd (D.tail w)
  · obtain ⟨g, rfl, and⟩ := h.exists_output
    rw [C.weight_gate and, source, ite_eq_left and, Source.weight, Shape.weight,
      ite_eq_right (by simpa [shape, -IsAnd] using head), add_assoc, CharTwo.add_cancel_left]
    simp only [Shape.heavy, source_shape, source_eq_external]
    congr
  · rw [C.source_eq_external.2 h, C.weight_external h, Source.weight]

/-! ## The code -/

/-- The probability that the code gives to the bit `b` on the wire `w`. -/
def chance (w : D.Wire) (t : BitString n) (b : F2) : ℚ :=
  if C.IsAnd (D.head w) then
    match D.feed.symm w with
    | .arg g i => (C.shape g).chance (C.factor t g false) (b + C.negation g i) i
    | _ => 1 / 2
  else if C.IsAnd (D.tail w) then C.weight b w / 2 else 1 / 2

theorem chance_arg (and : C.IsAnd (.gate g)) (i : Bool) (t : BitString n) (b : F2) :
    C.chance (D.arg g i) t b = (C.shape g).chance (C.factor t g false) (b + C.negation g i) i := by
  rw [chance, ite_eq_left (by rwa [D.head_arg])]
  simp [Drawing.arg]

/-- On every wire the two probabilities add up to one. -/
theorem chance_add (w : D.Wire) (t : BitString n) : C.chance w t 0 + C.chance w t 1 = 1 := by
  have both (φ : F2 → ℚ) (c : F2) : φ (0 + c) + φ (1 + c) = φ 0 + φ 1 := by
    obtain rfl | rfl := Complexity.F2.eq_zero_or_one c
    exacts [rfl, add_comm _ _]
  by_cases head : C.IsAnd (D.head w)
  · obtain ⟨g, i, rfl, and⟩ := head.exists_arg
    rw [C.chance_arg and, C.chance_arg and, both ((C.shape g).chance _ · i), Shape.chance_add _ (C.valid g)]
  simp only [chance, ite_eq_right head]
  split_ifs with tail
  · -- The weights of a top gate add up to two.
    obtain ⟨g, rfl, and⟩ := tail.exists_output
    have top : (C.shape g).top := decide_eq_true head
    rw [← add_div, C.weight_gate and, C.weight_gate and, both]
    simp only [Shape.weight, top, ite_true, ite_eq_right (by decide : ¬(1 : F2) = 0)]
    ring
  · norm_num

/-- No bit is very unlikely, and only between two AND gates can a bit be very likely. -/
theorem chance_mem (w : D.Wire) (t : BitString n) (b : F2) : 1 / 16 ≤ C.chance w t b ∧
    C.chance w t b ≤ if C.IsAnd (D.head w) ∧ C.IsAnd (D.tail w) then 1 else 7 / 10 := by
  by_cases head : C.IsAnd (D.head w)
  · obtain ⟨g, i, rfl, and⟩ := head.exists_arg
    obtain ⟨lower, upper, -⟩ := Shape.chance_mem _ (C.valid g) (C.factor t g false) (b + C.negation g i) i
    rw [C.chance_arg and]
    exact ⟨lower, by simpa only [head, true_and, source_shape, source_eq_external, ite_not] using upper⟩
  · simp only [chance, head, false_and, ite_false]
    split_ifs <;> constructor <;> linarith [(C.weight_mem b w).1, (C.weight_mem b w).2]

theorem chance_pos (w : D.Wire) (t : BitString n) (b : F2) : (0 : ℝ) < C.chance w t b :=
  Rat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (C.chance_mem w t b).1)

/-- A bit of probability `p` gets the code length `-log p`. -/
def code : Code C where
  length w t b := -logb 2 (C.chance w t b)
  kraft w t := by
    simp only [neg_neg, rpow_logb two_pos (by norm_num) (C.chance_pos ..)]
    exact_mod_cast (C.chance_add w t).le
  known w t t' same := funext fun b => by
    by_cases head : C.IsAnd (D.head w)
    · obtain ⟨g, _ | _, rfl, and⟩ := head.exists_arg <;> rw [C.chance_arg and, C.chance_arg and]
      · rfl
      · rw [factor, factor, same _ (by simp) (by simp [D.time_arg])]
    · simp only [chance, ite_eq_right head]

theorem bits_code (t : BitString n) (w : D.Wire) : C.code.bits t w = -logb 2 (C.chance w t (C.val t w)) := rfl

/-- The bounds on the probabilities, as bounds on the code lengths. -/
theorem isModest_code : C.code.IsModest := by
  have half : -logb 2 ((1 / 2 : ℚ) : ℝ) = 1 := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div, logb_inv, logb_self_eq_one one_lt_two, neg_neg]
  have mono {p q : ℚ} (pos : 0 < p) (le : p ≤ q) : logb 2 p ≤ logb 2 q :=
    logb_le_logb_of_le one_lt_two (Rat.cast_pos.2 pos) (Rat.cast_le.2 le)
  have pos (t w) := Rat.cast_pos.1 (C.chance_pos w t (C.val t w))
  refine ⟨fun t w => ?_, fun t w h => ?_, fun t w head tail => ?_, fun t w fresh => ?_⟩ <;> rw [bits_code]
  · -- The probability lies between `(1 / 2) ^ 4` and `1`.
    have upper := mono (q := 1) (pos t w) ((C.chance_mem ..).2.trans (by split_ifs <;> norm_num))
    have lower := mono (p := (1 / 2) ^ 4) (by norm_num) (le_trans (by norm_num) (C.chance_mem w t (C.val t w)).1)
    rw [Rat.cast_one, logb_one] at upper
    rw [Rat.cast_pow, logb_pow, Nat.cast_ofNat] at lower
    constructor <;> linarith
  · -- Its square is at most `0.49`.
    have := mono (q := 1 / 2) (pow_pos (pos t w) 2)
      ((pow_le_pow_left₀ (pos t w).le (C.chance_mem ..).2 2).trans (by rw [ite_eq_right h]; norm_num))
    rw [Rat.cast_pow, logb_pow, Nat.cast_ofNat] at this
    linarith
  · rw [chance, ite_eq_right head, ite_eq_right tail, half]
  · obtain ⟨g, i, rfl, and⟩ := fresh.1.exists_arg
    rw [C.chance_arg and, (Shape.chance_mem _ (C.valid g) _ _ i).2.2 fresh.fair, half]

end Circuit

end FiveNGates
