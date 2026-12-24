import SatTimeSpace.Background.PolynomialTime.Decoding
import SatTimeSpace.LocalReduction.PathsAsRecords.Equations
/-!
# The records of the input

The input is a tree, made of a short part `q` and an array `A`. Its nodes are numbered so that the
children of each are computed from one bit of the array. This is what makes the reduction local.

Node 4 h is h in unary, node 4 h + 1 the subtree of `q` that starts at position h of its bit string,
node 4 h + 2 a subtree of the array, node 7 the array with its depth, and node 3 the whole input.
-/
namespace SatTimeSpace.Records
open scoped BinaryTree

/-! ## The short part -/

/-- A subtree starts at every position of the bit string of a tree. -/
theorem drop_serialize (T : Tree) (rest : List Bool) (k : ℕ) (hk : k < (serialize T).length) :
    ∃ T' rest', (serialize T ++ rest).drop k = serialize T' ++ rest' := by
  induction T generalizing rest k with
  | nil => exact ⟨.nil, rest, by rw [Nat.lt_one_iff.1 hk, List.drop_zero]⟩
  | node _ a b first second =>
    rcases k with _ | k
    · exact ⟨a △ b, rest, rfl⟩
    rw [serialize, List.cons_append, List.drop_succ_cons, List.append_assoc]
    rcases lt_or_ge k (serialize a).length with early | late
    · exact first _ k early
    obtain ⟨j, rfl⟩ := exists_add_of_le late
    rw [← List.drop_drop, List.drop_left]
    exact second _ j (by simpa [serialize] using hk)

/-- The subtree that starts at position `h`. -/
def subtree (q : Tree) (h : ℕ) : Tree := parse ((serialize q).drop h)

/-- Its first bit says whether it is a pair, and then its two halves follow. -/
theorem subtree_spec (q : Tree) (h : ℕ) :
    (((serialize q).drop h).headD false = true →
      h + 1 + (serialize (subtree q (h + 1))).length ≤ (serialize q).length ∧
      subtree q h = subtree q (h + 1) △ subtree q (h + 1 + (serialize (subtree q (h + 1))).length)) ∧
    (((serialize q).drop h).headD false = false → subtree q h = .nil) := by
  unfold subtree
  rcases le_or_gt (serialize q).length h with beyond | inside
  · rw [List.drop_eq_nil_of_le beyond]
    exact ⟨nofun, fun _ => rfl⟩
  obtain ⟨T, rest, whole⟩ := drop_serialize q [] h inside
  rw [List.append_nil] at whole
  rcases T with _ | ⟨_, a, b⟩
  · rw [whole]
    exact ⟨nofun, fun _ => parse_serialize _ _⟩
  have first : (serialize q).drop (h + 1) = serialize a ++ (serialize b ++ rest) := by
    rw [← List.drop_drop, whole, ← List.append_assoc]; rfl
  have second : (serialize q).drop (h + 1 + (serialize a).length) = serialize b ++ rest := by
    rw [← List.drop_drop, first, List.drop_left]
  have length := congrArg List.length first
  rw [List.length_drop, List.length_append] at length
  rw [first, parse_serialize, second, parse_serialize, whole, parse_serialize]
  exact ⟨fun _ => ⟨by omega, rfl⟩, nofun⟩

/-! ## The array -/

/-- The subtrees of an array of depth `d`. Number 2^k + j holds the bits whose index is j modulo
2^k. -/
def arrayNode (d : ℕ) (f : ℕ → Bool) (h : ℕ) : Tree :=
  if h = 0 ∨ d < h.log2 then .nil
  else full (d - h.log2) fun i => f (i * 2 ^ h.log2 + (h - 2 ^ h.log2))

theorem arrayNode_eq {d j : ℕ} {f : ℕ → Bool} (k : ℕ) (hk : k ≤ d) (hj : j < 2 ^ k) :
    arrayNode d f (2 ^ k + j) = full (d - k) fun i => f (i * 2 ^ k + j) := by
  have level : (2 ^ k + j).log2 = k := (Nat.log2_eq_iff (by omega)).2 (by omega)
  rw [arrayNode, level, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem arrayNode_root (d : ℕ) (f : ℕ → Bool) : arrayNode d f 1 = full d f := by
  simpa using arrayNode_eq (f := f) (j := 0) 0 d.zero_le one_pos

theorem arrayNode_children {d h : ℕ} (f : ℕ → Bool) (positive : h ≠ 0) (inner : h.log2 < d) :
    h + 2 * 2 ^ h.log2 < 2 * 2 ^ d ∧
    arrayNode d f h = arrayNode d f (h + 2 ^ h.log2) △ arrayNode d f (h + 2 * 2 ^ h.log2) := by
  have lower := Nat.log2_self_le positive
  have upper := Nat.lt_log2_self (n := h)
  generalize h.log2 = k at *
  obtain ⟨j, rfl⟩ := exists_add_of_le lower
  have : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right two_pos inner
  refine ⟨by omega, ?_⟩
  rw [show 2 ^ k + j + 2 ^ k = 2 ^ (k + 1) + j by omega,
    show 2 ^ k + j + 2 * 2 ^ k = 2 ^ (k + 1) + (2 ^ k + j) by omega,
    arrayNode_eq k inner.le (by omega), arrayNode_eq (k + 1) inner (by omega),
    arrayNode_eq (k + 1) inner (by omega), show d - k = d - (k + 1) + 1 by omega, full]
  congr! 4 <;> ring

/-! ## All nodes -/

/-- The nodes of the input (q, A). -/
def node (q : Tree) (A : BitArray) (u : ℕ) : Tree :=
  if u % 4 = 0 then enc (Unary.mk (u / 4))
  else if u % 4 = 1 then subtree q (u / 4)
  else if u % 4 = 2 then arrayNode A.logLength A.bit (u / 4)
  else if u = 3 then enc (q, A) else enc A

theorem node_unary (q : Tree) (A : BitArray) (h : ℕ) : node q A (4 * h) = enc (Unary.mk h) := by
  simp [node]

theorem node_short (q : Tree) (A : BitArray) (h : ℕ) : node q A (4 * h + 1) = subtree q h := by
  simp [node, Nat.mul_add_div]

theorem node_array (q : Tree) (A : BitArray) (h : ℕ) :
    node q A (4 * h + 2) = arrayNode A.logLength A.bit h := by
  simp [node, Nat.mul_add_div]

/-- The bit of the array that a node depends on. -/
def bitOf (u : ℕ) : ℕ := u / 4 - 2 ^ (u / 4).log2

/-- Whether a node is a pair, and its two children. -/
def children (q : Tree) (d u : ℕ) (b : Bool) : Children :=
  if u % 4 = 0 then (decide (0 < u), 0, 4 * (u / 4 - 1))
  else if u % 4 = 1 then (((serialize q).drop (u / 4)).headD false, 4 * (u / 4 + 1) + 1,
    4 * (u / 4 + 1 + (serialize (subtree q (u / 4 + 1))).length) + 1)
  else if u % 4 = 2 then
    if u / 4 = 0 ∨ d < (u / 4).log2 then (false, 0, 0)
    else if (u / 4).log2 < d then
      (true, 4 * (u / 4 + 2 ^ (u / 4).log2) + 2, 4 * (u / 4 + 2 * 2 ^ (u / 4).log2) + 2)
    else (b, 0, 0)
  else if u = 3 then (true, 1, 7) else (true, 4 * d, 6)

/-- The children `z` have numbers below `M`. If they were computed from the right bit of the array,
they are those of the tree `T`. -/
def AreChildren (q : Tree) (A : BitArray) (M : ℕ) (rightBit : Prop) (T : Tree) (z : Children) : Prop :=
  (z.1 = true → z.2.1 < M ∧ z.2.2 < M ∧ (rightBit → T = node q A z.2.1 △ node q A z.2.2)) ∧
  (¬ z.1 = true → rightBit → T = .nil)

section
variable {q T : Tree} {A : BitArray} {M i j : ℕ} {rightBit : Prop}

theorem AreChildren.nil : AreChildren q A M rightBit .nil (false, i, j) := ⟨nofun, fun _ _ => rfl⟩

theorem AreChildren.pair (hi : i < M) (hj : j < M) (halves : T = node q A i △ node q A j) :
    AreChildren q A M rightBit T (true, i, j) :=
  ⟨fun _ => ⟨hi, hj, fun _ => halves⟩, absurd rfl⟩

end

theorem children_spec (q : Tree) (A : BitArray) {M : ℕ} (hq : 4 * (serialize q).length + 4 ≤ M)
    (hA : 8 * 2 ^ A.logLength ≤ M) (u : ℕ) (hu : u < M) (b : Bool) :
    AreChildren q A M (b = A.bit (bitOf u)) (node q A u) (children q A.logLength u b) := by
  have : A.logLength < 2 ^ A.logLength := Nat.lt_two_pow_self
  rw [children, node]
  split_ifs with unary short array unused inner whole
  · obtain ⟨_ | h, rfl⟩ := Nat.dvd_of_mod_eq_zero unary
    · exact .nil
    rw [Nat.mul_div_cancel_left _ four_pos, decide_eq_true (by omega : 0 < 4 * (h + 1))]
    exact .pair (by omega) (by omega) (by rw [node_unary]; rfl)
  · cases firstBit : ((serialize q).drop (u / 4)).headD false
    · rw [(subtree_spec q _).2 firstBit]; exact .nil
    obtain ⟨inside, halves⟩ := (subtree_spec q _).1 firstBit
    exact .pair (by omega) (by omega) (by rwa [node_short, node_short])
  · rw [arrayNode, ite_eq_left unused]; exact .nil
  · obtain ⟨inside, halves⟩ := arrayNode_children A.bit (by omega) inner
    exact .pair (by omega) (by omega) (by rwa [node_array, node_array])
  · -- Only a leaf of the array depends on the bit.
    rw [arrayNode, ite_eq_right unused, Nat.sub_eq_zero_of_le (not_lt.1 inner), full, zero_mul, zero_add,
      ← bitOf]
    have positive : 0 < M := by omega
    cases b
    · exact ⟨nofun, fun _ same => by rw [← same]; rfl⟩
    · exact ⟨fun _ => ⟨positive, positive, fun same => by rw [← same]; rfl⟩, absurd rfl⟩
  · have root : subtree q 0 = q := by simpa [subtree] using parse_serialize q []
    exact .pair (by omega) (by omega) (by rw [node_short q A 0, root]; rfl)
  · exact .pair (by omega) (by omega) (by rw [node_unary, node_array q A 1, arrayNode_root]; rfl)

/-! ## The rules of a unit are computed quickly -/

@[pt] theorem bitOf_pt {α : Type} [Enc α] {u : α → ℕ} (hu : PolyTime u) :
    PolyTime fun x => bitOf (u x) := by
  unfold bitOf; pt

@[pt] theorem children_pt {α : Type} [Enc α] {q : α → Tree} {d u : α → ℕ} {b : α → Bool}
    (hq : PolyTime q) (hd : PolyTime d) (hu : PolyTime u) (hb : PolyTime b) :
    PolyTime fun x => children (q x) (d x) (u x) (b x) := by
  unfold children subtree; pt

@[pt] theorem rulesOf_pt {α : Type} [Enc α] {M u : α → ℕ} {kids : α → Children}
    {row : α → Row} (hM : PolyTime M) (hu : PolyTime u) (hn : PolyTime kids) (hc : PolyTime row) :
    PolyTime fun x => rulesOf (M x) (u x) (kids x) (row x) := by
  unfold rulesOf unitRules; pt

/-- The logarithm of M. There is room for the path, the program and both inputs. -/
def logUnits (p : RunDescription) : ℕ := p.2.2.2.val + lg p + 5

/-- The rules of unit `u`, if the bit of the array at `bitOf u` is `b`. -/
def rules (p : RunDescription) (u : ℕ) (b : Bool) : List (List Equation) :=
  rulesOf (2 ^ logUnits p) u (children p.2.1 p.2.2.1.val u b)
    ((Data.dec p.1 : List Row).getD (u - 2 * 2 ^ logUnits p) (0, 0, 0))

theorem rules_pt : PolyTime3 rules := by
  unfold rules logUnits; pt

end SatTimeSpace.Records
