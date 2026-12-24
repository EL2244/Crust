import ConcreteGap.Extraction.Code.Elimination

/-!
# Many eliminations at once

We need the ranks of thousands of small matrices. So the kernel treats them side by side, one in each *lane*. A list of
large numbers stands for one small number in each lane: the digit `c` of the number in the lane `u` is the digit `u` of the
`c`-th member of the list.
-/

namespace ConcreteGap.Code.Sliced
open Finset

/-- The number in the lane `u`. -/
def lane (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.bit (a.testBit u) (lane u l)

/-- XOR, in each lane. -/
def add : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, l' => (a ^^^ l'.headD 0) :: add l l'.tail

/-- Keeps the lanes that `flag` marks, and clears the others. -/
def keep (flag : ℕ) (v : List ℕ) : List ℕ := v.map flag.land

/-- Marks the lanes in which `v` has the highest bit of `b`. Where `b` is zero, the marks are those of `flag`. -/
def atPivot (flag : ℕ) : (b v : List ℕ) → ℕ
  | [], _ => flag
  | a :: b, v => atPivot (flag ^^^ (a &&& (flag ^^^ v.headD 0))) b v.tail

/-- `Code.eliminate`, in each lane. -/
def reduce : List (List ℕ) → List ℕ → List ℕ
  | [], v => v
  | b :: rest, v => add (reduce rest v) (keep (atPivot 0 b (reduce rest v)) b)

/-- `Code.basis`, in each lane, but with the zero vectors left in. -/
def echelon : List (List ℕ) → List (List ℕ)
  | [] => []
  | v :: rest => reduce (echelon rest) v :: echelon rest

/-- Doubles the weight of each lane once for each of the vectors that is zero there. -/
def doubleAtZeros (weight : List ℕ) : List (List ℕ) → List ℕ
  | [] => weight
  | v :: rest =>
    let w := doubleAtZeros weight rest
    add (0 :: w) (keep (v.foldr Nat.lor 0) (add (0 :: w) w))

/-- Adds the lane `h + u` and a carry to the lane `u`. -/
def addShifted (h carry : ℕ) : List ℕ → List ℕ
  | [] => [carry]
  | a :: l => (a ^^^ a >>> h ^^^ carry) :: addShifted h (a &&& a >>> h ||| carry &&& (a ^^^ a >>> h)) l

/-- The sum of the first `2 ^ k` lanes. -/
def total : ℕ → List ℕ → ℕ
  | 0, w => lane 0 w
  | k + 1, w => total k (addShifted (2 ^ k) 0 w)

/-- The sum of those members of a list that the digits of `u` choose. -/
def subsetSum {G : Type} [AddMonoid G] : List G → ℕ → G
  | [], _ => 0
  | g :: l, u => if u < 2 ^ l.length then subsetSum l u else g + subsetSum l (u - 2 ^ l.length)

/-- The parities of all subsets of some bits, one in each lane. -/
def parities : List Bool → ℕ
  | [] => 0
  | b :: l => parities l % 2 ^ 2 ^ l.length ||| ((bif b then 2 ^ 2 ^ l.length - 1 else 0) ^^^ parities l) <<< 2 ^ l.length

variable (u : ℕ)

theorem lane_eq (v : List ℕ) : lane u v = Nat.bit ((v.headD 0).testBit u) (lane u v.tail) := by
  cases v <;> simp [lane, Nat.bit]

theorem lane_add (v v' : List ℕ) : lane u (add v v') = lane u v ^^^ lane u v' := by
  induction v generalizing v' with
  | nil => exact (Nat.zero_xor _).symm
  | cons a v ih => rw [add, lane, lane, lane_eq u v', Nat.xor_bit, ih, Nat.testBit_xor]

theorem lane_keep (flag : ℕ) (v : List ℕ) : lane u (keep flag v) = if flag.testBit u then lane u v else 0 := by
  induction v with
  | nil => exact (ite_self 0).symm
  | cons a v ih =>
    change Nat.bit ((flag &&& a).testBit u) (lane u (keep flag v)) = _
    rw [ih, Nat.testBit_and]
    cases flag.testBit u <;> rfl

theorem testBit_atPivot (flag : ℕ) (b v : List ℕ) :
    (atPivot flag b v).testBit u = if lane u b = 0 then flag.testBit u else (lane u v).testBit (lane u b).log2 := by
  induction b generalizing flag v with
  | nil => rfl
  | cons a b ih =>
    rw [atPivot, ih, lane, lane_eq u v, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
    generalize a.testBit u = low, (v.headD 0).testBit u = c, lane u b = high
    by_cases zero : high = 0
    · subst zero
      cases low
      · simp [Nat.bit]
      · rw [ite_eq_left rfl, ite_eq_right (by decide), show (Nat.bit true 0).log2 = 0 by decide, Nat.testBit_bit_zero]
        cases flag.testBit u <;> cases c <;> rfl
    · have two : 2 ≤ Nat.bit low high := by rw [Nat.bit_val]; omega
      rw [ite_eq_right zero, ite_eq_right (by omega), Nat.log2_def (Nat.bit low high), ite_eq_left two, Nat.bit_div_two, Nat.testBit_bit_succ]

theorem lane_reduce (B : List (List ℕ)) (v : List ℕ) :
    lane u (reduce B v) = eliminate ((B.map (lane u)).filter (· ≠ 0)) (lane u v) := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [reduce, lane_add, lane_keep, testBit_atPivot, ih, List.map_cons]
    by_cases zero : lane u b = 0
    · simp [zero]
    · rw [List.filter_cons_of_pos (by simpa), eliminate_cons, clear_eq, ite_eq_right zero]
      split_ifs <;> simp

theorem lane_echelon (l : List (List ℕ)) : ((echelon l).map (lane u)).filter (· ≠ 0) = basis (l.map (lane u)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [echelon, List.map_cons, List.filter_cons, lane_reduce, ih, List.map_cons, basis]
    simp [cond_eq_ite]

theorem length_echelon (l : List (List ℕ)) : (echelon l).length = l.length := by induction l <;> simp [echelon, *]

theorem lane_doubleAtZeros (weight : List ℕ) (B : List (List ℕ)) :
    lane u (doubleAtZeros weight B) * 2 ^ ((B.map (lane u)).filter (· ≠ 0)).length = 2 ^ B.length * lane u weight := by
  have nonzero (v : List ℕ) : (v.foldr Nat.lor 0).testBit u = true ↔ lane u v ≠ 0 := by
    induction v with
    | nil => simp [lane]
    | cons a v ih =>
      rw [List.foldr_cons, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, ih, lane, Nat.bit_val]
      cases a.testBit u <;> simp
  induction B with
  | nil => simp [doubleAtZeros]
  | cons v B ih =>
    rw [doubleAtZeros, lane_add, lane_keep, lane_add, List.map_cons, List.length_cons, pow_succ', mul_assoc, ← ih]
    by_cases zero : lane u v = 0
    · simp [nonzero, zero, lane, Nat.bit_val, mul_assoc]
    · rw [ite_eq_left ((nonzero v).2 zero), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, List.filter_cons_of_pos (by simpa),
        List.length_cons]
      ring

/-- The weight of a lane is multiplied by two to the number of vectors minus their rank. -/
theorem lane_doubleAtZeros_echelon (weight : List ℕ) (l : List (List ℕ)) :
    lane u (doubleAtZeros weight (echelon l)) * 2 ^ (basis (l.map (lane u))).length = 2 ^ l.length * lane u weight := by
  rw [← lane_echelon, lane_doubleAtZeros, length_echelon]

theorem lane_addShifted (h carry : ℕ) (w : List ℕ) :
    lane u (addShifted h carry w) = lane u w + lane (h + u) w + (carry.testBit u).toNat := by
  induction w generalizing carry with
  | nil => simp [addShifted, lane, Nat.bit_val]
  | cons a w ih =>
    simp only [addShifted, lane, ih, Nat.bit_val, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
    cases a.testBit u <;> cases a.testBit (h + u) <;> cases carry.testBit u <;> simp <;> omega

theorem total_eq (k : ℕ) (w : List ℕ) : total k w = ∑ u ∈ range (2 ^ k), lane u w := by
  induction k generalizing w with
  | zero => simp [total]
  | succ k ih => rw [total, ih, pow_succ, mul_two, sum_range_add]; simp [lane_addShifted, sum_add_distrib]

variable {G : Type} [AddMonoid G] {u}

theorem testBit_parities {φ : G → Bool} (linear : ∀ g g', φ (g + g') = (φ g ^^ φ g')) {l : List G} (lt : u < 2 ^ l.length) :
    (parities (l.map φ)).testBit u = φ (subsetSum l u) := by
  induction l generalizing u with
  | nil => simpa [parities, subsetSum] using linear 0 0
  | cons g l ih =>
    rw [List.length_cons] at lt
    rw [List.map_cons, parities, subsetSum, List.length_map]
    split_ifs with low
    · simp [low, ih low, Nat.not_le.2 low]
    · have high : u - 2 ^ l.length < 2 ^ l.length := by omega
      rw [linear]
      cases φ g <;> simp [low, Nat.not_lt.1 low, ih high, high]

end ConcreteGap.Code.Sliced
