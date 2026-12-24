import ConstantNoise.Compression.Transitions
import Shared.Probability.Computing.Digits

/-! # Computing the law of the scaled biases at each node

We keep lower bounds on the 65 probabilities of |t| as the digits of one large number, in base 2^98. A step from a node to its
two children is then a few multiplications of large numbers, which the kernel does quickly. -/

noncomputable section
namespace ConstantNoise.Compression
open Finset
variable {ν : Law ℤ} {P i j : ℕ}

/-! ## Digits of large numbers -/

/-- A sum, in a form that the kernel evaluates directly. -/
def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i sum => Nat.add sum (f i)) n

/-- `width` bits of `N`, from the bit `first` on. -/
def slice (N first width : ℕ) : ℕ := Nat.land (Nat.shiftRight N first) (Nat.sub (Nat.shiftLeft 1 width) 1)

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem slice_eq_digit (N width k : ℕ) : slice N (width * k) width = PackedLaw.digit width N k := by
  show N >>> (width * k) &&& (1 <<< width - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, PackedLaw.digit]

theorem slice_sum {width n k : ℕ} {a : ℕ → ℕ} (small : ∀ j ∈ range n, a j < 2 ^ width) (lt : k < n) :
    slice (∑ j ∈ range n, a j * 2 ^ (width * j)) (width * k) width = a k := by
  have place (k) : ∑ j ∈ range n with j = k, a j = if k ∈ range n then a k else 0 := by rw [sum_filter, sum_ite_eq']
  simp only [slice_eq_digit, pow_mul]
  rw [PackedLaw.digit_sum _ a (fun j => j) fun k => ?_] <;> rw [place]
  · exact ite_eq_left (mem_range.2 lt)
  · split
    exacts [small k ‹_›, Nat.two_pow_pos _]

/-! ## One step -/

/-- The lower bound on the probability of `i`, in units of 2^-41. A digit has 54 more bits, which are dropped. -/
def massAt (P i : ℕ) : ℕ := Nat.shiftRight (slice P (Nat.mul 98 i) 98) 54

/-- The number whose 132 digits are the weights of a transition. It has 132 · 98 = 12936 bits. -/
def packed (i j : ℕ) : ℕ := transition i j fun c => 1 <<< (98 * c)

/-- The transitions for `i` and all j ≤ i, side by side. By symmetry, those with j < i count twice. -/
def packedRow (i : ℕ) : ℕ := sumTo (i + 1) fun j => ((if j = i then 1 else 2) * packed i j) <<< (12936 * j)

/-- The bounds for the left child, followed by those for the right child. -/
def children (P : ℕ) : ℕ :=
  (fun rows => sumTo 65 fun j => Nat.mul (massAt P j) (slice rows (Nat.mul 12936 j) 12936))
    (sumTo 65 fun i => Nat.mul (massAt P i) (packedRow i))

def rightHalf (P : ℕ) : ℕ := P >>> (98 * 66)

theorem massAt_rightHalf (P i : ℕ) : massAt (rightHalf P) i = massAt P (66 + i) := by
  rw [rightHalf]
  generalize 66 = a
  simp only [massAt, slice, Nat.mul_eq, Nat.shiftRight_eq, Nat.mul_add, Nat.shiftRight_add]

theorem packed_eq (hi : i ∈ range 65) (hj : j ∈ range 65) : packed i j = ∑ c ∈ range 132, weight i j c * 2 ^ (98 * c) := by
  simp only [packed, transition_eq hi hj, Nat.one_shiftLeft, Nat.cast_id]

theorem sum_triangle (f : ℕ → ℕ → ℕ) (symm : ∀ i j, f i j = f j i) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range (i + 1), (if j = i then 1 else 2) * f i j = ∑ i ∈ range n, ∑ j ∈ range n, f i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ,
      sum_congr rfl (f := fun j => (if j = n then 1 else 2) * f n j) fun j mem => by rw [ite_eq_right (mem_range.1 mem).ne]]
    simp only [sum_range_succ, sum_add_distrib, ite_true, ← mul_sum, symm _ n]
    ring

section Total
variable (total : ∑ i ∈ range 65, massAt P i ≤ 2 ^ 41)
include total

theorem sum_massAt_mul_le {f : ℕ → ℕ} {bound : ℕ} (h : ∀ i ∈ range 65, f i ≤ bound) :
    ∑ i ∈ range 65, massAt P i * f i ≤ 2 ^ 41 * bound :=
  (sum_le_sum fun i mem => Nat.mul_le_mul_left _ (h i mem)).trans ((sum_mul ..).ge.trans (Nat.mul_le_mul_right _ total))

/-- In the weighted sum of the rows, the blocks for different j do not run into each other. -/
theorem children_eq : children P = ∑ i ∈ range 65, ∑ j ∈ range 65, massAt P i * (massAt P j * packed i j) := by
  have cut {i} (mem : i ∈ range 65) (f : ℕ → ℕ) : ∑ j ∈ range (i + 1), f j = ∑ j ∈ range 65, if j ≤ i then f j else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext; simp only [mem_filter, mem_range] at mem ⊢; omega) fun _ _ => rfl
  let block (j) := ∑ i ∈ range 65, massAt P i * if j ≤ i then (if j = i then 1 else 2) * packed i j else 0
  have rows : ∑ i ∈ range 65, massAt P i * packedRow i = ∑ j ∈ range 65, block j * 2 ^ (12936 * j) := by
    simp only [block, sum_mul, packedRow, sumTo_eq, Nat.shiftLeft_eq]
    rw [sum_comm]
    refine sum_congr rfl fun i mem => ?_
    rw [cut mem, mul_sum]
    exact sum_congr rfl fun j _ => by split <;> simp only [mul_assoc, mul_zero, zero_mul]
  have fits (j) (hj : j ∈ range 65) : block j < 2 ^ 12936 := by
    obtain ⟨top, e, le⟩ : ∃ top, 12936 = 98 + top ∧ ∀ c < 132, 98 * c ≤ top := ⟨12838, rfl, by omega⟩
    have small (i) (hi : i ∈ range 65) : packed i j ≤ 2 ^ 14 * 2 ^ top := by
      rw [packed_eq hi hj, ← sum_weight hi hj, sum_mul]
      exact sum_le_sum fun c mem => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (le c (mem_range.1 mem)))
    refine (sum_massAt_mul_le total (bound := 2 ^ 15 * 2 ^ top) fun i hi => ?_).trans_lt ?_
    · have := small i hi
      split_ifs <;> omega
    · have := Nat.two_pow_pos top
      rw [e, pow_add]
      omega
  rw [← sum_triangle _ fun i j => by rw [packed, packed, transition_comm, mul_left_comm]]
  simp only [children, sumTo_eq, Nat.mul_eq, rows]
  rw [sum_congr rfl fun j hj => by rw [slice_sum fits (mem_range.1 hj), mul_sum], sum_comm]
  refine sum_congr rfl fun i mem => ?_
  rw [cut mem]
  exact sum_congr rfl fun j _ => by split <;> ring

/-- No digit overflows, so the digits of `children P` are what they should be. -/
theorem slice_children {c : ℕ} (lt : c < 132) :
    slice (children P) (98 * c) 98 = ∑ i ∈ range 65, massAt P i * ∑ j ∈ range 65, massAt P j * weight i j c := by
  have fits (c) (mem : c ∈ range 132) : ∑ i ∈ range 65, massAt P i * ∑ j ∈ range 65, massAt P j * weight i j c < 2 ^ 98 :=
    (sum_massAt_mul_le total fun i hi => sum_massAt_mul_le total fun j hj =>
      (single_le_sum (fun _ _ => Nat.zero_le _) mem).trans (sum_weight hi hj).le).trans_lt (by norm_num)
  rw [← slice_sum (width := 98) fits lt]
  refine congrArg (slice · _ _) ?_
  simp only [children_eq total, sum_mul, mul_sum, sum_comm (s := range 132)]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [packed_eq hi hj, mul_sum, mul_assoc]

end Total

/-! ## The step keeps lower bounds -/

/-- The number `P` holds lower bounds on the law of |t|. -/
def Bounds (P : ℕ) (ν : Law ℤ) : Prop :=
  ∀ φ : ℕ → ℝ, (∀ i, 0 ≤ φ i) → ∑ i ∈ range 65, massAt P i * φ i ≤ 2 ^ 41 * ν.ex (φ ·.natAbs)

/-- At the root every scaled bias is 56. -/
def rootMasses : ℕ := 1 <<< (98 * 56 + 95)

theorem bounds_root : Bounds rootMasses (.pure 56) := by
  intro φ _
  have masses : ∀ i ∈ range 65, massAt rootMasses i = if i = 56 then 2 ^ 41 else 0 := by decide +kernel
  rw [sum_eq_single_of_mem 56 (by simp) fun i mem ne => by simp [masses i mem, ne], masses 56 (by simp)]
  norm_num [Law.ex_pure]

theorem Bounds.total (h : Bounds P ν) : ∑ i ∈ range 65, massAt P i ≤ 2 ^ 41 := by
  have le := h (fun _ => 1) fun _ => zero_le_one
  simp only [Law.ex_const, mul_one] at le
  exact_mod_cast le

theorem Bounds.both (h : Bounds P ν) (inRange : InRange ν) {φ : ℕ → ℝ} (nonneg : ∀ i, 0 ≤ φ i) :
    ∑ c ∈ range 132, massAt (children P) c * φ c ≤
      2 ^ 41 * ((leftLaw ν).ex (φ ·.natAbs) + (rightLaw ν).ex fun t => φ (66 + t.natAbs)) := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 54)
  calc _ ≤ ∑ c ∈ range 132, slice (children P) (98 * c) 98 * φ c := by
        simp only [mul_sum, ← mul_assoc]
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (nonneg c)
        rw [show massAt (children P) c = slice (children P) (98 * c) 98 / 2 ^ 54 from Nat.shiftRight_eq_div_pow ..]
        exact_mod_cast Nat.mul_div_le _ (2 ^ 54)
    _ = ∑ i ∈ range 65, massAt P i * ∑ j ∈ range 65, massAt P j * transition i j φ := by
        rw [sum_congr rfl fun c mem => by rw [slice_children h.total (mem_range.1 mem)]]
        simp only [Nat.cast_sum, Nat.cast_mul, sum_mul, mul_sum, sum_comm (s := range 132)]
        exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [transition_eq hi hj, mul_sum, mul_assoc]
    _ ≤ 2 ^ 41 * ν.ex fun t => ∑ j ∈ range 65, massAt P j * transition t.natAbs j φ :=
        h _ fun i => sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (transition_nonneg nonneg i j)
    _ ≤ 2 ^ 41 * ν.ex fun t => 2 ^ 41 * ν.ex fun t' => transition t.natAbs t'.natAbs φ :=
        mul_le_mul_of_nonneg_left (Law.ex_mono _ fun t => h _ (transition_nonneg nonneg _)) (by positivity)
    _ = _ := by
        rw [Law.ex_const_mul, ex_transition inRange]
        ring

theorem Bounds.left (h : Bounds P ν) (inRange : InRange ν) : Bounds (children P) (leftLaw ν) := by
  intro φ nonneg
  have both := h.both inRange (φ := fun c => if c < 65 then φ c else 0) fun c => by split; exacts [nonneg c, le_rfl]
  rw [sum_range_add _ 65 67] at both
  simp +contextual (disch := omega) only [ite_eq_right, mul_zero, sum_const_zero, add_zero, Law.ex_const] at both
  rw [sum_congr rfl fun c mem => by rw [ite_eq_left (mem_range.1 mem)]] at both
  exact both.trans (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun t => by split; exacts [le_rfl, nonneg _]) (by positivity))

theorem Bounds.right (h : Bounds P ν) (inRange : InRange ν) : Bounds (rightHalf (children P)) (rightLaw ν) := by
  intro φ nonneg
  have both := h.both inRange (φ := fun c => if c < 66 then 0 else φ (c - 66)) fun c => by split; exacts [le_rfl, nonneg _]
  rw [sum_range_add _ 66 66, sum_eq_zero fun c mem => by rw [ite_eq_left (mem_range.1 mem), mul_zero], sum_range_succ,
    Law.ex_congr_support (leftLaw ν) fun t mem => ite_eq_left (by have := abs_le.1 (inRange.left t mem); omega)] at both
  simp (disch := omega) only [ite_eq_right, Nat.add_sub_cancel_left, zero_add, Law.ex_const] at both
  simp only [massAt_rightHalf]
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (nonneg _))).trans both

/-- An upper bound on the probability that a position is forced, in units of 2^-47. -/
def forcedMass (P : ℕ) : ℕ := 2 ^ 47 - sumTo 65 fun i => Nat.mul (massAt P i) (Nat.sub 64 i)

theorem Bounds.forced (h : Bounds P ν) (inRange : InRange ν) : (ν.bind isForced).pr (· = true) ≤ forcedMass P / 2 ^ 47 := by
  have unforced (t) (mem : t ∈ ν.support) : ((64 - t.natAbs : ℕ) : ℝ) = 64 - 64 * (isForced t).pr (· = true) := by
    rw [Nat.cast_sub (by have := abs_le.1 (inRange t mem); omega), Law.pr_eq, ex_isForced (inRange t mem)]
    simp
    ring
  have free := h (fun i => (64 - i : ℕ)) fun _ => Nat.cast_nonneg _
  rw [ν.ex_congr_support unforced, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_bind] at free
  have rest : 2 ^ 47 ≤ forcedMass P + ∑ i ∈ range 65, massAt P i * (64 - i) := by rw [forcedMass, sumTo_eq]; exact le_tsub_add
  replace rest := (Nat.cast_le (α := ℝ)).2 rest
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at rest
  linarith

end ConstantNoise.Compression
