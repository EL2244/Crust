import ThreeXors.Pads.Tree.ShapeOfTree
import Foundations.Math.Growth

/-! # The sizes of the segments

A segment needs many more columns than there are coordinates below it, and many more coordinates than columns
(`Shape.Fits`). So the sizes are defined by recursion from the bottom up (`sizedShape`), and the segments are
consecutive intervals of coordinates (`sizedFloor`). This follows Construction 18.13, with other constants. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset Filter

/-- The inequalities that a tree on `n` coordinates has to satisfy, where `floor` gives the segment of each coordinate.
Here `ka` bounds the number of nodes whose sets must overlap, `k * u` is the paper's ℓ, `m` bounds the numbers of
regions and parts, and `g` is the number of copies in Theorem 18.17. The field `wide` gives each segment enough columns
for splitting, and `big` gives it enough coordinates for random columns to overlap. -/
structure Shape.Fits (τ : Shape) {n : ℕ} (floor : Fin n → τ.Floor) (ka k m a g u : ℕ) : Prop where
  /-- Each zone has more tiers than there are nodes to intersect. -/
  blocks : ka < τ.half
  /-- A tier has more segments than these nodes can leave out or part ways on. -/
  floors : ka * τ.h + ka ^ 2 < τ.steps + τ.h
  g_pos : 0 < g
  /-- The rule of Theorem 18.17 has at least (log n)^a windows. -/
  le_players : Nat.clog 2 n ^ a ≤ g ^ τ.h
  players_le : g ^ τ.h ≤ n
  /-- A node has at most `2 ^ u` products. -/
  index : τ.h * 2 ^ g ≤ 2 ^ u
  chunk : 3 ≤ u
  parts : m ≤ 2 ^ u
  card_floor : Fintype.card τ.Floor ≤ 2 ^ u
  card_node : Fintype.card τ.Node ≤ 2 ^ u
  cols : ∀ φ, τ.cols φ ≤ n
  /-- A segment has many more columns than there are coordinates below it. -/
  wide : ∀ φ, 4 * g ^ ((g + 1) * τ.h + 2) *
    (u + 8 * (k * u) + g * #{x | τ.rank (floor x) < τ.rank φ} + g + τ.t + 1) ≤ τ.cols φ
  /-- A segment has many more coordinates than a power of the ratio of its columns to the `t` that a step picks. -/
  big : ∀ φ, 8 * (k * u + 10 * (k * u) + 2) * (4 * m ^ 2 * τ.cols φ) ^ (2 * ka) ≤ #{x | floor x = φ} * τ.t ^ (2 * ka)

/-- A tree that fits still fits when ℓ is made smaller. -/
theorem Shape.Fits.mono {τ : Shape} {n : ℕ} {floor : Fin n → τ.Floor} {ka k k' m a g u : ℕ}
    (h : τ.Fits floor ka k m a g u) (le : k' ≤ k) : τ.Fits floor ka k' m a g u :=
  { h with wide φ := le_trans (by gcongr) (h.wide φ), big φ := le_trans (by gcongr) (h.big φ) }

/-- The combined size of the first `r` segments, in units of `t`. If the lower segments have the total size `x`, then
the next one has `y = A (b + x)` columns and `c y ^ e + y` coordinates. -/
def total (A b c e : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => total A b c e r + (c * (A * (b + total A b c e r)) ^ e + A * (b + total A b c e r))

theorem total_mono (A b c e : ℕ) : Monotone (total A b c e) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The interval containing `x`, where the natural numbers are split at the points `S r` into `R` consecutive
intervals and the last interval takes all that remains. -/
def intervalOf {R : ℕ} (hR : 0 < R) (S : ℕ → ℕ) (x : ℕ) : Fin R :=
  ⟨Nat.findGreatest (S · ≤ x) (R - 1), (Nat.findGreatest_le _).trans_lt (Nat.sub_one_lt hR.ne')⟩

theorem intervalOf_le_iff {R : ℕ} {hR : 0 < R} {S : ℕ → ℕ} {x i : ℕ} :
    intervalOf hR S x ≤ i ↔ ∀ r : Fin R, S r ≤ x → r ≤ i :=
  ⟨fun h r hr => (Nat.le_findGreatest (Nat.le_sub_one_of_lt r.2) hr).trans h, fun h =>
    (Nat.eq_zero_or_pos _).elim (·.le.trans i.zero_le) fun pos =>
      h (intervalOf hR S x) (Nat.findGreatest_of_ne_zero (P := (S · ≤ x)) rfl pos.ne')⟩

/-- At most `S r` coordinates come before the interval `r`, and it has at least `S (r + 1) - S r` of its own. -/
theorem card_intervalOf {n R : ℕ} (hR : 0 < R) {S : ℕ → ℕ} (mono : Monotone S) (hn : S R ≤ n) (r : Fin R) :
    #{x : Fin n | intervalOf hR S x < r} ≤ S r ∧ S (r + 1) ≤ S r + #{x : Fin n | intervalOf hR S x = r} := by
  have le (x : ℕ) (h : S r ≤ x) : r ≤ intervalOf hR S x := intervalOf_le_iff.1 le_rfl r h
  constructor
  · rw [← card_range (S r)]
    refine card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn
    simpa using mt (le x) (by simpa using hx)
  · rw [← Nat.sub_le_iff_le_add', ← Nat.card_Ico]
    refine card_le_card_of_surjOn Fin.val fun y hy => ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.1 hy
    let x : Fin n := ⟨y, h₂.trans_le ((mono r.2).trans hn)⟩
    refine ⟨x, (mem_filter_univ x).2 (le_antisymm (intervalOf_le_iff.2 fun j hj => ?_) (le x h₁)), rfl⟩
    exact Nat.le_of_lt_succ (mono.reflect_lt (hj.trans_lt h₂))

theorem Shape.rank_eq {τ : Shape} (φ : τ.Floor) : τ.rank φ = finProdFinEquiv φ := by
  simp [Shape.rank, add_comm, mul_comm]

/-- The coordinates from `S r` up to `S (r + 1)` form the segment of rank `r`. -/
def Shape.floorOf (τ : Shape) (half : 0 < τ.half) (S : ℕ → ℕ) (x : ℕ) : τ.Floor :=
  finProdFinEquiv.symm (intervalOf (by positivity [τ.steps_pos]) S x)

/-- An upper bound on the number of coordinates below a segment, and a lower bound on the number in it. -/
theorem Shape.card_floorOf (τ : Shape) (half : 0 < τ.half) {n : ℕ} {S : ℕ → ℕ} (mono : Monotone S)
    (hn : S (2 * τ.half * (τ.steps + τ.h)) ≤ n) (φ : τ.Floor) :
    #{x : Fin n | τ.rank (τ.floorOf half S x) < τ.rank φ} ≤ S (τ.rank φ) ∧
      S (τ.rank φ + 1) ≤ S (τ.rank φ) + #{x : Fin n | τ.floorOf half S x = φ} := by
  simpa only [floorOf, rank_eq, Equiv.apply_symm_apply, Equiv.symm_apply_eq, Fin.lt_def] using
    card_intervalOf _ mono hn (finProdFinEquiv φ)

/-- The combined size of the first `r` segments of `sizedShape`, in units of `t`, for `u = w t`. It plays the part of
s_r in Construction 18.13. -/
def units (ka k m h g w r : ℕ) : ℕ :=
  total (4 * g ^ ((g + 1) * h + 2) * g) (w * (8 * k + 1) + 3) (8 * (11 * (k * w) + 2) * (4 * m ^ 2) ^ (2 * ka))
    (2 * ka) r

/-- The condition `big` of `Shape.Fits`, for a segment with `t y` columns and `N` coordinates, follows from a bound on
`N / t` in which `t` does not occur. -/
theorem big_of_le {M e k w t y N : ℕ} (ht : 0 < t) (h : t * (8 * (11 * (k * w) + 2) * M ^ e * y ^ e) ≤ N) :
    8 * (k * (w * t) + 10 * (k * (w * t)) + 2) * (M * (t * y)) ^ e ≤ N * t ^ e :=
  calc _ ≤ 8 * (k * (w * t) + 10 * (k * (w * t)) + 2 * t) * (M * (t * y)) ^ e := by
        gcongr
        omega
    _ = t * (8 * (11 * (k * w) + 2) * M ^ e * y ^ e) * t ^ e := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- The tree that the main theorems use, for `u = w t` and `ℓ = k u`. It has `2 (ka + 1)` tiers, and a path leaves out
`2 a` segments of each. -/
def sizedShape (ka k m a w : ℕ) {g t : ℕ} (hg : 0 < g) (ht : 0 < t) : Shape where
  half := ka + 1
  h := 2 * a
  steps := ka * (2 * a + ka) + 1
  t := t
  cols φ := t * (4 * g ^ ((g + 1) * (2 * a) + 2) * g *
    (w * (8 * k + 1) + 3 + units ka k m (2 * a) g w (φ.1 * (ka * (2 * a + ka) + 1 + 2 * a) + φ.2)))
  steps_pos := Nat.succ_pos _
  t_pos := ht
  t_le _ := Nat.le_mul_of_pos_right _ (by positivity)

/-- The segment of each coordinate in the tree `sizedShape`. -/
def sizedFloor (ka k m a w : ℕ) {g t : ℕ} (hg : 0 < g) (ht : 0 < t) {n : ℕ} :
    Fin n → (sizedShape ka k m a w hg ht).Floor :=
  fun x => Shape.floorOf _ ka.succ_pos (fun r => t * units ka k m (2 * a) g w r) x

end Pke.Keys
