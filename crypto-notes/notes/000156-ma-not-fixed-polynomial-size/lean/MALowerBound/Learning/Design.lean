import MALowerBound.Background.Fields
import Shared.Algebra.Polynomial.Roots
import Shared.Probability.Basic

/-!
# The Nisan–Wigderson design (Section 8.2)

Many points are read from one seed, in such a way that any two of the first `T` share at most `log T` bits. Write a
point `x` into one place of the seed. As `x` varies, each of the other points has at most `T` possibilities, so one
small table holds all their values.

A seed has a column for each bit of a point, and its rows are the elements of a small field. The point number `s` takes
from the column `u` the row `P(u)`, where the coefficients of the polynomial `P` are the binary digits of `s`.
-/

noncomputable section

namespace MALowerBound

open Complexity Finset Polynomial

variable {𝔽 : BinaryFields} {M κ T s s' : ℕ}

/-- The element whose bits are the binary digits of `n`. -/
def element (𝔽 : BinaryFields) (κ n : ℕ) : 𝔽 κ := 𝔽.bits.symm fun i => n.testBit i

theorem element_inj {m n : ℕ} (hm : m < 2 ^ (κ + 1)) (hn : n < 2 ^ (κ + 1)) (h : element 𝔽 κ m = element 𝔽 κ n) :
    m = n := by
  simpa only [Nat.ofBits_testBit, Nat.mod_eq_of_lt, hm, hn] using congrArg Nat.ofBits (𝔽.bits.symm.injective h)

/-! ## The design -/

/-- The positions of the bits of a point. -/
abbrev Position (M κ : ℕ) : Type := Fin M × Fin (κ + 1)

/-- The row in which the point number `s` finds its bit `u`. There are more rows than a point has bits. -/
def design (𝔽 : BinaryFields) (s : ℕ) (u : Position M κ) : 𝔽 (M * (κ + 1)).log2 :=
  ∑ k ∈ range (s.log2 + 1), if s.testBit k then element 𝔽 _ (u.2 + (κ + 1) * u.1) ^ k else 0

/-- The bits that two points share. -/
def overlap (𝔽 : BinaryFields) (M κ s s' : ℕ) : Finset (Position M κ) := {u | design 𝔽 s u = design 𝔽 s' u}

/-- **Fact 8.2.** Two of the first `T` points share at most `log T` bits. -/
theorem card_overlap_le (hs : s < T) (hs' : s' < T) (ne : s ≠ s') : #(overlap 𝔽 M κ s s') ≤ T.log2 := by
  let P (s : ℕ) : (𝔽 (M * (κ + 1)).log2)[X] := ∑ k ∈ range (s.log2 + 1) with s.testBit k, X ^ k
  have high {s n k : ℕ} (le : s ≤ n) (h : n.log2 < k) : s.testBit k = false :=
    Nat.testBit_lt_two_pow (le.trans_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos h)))
  have digit (s k : ℕ) : (P s).coeff k = if s.testBit k then 1 else 0 := by
    rcases lt_or_ge k (s.log2 + 1) with h | h
    · simp [P, coeff_X_pow, h]
    · simp [P, coeff_X_pow, high le_rfl h]
  have nonzero : P s - P s' ≠ 0 := fun h => ne <| Nat.eq_of_testBit_eq fun k => by
    have same := digit s k
    rw [sub_eq_zero.1 h, digit] at same
    split_ifs at same <;> simp_all
  have degree : (P s - P s').natDegree ≤ T.log2 :=
    natDegree_le_iff_coeff_eq_zero.2 fun k h => by simp [digit, high hs.le h, high hs'.le h]
  have small (u : Position M κ) := (finProdFinEquiv u).2.trans Nat.lt_log2_self
  refine le_trans (card_le_card fun u => ?_) <| (card_filter_eval_comp_eq_zero_le nonzero (s := univ)
    (v := fun u : Position M κ => element 𝔽 _ (u.2 + (κ + 1) * u.1))
    fun u _ u' _ h => finProdFinEquiv.injective (Fin.ext (element_inj (small u) (small u') h))).trans degree
  simp [overlap, design, P, eval_finsetSum, sub_eq_zero, ← sum_filter]

/-! ## Seeds -/

/-- A seed has a point in each row. -/
abbrev Seed (𝔽 : BinaryFields) (M κ : ℕ) : Type := 𝔽 (M * (κ + 1)).log2 → Fin M → 𝔽 κ

/-- The point number `s` of a seed, `z|ₛ` in the paper. -/
def readPoint (z : Seed 𝔽 M κ) (s : ℕ) : Fin M → 𝔽 κ :=
  fun i => 𝔽.bits.symm fun b => 𝔽.bits (z (design 𝔽 s (i, b)) i) b

/-- The seed with its point number `s` overwritten, `z[s ← x]` in the paper. -/
def writePoint (z : Seed 𝔽 M κ) (s : ℕ) (x : Fin M → 𝔽 κ) : Seed 𝔽 M κ :=
  fun row i => 𝔽.bits.symm fun b => if design 𝔽 s (i, b) = row then 𝔽.bits (x i) b else 𝔽.bits (z row i) b

@[simp] theorem readPoint_writePoint (z : Seed 𝔽 M κ) (s : ℕ) (x : Fin M → 𝔽 κ) :
    readPoint (writePoint z s x) s = x := by
  funext i
  simp [readPoint, writePoint]

/-- A random point written into a random seed gives a random seed. -/
theorem law_writePoint (s : ℕ) : (law fun p : Seed 𝔽 M κ × (Fin M → 𝔽 κ) => writePoint p.1 s p.2) = unif _ := by
  refine law_fst_of_bijective (e := fun p : Seed 𝔽 M κ × _ => (writePoint p.1 s p.2, readPoint p.1 s))
    (Function.Involutive.bijective fun p => Prod.ext ?_ (readPoint_writePoint ..))
  funext row i
  refine 𝔽.bits.symm_apply_eq.2 (funext fun b => ?_)
  by_cases h : design 𝔽 s (i, b) = row <;> simp [readPoint, writePoint, h]

/-! ## One table for all points -/

/-- The point that has the binary digits of `n` at the positions `U`. -/
def pattern (𝔽 : BinaryFields) (U : Finset (Position M κ)) (n : ℕ) : Fin M → 𝔽 κ :=
  fun i => 𝔽.bits.symm fun b => n.testBit ((sorted U).idxOf (i, b))

/-- The set `W(z)` of at most `T ^ 3` points. -/
def neighbors (T : ℕ) (z : Seed 𝔽 M κ) : List (Fin M → 𝔽 κ) :=
  (allOf (Fin T × Fin T × Fin T)).map fun i =>
    readPoint (writePoint z i.1 (pattern 𝔽 (overlap 𝔽 M κ i.1 i.2.1) i.2.2)) i.2.1

/-- Whatever is written into one place, the points in the other places lie in `W(z)`. -/
theorem mem_neighbors (hs : s < T) (hs' : s' < T) (ne : s ≠ s') (z : Seed 𝔽 M κ) (x : Fin M → 𝔽 κ) :
    readPoint (writePoint z s x) s' ∈ neighbors T z := by
  -- The pattern has the bits of `x` that the two points share.
  let U := sorted (overlap 𝔽 M κ s s')
  let n := Nat.ofBits fun j => 𝔽.bits (x (U.get j).1) (U.get j).2
  have few : n < T := (Nat.ofBits_lt_two_pow _).trans_le <| length_sorted (overlap 𝔽 M κ s s') ▸
    (Nat.pow_le_pow_right two_pos (card_overlap_le hs hs' ne)).trans (Nat.log2_self_le (by omega))
  refine List.mem_map.2 ⟨(⟨s, hs⟩, ⟨s', hs'⟩, ⟨n, few⟩), mem_allOf _, funext fun i => congrArg _ (funext fun b => ?_)⟩
  by_cases shared : design 𝔽 s (i, b) = design 𝔽 s' (i, b)
  · have inside : U.idxOf (i, b) < U.length := List.idxOf_lt_length_of_mem (by simp [U, overlap, shared])
    have digit : n.testBit (U.idxOf (i, b)) = 𝔽.bits (x i) b := by simp [n, inside]
    simpa [writePoint, pattern, shared] using digit
  · simp [writePoint, shared]

/-! ## Running times -/

variable {α : Type} {e : α → Tree} {M κ s n : α → ℕ} {z : ∀ a, Seed 𝔽 (M a) (κ a)}

@[ptime] theorem ptime_element (hκ : PTime e κ) (hn : PTime e n) : PTime e fun a => element 𝔽 (κ a) (n a) := by
  unfold element
  ptime

@[ptime] theorem pbound_two_pow_log2 (hn : PTime e n) : PBound e fun a => 2 ^ (n a).log2 :=
  hn.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge

@[ptime] theorem ptime_design {u : ∀ a, Position (M a) (κ a)} (hM : PTime e M) (hκ : PTime e κ) (hs : PTime e s)
    (hu : PTime e u) : PTime e fun a => design 𝔽 (s a) (u a) := by
  unfold design
  ptime

@[ptime] theorem ptime_readPoint (hM : PTime e M) (hκ : PTime e κ) (hz : PTime e z) (hs : PTime e s) :
    PTime e fun a => readPoint (z a) (s a) := by
  unfold readPoint
  ptime

@[ptime] theorem ptime_writePoint {x : ∀ a, Fin (M a) → 𝔽 (κ a)} (hM : PTime e M) (hκ : PTime e κ) (hz : PTime e z)
    (hs : PTime e s) (hx : PTime e x) : PTime e fun a => writePoint (z a) (s a) (x a) := by
  unfold writePoint
  ptime

@[ptime] theorem ptime_neighbors (hM : PTime e M) (hκ : PTime e κ) (hn : PTime e n) (hz : PTime e z) :
    PTime e fun a => neighbors (n a) (z a) := by
  unfold neighbors pattern overlap
  ptime

end MALowerBound
