import LatticeGap.LatticeAlgorithms.LLL
import LatticeGap.LatticeAlgorithms.Gram
/-!
# LLL and the nearest-plane algorithm take polynomial time

All numbers are rationals in binary. Each of the two loops needs a bound on the integers in its state.
-/
noncomputable section
namespace LatticeGap.LLL
open Complexity Matrix Finset

variable {α : Type} {e : α → Tree} {n k : α → ℕ} {A G : ∀ a, RatMatrix (n a)} {c : ∀ a, Fin (n a) → ℚ}
  {i j : ∀ a, Fin (n a)}

/-- Tables of short entries are short. -/
theorem smallIf_table {ι β : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Coded (β a)]
    {P : ∀ a, ι a → β a → Prop} (hι : Listed e ι) (h : SmallIf (ext e ι) fun p => P p.1 p.2) :
    SmallIf e fun a (f : ι a → β a) => ∀ i, P a i (f i) := by
  obtain ⟨b, hb, le⟩ := h
  obtain ⟨b', hb', le'⟩ := Bounded.pi (δ := fun a i => Subtype (P a i)) hι ⟨b, hb, fun p x => le p x.1 x.2⟩
  refine ⟨b', hb', fun a f hf => le_of_eq_of_le ?_ (le' a fun i => ⟨f i, hf i⟩)⟩
  change (Tree.ofList (List.map _ (List.map _ _))).size = (Tree.ofList (List.map _ (List.map _ _))).size
  rw [List.map_map, List.map_map]
  rfl

/-- Integers below a computed bound are short. -/
theorem smallIf_abs_le {b : α → ℚ} (hb : BTime e b) : SmallIf e fun a (z : Binary ℤ) => |(z.val : ℚ)| ≤ b a := by
  obtain ⟨s, hs, le⟩ := SmallIf.le_binary hb.ceilRat.toNat
  obtain ⟨s', hs', le'⟩ := (Bounded.const (e := e) Bool).prod
    (show Bounded e fun a => {x : Binary ℕ // x.val ≤ ⌈b a⌉.toNat} from ⟨s, hs, fun a x => le a x.1 x.2⟩)
  refine ⟨s', hs', fun a z hz => le' a (decide (z.val < 0), ⟨⟨z.val.natAbs⟩, ?_⟩)⟩
  have : |z.val| ≤ ⌈b a⌉ := by exact_mod_cast hz.trans (Int.le_ceil _)
  have := abs_le.1 this
  dsimp only
  omega

@[scoped ptime] theorem btime_dotProduct {x y : ∀ a, Fin (n a) → ℚ} (h : BTime e fun a => ∑ l, x a l * y a l) :
    BTime e fun a => x a ⬝ᵥ y a := h

@[scoped ptime] theorem btime_mulVec (h : BTime e fun a => ∑ l, A a (i a) l * c a l) :
    BTime e fun a => (A a *ᵥ c a) (i a) := h

@[scoped ptime] theorem btime_transpose (h : BTime e fun a => A a (j a) (i a)) :
    BTime e fun a => (A a)ᵀ (i a) (j a) := h

@[scoped ptime] theorem btime_of_int {f : ∀ a, Fin (n a) → Fin (n a) → ℤ} (h : BTime e fun a => f a (i a) (j a)) :
    BTime e fun a => Matrix.of (f a) (i a) (j a) := h

@[scoped ptime] theorem btime_toRat {U : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℤ}
    (h : BTime e fun a => (U a (i a) (j a) : ℚ)) : BTime e fun a => toRat (U a) (i a) (j a) := h

/-! ## The nearest-plane algorithm -/

/-- Each round multiplies the size of the unknowns by at most a fixed factor. -/
theorem abs_iterate_correct_le {n : ℕ} (A : RatMatrix n) (c : Fin n → ℚ) {K : ℚ}
    (hK : ∀ i, ∑ j, |A i j| + |c i| + 2 ≤ K) (one : 1 ≤ K) (t : ℕ) (i : Fin n) :
    |((correct A c)^[t] (fun _ => 0) i : ℚ)| ≤ K ^ t := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    generalize (correct A c)^[t] (fun _ => 0) = z at ih
    have one : 1 ≤ K ^ t := one_le_pow₀ one
    have row : |∑ j, A i j * z j| ≤ (∑ j, |A i j|) * K ^ t := by
      rw [Finset.sum_mul]
      exact (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j _ => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)))
    have shift := abs_le.1 (le_mul_of_one_le_right (abs_nonneg (c i)) one)
    have total := mul_le_mul_of_nonneg_left (hK i) (zero_le_one.trans one)
    rw [correct, Int.cast_sub]
    exact abs_le.2 ⟨by linarith [(abs_le.1 row).2, shift.2, (abs_le.1 (ih i)).1, Int.floor_le (∑ j, A i j * z j + c i)],
      by linarith [(abs_le.1 row).1, shift.1, (abs_le.1 (ih i)).2, Int.lt_floor_add_one (∑ j, A i j * z j + c i)]⟩

@[scoped ptime] theorem btime_nearestPlane (hn : PTime e n)
    (hA : BTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => A p.1.1 p.1.2 p.2)
    (hc : BTime (ext e fun a => Fin (n a)) fun p => c p.1 p.2) (hi : PTime e i) :
    BTime e fun a => nearestPlane (A a) (c a) (i a) := by
  obtain ⟨K, hK, large⟩ : ∃ K : α → ℚ, BTime e K ∧ ∀ a, 1 ≤ K a ∧ ∀ i, ∑ j, |A a i j| + |c a i| + 2 ≤ K a := by
    have nonneg (a i) (_ : i ∈ univ) : 0 ≤ ∑ j, |A a i j| + |c a i| := by positivity
    exact ⟨fun a => ∑ i, (∑ j, |A a i j| + |c a i|) + 2, by polytime, fun a =>
      ⟨by linarith [sum_nonneg (nonneg a)], fun i => add_le_add (single_le_sum (nonneg a) (mem_univ i)) le_rfl⟩⟩
  have all : PTime e fun a l => Binary.mk (nearestPlane (A a) (c a) l) :=
    PTime.recursion (σ := fun a t l => Binary.mk ((correct (A a) (c a))^[t] (fun _ => 0) l))
      (fun a _ z l => Binary.mk (correct (A a) (c a) (fun m => (z m).val) l))
      (fun a t => by rw [Function.iterate_succ_apply'])
      (smallIf_table (P := fun a _ (z : Binary ℤ) => |(z.val : ℚ)| ≤ K a ^ n a) (.fin hn)
        (smallIf_abs_le (by polytime)))
      (fun a t le l =>
        (abs_iterate_correct_le _ _ (large a).2 (large a).1 t l).trans (pow_le_pow_right₀ (large a).1 le))
      hn (show PTime e fun a (_ : Fin (n a)) => Binary.mk (0 : ℤ) by polytime) (by polytime)
  exact PTime.app _ i all hi

/-! ## LLL -/

section
variable (hn : PTime e n) (hG : BTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => G p.1.1 p.1.2 p.2)
include hn hG

@[scoped ptime] theorem btime_minor (hk : PTime e k) : BTime e fun a => minor (G a) (k a) := by polytime

@[scoped ptime] theorem btime_orthogonal (hi : PTime e i) (hj : PTime e j) :
    BTime e fun a => orthogonal (G a) (i a) (j a) :=
  btime_inv (A := fun a => leading (G a) (i a)) hn (by polytime) hj hi

@[scoped ptime] theorem btime_sqLength (hi : PTime e i) : BTime e fun a => sqLength (G a) (i a) := by polytime

@[scoped ptime] theorem btime_coefficients (hi : PTime e i) (hj : PTime e j) :
    BTime e fun a => coefficients (G a) (i a) (j a) := btime_inv (A := fun a => orthogonal (G a)) hn (by polytime) hi hj

@[scoped ptime] theorem btime_sizeReduce (hi : PTime e i) (hj : PTime e j) :
    BTime e fun a => sizeReduce (G a) (i a) (j a) := by polytime

@[scoped ptime] theorem ptime_findDescent : PTime e fun a => findDescent (G a) := by polytime

@[scoped ptime] theorem btime_rebase {U : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℤ}
    (hU : BTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => U p.1.1 p.1.2 p.2) (hi : PTime e i)
    (hj : PTime e j) : BTime e fun a => rebase (G a) (U a) (i a) (j a) := by polytime

@[scoped ptime] theorem btime_step {U : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℤ}
    (hU : BTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => U p.1.1 p.1.2 p.2) (hi : PTime e i)
    (hj : PTime e j) : BTime e fun a => step (G a) (U a) (i a) (j a) := by
  refine PTime.congr (f := fun a => (findDescent (rebase (G a) (U a))).elim (Binary.mk (U a (i a) (j a))) fun p =>
    Binary.mk (∑ l, exchange (rebase (G a) (U a)) p.1 p.2 (i a) l * U a l (j a))) (by polytime) fun a => ?_
  dsimp only [step]
  cases findDescent (rebase (G a) (U a)) <;> rfl

/-- **LLL runs in polynomial time.** -/
theorem ptime_reduce (gram : ∀ a, IsGram (G a)) : PTime e fun a i j => Binary.mk (reduce (G a) i j) :=
  PTime.recursion (σ := fun a t i j => Binary.mk ((step (G a))^[t] 1 i j)) (n := fun a => stepCount (G a))
    (fun a _ U i j => Binary.mk (step (G a) (.of fun k l => (U k l).val) i j))
    (fun a t => by rw [Function.iterate_succ_apply']; rfl)
    (smallIf_table (.fin hn) (P := fun a _ (row : Fin (n a) → Binary ℤ) =>
        ∀ l, |((row l).val : ℚ)| ≤ max 1 (lengthBound (G a) + normSq (G a) ((G a)⁻¹ l))) <|
      smallIf_table (P := fun (p : Σ a, Fin (n a)) l (z : Binary ℤ) =>
        |(z.val : ℚ)| ≤ max 1 (lengthBound (G p.1) + normSq (G p.1) ((G p.1)⁻¹ l))) (.fin hn.weaken) <|
      smallIf_abs_le (by polytime [btime_inv]))
    (fun a t _ => (gram a).abs_iterate_le t) (by polytime)
    (show PTime e fun a (i j : Fin (n a)) => Binary.mk (if i = j then 1 else 0 : ℤ) by polytime) (by polytime)

end
end LatticeGap.LLL
