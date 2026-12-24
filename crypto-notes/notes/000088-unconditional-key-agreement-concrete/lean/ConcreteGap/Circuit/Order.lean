import ConcreteGap.Circuit.Routing
import ConcreteGap.Protocol.UniformOrder

/-!
# Bob's circuit for a bucket

Bob draws the involutions of his order once. To answer a position he applies them. His positions for all tiles form an
affine function, whose slopes he finds by applying the involutions in the other direction.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

/-- What Bob keeps of the `k`-th involution: its vector, and then its linear form. -/
def orderRow {a : ℕ} (o : OrderData a) (k i : ℕ) : F2 :=
  if h : k < a then if i < a then pad (o.2 ⟨k, h⟩).1 i else pad (pivot ⟨k, h⟩ (o.2 ⟨k, h⟩)) (i - a) else 0

theorem firstNonzero_step (h : ℕ) {T t i : ℕ} (ht : t < T) (hi : i < h) (coins : ℕ → F2) :
    coins ((T - (t + 1)) * h + i) +
        bitOf (∀ l < h, coins ((T - (t + 1)) * h + l) = 0) * firstNonzero h t (skip ((T - t) * h) coins) i =
      firstNonzero h (t + 1) (skip ((T - (t + 1)) * h) coins) i := by
  have next : skip h (skip ((T - (t + 1)) * h) coins) = skip ((T - t) * h) coins := funext fun i => by
    rw [show T - t = T - (t + 1) + 1 by omega]; exact congrArg coins (by ring)
  rw [firstNonzero, next, bitOf_eq]
  by_cases zero : ∀ l < h, coins ((T - (t + 1)) * h + l) = 0
  · rw [ite_eq_left zero, zero i hi, zero_add, one_mul]; exact (congrFun (ite_eq_left zero) i).symm
  · rw [ite_eq_right zero, zero_mul, add_zero]; exact (congrFun (ite_eq_right zero (e := skip _ coins)) i).symm

/-- The first nonzero string costs three gates for each coin. The strings are examined from the last to the first. -/
theorem Vec.firstNonzero (h T : α → ℕ) {coins : α → ℕ → F2} (hcoins : Vec e Γ free (fun a => T a * h a) coins)
    (hh : PTime e h := by ptime) (hT : PTime e T := by ptime) :
    Vec e Γ (fun a => 3 * (T a * h a)) h fun a => firstNonzero (h a) (T a) (coins a) :=
  .as (Vec.iterate (t := free) (s := fun p => 3 * h p.1) T (fun a _ => h a)
    (fun a t => ConcreteGap.firstNonzero (h a) t (skip ((T a - t) * h a) (coins a)))
    (.as (Vec.of h (Bit.const fun p => if p.2 = 0 then 1 else 0))) fun old =>
      have next := hcoins.slice (Γ' := old.scope) (e' := counted e) (fun p => h p.1) (fun p i => (T p.1 - (p.2 + 1)) * h p.1 + i)
        fun p live i hi => mul_add_lt (Nat.sub_lt (Nat.zero_lt_of_lt live.2) (Nat.succ_pos _)) hi
      .as (let_bits zero := Test.equals (fun p => h p.1) (fun _ => 0) (next.get fun p => p.2);
        Vec.of (fun p => h p.1) (Bit.add (next.get fun p => p.2) (Bit.mul zero.within (old.get fun p => p.2))))
        fun p live i hi => firstNonzero_step _ live.2 hi _)
    fun a _ i _ => by unfold skip; simp

/-- The gates that draw one order. -/
def drawCost (a W : ℕ) : ℕ :=
  ∑ k ∈ range a, (3 * ((W / (a - k) + 1) * (a - k)) + (a - k) * (a - k + 1) / 2)

variable {A : α → ℕ} (hA : PTime e A)
include hA

/-- Bob draws the vectors of his involutions and finds their linear forms. -/
theorem Mat.drawOrder {W : α → ℕ} (r : ∀ a, OrderCoins (A a) (W a)) {coins : α → ℕ × ℕ → F2}
    (hcoins : Makes e Γ free (fun a k => k.1 < A a ∧ k.2 < A a + W a) coins)
    (same : ∀ a k i, (r a).2 k i = coins a (k, i)) (hW : PTime e W) :
    Mat e Γ (fun a => drawCost (A a) (W a)) A (fun a => A a + A a) fun a => orderRow (drawOrder (r a)) := by
  have padded : Mat e Γ free A (fun a => A a + W a) fun a k i => if h : k < A a then pad ((r a).2 ⟨k, h⟩) i else 0 :=
    hcoins.is fun a _ k hk => by simp only [dite_eq_left hk.1, pad_of_lt _ hk.2, same]
  have vector : Vec (counted e) (Γ.loop A) (fun p => 3 * ((W p.1 / (A p.1 - p.2) + 1) * (A p.1 - p.2))) (fun p => A p.1)
      fun p => orderRow (ConcreteGap.drawOrder (r p.1)) p.2 :=
    .as (Vec.append (padded.slice (fun p => p.2) fun p i => (p.2, i))
      (Vec.firstNonzero (fun p => A p.1 - p.2) (fun p => W p.1 / (A p.1 - p.2) + 1)
        (padded.slice _ (fun p i => (p.2, p.2 + i)) fun p live i hi => ⟨live.2, by
          have := Nat.div_mul_le_self (W p.1) (A p.1 - p.2)
          have := live.2
          dsimp only at *; rw [Nat.succ_mul] at hi; omega⟩)))
      fun p live i hi => by
        simp only [orderRow, dite_eq_left live.2, ite_eq_left hi, pad_of_lt _ hi]; rfl
  refine .as (Mat.of A (fun a => A a + A a) (let_bits n := vector; Vec.append n (Vec.of (fun p => A p.1)
    (Bit.ite (fun p => p.1.2 < p.2)
      (Bit.op (fun b first => bitOf (b = 1 ∧ first = 1)) (n.get fun p => p.2)
        (Test.equals (fun p => p.2 - p.1.2) (fun _ => 0) (n.get fun p => p.1.1.2 + p.2)))
      (Bit.const fun p => if p.2 = p.1.2 then 1 else 0))))) ?_ fun a _ => sum_le_sum fun k hk => ?_
  · rintro a - ⟨k, i⟩ ⟨(hk : k < _), (hi : i < _)⟩
    dsimp only
    refine ite_eq_left_iff.2 fun high => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 high)
    have hi : i < A a := by omega
    simp only [orderRow, dite_eq_left hk, ite_eq_right high, Nat.add_sub_cancel_left, ite_eq_left hi, pad_of_lt _ hi, pivot, bitOf_eq_one]
    generalize ((ConcreteGap.drawOrder (r a)).2 ⟨k, hk⟩).1 = n
    have between : (∀ l < i - k, (if k + l < A a then pad n (k + l) else pad (pivot ⟨k, hk⟩ n) (k + l - A a)) = 0) ↔
        ∀ l : Fin (A a), ⟨k, hk⟩ ≤ l → l < ⟨i, hi⟩ → n l = 0 :=
      ⟨fun h l (low : k ≤ l.1) (high : l.1 < i) => by simpa [low] using h (l - k) (by omega), fun h l hl => by
        rw [ite_eq_left (by omega), pad_of_lt _ (by omega)]; exact h _ (Nat.le_add_right k l) (show k + l < i by omega)⟩
    rw [between]
    by_cases later : k < i
    · simp [later, later.ne', bitOf_eq]
    · simp [later]
  · have triangle (n) : (∑ i ∈ range n, if k < i then i - k + 1 else 0) * 2 ≤ (n - k) * (n - k + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        split
        · rw [show n + 1 - k = n - k + 1 by omega]; linarith
        · exact ih.trans (Nat.mul_le_mul (by omega) (by omega))
    have := triangle (A a)
    tally; omega

variable {o : ∀ a, OrderData (A a)} (rows : Mat e Γ free A (fun a => A a + A a) fun a => orderRow (o a))
include rows

/-- The involutions, applied one after another. The `i`-th to be applied has the number `index i`. -/
theorem Vec.exchanges (index : α → ℕ → ℕ) (x : ∀ a, ℕ → Point (A a)) (start : Vec e Γ free A fun a => pad (x a 0))
    (inside : ∀ a, ∀ i < A a, index a i < A a)
    (step : ∀ a i (hi : i < A a), x a (i + 1) = exchange ⟨_, inside a i hi⟩ ((o a).2 ⟨_, inside a i hi⟩) (x a i))
    (total : ∀ a, ∑ i ∈ range (A a), (A a - index a i) = ∑ i ∈ range (A a), (i + 1))
    (hindex : PTime (counted e) fun p => index p.1 p.2 := by ptime) :
    Vec e Γ (fun a => A a * (3 * A a + 1)) A fun a => pad (x a (A a)) := by
  refine .mono (Vec.iterate (s := fun p => 2 * (A p.1 - index p.1 p.2) + 2 * A p.1) A (fun a _ => A a)
    (fun a i => pad (x a i)) start fun old => ?_) fun a _ => ?_
  · have row := rows.slice (Γ' := old.scope) (e' := counted e) (fun p => A p.1 + A p.1) (fun p i => (index p.1 p.2, i))
      fun p live i hi => ⟨inside _ _ live.2, hi⟩
    refine .as (let_bits form := Bit.sumWhere (fun p => A p.1) (fun p => index p.1.1 p.1.2 ≤ p.2)
      (Bit.mul (row.get fun p => A p.1.1 + p.2) (old.get fun p => p.2));
      Vec.of (fun p => A p.1) (Bit.add (old.get fun p => p.2) (Bit.ite (fun p => p.2 = index p.1.1 p.1.2)
        (Bit.op (fun f b => f * (b + 1)) form.within (row.get fun p => p.2)) (Bit.mul form.within (row.get fun p => p.2)))))
      ?_ fun p _ => ?_
    · rintro ⟨a, t⟩ ⟨-, (ht : t < A a)⟩ i (hi : i < A a)
      have form (n : Point (A a)) (k : Fin (A a)) :
          ∑ l ∈ range (A a) with k.1 ≤ l, pad (pivot k n) l * pad (x a t) l = pivot k n ⬝ᵥ x a t := by
        rw [sum_filter, sum_range]
        refine sum_congr rfl fun l _ => ?_
        rw [pad_val, pad_val, ite_eq_left_iff, pivot]
        exact fun low => by rw [ite_eq_right (by omega), zero_mul]
      simp only [orderRow, dite_eq_left (inside a t ht), ite_eq_left hi, ite_eq_right (not_lt.2 (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, form _ ⟨_, inside a t ht⟩, pad_of_lt _ hi, step a t ht, exchange_apply]
      split <;> simp [Pi.single_apply, mul_add, *]
    · have : {l ∈ range (A p.1) | index p.1 p.2 ≤ l} = Ico (index p.1 p.2) (A p.1) := by ext; simp [and_comm]
      tally; rw [this, Nat.card_Ico]; omega
  · have triangle := sum_range_id_mul_two (A a + 1)
    rw [sum_range_succ', Nat.add_sub_cancel] at triangle
    rw [sum_add_distrib, ← mul_sum, total]
    tally; linarith

variable (shift : Vec e Γ free A fun a => pad (o a).1)
include shift

/-- The tile in which Bob uses the position `z`. -/
theorem Vec.order (z : ∀ a, Point (A a)) (hz : Vec e Γ free A fun a => pad (z a)) :
    Vec e Γ (fun a => A a * (3 * A a + 2)) A fun a => pad ((o a).toEquiv (z a)) :=
  .as (let_bits linear := Vec.exchanges hA rows (fun a i => A a - (i + 1))
    (fun a i => ConcreteGap.exchanges (o a).2 ((List.finRange (A a)).drop (A a - i)) (z a))
    (by simpa [List.drop_eq_nil_of_le, ConcreteGap.exchanges] using hz) (by intros; omega)
    (fun a i hi => by
      rw [List.drop_eq_getElem_cons (by simp; omega), exchanges_cons, show A a - (i + 1) + 1 = A a - i by omega,
        List.getElem_finRange]; rfl)
    (fun a => sum_congr rfl fun i hi => by rw [mem_range] at hi; omega);
    Vec.of A (Bit.add (linear.get fun p => p.2) (shift.get fun p => p.2)))
    fun a _ i _ => by simp [OrderData.toEquiv_apply, pad_add]

/-- The positions that Bob uses in all tiles. -/
theorem Mat.bobsPositions (hT : PTime e fun a => 2 ^ A a) :
    Mat e Γ (fun a => (A a + 1) * (A a * (3 * A a + 1)) + A a * 2 ^ A a) (fun a => 2 ^ A a) A
      fun a x => pad ((o a).toEquiv.symm (bin (A a) x)) := by
  let back (a) := (exchanges (o a).2 (List.finRange (A a))).symm
  have additive (a x y) : back a (x + y) = back a x + back a y := map_add _ x y
  have inverse (a x) : (o a).toEquiv.symm x = back a x + back a (o a).1 := by
    rw [Equiv.symm_apply_eq, ← additive, OrderData.toEquiv_apply, LinearEquiv.apply_symm_apply, add_assoc,
      ZModModule.add_self, add_zero]
  have last (a) (l : List (Fin (A a))) (k x) :
      (exchanges (o a).2 (l ++ [k])).symm x = exchange k ((o a).2 k) ((exchanges (o a).2 l).symm x) := by
    induction l generalizing x with
    | nil => rfl
    | cons k' l ih => exact ih _
  -- The unit vectors, and after them the shift.
  let point (a l) : Point (A a) := fun i => if l = A a then (o a).1 i else if i.1 = l then 1 else 0
  have images : Mat e Γ (fun a => (A a + 1) * (A a * (3 * A a + 1))) (fun a => A a + 1) A fun a l => pad (back a (point a l)) :=
    .as (Mat.of (fun a => A a + 1) A (Vec.exchanges hA.weaken (o := fun p => o p.1) rows.within (fun _ i => i)
      (fun p i => (exchanges (o p.1).2 ((List.finRange (A p.1)).take i)).symm (point p.1 p.2))
      (.as (Vec.of (fun p => A p.1) (Bit.ite (fun p => p.1.2 = A p.1.1) (shift.get fun p => p.2)
        (Bit.const fun p => if p.2 = p.1.2 then 1 else 0))) fun p _ i hi => by simp only [pad_of_lt _ hi]; rfl)
      (fun _ _ hi => hi) (fun p i hi => by rw [List.take_succ_eq_append_getElem (by simpa), last, List.getElem_finRange]; rfl)
      fun p => (sum_range_reflect _ _).symm.trans (sum_congr rfl fun i hi => by rw [mem_range] at hi; omega)))
      fun a _ k _ => by simp [List.take_of_length_le, back]
  refine Makes.reindex (let_bits images := images; Makes.each A (Vec.affine (fun p => A p.1) (fun p => 2 ^ A p.1)
    (fun p x => pad ((o p.1).toEquiv.symm (bin (A p.1) x)) p.2) (images.get fun p => (A p.1, p.2))
    (images.get fun p => (p.2, p.1.2)) fun p _ => ⟨le_rfl, ?_, fun l hl x hx => ?_⟩) hA)
    (fun _ k => (k.2, k.1)) (by ptime) (by count) fun _ _ k hk => ⟨hk.symm, rfl⟩
  · rw [inverse, ← additive]
    congr 2; funext i; simp [point, bin, binDigit]
  · dsimp only at hl ⊢
    rw [← Pi.add_apply, ← pad_add, inverse, inverse, add_right_comm, ← additive _ _ (point _ _)]
    congr 3; funext i; simp [point, bin, binDigit_two_pow_add hx, hl.ne]

end ConcreteGap.Circuit
