import EKEX.DirectProduct.Clipping

/-! # What a change of one target bit does to the actual bits

If the target bit of the run `o` changes to a bit that is already at its limit, then `o` gets that bit only with some probability,
and another run has to give it up. So the change of any mean is a combination of changes of single actual bits. In each of
them the other runs are drawn as if the run that changes had a fixed view, which lets the induction go on. -/

noncomputable section
namespace EKEX.Layout
open Finset Function
variable {W : ℕ} {L : Layout W} {S F : Finset (Fin W)} {t : Fin W → Bool} {g x : Bool} {o j : Fin W}

/-- The effect on `Φ` of giving run `j` the bit `x` rather than the other. -/
def change (Φ : (Fin W → Bool) → ℝ) (j : Fin W) (x : Bool) (a : Fin W → Bool) : ℝ := Φ (update a j x) - Φ (update a j (!x))

theorem load_update_self (hidden : o ∈ S) (free : o ∉ F) (half : L.half o = g) (bit : t o = !x) :
    L.load F g (update t o x) x = L.load F g t x + 1 := by
  rw [← load_update (S := S) (j := o) (mem_movable.mpr ⟨hidden, free, half, update_self ..⟩), update_idem, ← bit, update_eq_self]

/-- The identity in one half-batch, where `r + e` movable runs have the bit `x` and `r` of them may keep it. -/
theorem clip_flip (spare : L.size + #F < 2 * L.degree) (hidden : o ∈ S) (free : o ∉ F) (half : L.half o = g)
    (Φ : (Fin W → Bool) → ℝ) {r : ℕ} (pos : 0 < r) (e : ℕ) (bit : t o = !x) (full : L.load F g t x = L.degree + e)
    (count : #(L.movable S F g t x) = r + e) :
    (r + e + 1) * ((L.clip S F g (update t o x)).ex Φ - (L.clip S F g t).ex Φ) =
      r * ((L.clip S (insert o F) g t).ex (change Φ o x) -
        (∑ j ∈ L.movable S F g t x, (L.clip S (insert j F) g t).ex (change Φ j x)) / (r + e)) := by
  have spare' (j : Fin W) : L.size + #(insert j F) ≤ 2 * L.degree := by have := card_insert_le j F; omega
  induction e using Nat.strong_induction_on generalizing t with | _ e ih => ?_
  have out : o ∉ L.movable S F g t x := by simp [mem_movable, bit]
  have back : update t o (!x) = t := by rw [← bit, update_eq_self]
  have joined : L.movable S F g (update t o x) x = insert o (L.movable S F g t x) := by
    ext i
    by_cases h : i = o <;> simp [mem_movable, h, hidden, free, half]
  have raised := load_update_self hidden free half bit
  have bit' (j) (hj : j ∈ L.movable S F g t x) : update t j (!x) o = !x := by rw [update_of_ne (ne_of_mem_of_not_mem hj out).symm, bit]
  have stays (j) (hj : j ∈ L.movable S F g t x) : update t j x = t := update_eq_self_iff.mpr (mem_movable.mp hj).2.2.2.symm
  have withO := card_mul_ex_clip (S := S) (g := g) (t := update t o x) (x := x) spare.le (by omega)
    (by rw [joined, card_insert_of_notMem out]; omega) Φ
  rw [joined, card_insert_of_notMem out, sum_insert out, update_idem, back, count,
    sum_congr rfl fun j hj => by rw [update_comm (ne_of_mem_of_not_mem hj out).symm]] at withO
  have fixedO := card_mul_ex_clip (S := S) (g := g) (t := t) (x := x) (spare' o) (by rw [load_insert]; omega)
    (by rw [load_insert, movable_insert, erase_eq_of_notMem out]; omega) (change Φ o x)
  rw [movable_insert, erase_eq_of_notMem out, count] at fixedO
  have nonzero : (r + e : ℝ) ≠ 0 := by positivity
  rw [mul_sub (r : ℝ), mul_div_assoc', eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, div_eq_iff nonzero]
  rcases e with _ | e
  · have each (j) (hj : j ∈ L.movable S F g t x) : (L.clip S (insert j F) g t).ex (change Φ j x) = (L.clip S F g t).ex Φ +
        ((L.clip S (insert o F) g (update t j (!x))).ex (change Φ o x) - (L.clip S F g (update (update t j (!x)) o x)).ex Φ) := by
      have same : L.load F g (update (update t j (!x)) o x) x = L.degree := by
        rw [load_update_self hidden free half (bit' j hj), load_update hj, full, add_zero]
      rw [clip_of_eq (x := x) (spare' j) (by rw [load_insert, stays j hj, full, add_zero]), clip_of_eq spare.le full,
        clip_of_eq (spare' o) (load_insert.trans same), clip_of_eq spare.le same]
      simp only [Law.ex_pure, change, stays j hj, (update_eq_self_iff (f := update t j (!x)) (a := o)).mpr (bit' j hj).symm]
      ring
    rw [sum_congr rfl each, sum_add_distrib, sum_sub_distrib, sum_const, count, nsmul_eq_mul]
    push_cast at withO fixedO ⊢
    linear_combination (r : ℝ) * (withO - fixedO)
  · have without := card_mul_ex_clip (S := S) (g := g) (t := t) (x := x) spare.le (by omega) (by omega) Φ
    have smaller := sum_congr rfl fun j (hj : j ∈ L.movable S F g t x) =>
      ih e e.lt_succ_self (bit' j hj) (by have := load_update hj; omega) (by rw [movable_update, card_erase_of_mem hj]; omega)
    have others : ∑ j ∈ L.movable S F g t x,
        (∑ k ∈ L.movable S F g (update t j (!x)) x, (L.clip S (insert k F) g (update t j (!x))).ex (change Φ k x)) / (r + e) =
          ∑ k ∈ L.movable S F g t x, (L.clip S (insert k F) g t).ex (change Φ k x) := by
      simp only [movable_update]
      rw [← sum_div, div_eq_iff (by positivity), sum_mul,
        sum_comm' (t' := L.movable S F g t x) (s' := fun k => (L.movable S F g t x).erase k) (by simp only [mem_erase]; tauto)]
      refine sum_congr rfl fun k hk => ?_
      have size : #(L.movable S (insert k F) g t x) = r + e := by rw [movable_insert, card_erase_of_mem hk]; omega
      rw [← movable_insert, ← card_mul_ex_clip (spare' k) (by rw [load_insert, stays k hk]; omega)
        (by rw [load_insert, stays k hk]; omega), size, mul_comm, Nat.cast_add]
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, others] at smaller
    rw [count] at without
    push_cast at withO fixedO without ⊢
    linear_combination smaller + (r + e + 1 : ℝ) * (withO - without) - (r : ℝ) * fixedO

/-! ## Both half-batches -/

variable (L S F)

/-- The probability that one more run may have the bit `x`. -/
def share (g : Bool) (t : Fin W → Bool) (x : Bool) : ℝ :=
  if L.degree ≤ L.load F g t x then
    (L.degree + #(L.movable S F g t x) - L.load F g t x : ℕ) / (#(L.movable S F g t x) + 1) else 1

/-- The weight of the change of the actual bit of `o` itself. -/
def own (o : Fin W) (t : Fin W → Bool) : ℝ :=
  L.share S F (L.half o) (update t o false) true * L.share S F (L.half o) (update t o true) false

/-- The weight of the change of the actual bit of another run `j`. -/
def other (o j : Fin W) (t : Fin W → Bool) : ℝ :=
  if t o ≠ t j ∧ L.degree ≤ L.load F (L.half o) t (t j) then
    2 * L.share S F (L.half o) t (t j) / #(L.movable S F (L.half o) t (t j)) else 0

/-- The runs that may have to give up their bit for `o`. -/
def neighbours (o : Fin W) : Finset (Fin W) := {j | j ∈ S ∧ j ∉ F ∧ L.half j = L.half o ∧ j ≠ o}

/-- The weighted changes of single actual bits. -/
def effects (Φ : (Fin W → Bool) → ℝ) (o : Fin W) (x : Bool) (t : Fin W → Bool) : ℝ :=
  L.own S F o t * (L.actual S (insert o F) t).ex (change Φ o x) -
    ∑ j ∈ L.neighbours S F o, L.other S F o j t * (L.actual S (insert j F) t).ex (change Φ j x)

variable {L S F}

theorem share_mem (L : Layout W) (S F g t x) : 0 ≤ L.share S F g t x ∧ L.share S F g t x ≤ 1 := by
  unfold share
  split_ifs
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by norm_cast; omega)⟩
  · simp

/-- The case in which the bit that `o` has now is not too frequent. -/
theorem actual_flip_of_le (spare : L.size + #F < 2 * L.degree) (hidden : o ∈ S) (free : o ∉ F) (Φ : (Fin W → Bool) → ℝ)
    (bit : t o = !x) (light : L.load F (L.half o) t (!x) ≤ L.degree)
    (quota : L.load F (L.half o) t x < L.degree + #(L.movable S F (L.half o) t x)) :
    2 * ((L.actual S F (update t o x)).ex Φ - (L.actual S F t).ex Φ) =
      L.effects S F Φ o x t + L.effects S F Φ o x (update t o x) := by
  have back : update t o (!x) = t := by rw [← bit, update_eq_self]
  have lowered := load_update (L := L) (g := L.half o) (mem_movable.mpr ⟨hidden, free, rfl, bit⟩)
  rw [Bool.not_not] at lowered
  have notFull : ¬L.degree ≤ L.load F (L.half o) (update t o x) (!x) := by omega
  have one : L.share S F (L.half o) (update t o x) (!x) = 1 := ite_eq_right notFull
  have own_eq : L.own S F o t = L.share S F (L.half o) t x := by
    cases x <;> simp only [Bool.not_false, Bool.not_true] at back one <;> simp only [own, back, one, one_mul, mul_one]
  have second : L.effects S F Φ o x (update t o x) = L.own S F o t * (L.actual S (insert o F) t).ex (change Φ o x) := by
    rw [effects, sum_eq_zero fun j _ => by
      rw [other, ite_eq_right fun h => notFull (by rw [update_self, ne_comm, ← Bool.eq_not] at h; exact h.1 ▸ h.2), zero_mul]]
    simp only [own, actual_update (mem_insert_self o F), Law.ex_map, sub_zero, update_idem]
    exact congrArg _ (Law.ex_congr _ fun a => by simp only [change, update_idem])
  -- Average over the other half-batch.
  let Ψ (a : Fin W → Bool) : ℝ := (L.clip S F (!L.half o) t).ex fun b => Φ fun j => if L.half j = L.half o then a j else b j
  have split (F : Finset (Fin W)) (t) (Φ : (Fin W → Bool) → ℝ) : (L.actual S F t).ex Φ = (L.clip S F (L.half o) t).ex fun a =>
      (L.clip S F (!L.half o) t).ex fun b => Φ fun j => if L.half j = L.half o then a j else b j := by
    cases L.half o
    · exact (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
        congrArg Φ (funext fun j => by dsimp only; cases L.half j <;> rfl))
    · rfl
  have moved : (L.actual S F (update t o x)).ex Φ = (L.clip S F (L.half o) (update t o x)).ex Ψ := by
    rw [split, clip_update (g := !L.half o) (.inl (by simp))]
    exact Law.ex_congr _ fun a => Law.ex_congr (L.clip S F _ t) fun b =>
      congrArg Φ (funext fun j => by by_cases h : j = o <;> simp [h])
  have changes (j) (half : L.half j = L.half o) :
      (L.actual S (insert j F) t).ex (change Φ j x) = (L.clip S (insert j F) (L.half o) t).ex (change Ψ j x) := by
    have commute (a b : Fin W → Bool) (y) : update (fun i => if L.half i = L.half o then a i else b i) j y =
        fun i => if L.half i = L.half o then update a j y i else b i := funext fun i => by by_cases h : i = j <;> simp [h, half]
    rw [split, clip_insert (g := !L.half o) (by simp [half])]
    exact Law.ex_congr _ fun a => by simp only [change, Ψ, Law.ex_sub, commute]
  rw [second, effects, own_eq, moved, show (L.actual S F t).ex Φ = (L.clip S F (L.half o) t).ex Ψ from split .., changes o rfl]
  have differs (j) : t o ≠ t j ↔ t j = x := by rw [bit]; cases t j <;> cases x <;> simp
  by_cases full : L.degree ≤ L.load F (L.half o) t x
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le full
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show e ≤ #(L.movable S F (L.half o) t x) by omega)
    have pos : 0 < r := by omega
    have share_eq : L.share S F (L.half o) t x = r / (r + e + 1) := by
      rw [share, ite_eq_left full, he, hr, show L.degree + (r + e) - (L.degree + e) = r by omega, Nat.cast_add]
    have others : ∑ j ∈ L.neighbours S F o, L.other S F o j t * (L.actual S (insert j F) t).ex (change Φ j x) =
        2 * L.share S F (L.half o) t x / (r + e) *
          ∑ j ∈ L.movable S F (L.half o) t x, (L.clip S (insert j F) (L.half o) t).ex (change Ψ j x) := by
      rw [show L.movable S F (L.half o) t x = {j ∈ L.neighbours S F o | t j = x} by
        ext j; by_cases h : j = o <;> simp [mem_movable, neighbours, h, bit, and_assoc], sum_filter, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [changes j (mem_filter.mp hj).2.2.2.1]
      simp only [other, differs]
      by_cases h : t j = x <;> simp [h, full, hr]
    have identity := clip_flip spare hidden free rfl Ψ pos e bit he hr
    rw [others, share_eq, (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans identity)]
    ring
  · have both {F t} (a : L.load F (L.half o) t x ≤ L.degree) (b : L.load F (L.half o) t (!x) ≤ L.degree) :
        L.clip S F (L.half o) t = .pure t :=
      relieveTimes_of_le (fun y => by rcases Bool.eq_or_eq_not y x with rfl | rfl <;> assumption) _
    have raised := load_update_self (L := L) hidden free rfl bit
    have none (j) : L.other S F o j t = 0 := ite_eq_right (by rw [differs]; rintro ⟨rfl, h⟩; exact full h)
    rw [sum_eq_zero fun j _ => by rw [none, zero_mul], share, ite_eq_right full,
      both (F := F) (t := update t o x) (by omega) (by omega), both (F := F) (t := t) (by omega) light,
      both (by rw [load_insert]; omega) (by rwa [load_insert, back])]
    simp only [Law.ex_pure, change, back]
    ring

/-- **One flip.** The effect of the target bit of `o` is the mean of the weighted changes of single actual bits. -/
theorem actual_flip (spare : L.size + #F < 2 * L.degree) (hidden : o ∈ S) (free : o ∉ F) (Φ : (Fin W → Bool) → ℝ)
    (quota : ∀ b x, L.load F (L.half o) (update t o b) x < L.degree + #(L.movable S F (L.half o) (update t o b) x)) :
    2 * ((L.actual S F (update t o true)).ex Φ - (L.actual S F (update t o false)).ex Φ) =
      L.effects S F Φ o true (update t o false) + L.effects S F Φ o true (update t o true) := by
  by_cases light : L.load F (L.half o) (update t o false) false ≤ L.degree
  · simpa only [update_idem, Bool.not_true] using actual_flip_of_le (x := true) spare hidden free Φ (update_self ..) light (quota _ _)
  · have total := L.load_add_load_le F (L.half o) (update t o false) false
    have raised := load_update_self (L := L) (t := update t o false) (x := true) hidden free rfl (update_self ..)
    rw [update_idem] at raised
    rw [Bool.not_false] at total
    have opposite (t) : L.effects S F Φ o false t = -L.effects S F Φ o true t := by
      have this (j) : change Φ j false = fun a => -change Φ j true a := funext fun a => (neg_sub _ _).symm
      simp only [effects, this, Law.ex_neg, mul_neg, sum_neg_distrib]
      ring
    have := actual_flip_of_le (t := update t o true) (x := false) spare hidden free Φ (update_self ..)
      (by rw [Bool.not_false]; omega) (quota _ _)
    rw [update_idem, opposite, opposite] at this
    linarith

end EKEX.Layout
