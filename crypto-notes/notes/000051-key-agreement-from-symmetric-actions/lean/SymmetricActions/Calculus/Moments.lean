import Shared.Complexity.Definitions.Bits

/-! # Threshold sharings, and their product (Section 9)

The paper shares a secret `s` with threshold `j` by elements `c p` of a field of characteristic 2, whose moments
`∑ p, c p * a p ^ e` are 0 for `e < j - 1` and `s` for `e = j - 1`. Here the field is replaced by the functions on `ZMod q`
modulo constants, for an odd prime `q`. Multiplying by `a p` is a shift and the product is convolution, so the parties need
no field arithmetic. The moments are required only modulo a subspace `U`, which takes the place of the paper's dummies. -/

noncomputable section
namespace SymmetricActions.Threshold
open Complexity Finset

variable {q : ℕ} {P M M' : Type} [Fintype P] [AddCommGroup M] [AddCommGroup M'] {mul : M →+ M →+ M'}

def shift (a : ZMod q) : (ZMod q → M) →+ ZMod q → M := .mk' (fun f x => f (x + a)) fun _ _ => rfl

@[simp] theorem shift_apply (a : ZMod q) (f : ZMod q → M) (x : ZMod q) : shift a f x = f (x + a) := rfl

/-- The function that stands for the scalar `s`. -/
def spike : M →+ ZMod q → M := .single (fun _ => M) 0

theorem spike_apply (s : M) (x : ZMod q) : spike s x = if x = 0 then s else 0 := Pi.single_apply 0 s x

def moment (a : P → ZMod q) (c : P → ZMod q → M) (e : ℕ) : ZMod q → M := ∑ p, shift ((e : ZMod q) * a p) (c p)

theorem moment_apply (a : P → ZMod q) (c : P → ZMod q → M) (e : ℕ) (x : ZMod q) :
    moment a c e x = ∑ p, c p (x + e * a p) := Finset.sum_apply _ _ _

variable [Fact q.Prime]

def conv (mul : M →+ M →+ M') : (ZMod q → M) →+ (ZMod q → M) →+ ZMod q → M' :=
  .mk' (fun f => .mk' (fun g x => ∑ y, mul (f y) (g (x - y))) fun _ _ => funext fun _ => by simp [sum_add_distrib])
    fun _ _ => AddMonoidHom.ext fun _ => funext fun _ => by simp [sum_add_distrib]

theorem conv_apply (f g : ZMod q → M) (x : ZMod q) : conv mul f g x = ∑ y, mul (f y) (g (x - y)) := rfl

theorem conv_comm (comm : ∀ s t, mul s t = mul t s) (f g : ZMod q → M) : conv mul f g = conv mul g f :=
  funext fun x => Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => by simp [comm (f y)]

theorem conv_shift (a b : ZMod q) (f g : ZMod q → M) : conv mul (shift a f) (shift b g) = shift (a + b) (conv mul f g) :=
  funext fun x => Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => by
    simp only [shift_apply, Equiv.coe_addRight]
    congr 2
    ring

theorem conv_spike (s t : M) : conv mul (spike (q := q) s) (spike t) = spike (mul s t) := funext fun x => by
  rw [conv_apply, Fintype.sum_eq_single 0 fun y hy => by simp [spike_apply, hy]]
  by_cases h : x = 0 <;> simp [spike_apply, h]

/-- Division by the difference of the shifts by `a` and by `b`. -/
def divide (a b : ZMod q) (f : ZMod q → M) (x : ZMod q) : M := ∑ z : ZMod q, z.val • f (x - b + z * (a - b))

variable [Module F2 M] [Module F2 M'] {U : Submodule F2 M} {U' : Submodule F2 M'} {a : P → ZMod q}
  {c c' : P → ZMod q → M} {i j : ℕ} {s t : M}

theorem divide_spec (odd : Odd q) {a b : ZMod q} (ne : a ≠ b) (f : ZMod q → M) (x : ZMod q) :
    divide a b f (x + a) + ∑ y, f y = divide a b f (x + b) + f x := by
  have moved : divide a b f (x + a) = ∑ z : ZMod q, (z - 1).val • f (x + z * (a - b)) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun z => by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      congr 2
      ring
  have total : ∑ z, f (x + z * (a - b)) = ∑ y, f y :=
    Fintype.sum_equiv ((Equiv.mulRight₀ _ (sub_ne_zero.2 ne)).trans (Equiv.addLeft x)) _ _ fun _ => rfl
  have wrap (z : ZMod q) : (z - 1).val + 1 = z.val + if z = 0 then q else 0 := by
    have val := ZMod.val_add (z - 1) 1
    have := (z - 1).val_lt
    rw [sub_add_cancel, ZMod.val_one] at val
    simp only [← ZMod.val_eq_zero z]
    obtain lt | eq := (Nat.add_one_le_of_lt this).lt_or_eq
    · simp [val, Nat.mod_eq_of_lt lt]
    · simp [val, eq]
  have once : q • f x = f x := by rw [← Nat.cast_smul_eq_nsmul F2, odd.natCast_zmod_two, one_smul]
  rw [moved, ← total, ← sum_add_distrib]
  simp only [← succ_nsmul, wrap]
  simp [add_nsmul, sum_add_distrib, ite_smul, divide, once]

/-- The functions that are constant modulo `U`. -/
def flat (U : Submodule F2 M) : AddSubgroup (ZMod q → M) where
  carrier := {f | ∀ x, f x - f 0 ∈ U}
  zero_mem' _ := by simp
  add_mem' hf hg x := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hf x) (hg x)
  neg_mem' hf x := by simpa only [Pi.neg_apply, neg_sub'] using neg_mem (hf x)

theorem shift_mem_flat {f : ZMod q → M} (h : f ∈ flat U) (a : ZMod q) : shift a f ∈ flat U := fun x => by
  simpa using sub_mem (h (x + a)) (h a)

theorem conv_mem_flat (absorb : ∀ s, ∀ u ∈ U, mul s u ∈ U') (f : ZMod q → M) {g : ZMod q → M} (h : g ∈ flat U) :
    conv mul f g ∈ flat U' := fun x => by
  simp only [conv_apply, ← sum_sub_distrib, ← map_sub]
  exact Submodule.sum_mem _ fun y _ => absorb _ _ (by simpa using sub_mem (h (x - y)) (h (0 - y)))

/-- `c` shares `s` with threshold `j`, modulo `U` (Definition 9.1). -/
def Shares (a : P → ZMod q) (U : Submodule F2 M) (j : ℕ) (c : P → ZMod q → M) (s : M) : Prop :=
  ∀ e < j, moment a c e - spike (if e + 1 = j then s else 0) ∈ flat U

theorem shares_one (t : P → M) : Shares a U 1 (fun p => spike (t p)) (∑ p, t p) := fun e he x => by
  obtain rfl : e = 0 := by omega
  simp [moment_apply, map_sum, Finset.sum_apply]

/-- Fewer than `j` shares cannot meet the threshold `j`: eliminate them one at a time (Lemma 9.2(d)). -/
theorem Shares.mem_of_card_le (h : Shares a U (j + 1) c s) (I : Finset P) (few : I.card ≤ j) (zero : ∀ p ∉ I, c p = 0) :
    s ∈ U := by
  classical
  induction I using Finset.induction_on generalizing j c with
  | empty => simpa [moment_apply, zero, spike_apply] using h j j.lt_succ_self 1
  | insert o I new ih =>
    rw [card_insert_of_notMem new] at few
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ih (j := j) (c := fun p => shift (a p) (c p) - shift (a o) (c p)) (fun e he => ?_) (by omega) fun p hp => ?_
    · have lower : moment a (fun p => shift (a p) (c p) - shift (a o) (c p)) e =
          moment a c (e + 1) - shift (a o) (moment a c e) := funext fun x => by
        simp [moment_apply, add_mul, add_assoc, add_comm (a o)]
      have small := h e (by omega)
      rw [ite_eq_right (by omega), map_zero, sub_zero] at small
      rw [lower, sub_right_comm]
      exact sub_mem (by simpa using h (e + 1) (by omega)) (shift_mem_flat small _)
    · by_cases eq : p = o
      · simp [eq]
      · simp [zero p (by simp [eq, hp])]

/-- Partial fractions: up to the double poles, these shares have the moments of the product of two rational functions. -/
theorem moment_product (odd : Odd q) (distinct : Function.Injective a) (double : ∀ p x y, mul (c p x) (c' p y) ∈ U') (e : ℕ) :
    let d (p p' : P) := divide (a p) (a p') (conv mul (c p) (c' p'))
    moment a (fun p => ∑ p', d p p' - ∑ p', d p' p) e -
      ∑ k ∈ range e, conv mul (moment a c k) (moment a c' (e - 1 - k)) ∈ flat U' := by
  intro d
  have pole (p p') : shift (a p) (d p p') - shift (a p') (d p p') - conv mul (c p) (c' p') ∈ flat U' := by
    by_cases eq : p = p'
    · have this (x) : conv mul (c p') (c' p') x ∈ U' := Submodule.sum_mem _ fun _ _ => double ..
      rw [eq, sub_self, zero_sub]
      exact neg_mem fun x => sub_mem (this x) (this 0)
    · have this (x) :
        (shift (a p) (d p p') - shift (a p') (d p p') - conv mul (c p) (c' p')) x = -∑ y, conv mul (c p) (c' p') y := by
        simp only [Pi.sub_apply, shift_apply, sub_sub, d, ← divide_spec odd (distinct.ne eq)]
        abel
      exact fun x => by rw [this, this, sub_self]; exact zero_mem _
  have telescope (p p') : ∑ k ∈ range e, shift ((k : ZMod q) * a p + ((e - 1 - k : ℕ) : ZMod q) * a p') (shift (a p) (d p p') - shift (a p') (d p p')) =
      shift ((e : ZMod q) * a p) (d p p') - shift ((e : ZMod q) * a p') (d p p') := by
    refine Eq.trans (sum_congr rfl fun k hk => funext fun x => ?_)
      ((sum_range_sub (fun k : ℕ => shift ((k : ZMod q) * a p + (e - k : ZMod q) * a p') (d p p')) e).trans (by simp))
    simp only [shift_apply, Pi.sub_apply, Nat.sub_sub, Nat.cast_sub (show 1 + k ≤ e by have := mem_range.1 hk; omega)]
    congr 2 <;> push_cast <;> ring
  have left : moment a (fun p => ∑ p', d p p' - ∑ p', d p' p) e =
      ∑ p, ∑ p', (shift ((e : ZMod q) * a p) (d p p') - shift ((e : ZMod q) * a p') (d p p')) := by
    simp only [moment, map_sub, map_sum, sum_sub_distrib]
    exact congrArg _ sum_comm
  have right : ∑ k ∈ range e, conv mul (moment a c k) (moment a c' (e - 1 - k)) =
      ∑ p, ∑ p', ∑ k ∈ range e, shift ((k : ZMod q) * a p + ((e - 1 - k : ℕ) : ZMod q) * a p') (conv mul (c p) (c' p')) := by
    simp only [moment, map_sum (conv mul), AddMonoidHom.finsetSum_apply]
    simp only [map_sum, conv_shift]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  rw [left, right, ← sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← sum_sub_distrib]
  refine sum_mem fun p' _ => ?_
  rw [← telescope, ← sum_sub_distrib]
  exact sum_mem fun k _ => shift_mem_flat (pole p p') _

/-- Thresholds add under multiplication (Lemma 9.4). Each new share is a sum of multiples of the old shares at the same
place, and the products of two shares at one place go into `U'`. -/
theorem Shares.product (h : Shares a U (i + 1) c s) (h' : Shares a U (j + 1) c' t) (odd : Odd q)
    (distinct : Function.Injective a) (comm : ∀ s t, mul s t = mul t s) (absorb : ∀ s, ∀ u ∈ U, mul s u ∈ U')
    (double : ∀ p x y, mul (c p x) (c' p y) ∈ U') {V : P → Submodule F2 M'} (left : ∀ p x t, mul (c p x) t ∈ V p)
    (right : ∀ p x s, mul s (c' p x) ∈ V p) :
    ∃ r : P → ZMod q → M', (∀ p x, r p x ∈ V p) ∧ Shares a U' (i + 1 + (j + 1)) r (mul s t) := by
  have via {f g h : ZMod q → M'} (hf : f - g ∈ flat U') (hg : g - h ∈ flat U') : f - h ∈ flat U' :=
    sub_add_sub_cancel f g h ▸ add_mem hf hg
  refine ⟨_, fun p x => ?_, fun e he => via (moment_product odd distinct double e) ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_apply, divide, conv_apply]
    exact sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => nsmul_mem (sum_mem fun _ _ => left ..) _)
      (sum_mem fun _ _ => sum_mem fun _ _ => nsmul_mem (sum_mem fun _ _ => right ..) _)
  have only : (if e + 1 = i + 1 + (j + 1) then mul s t else 0) =
      ∑ k ∈ range e, if k = i ∧ e - 1 - k = j then mul s t else 0 := by
    simp only [ite_and, sum_ite_eq', mem_range]
    split_ifs <;> first | rfl | omega
  rw [only, map_sum, ← sum_sub_distrib]
  refine sum_mem fun k hk => ?_
  rw [mem_range] at hk
  split_ifs with top
  · have hs := h i i.lt_succ_self
    have ht := h' j j.lt_succ_self
    rw [ite_eq_left rfl] at hs ht
    have := add_mem (conv_mem_flat absorb (moment a c i) ht) (conv_mem_flat absorb (spike t) hs)
    rwa [map_sub, map_sub, conv_comm comm (spike t), sub_add_sub_cancel, conv_spike, comm t, ← top.2, ← top.1] at this
  · rw [map_zero, sub_zero]
    obtain low | low : k < i ∨ e - 1 - k < j := by omega
    · rw [conv_comm comm]
      exact conv_mem_flat absorb _ (by simpa [low.ne] using h k (by omega))
    · exact conv_mem_flat absorb _ (by simpa [low.ne] using h' (e - 1 - k) (by omega))

end SymmetricActions.Threshold
