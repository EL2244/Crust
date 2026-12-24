import Standards.Sp800186
import Theorems.Basic
import Theorems.BinaryField.Spaced
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! G.3: arithmetic in a Gaussian normal basis, and the conversions. -/
namespace Standards.Sp800186
open Finset

variable {m : ℕ} {L : Type} [CommRing L] [CharP L 2]

/-- 3.1.3: the element `a₀ θ + a₁ θ² + … + a_(m-1) θ^(2^(m-1))`. -/
def element (θ : L) (a : Vector Bool m) : L := ∑ i : Fin m, if a[i] then θ ^ 2 ^ i.val else 0

private def num (b : Bool) : L := if b then 1 else 0
private theorem num_xor (a b : Bool) : (num (a ^^ b) : L) = num a + num b := by
  cases a <;> cases b <;> simp [num, CharTwo.add_self_eq_zero]
omit [CharP L 2] in
private theorem num_and (a b : Bool) : (num (a && b) : L) = num a * num b := by cases a <;> cases b <;> simp [num]
omit [CharP L 2] in
private theorem element_eq (θ : L) (a : Vector Bool m) : element θ a = ∑ i : Fin m, num a[i] * θ ^ 2 ^ i.val := by
  simp [element, num]

private theorem foldl_finRange {α : Type} {n : ℕ} (P : ℕ → α → Prop) (f : α → Fin n → α) {s : α} (start : P 0 s)
    (step : ∀ (i : Fin n) s, P i s → P (i + 1) (f s i)) : P n ((List.finRange n).foldl f s) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    exact step (.last n) _ (ih _ fun i => step i.castSucc)

namespace NormalBasis

theorem element_add (θ : L) (a b : Vector Bool m) : element θ (add a b) = element θ a + element θ b := by
  simp only [element_eq, ← sum_add_distrib, ← add_mul, ← num_xor]
  exact sum_congr rfl fun i _ => by congr 2; exact Vector.getElem_zipWith ..

variable [NeZero m]

/-- The bits with indices modulo `m`. -/
private def bitAt (a : Vector Bool m) (i : ZMod m) : Bool := a[i.val]'i.val_lt

private theorem getElem_eq (a : Vector Bool m) (i : Fin m) : a[i] = bitAt a i.val := by
  simp [bitAt, Nat.mod_eq_of_lt]

private theorem cast_mod {n : ℕ} [NeZero n] (x : ℤ) : ((x mod n).val : ZMod n) = x := by
  rw [← Int.cast_natCast, coe_mod, ZMod.intCast_mod]

omit [CharP L 2] in
private theorem sum_zmod {n : ℕ} [NeZero n] (f : ℕ → L) : ∑ i : ZMod n, f i.val = ∑ i : Fin n, f i := by
  rcases n with _ | n; exacts [absurd rfl (NeZero.ne 0), rfl]

omit [CharP L 2] in
private theorem element_zmod (θ : L) (a : Vector Bool m) :
    element θ a = ∑ i : ZMod m, num (bitAt a i) * θ ^ 2 ^ i.val := by
  simp only [element_eq, getElem_eq]
  rw [← sum_zmod fun i => num (bitAt a i) * θ ^ 2 ^ i]; simp

theorem element_square {θ : L} (hθ : θ ^ 2 ^ m = θ) (a : Vector Bool m) : element θ (square a) = element θ a ^ 2 := by
  have (i : ZMod m) : bitAt (square a) (i + 1) = bitAt a i := by
    simp only [bitAt, square, Vector.getElem_ofFn]
    rw [getElem_eq, cast_mod]; simp [bitAt]
  rw [element_zmod, element_zmod, sum_pow_char, ← Equiv.sum_comp (Equiv.addRight 1)]
  refine sum_congr rfl fun i _ => ?_
  have lt := i.val_lt
  have : θ ^ 2 ^ (i + 1).val = (θ ^ 2 ^ i.val) ^ 2 := by
    rw [← pow_mul, ← pow_succ, ← Nat.cast_one (R := ZMod m), ← i.natCast_zmod_val, ← Nat.cast_add, ZMod.val_natCast,
      ZMod.val_natCast_of_lt lt]
    rcases (Nat.succ_le_of_lt lt).eq_or_lt with e | e
    · rw [show i.val + 1 = m from e, hθ]; simp
    · rw [Nat.mod_eq_of_lt e]
  simp only [Equiv.coe_addRight, *, mul_pow]
  cases bitAt a i <;> simp [num]

variable (B : NormalBasis m)

/-- The condition under which the numbers `u^j 2^i` are all the nonzero residues modulo `p`. -/
def Exists : Prop := B.p.Prime ∧ orderOf ((2 : ZMod B.p) ^ B.T) = m

/-- The Gaussian period of `γ`. -/
def period (γ : L) : L := ∑ j ∈ range B.T, γ ^ B.u ^ j

variable {B} (h : B.Exists)
include h

omit [NeZero m] in
private theorem primitive : IsPrimitiveRoot (B.u : ZMod B.p) B.T ∧ IsPrimitiveRoot ((2 : ZMod B.p) ^ B.T) m := by
  have hT : 0 < B.T := Nat.pos_of_ne_zero fun e => by have := h.1.two_le; simp [p, e] at this
  have one (t) : (B.u : ZMod B.p) ^ t = 1 ↔ B.u ^ t % B.p = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h.1.one_lt]
  refine ⟨.mk_of_lt _ hT ((one _).2 B.order.1) fun t h₀ h₁ => mt (one t).1 (B.order.2 ⟨t, by omega⟩ ?_),
    by have := IsPrimitiveRoot.orderOf ((2 : ZMod B.p) ^ B.T); rwa [h.2] at this⟩
  exact List.mem_map.2 ⟨⟨t - 1, by omega⟩, List.mem_finRange _, Subtype.ext (by simp; omega)⟩

omit [NeZero m] in
private theorem power (j i : ℕ) : ((B.u : ZMod B.p) ^ j * 2 ^ i) ^ B.T = (2 ^ B.T) ^ i := by
  rw [mul_pow, pow_right_comm, (primitive h).1.pow_eq_one, one_pow, one_mul, pow_right_comm]

/-- Step 3 sets `F(u^j 2^i) = i`. -/
theorem F_spec {j i : ℕ} (hj : j < B.T) (hi : i < m) (n : Fin B.p) (e : (n.val : ZMod B.p) = B.u ^ j * 2 ^ i) :
    B.F[n].val = i := by
  simp only [F, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (foldl_finRange (fun J (s : Vector (Fin m) B.p × Fin B.p) => (s.2.val : ZMod B.p) = B.u ^ J ∧
    ∀ j < J, ∀ i < m, ∀ n : Fin B.p, (n.val : ZMod B.p) = B.u ^ j * 2 ^ i → s.1[n].val = i) _
    ⟨by simp [cast_mod, -val_mod], by omega⟩ fun J s hs => ⟨by simp [cast_mod, hs.1, pow_succ', -val_mod],
      fun j hj i hi => ?_⟩).2 j hj i hi n e
  refine (foldl_finRange (fun I (t : Vector (Fin m) B.p × Fin B.p) => (t.2.val : ZMod B.p) = B.u ^ J.val * 2 ^ I ∧
    ∀ j : ℕ, ∀ i < m, j < J.val ∨ j = J.val ∧ i < I → ∀ n : Fin B.p, (n.val : ZMod B.p) = B.u ^ j * 2 ^ i → t.1[n].val = i) _
    ⟨by simp [hs.1], fun j i hi hj => hs.2 j (by omega) i hi⟩
    fun I t ht => ⟨by simp [cast_mod, ht.1, -val_mod]; ring, fun j i hi hj n e => ?_⟩).2 j i hi (by omega)
  simp only [Fin.getElem_fin, Vector.getElem_set]
  split
  · next eq => exact (primitive h).2.pow_inj I.2 hi (by rw [← power h J, ← power h j, ← ht.1, eq, e])
  · next ne =>
    refine ht.2 j i hi (hj.imp_right fun ⟨hj, lt⟩ => ⟨hj, lt_of_le_of_ne (by omega) fun eq => ne ?_⟩) n e
    have := congrArg ZMod.val (ht.1.trans (hj ▸ eq ▸ e.symm))
    rwa [ZMod.val_natCast_of_lt t.2.2, ZMod.val_natCast_of_lt n.2] at this

private theorem exists_eq {x : ZMod B.p} (hx : x ≠ 0) : ∃ j < B.T, ∃ i < m, x = B.u ^ j * 2 ^ i := by
  have := Fact.mk h.1
  have : NeZero B.T := ⟨fun e => by have := h.1.two_le; simp [p, e] at this⟩
  obtain ⟨i, hi, e⟩ := (primitive h).2.eq_pow_of_pow_eq_one (ξ := x ^ B.T) (by
    rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx)
  have two : (2 : ZMod B.p) ≠ 0 := fun z => (primitive h).2.ne_zero (NeZero.ne m) (by simp [z, NeZero.ne])
  obtain ⟨j, hj, e'⟩ := (primitive h).1.eq_pow_of_pow_eq_one (ξ := x / 2 ^ i) (by
    rw [div_pow, ← e, pow_right_comm, div_self (by positivity)])
  exact ⟨j, hj, i, hi, by rw [e', div_mul_cancel₀ _ (by positivity)]⟩

omit h in
variable (B) in
private def log (x : ZMod B.p) : ZMod m := (B.F[x.val]'x.val_lt).val

private theorem log_eq_iff {x : ZMod B.p} (hx : x ≠ 0) (i : ℕ) : B.log x = i ↔ x ^ B.T = (2 ^ B.T) ^ i := by
  obtain ⟨j, hj, k, hk, rfl⟩ := exists_eq h hx
  have := Fact.mk h.1
  rw [log, power h, ((primitive h).2.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq, h.2, ← ZMod.natCast_eq_natCast_iff]
  exact Eq.congr_left (congrArg _ (F_spec h hj hk ⟨_, ZMod.val_lt ((B.u : ZMod B.p) ^ j * 2 ^ k)⟩
    (ZMod.natCast_zmod_val (n := B.p) _)))

private theorem log_mul {x y : ZMod B.p} (hx : x ≠ 0) (hy : y ≠ 0) : B.log (x * y) = B.log x + B.log y := by
  have := Fact.mk h.1
  rw [← (B.log x).natCast_zmod_val, ← (B.log y).natCast_zmod_val, ← Nat.cast_add, log_eq_iff h (mul_ne_zero hx hy), mul_pow,
    pow_add, ← (log_eq_iff h hx _).1 (ZMod.natCast_zmod_val _).symm, ← (log_eq_iff h hy _).1 (ZMod.natCast_zmod_val _).symm]

omit h in
variable (B) in
/-- The coefficient of `γ^x` in an element. -/
private def coeff (a : Vector Bool m) (x : ZMod B.p) : L := if x = 0 then 0 else num (bitAt a (B.log x))

omit [CharP L 2] in
private theorem coeff_neg (a : Vector Bool m) (x : ZMod B.p) : (B.coeff a (-x) : L) = B.coeff a x := by
  have := Fact.mk h.1
  by_cases hx : x = 0
  · simp [hx]
  have : B.log (-1) = 0 := by
    simpa using (log_eq_iff h (x := -1) (by simp) 0).2 (by simp [Nat.even_iff.2 B.parity.2])
  rw [coeff, coeff, if_no (by simpa), if_no hx, neg_eq_neg_one_mul, log_mul h (by simp) hx, this, zero_add]

private theorem element_period {γ : L} (hγ : γ ^ B.p = 1) (a : Vector Bool m) :
    element (B.period γ) a = ∑ x : ZMod B.p, B.coeff a x * γ ^ x.val := by
  have := Fact.mk h.1
  have ne (j i : ℕ) : (B.u : ZMod B.p) ^ j * 2 ^ i ≠ 0 := fun e => by
    have := power h j i
    rw [e, zero_pow fun e => by have := h.1.two_le; simp [p, e] at this] at this
    exact pow_ne_zero _ ((primitive h).2.ne_zero (NeZero.ne m)) this.symm
  simp only [element_eq, period, sum_pow_char_pow, mul_sum]
  rw [← sum_product', ← sum_erase (s := univ) (a := 0) (by simp [coeff])]
  refine sum_bij (fun q _ => (B.u : ZMod B.p) ^ q.2 * 2 ^ q.1.val) (by simp [ne]) (fun q hq q' hq' e => ?_) (fun x hx => ?_)
    fun q _ => ?_
  · have := Fin.ext ((primitive h).2.pow_inj q.1.2 q'.1.2 (by rw [← power h q.2, ← power h q'.2, e]))
    rw [this] at e
    simp only [mem_product, mem_range] at hq hq'
    exact Prod.ext this ((primitive h).1.pow_inj hq.2 hq'.2 (mul_right_cancel₀ (right_ne_zero_of_mul (ne 0 _)) e))
  · obtain ⟨j, hj, i, hi, rfl⟩ := exists_eq h (mem_erase.1 hx).1
    exact ⟨(⟨i, hi⟩, j), by simpa, rfl⟩
  · rw [coeff, if_no (ne _ _), (log_eq_iff h (ne _ _) _).2 (power h ..), getElem_eq, ← pow_mul, pow_eq_pow_mod _ hγ,
      ← ZMod.val_natCast]
    push_cast; rfl

omit h in
private theorem bitAt_mul (a b : Vector Bool m) (k : ZMod m) : (num (bitAt (B.mul a b) k) : L) =
    ∑ t ∈ Ico 1 (B.p - 1), num (bitAt a (B.log (t + 1) + k)) * num (bitAt b (B.log (-t) + k)) := by
  have shift (u : Vector Bool m) (i) : bitAt (LeftShift u) i = bitAt u (i + 1) := by
    simp only [bitAt, LeftShift, Vector.getElem_ofFn]
    rw [getElem_eq, cast_mod]; simp [bitAt]
  have formula (u v : Vector Bool m) : (num (B.formula B.F u v) : L) =
      ∑ t ∈ Ico 1 (B.p - 1), num (bitAt u (B.log (t + 1))) * num (bitAt v (B.log (-t))) := by
    by_cases hp : B.p < 2
    · rw [NormalBasis.formula, List.eq_nil_of_length_eq_zero (l := between ..) (by simp [between]; omega),
        Ico_eq_empty (by omega)]; rfl
    rw [show B.p - 1 = B.p - 2 + 1 by omega]
    refine foldl_between (fun i c => (num c : L) =
      ∑ t ∈ Ico 1 i, num (bitAt u (B.log (t + 1))) * num (bitAt v (B.log (-t)))) _ (by omega) (by simp [num]) ?_
    intro t ht c hc
    rw [sum_Ico_succ_top ht.1, num_xor, num_and, hc, getElem_eq, getElem_eq]
    have e₁ : ((t : ZMod B.p) + 1).val = t + 1 := by exact_mod_cast ZMod.val_natCast_of_lt (a := t + 1) (by omega)
    have e₂ : (-(t : ZMod B.p)).val = B.p - t := by
      rw [← ZMod.val_natCast_of_lt (a := B.p - t) (n := B.p) (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    simp only [log, e₁, e₂]
  simp only [mul, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (foldl_finRange (fun K (s : Vector Bool m × Vector Bool m × Vector Bool m) =>
    (∀ i, bitAt s.2.1 i = bitAt a (i + K) ∧ bitAt s.2.2 i = bitAt b (i + K)) ∧ ∀ k : ZMod m, k.val < K →
      (num (bitAt s.1 k) : L) = ∑ t ∈ Ico 1 (B.p - 1), num (bitAt a (B.log (t + 1) + k)) * num (bitAt b (B.log (-t) + k))) _
    ⟨by simp, by omega⟩ fun K s hs => ⟨fun i => by simp [shift, hs.1, add_right_comm i 1, add_assoc], fun k hk => ?_⟩).2 k k.val_lt
  rw [bitAt, Vector.getElem_set]
  split
  · next e => simp only [formula, hs.1, e, ZMod.natCast_zmod_val]
  · exact hs.2 k (by omega)

/-- The product is the product of the field, in the basis of the conjugates of a Gaussian period. -/
theorem element_mul {γ : L} (hγ : γ ^ B.p = 1) (a b : Vector Bool m) :
    element (B.period γ) (B.mul a b) = element (B.period γ) a * element (B.period γ) b := by
  have := Fact.mk h.1
  have add (x y : ZMod B.p) : γ ^ (x + y).val = γ ^ x.val * γ ^ y.val := by rw [ZMod.val_add, ← pow_eq_pow_mod _ hγ, pow_add]
  have conv (z : ZMod B.p) : (B.coeff (B.mul a b) z : L) = ∑ x, B.coeff a x * B.coeff b (z - x) := by
    by_cases hz : z = 0
    · have odd : (2 : ZMod B.p) ≠ 0 := fun e => by
        have := (Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 _).1 e)
        have := B.parity; have := Nat.mul_mod B.T m 2; simp only [p] at *; grind
      rw [coeff, if_yes hz, hz]
      refine (sum_involution (fun x _ => -x) (by simp [coeff_neg h, CharTwo.add_self_eq_zero]) (fun x _ n e => n ?_)
        (by simp) (by simp)).symm
      have : x = 0 := by grind
      simp [this, coeff]
    rw [coeff, if_no hz, bitAt_mul, ← Equiv.sum_comp ((Equiv.addRight 1).trans (Equiv.mulLeft₀ z hz))]
    have := sum_zmod (n := B.p) fun t => (B.coeff a (z * (t + 1)) * B.coeff b (z - z * (t + 1)) : L)
    simp only [ZMod.natCast_zmod_val] at this
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.mulLeft₀_apply, this]
    rw [← sum_range fun t => (B.coeff a (z * (t + 1)) * B.coeff b (z - z * (t + 1)) : L)]
    symm
    have two := h.1.two_le
    refine (sum_subset (s₁ := Ico 1 (B.p - 1)) (fun t ht => by simp only [mem_Ico, mem_range] at *; omega)
      fun t ht n => ?_).symm.trans (sum_congr rfl fun t ht => ?_) <;> simp only [mem_Ico, mem_range] at *
    · rcases (by omega : t = 0 ∨ t + 1 = B.p) with rfl | e
      · simp [coeff]
      · simp [coeff, show (t : ZMod B.p) + 1 = 0 by rw [← ZMod.natCast_self B.p, ← Nat.cast_succ]; exact congrArg _ e]
    · have n₁ : (t : ZMod B.p) + 1 ≠ 0 := by
        exact_mod_cast mt (ZMod.natCast_eq_zero_iff (t + 1) _).1 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have n₂ : -(t : ZMod B.p) ≠ 0 :=
        neg_ne_zero.2 (mt (ZMod.natCast_eq_zero_iff t _).1 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      rw [show z - z * (t + 1) = z * -t by ring, coeff, coeff, if_no (mul_ne_zero hz n₁), if_no (mul_ne_zero hz n₂),
        log_mul h hz n₁, log_mul h hz n₂, add_comm (B.log z), add_comm (B.log z)]
  simp only [element_period h hγ, conv, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, add]
  exact sum_congr rfl fun y _ => by ring

end NormalBasis

theorem example_F : (⟨4, 12, by decide, by decide⟩ : NormalBasis 7).F.toList.tail =
      [0, 1, 5, 2, 1, 6, 5, 3, 3, 2, 4, 0, 4, 6, 6, 4, 0, 4, 2, 3, 3, 5, 6, 1, 2, 5, 1, 0] ∧
    (⟨4, 17, by decide, by decide⟩ : NormalBasis 7).F = (⟨4, 12, by decide, by decide⟩ : NormalBasis 7).F := by
  decide +kernel

theorem example_add : NormalBasis.add #v[1, 1, 0, 0, 1, 1, 1] #v[1, 0, 1, 0, 0, 1, 0] = #v[0, 1, 1, 0, 1, 0, 1] := by
  decide +kernel

theorem example_mul : (⟨4, 12, by decide, by decide⟩ : NormalBasis 7).mul #v[1, 0, 1, 0, 1, 1, 1] #v[1, 1, 0, 0, 0, 0, 1] =
    #v[1, 0, 1, 1, 0, 0, 1] := by
  decide +kernel

/-! ## G.3.2, G.3.3 -/

theorem getElem_iterates {α : Type} (f : α → α) (x : α) {n i : ℕ} (h : i < n) : (iterates f x n)[i] = f^[i] x := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih => rcases i with _ | i <;> simp [iterates, ih]

/-- An additive map takes the product of a row and a matrix to the sum of the chosen rows. -/
private theorem map_times {A : Type} [AddCommMonoid A] (φ : Vector Bool m → A) (zero : φ (zeros m) = 0)
    (add : ∀ a b, φ (a ^^^ b) = φ a + φ b) (x : Vector Bool m) (M) :
    φ (times x M) = ∑ i : Fin m, if x[i] then φ M[i] else 0 := by
  have (l : List (Fin m)) (s) : φ (l.foldl (fun s i => if x[i] then s ^^^ M[i] else s) s) =
      φ s + (l.map fun i => if x[i] then φ M[i] else 0).sum := by
    induction l generalizing s with
    | nil => simp
    | cons i l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; split <;> simp [add, add_assoc]
  rw [times, this, zero, zero_add, Fin.sum_univ_def]

variable {r : BitVec m} [Fact (Irreducible (modulus r))]

theorem normalToPolynomial_eq (β : GF2 m r) (n : Vector Bool m) : normalToPolynomial r (Δ β) n = element β n := by
  have surj (a : Vector Bool m) : ∃ x, bitsMsb x = a := ⟨_, bitsMsb_natOfBitsMsb a⟩
  have inv (x : BitVec m) : BitVec.ofNat m (bitStringToInteger (bitsMsb x)) = x := by
    simp [bitStringToInteger, natOfBitsMsb_bitsMsb]
  refine (map_times (A := GF2 m r) (fun a => BitVec.ofNat m (bitStringToInteger a)) ?_ (fun a b => ?_) ..).trans ?_
  · rw [show zeros m = bitsMsb 0#m by ext; simp [bitsMsb, bitsLsb], inv]; rfl
  · obtain ⟨a, rfl⟩ := surj a; obtain ⟨b, rfl⟩ := surj b
    rw [show bitsMsb a ^^^ bitsMsb b = bitsMsb (a ^^^ b) by
      ext; exact (Vector.getElem_zipWith ..).trans (by simp [bitsMsb, bitsLsb]), inv, inv, inv]; rfl
  · have (i : ℕ) : (· ^ 2)^[i] β = β ^ 2 ^ i := by
      induction i <;> simp [Function.iterate_succ_apply', *, pow_succ 2, pow_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [show (Δ β)[i] = bitsMsb (β ^ 2 ^ i.val) from (Vector.getElem_map ..).trans 
      (congrArg bitsMsb ((getElem_iterates ..).trans (this i))), inv]; rfl

omit [Fact (Irreducible (modulus r))] in
/-- The conversion by Γ, with the second-to-last row `ρ`, and that by Δ, with the top row `β`, undo each other. -/
def Inverse [NeZero m] (B : NormalBasis m) (ρ : Vector Bool m) (β : GF2 m r) : Prop :=
  (∀ α, normalToPolynomial r (Δ β) (polynomialToNormal (Γ B ρ) α) = α) ∧
    ∀ n, polynomialToNormal (Γ B ρ) (normalToPolynomial r (Δ β) n) = n

theorem inverse_of_mul [NeZero m] (hm : 1 < m) {B : NormalBasis m} {β : GF2 m r} {ρ : Vector Bool m}
    (mul : ∀ a b, element β (B.mul a b) = element β a * element β b) (z : element β ρ = GF2.z r)
    (one : element β (.replicate m true) = 1) : Inverse B ρ β := by
  have left (α : GF2 m r) : normalToPolynomial r (Δ β) (polynomialToNormal (Γ B ρ) α) = α := by
    have (i : ℕ) : element β ((B.mul ρ)^[i] (.replicate m true)) = GF2.z r ^ i := by
      induction i <;> simp [Function.iterate_succ_apply', *, pow_succ']
    rw [normalToPolynomial_eq, polynomialToNormal, map_times _ (by simp [element]) (NormalBasis.element_add β),
      ← Equiv.sum_comp Fin.revPerm]
    apply GF2.equivAdjoinRoot.injective
    rw [map_sum]
    refine (sum_congr rfl fun i _ => ?_).trans (map_sum (AdjoinRoot.mk _) ..).symm
    have e : m - 1 - (m - (i + 1)) = i := by omega
    simp only [Γ, bitsMsb, bitsLsb, Fin.getElem_fin, Vector.getElem_reverse, Vector.getElem_ofFn, getElem_iterates, this,
      Fin.revPerm_apply, Fin.val_rev, e, bit, show (1 : Bool) = true from rfl]
    split
    · rw [map_pow, Polynomial.monomial_one_right_eq_X_pow, map_pow, AdjoinRoot.mk_X]; exact congrArg (· ^ _) (GF2.residue_z hm)
    · simp
  refine ⟨left, Function.LeftInverse.rightInverse_of_surjective left ?_⟩
  exact (Finite.injective_iff_surjective_of_equiv (α := GF2 m r)
    (.ofBijective bitsMsb ⟨fun _ _ => bitsMsb_inj, fun a => ⟨_, bitsMsb_natOfBitsMsb a⟩⟩)).1 (Function.LeftInverse.injective left)

end Standards.Sp800186
