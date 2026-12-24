import ConcreteGap.Circuit.Karatsuba

/-!
# Arithmetic in a field

Polynomials are multiplied by Karatsuba's method, and reduced by long division, which is cheap when the modulus has few
terms. Squaring only spreads out the coefficients.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Polynomial hiding ext
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

variable (e) in
/-- The printer knows the modulus. -/
structure PrintedModulus (P : α → Modulus) : Prop where
  degree : PTime e fun a => (P a).degree
  lower : PTime e fun a => (P a).lower

theorem PrintedModulus.weaken {P : α → Modulus} (h : PrintedModulus e P) : PrintedModulus (counted e) fun p => P p.1 :=
  ⟨h.degree.weaken, h.lower.weaken⟩

variable (e Γ) in
/-- The field element `x` is computed with `s` gates. -/
abbrev Element (s : α → ℕ) (P : α → Modulus) (x : ∀ a, (P a).Residue) : Prop :=
  Vec e Γ s (fun a => (P a).degree) fun a => (P a).toBits (x a)

/-- Long division, one coefficient at a time. -/
theorem coeff_division (P : Modulus) (C : F2[X]) (i : ℕ) :
    C.coeff i - ∑ t ∈ range P.degree with t ∈ P.lower, (if t ≤ i then (C /ₘ P.poly).coeff (i - t) else 0) =
      P.toBits (AdjoinRoot.mk P.poly C) i + if P.degree ≤ i then (C /ₘ P.poly).coeff (i - P.degree) else 0 := by
  have division : C = C %ₘ P.poly + P.poly * (C /ₘ P.poly) := by rw [modByMonic_add_div]
  rw [Modulus.toBits_mk]
  generalize C %ₘ P.poly = R, C /ₘ P.poly = Q at *
  simp only [division, Modulus.poly, add_mul, sum_mul, coeff_add, finsetSum_coeff, coeff_X_pow_mul']
  ring

/-- Squaring spreads out the coefficients. -/
theorem coeff_polyOf_sq (n : ℕ) (y : ℕ → F2) (i : ℕ) :
    (polyOf n y ^ 2).coeff i = if i % 2 = 0 ∧ i / 2 < n then y (i / 2) else 0 := by
  rw [← ZMod.expand_card, coeff_expand two_pos, polyOf]
  rcases lt_or_ge (i / 2) n with h | h
  · simp only [ofFn_coeff_eq_val_of_lt _ h, h, and_true, Nat.dvd_iff_mod_eq_zero]
  · simp only [ofFn_coeff_eq_zero_of_ge _ h, h.not_gt, and_false, ite_false, ite_self]

theorem mk_polyOf_toBits (P : Modulus) (x : P.Residue) : AdjoinRoot.mk P.poly (polyOf P.degree (P.toBits x)) = x := by
  rw [polyOf_eq_sum, ← Modulus.ofBits_eq_mk, Modulus.ofBits_toBits]

/-- The gates that reduce a product. -/
def reduceCost (P : Modulus) : ℕ := 2 * P.degree * (P.lower.length + 1)

variable {P : α → Modulus} (printed : PrintedModulus e P)
include printed

/-- A polynomial is reduced by finding first the quotient and then the remainder. -/
theorem Element.reduce (C : α → F2[X]) (hC : Vec e Γ free (fun a => 2 * (P a).degree) fun a i => (C a).coeff i)
    (short : ∀ a i, 2 * (P a).degree ≤ i → (C a).coeff i = 0) :
    Element e Γ (fun a => reduceCost (P a)) P fun a => AdjoinRoot.mk (P a).poly (C a) := by
  obtain ⟨hdegree, hlower⟩ := printed
  have top (a i) (pos : 0 < (P a).degree) (hi : (P a).degree ≤ i) : (C a /ₘ (P a).poly).coeff i = 0 := by
    have : (C a).natDegree ≤ 2 * (P a).degree - 1 := natDegree_le_iff_coeff_eq_zero.2 fun i hi => short a i (by omega)
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_divByMonic _ (P a).monic, Modulus.natDegree_poly]; omega)
  -- The coefficients of the quotient, from the highest down.
  have quotient := Vec.recurrence (e := e) (Γ := Γ) (s := fun p => #{t ∈ range (P p.1).degree | t ∈ (P p.1).lower} + 1)
    (fun a => (P a).degree) (fun a k => (C a /ₘ (P a).poly).coeff ((P a).degree - 1 - k)) fun earlier =>
    .as (Bit.op (· - ·) (hC.get fun p => 2 * (P p.1).degree - 1 - p.2)
      (Bit.sumWhere (fun p => (P p.1).degree) (fun p => p.2 ∈ (P p.1.1).lower)
        (Bit.ite (fun p => (P p.1.1).degree ≤ p.1.2 + p.2) (earlier.get fun p => p.1.2 + p.2 - (P p.1.1).degree) Bit.zero))) (by
      rintro ⟨a, k⟩ ⟨-, (hk : k < (P a).degree)⟩ - -
      have := coeff_division (P a) (C a) (2 * (P a).degree - 1 - k)
      rw [Modulus.toBits_of_le _ _ (by omega), ite_eq_left (by omega), zero_add] at this
      refine .trans (congrArg _ (sum_congr rfl fun t ht => ?_)) (this.trans (congrArg _ (by dsimp only; omega)))
      have := mem_range.1 (mem_filter.1 ht).1
      dsimp only at this ⊢
      rw [ite_eq_left (c := t ≤ _) (by omega)]
      split
      exacts [congrArg _ (by omega), (top a _ (by omega) (by omega)).symm])
  refine .as (let_bits quotient := quotient; Vec.of (fun a => (P a).degree) (Bit.op (· - ·) (hC.get fun p => p.2)
    (Bit.sumWhere (fun p => (P p.1).degree) (fun p => p.2 ∈ (P p.1.1).lower)
      (Bit.ite (fun p => p.2 ≤ p.1.2) (quotient.get fun p => (P p.1.1).degree - 1 - (p.1.2 - p.2)) Bit.zero))))
    (fun a _ i hi => ?_) fun a _ => ?_
  · have back (t) : (P a).degree - 1 - ((P a).degree - 1 - (i - t)) = i - t := by omega
    simp only [back, coeff_division, ite_eq_right (not_le.2 hi), add_zero]
  · have : #{t ∈ range (P a).degree | t ∈ (P a).lower} ≤ (P a).lower.length :=
      (card_le_card fun t ht => List.mem_toFinset.2 (mem_filter.1 ht).2).trans (List.toFinset_card_le _)
    tally; unfold reduceCost; nlinarith

/-- Squaring costs only the reduction. -/
theorem Element.square {x : ∀ a, (P a).Residue} (hx : Element e Γ free P x) :
    Element e Γ (fun a => reduceCost (P a)) P fun a => x a ^ 2 := by
  have hdegree := printed.degree
  exact .as (Element.reduce printed (fun a => polyOf (P a).degree ((P a).toBits (x a)) ^ 2)
    (.as (Vec.of (fun a => 2 * (P a).degree)
      (Bit.ite (fun p => p.2 % 2 = 0 ∧ p.2 / 2 < (P p.1).degree) (hx.get fun p => p.2 / 2) Bit.zero))
      fun a _ i _ => (coeff_polyOf_sq ..).symm)
    fun a i hi => by rw [coeff_polyOf_sq, ite_eq_right (by omega)])
    fun a _ i _ => by simp only [map_pow, mk_polyOf_toBits]

omit printed in
/-- The gates for `r` sums of `d` products in all, from a pool of `n` elements, with `k` levels of Karatsuba's method. -/
def productsCost (P : Modulus) (k n d r : ℕ) : ℕ := karatsubaCost (P.degree / 2 ^ k + 1) n d r k + r * reduceCost P

/-- Sums of products in the field. Each sum is reduced once. -/
theorem Mat.products {T : α → Products} {n : α → ℕ} (list : Products.Printed e T n) (r : α → ℕ) (k : ℕ)
    (x : ∀ a, ℕ → (P a).Residue) (pool : Mat e Γ free n (fun a => (P a).degree) fun a j => (P a).toBits (x a j))
    (hr : PTime e r := by ptime) :
    Mat e Γ (fun a => productsCost (P a) k (n a) (T a).count (r a)) r (fun a => (P a).degree)
      fun a o => (P a).toBits ((T a).sum (x a) o) := by
  have hdegree := printed.degree
  have hn := list.pool
  have long (a) : (P a).degree ≤ ((P a).degree / 2 ^ k + 1) * 2 ^ k := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ k.two_pow_pos).le
  have padded (a y) : polyOf (((P a).degree / 2 ^ k + 1) * 2 ^ k) ((P a).toBits y) = polyOf (P a).degree ((P a).toBits y) := by
    rw [polyOf_eq_sum, polyOf_eq_sum]
    exact (sum_subset (range_mono (long a)) fun i _ hi => by rw [Modulus.toBits_of_le _ _ (by simpa using hi), map_zero]).symm
  have products := Mat.karatsuba (Γ := Γ) (b := fun a => (P a).degree / 2 ^ k + 1) (x := fun a j => (P a).toBits (x a j)) list
    (by ptime) hr k (.as (Mat.entries n (fun a => ((P a).degree / 2 ^ k + 1) * 2 ^ k)
      (Bit.ite (fun p => p.2 < (P p.1.1).degree) (pool.get fun p => (p.1.2, p.2)) Bit.zero))
      fun a _ i _ => ite_eq_left_iff.2 fun h => (Modulus.toBits_of_le _ _ (not_lt.1 h)).symm)
  simp only [padded] at products
  exact .as (let_bits products := products; Mat.of r (fun a => (P a).degree)
    (Element.reduce printed.weaken (fun p => (T p.1).sum (fun j => polyOf (P p.1).degree ((P p.1).toBits (x p.1 j))) p.2)
      (products.slice _ (fun p i => (p.2, i)) fun p live i hi => ⟨live.2, by have := long p.1; dsimp only at *; omega⟩)
      fun _ _ => Products.coeff_sum_of_le _ _ _))
    (fun a _ i _ => congrArg ((P a).toBits · i.2) <| (Products.map_sum ..).trans <| by simp only [mk_polyOf_toBits])
    (by unfold productsCost; count)

omit printed in
/-- The gates for one product. -/
def mulCost (P : Modulus) : ℕ := productsCost P 7 2 1 1

/-- One product in the field. -/
theorem Element.mul {x y : ∀ a, (P a).Residue} (hx : Element e Γ free P x) (hy : Element e Γ free P y) :
    Element e Γ (fun a => mulCost (P a)) P fun a => x a * y a := by
  have hdegree := printed.degree
  exact Makes.reindex (Mat.products printed (T := fun _ => ⟨1, fun _ => 0, fun _ => 1, fun _ => 0⟩) (n := fun _ => 2)
    ⟨.const 1, .const 0, .const 1, .const 0, .const 2, by simp⟩ (fun _ => 1) 7 (fun a j => if j = 0 then x a else y a)
    (.as (Mat.entries (fun _ => 2) (fun a => (P a).degree)
      (Bit.ite (fun p => p.1.2 = 0) (hx.get fun p => p.2) (hy.get fun p => p.2))) fun a _ i _ => by split <;> rfl))
    (fun _ i => (0, i)) (by ptime) (fun _ _ => le_rfl) fun a _ i hi => ⟨⟨Nat.one_pos, hi⟩, by simp [Products.sum]⟩

/-- The first `n + 1` terms of a sequence, each of which is computed from the one before. -/
theorem Mat.sequence (n : α → ℕ) (x : ∀ a, ℕ → (P a).Residue) (s : α → ℕ) (start : Element e Γ free P (x · 0))
    (step : ∀ (Γ' : Scope (Counted α) (ι ⊕ ℕ)) [Within (counted e) Γ' e Γ fun p => p.1],
      Element (counted e) Γ' free (fun p => P p.1) (fun p => x p.1 p.2) →
      Element (counted e) Γ' (fun p => s p.1) (fun p => P p.1) fun p => x p.1 (p.2 + 1)) (hn : PTime e n := by ptime) :
    Mat e Γ (fun a => n a * s a) (fun a => n a + 1) (fun a => (P a).degree) fun a j => (P a).toBits (x a j) := by
  have hdegree := printed.degree
  refine Makes.reindex (Vec.iterate (t := free) (s := fun p => s p.1) n (fun a j => (j + 1) * (P a).degree)
    (fun a _ i => (P a).toBits (x a (i / (P a).degree)) (i % (P a).degree))
    (.as start (fun a _ i hi => by rw [Nat.div_eq_of_lt (by simpa using hi), Nat.mod_eq_of_lt (by simpa using hi)]))
    fun old => ?_) (fun a k => k.1 * (P a).degree + k.2) (by ptime) (by count) fun a _ k hk =>
      ⟨mul_add_lt hk.1 hk.2, by simp only [mul_add_div _ hk.2, Nat.mul_add_mod_of_lt hk.2]⟩
  refine .as (Vec.append old (step _ (Makes.reindex old (fun p i => p.2 * (P p.1).degree + i) (by ptime) (fun _ _ => le_rfl)
    fun p _ i hi => ⟨mul_add_lt (Nat.lt_succ_self _) hi, by simp only [mul_add_div _ hi, Nat.mul_add_mod_of_lt hi]⟩)))
    (fun p _ i hi => ite_eq_left_iff.2 fun h => ?_) (by count) fun p _ i hi => by rwa [Nat.succ_mul] at hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
  have hk : k < (P p.1).degree := by rw [Nat.succ_mul (p.2 + 1)] at hi; omega
  simp only [Nat.add_sub_cancel_left, mul_add_div _ hk, Nat.mul_add_mod_of_lt hk]

/-- A geometric sequence. -/
theorem Mat.geometric (n : α → ℕ) {x z : ∀ a, (P a).Residue} (hx : Element e Γ free P x) (hz : Element e Γ free P z)
    (hn : PTime e n := by ptime) :
    Mat e Γ (fun a => n a * mulCost (P a)) (fun a => n a + 1) (fun a => (P a).degree)
      fun a j => (P a).toBits (x a * z a ^ j) :=
  Mat.sequence printed n (fun a j => x a * z a ^ j) _ (by simpa using hx) fun _ _ old => by
    simpa only [pow_succ, mul_assoc] using Element.mul printed.weaken old (y := fun p => z p.1) hz.within

omit printed in
theorem Element.ofBits {s : α → ℕ} {y : α → ℕ → F2} (h : Vec e Γ s (fun a => (P a).degree) y) :
    Element e Γ s P fun a => (P a).ofBits (y a) := .is h fun a _ i hi => by rw [Modulus.toBits_ofBits, ite_eq_left hi]

theorem Element.one (pos : ∀ a, 0 < (P a).degree) : Element e Γ free P fun _ => 1 := by
  have hdegree := printed.degree
  simpa [Modulus.ofBits, pos] using Element.ofBits (Γ := Γ) (e := e) (P := P)
    (Vec.of (fun a => (P a).degree) (Bit.const fun p => if p.2 = 0 then 1 else 0))

end ConcreteGap.Circuit
