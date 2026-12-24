import ConcreteGap.Circuit.Field

/-!
# The circuit for the hash function

Each output of the condenser is a sparse polynomial of degree below `C` in a power of `ξ`. It is evaluated by baby steps and
giant steps: the terms are multiplied by the first few powers, at most `2√C` of them, collected in as many sums, and joined by
Horner's rule.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

/-- The number of baby steps, and of giant steps. -/
def stride (H : Hash) : ℕ := 2 ^ (Nat.log 2 H.C / 2 + 1)

theorem stride_pos (H : Hash) : 0 < stride H := Nat.two_pow_pos _

theorem lt_stride_sq (H : Hash) : H.C < stride H * stride H := by
  rw [stride, ← pow_add]
  exact (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right two_pos (by omega))

/-- The exponent of the term `h` in the output `k`. -/
def exponent (H : Hash) (k h : ℕ) : ℕ := 2 ^ ((H.F.degree - H.η) * k) % H.C * h % H.C

/-- The products of the terms with baby steps. The pool lists the `d` terms, and then the baby steps for each output. -/
def babySteps (H : Hash) (d : ℕ) : Products where
  count := H.f * d
  left t := t % d
  right t := d + (t / d * stride H + exponent H (t / d) (t % d) % stride H)
  target t := t / d * stride H + exponent H (t / d) (t % d) / stride H

/-- That pool. -/
def babyPool {R : Type} [CommRing R] (H : Hash) (d : ℕ) (ξ : R) (Y : ℕ → R) (j : ℕ) : R :=
  if j < d then Y j else 1 * (ξ ^ 2 ^ (H.η * ((j - d) / stride H))) ^ ((j - d) % stride H)

/-- The giant steps join the sums to the `k`-th output of the condenser. -/
theorem condense_eq {R : Type} [CommRing R] (H : Hash) (d : ℕ) (ξ : R) (Y : ℕ → R) {k : ℕ} (hk : k < H.f) :
    ∑ g ∈ range (stride H), (babySteps H d).sum (babyPool H d ξ Y) (k * stride H + g) * (1 * (ξ ^ 2 ^ (H.η * k)) ^ stride H) ^ g =
      ∑ h ∈ range d, Y h * (ξ ^ 2 ^ (H.η * k)) ^ (2 ^ ((H.F.degree - H.η) * k) * h % H.C) := by
  have baby (x) : x % stride H < stride H := Nat.mod_lt _ (stride_pos H)
  have giant (k h) : exponent H k h / stride H < stride H :=
    Nat.div_lt_of_lt_mul ((Nat.mod_lt _ (Nat.pow_pos three_pos)).trans (lt_stride_sq H))
  have sums (g) (hg : g ∈ range (stride H)) : (babySteps H d).sum (babyPool H d ξ Y) (k * stride H + g) =
      ∑ h ∈ range d, if exponent H k h / stride H = g then Y h * (ξ ^ 2 ^ (H.η * k)) ^ (exponent H k h % stride H) else 0 := by
    rw [Products.sum, sum_filter]
    refine (sum_div_mod (fun k' h => if k' * stride H + exponent H k' h / stride H = k * stride H + g
      then babyPool H d ξ Y h * babyPool H d ξ Y (d + (k' * stride H + exponent H k' h % stride H)) else 0) H.f d).trans ?_
    rw [sum_eq_single_of_mem k (mem_range.2 hk) fun k' _ ne => sum_eq_zero fun h _ => ite_eq_right fun same => ne (by
      rw [← mul_add_div k' (giant k' h), same, mul_add_div _ (mem_range.1 hg)])]
    exact sum_congr rfl fun h hh => by simp [babyPool, mem_range.1 hh, mul_add_div _ (baby _)]
  rw [sum_congr rfl fun g hg => (congrArg (· * _) (sums g hg)).trans (sum_mul ..), sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, giant, ite_true, one_mul]
  rw [mul_assoc, ← pow_mul _ (stride H), ← pow_add, Nat.mod_add_div, exponent, Nat.mod_mul_mod]

theorem horner_step {R : Type} [CommRing R] (c : ℕ → R) (z : R) {n i : ℕ} (hi : i < n) :
    (∑ g ∈ range i, c (n - i + g) * z ^ g) * z + c (n - (i + 1)) = ∑ g ∈ range (i + 1), c (n - (i + 1) + g) * z ^ g := by
  simp only [sum_range_succ', sum_mul, pow_succ, mul_assoc, pow_zero, mul_one, add_zero,
    show ∀ g, n - (i + 1) + (g + 1) = n - i + g by omega]

/-- Horner's rule. -/
theorem Element.horner {P : α → Modulus} (printed : PrintedModulus e P) (n : α → ℕ) (c : ∀ a, ℕ → (P a).Residue)
    (z : ∀ a, (P a).Residue) (hc : Mat e Γ free n (fun a => (P a).degree) fun a g => (P a).toBits (c a g))
    (hz : Element e Γ free P z) (hn : PTime e n := by ptime) :
    Element e Γ (fun a => n a * (mulCost (P a) + (P a).degree)) P fun a => ∑ g ∈ range (n a), c a g * z a ^ g := by
  have hdegree := printed.degree
  refine .as (Vec.iterate (t := free) (s := fun p => mulCost (P p.1) + (P p.1).degree) n (fun a _ => (P a).degree)
    (fun a i => (P a).toBits (∑ g ∈ range i, c a (n a - i + g) * z a ^ g))
    (.as (Vec.of (fun a => (P a).degree) Bit.zero) (by simp [Modulus.toBits_zero])) fun old => ?_) (by simp)
  refine .as (let_bits product := Element.mul printed.weaken old (y := fun p => z p.1) hz.within;
    Vec.of (fun p => (P p.1).degree) (Bit.add (product.get fun p => p.2) (hc.get fun p => (n p.1.1 - (p.1.2 + 1), p.2)))) ?_
  exact fun p live k _ => ((P p.1).toBits_add ..).symm.trans (congrArg ((P p.1).toBits · k) (horner_step (c p.1) (z p.1) live.2))

variable (e) in
/-- The printer knows the parameters of the hash function. -/
structure PrintedHash (H : α → Hash) : Prop where
  F : PrintedModulus e fun a => (H a).F
  V : PrintedModulus e fun a => (H a).V
  f : PTime e fun a => (H a).f
  η : PTime e fun a => (H a).η
  C : PTime e fun a => (H a).C

/-- The gates of the condenser: squarings, baby steps, products, and giant steps. -/
def condenseCost (H : Hash) (d : ℕ) : ℕ :=
  H.f * (H.η * reduceCost H.F) + H.f * (stride H * mulCost H.F) +
    productsCost H.F 9 (d + H.f * stride H) (H.f * d) (H.f * stride H) + H.f * (stride H * (mulCost H.F + H.F.degree))

theorem ptime_two_pow_mod {n C : α → ℕ} (hn : PTime e n) (hC : PTime e C) (pos : ∀ a, 0 < C a) :
    PTime e fun a => 2 ^ n a % C a :=
  PTime.natRecurrence (σ := fun a i => 2 ^ i % C a) (f := fun a _ x => x * 2 % C a) (b := C)
    (fun a i _ => by simp [pow_succ]) hn (by simp only [pow_zero]; ptime) (by ptime) hC.pbound
    fun a _ _ => (Nat.mod_lt _ (pos a)).le

variable {H : α → Hash} (printed : PrintedHash e H) {d : α → ℕ} (hd : PTime e d)
include printed hd

/-- The circuit for the condenser. -/
theorem Mat.condense (pos : ∀ a, 0 < (H a).F.degree) (ξ : ∀ a, (H a).F.Residue) (Y : ∀ a, ℕ → (H a).F.Residue)
    (hξ : Element e Γ free (fun a => (H a).F) ξ)
    (hY : Mat e Γ free d (fun a => (H a).F.degree) fun a h => (H a).F.toBits (Y a h)) :
    Mat e Γ (fun a => condenseCost (H a) (d a)) (fun a => (H a).f) (fun a => (H a).F.degree)
      fun a k => (H a).F.toBits ((H a).condense (d a) (ξ a) (Y a) k) := by
  obtain ⟨field, -, hf, hη, hC⟩ := printed
  have hdegree := field.degree
  have hstride : PTime e fun a => stride (H a) := (PTime.const 2).powNat (by ptime) ((hC.mulNat (.const 2)).pbound.of_le
    fun a => Nat.mul_le_mul_right 2 ((Nat.pow_le_pow_right two_pos (Nat.div_le_self _ 2)).trans
      (Nat.pow_log_le_self 2 (Nat.pow_pos three_pos).ne')))
  have hpower : PTime (counted e) fun p => 2 ^ (((H p.1).F.degree - (H p.1).η) * p.2) % (H p.1).C :=
    ptime_two_pow_mod (by ptime) hC.weaken fun _ => Nat.pow_pos three_pos
  have hexponent : PTime (counted (counted e)) fun p => exponent (H p.1.1) p.1.2 p.2 := by unfold exponent; ptime
  have list : Products.Printed e (fun a => babySteps (H a) (d a)) fun a => d a + (H a).f * stride (H a) := by
    refine ⟨?_, ?_, ?_, ?_, by ptime, fun a t ht => ⟨Nat.lt_add_right _ (div_mod_lt ht).2,
      Nat.add_lt_add_left (mul_add_lt (div_mod_lt ht).1 (Nat.mod_lt _ (stride_pos _))) _⟩⟩ <;> dsimp only [babySteps] <;> ptime
  have points := Mat.sequence (Γ := Γ) field (fun a => (H a).f) (fun a k => ξ a ^ 2 ^ ((H a).η * k))
    (fun a => (H a).η * reduceCost (H a).F) (by simpa using hξ) fun Γ' _ old =>
      .as (Vec.iterate (s := fun p => reduceCost (H p.1.1).F) (fun p => (H p.1).η) (fun p _ => (H p.1).F.degree)
        (fun p i => (H p.1).F.toBits (ξ p.1 ^ 2 ^ ((H p.1).η * p.2 + i))) old fun old => by
          simpa only [← pow_mul, ← pow_succ, add_assoc] using Element.square field.weaken.weaken old)
        fun _ _ _ _ => by rw [Nat.mul_succ]
  refine .as (let_bits points := points;
    let_bits powers := Cube.of (fun a => (H a).f) (fun a => stride (H a) + 1) (fun a => (H a).F.degree)
      (Mat.geometric field.weaken (fun p => stride (H p.1)) (z := fun p => ξ p.1 ^ 2 ^ ((H p.1).η * p.2))
        (Element.one field.weaken fun p => pos p.1) (points.slice _ fun p i => (p.2, i)));
    let_bits sums := Mat.products field list (fun a => (H a).f * stride (H a)) 9 (fun a => babyPool (H a) (d a) (ξ a) (Y a))
      (.as (Mat.entries (fun a => d a + (H a).f * stride (H a)) (fun a => (H a).F.degree)
        (Bit.ite (fun p => p.1.2 < d p.1.1) (hY.get fun p => (p.1.2, p.2))
          (powers.get (fun p => ((p.1.2 - d p.1.1) / stride (H p.1.1), (p.1.2 - d p.1.1) % stride (H p.1.1), p.2)) fun p live =>
            have inside := div_mod_lt (Nat.sub_lt_left_of_lt_add (not_lt.1 live.2) live.1.1.2)
            ⟨inside.1, Nat.lt_succ_of_lt inside.2, live.1.2⟩)))
        fun a _ i _ => by dsimp only [babyPool]; split <;> rfl);
    Mat.of (fun a => (H a).f) (fun a => (H a).F.degree) (Element.horner field.weaken (fun p => stride (H p.1))
      (fun p g => (babySteps (H p.1) (d p.1)).sum (babyPool (H p.1) (d p.1) (ξ p.1) (Y p.1)) (p.2 * stride (H p.1) + g))
      (fun p => 1 * (ξ p.1 ^ 2 ^ ((H p.1).η * p.2)) ^ stride (H p.1))
      (sums.block _ _ (fun p g i => (p.2 * stride (H p.1) + g, i)) fun p live g hg i hi => ⟨mul_add_lt live.2 hg, hi⟩)
      (powers.slice _ fun p i => (p.2, stride (H p.1), i))))
    (fun a _ k hk => congrArg ((H a).F.toBits · k.2) (condense_eq (H a) (d a) (ξ a) (Y a) hk.1))
    (by unfold condenseCost babySteps; count)

omit printed hd in
/-- The gates that hash `d` field elements to `ℓ` bits. -/
def hashCost (H : Hash) (d ℓ : ℕ) : ℕ := condenseCost H d + (ℓ / H.V.degree + 1) * mulCost H.V + ℓ

/-- **The circuit for the hash function**: condense, and then fold. -/
theorem Vec.hash {ℓ : α → ℕ} {seed Y : α → ℕ → F2}
    (fits : ∀ a, 0 < (H a).F.degree ∧ 0 < (H a).V.degree ∧ (H a).V.degree + ℓ a ≤ (H a).f * (H a).F.degree)
    (hseed : Vec e Γ free (fun a => (H a).F.degree + (H a).V.degree) seed) (hY : Vec e Γ free (fun a => d a * (H a).F.degree) Y)
    (hℓ : PTime e ℓ) : Vec e Γ (fun a => hashCost (H a) (d a) (ℓ a)) ℓ fun a => (H a).apply (d a) (seed a) (Y a) := by
  have hF := printed.F.degree
  have hV := printed.V.degree
  have condensed : Vec e Γ (fun a => condenseCost (H a) (d a)) (fun a => (H a).V.degree + ℓ a)
      fun a => (H a).condenseBits (d a) (seed a) (Y a) :=
    Makes.reindex (Mat.condense printed hd (fun a => (fits a).1) (fun a => (H a).F.ofBits (seed a))
      (fun a h => (H a).F.ofBits (skip (h * (H a).F.degree) (Y a))) (Element.ofBits (hseed.slice _ fun _ i => i))
      (Makes.reindex hY (fun a k => k.1 * (H a).F.degree + k.2) (by ptime) (fun _ _ => le_rfl) fun a _ k hk =>
        ⟨mul_add_lt hk.1 hk.2, by rw [Modulus.toBits_ofBits, ite_eq_left hk.2]; rfl⟩))
      (fun a i => (i / (H a).F.degree, i % (H a).F.degree)) (by ptime) (fun _ _ => le_rfl)
      fun a _ i hi => ⟨div_mod_lt (lt_of_lt_of_le hi (fits a).2.2), rfl⟩
  exact .as (let_bits x := condensed;
    let_bits powers := Mat.geometric printed.V (fun a => ℓ a / (H a).V.degree + 1) (Element.ofBits (x.slice _ fun _ i => i))
      (Element.ofBits (hseed.slice _ fun a i => (H a).F.degree + i));
    Vec.of ℓ (Bit.add (x.get fun p => (H p.1).V.degree + p.2)
      (powers.get (fun p => (p.2 / (H p.1).V.degree + 1, p.2 % (H p.1).V.degree)) fun p live =>
        ⟨Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.div_le_div_right live.2.le)), Nat.mod_lt _ (fits _).2.1⟩)))
    (fun a _ i _ => by rw [mul_comm]; rfl) (by unfold hashCost; count)

end ConcreteGap.Circuit
