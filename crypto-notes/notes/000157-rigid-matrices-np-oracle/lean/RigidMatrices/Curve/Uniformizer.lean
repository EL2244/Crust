import Mathlib

/-!
# A function with simple zeros at the zeros of `δ`

The Frobenius map merges conditions faithfully only at the places where the separating element is a local parameter. So
the paper takes a second separating element, with simple zeros where the first one fails. Here we find that element, in
any ring `R` that is normal and in which `R / δ` is finite.
-/

namespace RigidMatrices.Curve

open Finset

variable {R : Type} [CommRing R] {δ ϖ : R} {P : Ideal R}

/-- `ϖ` has a simple zero at `P`: some function `W / δ` has at most a simple pole at `P` and no other pole, and its
product `t` with `ϖ` does not vanish at `P`. -/
private def SimpleZero (δ : R) (P : Ideal R) (ϖ : R) : Prop :=
  ϖ ∈ P ∧ ∃ W t, (∀ p ∈ P, δ ∣ p * W) ∧ t ∉ P ∧ ϖ * W = δ * t

/-- A simple zero survives a change of second order. -/
private theorem SimpleZero.perturb (h : SimpleZero δ P ϖ) {e : R} (small : e ∈ P ^ 2) : SimpleZero δ P (ϖ + e) := by
  obtain ⟨zero, W, t, pole, nonzero, product⟩ := h
  obtain ⟨s, mem, eq⟩ : ∃ s ∈ P, e * W = δ * s := by
    refine Submodule.mul_induction_on (sq P ▸ small : e ∈ P * P) (fun a ha b hb => ?_) ?_
    · obtain ⟨s, eq⟩ := pole b hb
      exact ⟨a * s, P.mul_mem_right _ ha, by linear_combination a * eq⟩
    · exact fun a b ⟨s, hs, eq⟩ ⟨s', hs', eq'⟩ => ⟨s + s', add_mem hs hs', by linear_combination eq + eq'⟩
  exact ⟨add_mem zero (Ideal.pow_le_self two_ne_zero small), W, t + s, pole, by rwa [P.add_mem_iff_left mem],
    by linear_combination product + eq⟩

/-- The Chinese remainder theorem prescribes simple zeros at finitely many places. -/
private theorem exists_common_simpleZero {S : Set (Ideal R)} (finite : S.Finite)
    (each : ∀ P ∈ S, P.IsMaximal ∧ ∃ ϖ, SimpleZero δ P ϖ) : ∃ ϖ, ∀ P ∈ S, SimpleZero δ P ϖ := by
  have := finite.to_subtype
  choose maximal parameter simple using fun P : S => each P P.2
  obtain ⟨ϖ, close⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun P : S => P.val ^ 2)
    (fun P P' ne => (Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.2 ne)).pow) parameter
  exact ⟨ϖ, fun P mem => by simpa using (simple ⟨P, mem⟩).perturb (close _)⟩

/-- In a normal ring, a function `W / δ` with just a simple pole at `P` yields a function with a simple zero there.
Otherwise `W / δ` would map `P` into itself, and all its powers would have the denominator `δ`. -/
private theorem exists_simpleZero (normal : ∀ g, (∀ i, δ ^ i ∣ δ * g ^ i) → δ ∣ g) (zero : δ ∈ P) {W : R}
    (pole : ∀ p ∈ P, δ ∣ p * W) (irregular : ¬ δ ∣ W) : ∃ ϖ, SimpleZero δ P ϖ := by
  by_contra none
  have powers (i : ℕ) : ∃ t ∈ P, δ * W ^ i = δ ^ i * t := by
    induction i with
    | zero => exact ⟨δ, zero, by simp⟩
    | succ i ih =>
      obtain ⟨p, mem, eq⟩ := ih
      obtain ⟨t, product⟩ := pole p mem
      exact ⟨t, by_contra fun out => none ⟨p, mem, W, t, pole, out, product⟩,
        by linear_combination W * eq + δ ^ i * product⟩
  exact irregular (normal W fun i => (powers i).imp fun _ => And.right)

/-- If the functions `gᵢ / δ` have at most simple poles at `P` and no others, then the terms `ϖ ^ i * (gᵢ / δ) ^ q` have
poles of different orders, which cannot cancel. -/
private theorem SimpleZero.dvd (cancel : IsLeftRegular δ) (maximal : P.IsMaximal) (h : SimpleZero δ P ϖ) {q : ℕ}
    {g : ℕ → R} (simple : ∀ p ∈ P, ∀ i < q, δ ∣ p * g i) (regular : δ ^ q ∣ ∑ i ∈ range q, ϖ ^ i * g i ^ q) (i : ℕ) :
    i < q → δ ∣ g i := by
  obtain ⟨zero, W, t, pole, nonzero, product⟩ := h
  choose! h shifted using simple ϖ zero
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  intro hi
  -- Times `ϖ ^ (q - i)`, every term but the `i`-th vanishes at `P`. So that one does too.
  obtain ⟨j, total⟩ : ∃ j, q = i + (j + 1) := ⟨q - i - 1, by omega⟩
  have later (k : ℕ) (hk : i + k < q) :
      ϖ ^ (j + 1) * (ϖ ^ (i + k) * g (i + k) ^ q) = δ ^ q * (ϖ ^ k * h (i + k) ^ q) := by
    rw [mul_left_comm (δ ^ q), ← mul_pow δ, ← shifted _ hk, total]
    ring
  have others : δ ^ q * ϖ ∣ ∑ k ∈ (range q).erase i, ϖ ^ (j + 1) * (ϖ ^ k * g k ^ q) := dvd_sum fun k mem => by
    rw [mem_erase, mem_range] at mem
    rcases Nat.lt_or_gt_of_ne mem.1 with less | more
    · obtain ⟨s, eq⟩ := ih k less mem.2
      exact ⟨ϖ ^ j * ϖ ^ k * s ^ q, by rw [eq]; ring⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt more
      exact ⟨ϖ ^ k * h (i + (k + 1)) ^ q, (later (k + 1) mem.2).trans (by ring)⟩
  have vanishes : h i ∈ P := by
    obtain ⟨⟨s, sum⟩, s', rest⟩ := And.intro regular others
    rw [← add_sum_erase _ _ (mem_range.2 hi)] at sum
    rw [← mul_sum] at rest
    have first := later 0 hi
    rw [Nat.add_zero] at first
    have : h i ^ q = ϖ * (ϖ ^ j * s - s') := cancel.pow q (by linear_combination ϖ ^ (j + 1) * sum - rest - first)
    exact maximal.isPrime.mem_of_pow_mem q (this ▸ P.mul_mem_right _ zero)
  -- Hence `ϖ gᵢ / δ` vanishes at `P`, and `gᵢ / δ` has no pole there.
  obtain ⟨y, p, mem, inverse⟩ := maximal.exists_inv nonzero
  obtain ⟨⟨s, eq⟩, s', eq'⟩ := And.intro (pole _ vanishes) (simple p mem i hi)
  have : t * g i = δ * s := cancel (by linear_combination -g i * product + W * shifted i hi + δ * eq)
  exact ⟨y * s + s', by linear_combination y * this + eq' - g i * inverse⟩

variable [Finite (R ⧸ Ideal.span {δ})]

/-- Only finitely many ideals contain `δ`. -/
private theorem finite_ideals : {P : Ideal R | δ ∈ P}.Finite :=
  (Set.finite_range (Ideal.comap (Ideal.Quotient.mk (.span {δ})))).subset fun P mem =>
    ⟨_, Ideal.comap_map_mk (P.span_singleton_le_iff_mem.2 mem)⟩

/-- The prime ones among them are maximal, as a finite domain is a field. -/
private theorem isMaximal_of_isPrime (prime : P.IsPrime) (zero : δ ∈ P) : P.IsMaximal :=
  have := Finite.of_surjective _ (Ideal.Quotient.factor_surjective (P.span_singleton_le_iff_mem.2 zero))
  Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain _)

/-- **The second separating element.** Let `R` be normal at the zeros of `δ`. There is a residue class `x` modulo `δ²`
such that `∑ i < q, x ^ i * (gᵢ / δ) ^ q` lies in `R` only if all `gᵢ / δ` do. -/
theorem exists_uniformizer (cancel : IsLeftRegular δ) (normal : ∀ g, (∀ i, δ ^ i ∣ δ * g ^ i) → δ ∣ g) :
    ∃ ϖ : R, ∀ (r : R) (q : ℕ) (g : ℕ → R),
      δ ^ q ∣ ∑ i ∈ range q, (ϖ + δ ^ 2 * r) ^ i * g i ^ q → ∀ i < q, δ ∣ g i := by
  have finite := (finite_ideals (δ := δ)).inter_of_left {P | P.IsMaximal ∧ ∃ ϖ, SimpleZero δ P ϖ}
  obtain ⟨ϖ, simple⟩ := exists_common_simpleZero finite fun _ => And.right
  refine ⟨ϖ, fun r q g regular => by_contra fun irregular => ?_⟩
  -- Take a counterexample with as few poles as possible.
  let Bad (g : ℕ → R) := δ ^ q ∣ ∑ i ∈ range q, (ϖ + δ ^ 2 * r) ^ i * g i ^ q ∧ ¬ ∀ i < q, δ ∣ g i
  obtain ⟨poles, mem_poles⟩ : ∃ poles : (ℕ → R) → Ideal R, ∀ g p, p ∈ poles g ↔ ∀ i < q, δ ∣ p * g i :=
    ⟨fun g => (Ideal.span {δ}).colon (g '' .Iio q), by simp [Submodule.mem_colon, Ideal.mem_span_singleton]⟩
  have zero (g : ℕ → R) : δ ∈ poles g := (mem_poles g δ).2 fun i _ => dvd_mul_right ..
  obtain ⟨_, ⟨g, bad, rfl⟩, fewest⟩ := Set.Finite.exists_maximal (s := poles '' {g | Bad g})
    ((finite_ideals (δ := δ)).subset (Set.image_subset_iff.2 fun g _ => zero g)) ⟨_, g, ⟨regular, irregular⟩, rfl⟩
  -- It has a single pole, since its multiples are counterexamples or have no poles.
  have maximal : (poles g).IsMaximal := by
    refine isMaximal_of_isPrime (δ := δ) ⟨?_, fun {a b} product => or_iff_not_imp_right.2 fun out => ?_⟩ (zero g)
    · simpa only [Ideal.ne_top_iff_one, mem_poles, one_mul] using bad.2
    · have multiple : Bad fun i => b * g i :=
        ⟨by simpa only [mul_sum, mul_pow, mul_left_comm] using bad.1.mul_left (b ^ q), by rwa [← mem_poles]⟩
      refine fewest ⟨_, multiple, rfl⟩ (fun p mem => (mem_poles _ _).2 fun i hi => ?_) ?_
      · exact mul_left_comm b p _ ▸ ((mem_poles _ _).1 mem i hi).mul_left b
      · simpa only [mem_poles, mul_assoc] using product
  obtain ⟨i, hi, pole⟩ : ∃ i < q, ¬ δ ∣ g i := by simpa using bad.2
  have := simple _ ⟨zero g, maximal, exists_simpleZero normal (zero g) (fun p mem => (mem_poles _ _).1 mem i hi) pole⟩
  have perturbed := this.perturb (Ideal.mul_mem_right r _ (Ideal.pow_mem_pow (zero g) 2))
  exact pole (perturbed.dvd cancel maximal (fun p => (mem_poles _ _).1) bad.1 i hi)

end RigidMatrices.Curve
