import RigidMatrices.Curve.Tower.Equation
import RigidMatrices.Curve.Tower.Kummer

/-!
# A place that stays prime in the tower

The paper finds its place `Q` of large degree by the Hasse–Weil bound. In the Fermat tower we can write one down.

The zero of `v` is totally ramified, because at each level `x` has valuation 1 there and each `s - x` with `s ∈ K \ {0}`
has valuation 0. We imitate this in a finite field, with the character of `(ℓ + 1)`-th powers in place of the valuation.
Then each step of the tower multiplies the degree of the field by `ℓ + 1`.
-/

noncomputable section

namespace RigidMatrices.Curve

open Finset Module Polynomial

variable {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L] {ℓ d : ℕ} {x y z : L}

variable (K) in
/-- The character of `(ℓ + 1)`-th powers on the extension of degree `d`. -/
private def character (ℓ d : ℕ) (z : L) : L := normFrom K d z ^ (ℓ - 1)

private theorem character_neg (hK : SquareOrder K ℓ) (z : L) : character K ℓ d (-z) = character K ℓ d z := by
  simp only [character, normFrom, pow_right_comm _ _ (ℓ - 1)]
  rw [neg_pow, hK.neg_one_pow, one_mul]

variable (K) in
/-- In the extension of degree `d`, and modulo `(ℓ + 1)`-th powers, `x` is a generator and its shifts are trivial. -/
private structure Inert (ℓ d : ℕ) (x : L) : Prop where
  mem : InExtension K d x
  generates : IsPrimitiveRoot (character K ℓ d x) (ℓ + 1)
  shifts : ∀ s ≠ (0 : K), character K ℓ d (algebraMap K L s - x) = 1

variable [Finite L]

/-- An `(ℓ + 1)`-th root of `z` has the property in the next extension, if `z` has it for the shifts by `(ℓ + 1)`-th
powers. -/
private theorem inert_of_root (hK : SquareOrder K ℓ) (mem : InExtension K d z)
    (generates : IsPrimitiveRoot (character K ℓ d z) (ℓ + 1))
    (shifts : ∀ s ≠ (0 : K), character K ℓ d (algebraMap K L (s ^ (ℓ + 1)) - z) = 1) (root : y ^ (ℓ + 1) = z) :
    Inert K ℓ (d * (ℓ + 1)) y := by
  obtain ⟨mem', norms⟩ := mem.root hK.card_sub_one generates root
  refine ⟨mem', ?_, fun s nonzero => by rw [character, norms]; exact shifts s nonzero⟩
  have : character K ℓ (d * (ℓ + 1)) (-y) = character K ℓ d (-z) := congrArg (· ^ (ℓ - 1)) (by simpa using norms 0)
  rwa [← character_neg hK, this, character_neg hK]

/-- The property passes up the tower, since `y ^ (ℓ + 1) - s ^ (ℓ + 1)` is a product of shifts of `x`, among which is
`x` itself only if `s = 0`. -/
private theorem Inert.step (hK : SquareOrder K ℓ) (h : Inert K ℓ d x) (step : FermatStep ℓ x y) :
    Inert K ℓ (d * (ℓ + 1)) y := by
  obtain ⟨ζ, primitive⟩ := FiniteField.exists_isPrimitiveRoot K (Dvd.intro_left _ hK.card_sub_one.symm)
  have factors (r : K) : character K ℓ d ((x + 1) ^ (ℓ + 1) - algebraMap K L (r ^ (ℓ + 1))) =
      ∏ i ∈ range (ℓ + 1), character K ℓ d (algebraMap K L (ζ ^ i * r - 1) - x) := by
    rw [map_pow, ← prod_sub_root_mul (primitive.map_of_injective (algebraMap K L).injective) ℓ.succ_pos, character,
      normFrom, ← prod_pow, ← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← character_neg hK]
    exact congrArg (character K ℓ d) (by simp; ring)
  refine inert_of_root hK ⟨h.mem.dvd, ?_⟩ ?_ (fun s nonzero => ?_) (eq_sub_of_add_eq step)
  · rw [FiniteField.sub_pow_card_pow, pow_right_comm, FiniteField.add_pow_card_pow, h.mem.fixed, one_pow]
  · have := factors 1
    rw [prod_range_succ', prod_eq_one fun i hi => h.shifts _ (sub_ne_zero.2 <| by
      rw [mul_one]; exact primitive.pow_ne_one_of_pos_of_lt i.succ_ne_zero (Nat.succ_lt_succ (mem_range.1 hi)))] at this
    simp only [one_pow, map_one, pow_zero, one_mul, sub_self, map_zero, zero_sub, character_neg hK] at this
    exact this ▸ h.generates
  · obtain ⟨r, norm⟩ := hK.exists_pow_eq_pow_add_one s
    have := factors r
    rw [prod_eq_one fun i _ => h.shifts _ (sub_ne_zero.2 fun one => ?_)] at this
    · rw [← character_neg hK]
      exact (congrArg (character K ℓ d) (by rw [norm, map_add, map_one]; ring)).trans this
    · have := congrArg (· ^ (ℓ + 1)) one
      simp [mul_pow, pow_right_comm ζ i, primitive.pow_eq_one, norm, nonzero] at this

/-- The start of the induction. If `g` is an irreducible cubic, then the shifts of a root of `g (X ^ (|K| - 1))` have
the norms `g 0` and `g 1`. -/
private theorem inert_of_cubic (hK : SquareOrder K ℓ) {β : K} (primitive : IsPrimitiveRoot β (Fintype.card K - 1))
    {g : K[X]} (irreducible : Irreducible g) (monic : g.Monic) (cubic : g.natDegree = 3) (atZero : g.eval 0 = -β)
    (atOne : g.eval 1 = 1) (root : aeval (y ^ (Fintype.card K - 1)) g = 0) :
    Inert K ℓ (3 * (Fintype.card K - 1)) y := by
  have large := Fintype.one_lt_card (α := K)
  obtain ⟨mem, norms⟩ := inExtension_of_irreducible irreducible monic root
  rw [cubic] at mem norms
  have primitive := primitive.map_of_injective (algebraMap K L).injective
  have sign : (-1 : L) ^ ∑ i ∈ range 3, Fintype.card K ^ i = -1 := by
    rw [← prod_pow_eq_pow_sum, ← map_one (algebraMap K L), ← map_neg]
    simp only [← map_pow, FiniteField.pow_card_pow]
    simp [pow_succ]
  have norm := norms 0
  rw [map_zero, zero_sub, normFrom, neg_pow, sign, atZero, map_neg, neg_one_mul, neg_inj] at norm
  obtain ⟨mem', norms'⟩ := mem.root (k' := 1) (one_mul _).symm (by rwa [pow_one, normFrom, norm]) rfl
  simp only [norms] at norms'
  refine ⟨mem', ?_, fun s nonzero => ?_⟩
  · rw [← character_neg hK, character, ← zero_sub, ← map_zero (algebraMap K L), norms', zero_pow (by omega), atZero,
      map_neg, neg_pow, hK.neg_one_pow, one_mul]
    exact primitive.pow (by omega) hK.card_sub_one
  · rw [character, norms', FiniteField.pow_card_sub_one_eq_one s nonzero, atOne, map_one, one_pow]

/-- Repeated `(ℓ + 1)`-th roots raise the degree as far as we like. -/
private theorem Inert.of_pow (hK : SquareOrder K ℓ) (i : ℕ) (h : Inert K ℓ d (y ^ (ℓ + 1) ^ i)) :
    Inert K ℓ (d * (ℓ + 1) ^ i) y := by
  induction i generalizing y with
  | zero => simpa using h
  | succ i ih =>
    have inert := ih (y := y ^ (ℓ + 1)) (by rwa [← pow_mul, ← pow_succ'])
    rw [pow_succ, ← mul_assoc]
    exact inert_of_root hK inert.mem inert.generates (fun s ne => inert.shifts _ (pow_ne_zero _ ne)) rfl

/-- A point of level `j` above the zero of `π` needs a field whose degree is `(ℓ + 1) ^ j` times that of `π`. -/
def StaysPrime (ℓ : ℕ) (π : K[X]) : Prop :=
  ∀ (L : Type) [Field L] [Finite L] [Algebra K L] (x : ℕ → L) (j : ℕ), aeval (x 0) π = 0 →
    (∀ i < j, FermatStep ℓ (x i) (x (i + 1))) → Fintype.card K ^ (π.natDegree * (ℓ + 1) ^ j) ≤ Nat.card L

/-- **There are polynomials of arbitrarily large degree that stay prime in the whole tower.** -/
theorem exists_staysPrime (hK : SquareOrder K ℓ) (bound : ℕ) :
    ∃ π : K[X], π.Monic ∧ bound < π.natDegree ∧ StaysPrime ℓ π := by
  have large := Fintype.one_lt_card (α := K)
  obtain ⟨β, primitive, -⟩ := FiniteField.exists_generator K
  obtain ⟨g, irreducible, monic, cubic, atZero, atOne⟩ :=
    exists_irreducible_cubic (neg_ne_zero.2 (primitive.ne_zero (by omega)))
  have exponent : bound < (ℓ + 1) ^ bound * (Fintype.card K - 1) :=
    (Nat.lt_pow_self (by have := hK.two_le; omega)).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨g.comp (X ^ ((ℓ + 1) ^ bound * (Fintype.card K - 1))),
    monic.comp (monic_X_pow _) (by rw [natDegree_X_pow]; omega), ?_⟩
  rw [StaysPrime, natDegree_comp, natDegree_X_pow, cubic]
  refine ⟨by omega, fun L _ _ _ x j root steps => ?_⟩
  suffices Inert K ℓ (3 * ((ℓ + 1) ^ bound * (Fintype.card K - 1)) * (ℓ + 1) ^ j) (x j) by
    have _ : Module.Finite K L := .of_finite
    rw [natCard_eq_pow_finrank (K := K) (V := L), Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_dvd finrank_pos this.mem.dvd)
  induction j with
  | zero =>
    rw [aeval_comp, aeval_X_pow, pow_mul] at root
    convert (inert_of_cubic hK primitive irreducible monic cubic atZero atOne root).of_pow hK bound using 1
    ring
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    exact (ih fun i hi => steps i (by omega)).step hK (steps j j.lt_succ_self)

end RigidMatrices.Curve
