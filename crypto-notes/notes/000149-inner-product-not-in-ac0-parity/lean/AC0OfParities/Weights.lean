import AC0OfParities.Statements
import AC0OfParities.Matching
import AC0OfParities.Hardness

/-!
# Fractional powers of 2

There are `m` blocks, and a variable of weight `ω` needs the factor `ϖ ^ ω` to enter `Λ`. The sign `1 - 2 z_S` of a monomial
provides `ϖ ^ D`. So the sign of every polynomial of weighted degree `D` lies in `Λ`, while a block, of weight `D + 1`, falls
one short (Section 4). This file draws the conclusion from the mask and the matching: the sum of the ANDs of the blocks is far
from all polynomials in such inputs.
-/

noncomputable section

namespace AC0OfParities

variable {D : ℕ} [NeZero D]

/-! ## Inputs have small denominators -/

namespace AdaptedBasis

variable {Ω Ω' V : Type} {f : Ω → ZMod 2} (b : AdaptedBasis D f)

/-- The sign `1 - 2 z_S` of a monomial lies in `Λ` if its weight is at most `D`, because `2 = ϖ ^ D`. -/
theorem sign_monomial_mem {x : Ω → V → ZMod 2} {n : ℕ} (hx : ∀ v, ϖ D ^ n • asBit (x · v) ∈ b.Λ) {S : Finset V}
    (le : n * S.card ≤ D) : (asSign fun z => ∏ v ∈ S, x z v) ∈ b.Λ := by
  have two : ϖ D ^ (D - n * S.card) * (ϖ D ^ n) ^ S.card = 2 := by rw [← pow_mul, pow_sub_mul_pow _ le, ϖ_pow]
  have bits : (asBit fun z => ∏ v ∈ S, x z v) = ∏ v ∈ S, asBit (x · v) :=
    funext fun z => (congrFun (Block.asBit_prod S) (x z)).trans (by rw [Finset.prod_apply]; rfl)
  have := b.Λ.sub_mem b.Λ.one_mem (b.smul_mem (ϖ_pow_mem (D - n * S.card)) (prod_mem (t := S) fun v _ => hx v))
  rwa [Finset.prod_smul, Finset.prod_const, smul_smul, two, ← bits, ← asSign_eq] at this

/-- So does the sign of a polynomial of degree `d` in variables of weight `n`, if `d * n ≤ D`: it is a product of such signs. -/
theorem sign_mem [Fintype V] {x : Ω → V → ZMod 2} {n d : ℕ} (hx : ∀ v, ϖ D ^ n • asBit (x · v) ∈ b.Λ)
    {p : (V → ZMod 2) → ZMod 2} (hp : HasDegreeLE p d) (le : d * n ≤ D) : (asSign fun z => p (x z)) ∈ b.Λ := by
  obtain ⟨c, eq⟩ := hasDegreeLE_zmod_two_iff.1 hp
  unfold asSign
  simp only [eq, bitSign_sum, ← Finset.prod_fn]
  refine prod_mem fun S hS => ?_
  obtain h | h := bit_cases (c S) <;> simp only [h, zero_mul, one_mul, bitSign_zero]
  exacts [b.Λ.one_mem, b.sign_monomial_mem hx (by nlinarith [(Finset.mem_filter.1 hS).2])]

/-- A polynomial of degree `w` in inputs whose signs lie in `Λ` has denominator `2 ^ w`. -/
theorem two_pow_smul_mem {A : Set (Ω' → ZMod 2)} {e : Ω → Ω'} (hA : ∀ a ∈ A, (asSign fun z => a (e z)) ∈ b.Λ) {P : Ω' → ℤ} {w : ℕ}
    (hP : IsPolynomialIn A P w) : ((2 : ℝ) ^ w • fun z => (P (e z) : ℝ)) ∈ b.Λ := by
  induction hP using HasDegreeLEIn.induction with
  | const a d =>
    convert intCast_mem b.Λ (2 ^ d * a) using 1
    exact funext fun z => by simp
  | add P Q d _ _ hP hQ =>
    convert b.Λ.add_mem hP hQ using 1
    exact funext fun z => by simp [mul_add]
  | mul_coord P d a _ hP =>
    convert b.Λ.mul_mem hP (b.Λ.sub_mem b.Λ.one_mem (hA a.1 a.2)) using 1
    funext z
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, asSign, bitSign_eq_one_sub, Int.cast_mul,
      Int.cast_natCast]
    ring

end AdaptedBasis

/-! ## The two counts -/

variable {B : Type} [Fintype B] [DecidableEq B] {m : ℕ} {ω : Fin m → B → ℕ} (total : ∀ i, ∑ j, ω i j = D + 1)

/-- The adapted basis for `m` blocks, in which the variable `j` of the block `i` has weight `ω i j`. -/
abbrev blocks := AdaptedBasis.product fun i => Block.basis (total i)

theorem variable_mem (i : Fin m) (j : B) : ϖ D ^ ω i j • asBit (fun z : Fin m → B → ZMod 2 => z i j) ∈ (blocks total).Λ := by
  convert AdaptedBasis.comp_mem_product (fun i => Block.basis (total i)) i (Block.weighted_mem (total i) {j}) using 1
  exact funext fun z => by simp [Block.weighted, Block.monomial, asBit]

/-- The ring `Λ` as Section 7 defines it lies in the span of the adapted basis. -/
theorem mem_blocks {F} (hF : F ∈ weightedSpan D fun v : Fin m × B => ω v.1 v.2) : (fun z => F z.uncurry) ∈ (blocks total).Λ := by
  refine (Submodule.span_le (p := (blocks total).Λ.toSubmodule.comap (LinearMap.funLeft _ ℝ Function.uncurry))).2 ?_ hF
  rintro _ ⟨S, rfl⟩
  change _ ∈ (blocks total).Λ
  convert prod_mem (t := S) fun v _ => variable_mem total v.1 v.2 using 1
  exact funext fun z => by rw [Finset.prod_apply]; rfl

/-- **Lemma 7.2**, inequality (7.1). -/
theorem weighted_mask : WeightedMask := fun m r D κ ω F hD total hF => by
  have : NeZero D := .of_pos hD
  rw [← pr_unif_equiv (Equiv.curry _ _ _).symm]
  exact (blocks total).pr_eq_sign_le (mem_blocks total hF)

/-- **Lemma 7.2**, inequality (7.2). -/
theorem weighted_matching : WeightedMatching := fun m r D κ ω P parts hD total hP sum => by
  have : NeZero D := .of_pos hD
  rw [← pr_unif_equiv (Equiv.curry _ _ _).symm]
  exact AdaptedBasis.pr_eq_bit_le (δ := step) (κ := κ) _ (fun _ => rfl) (by omega) (mem_blocks total hP) sum

/-- **The common core of Theorems 6.1 and 7.1.** Here `e` arranges the variables in blocks, and a walk of `n` steps spreads
over `√(ρ n)` values. The integer `N` only makes the length of a part a whole number. -/
theorem farFromPolynomials_of_weights {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Set (Ω → ZMod 2)} {f : Ω → ZMod 2}
    (e : (Fin m → B → ZMod 2) ≃ Ω) (hf : ∀ z, f (e z) = ∑ i, ∏ j, z i j)
    (hA : ∀ a ∈ A, (asSign fun z => a (e z)) ∈ (blocks total).Λ)
    {ρ : ℝ} {N : ℕ} (hN : ρ * N = 2) (spread : ∀ n, 1 ≤ n → ∀ i, (walk B n).mass i ≤ 1 / √(ρ * n)) (hm : 1 ≤ m) :
    FarFromPolynomials A f (ρ * m / D ^ 2) := by
  have hD : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (NeZero.pos D)
  have hρ : 0 < ρ := pos_of_mul_pos_left (hN ▸ two_pos) N.cast_nonneg
  constructor
  · intro P w hw hP
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hw
    -- `P` has degree `w + 1`, but `1 - 2 P` has denominator only `2 ^ w`. It equals `J` where `P` equals `f`.
    have hF : (ϖ D ^ (D * w) • fun z => 1 - 2 * (P (e z) : ℝ)) ∈ (blocks total).Λ := by
      convert sub_mem (natCast_mem _ (2 ^ w)) ((blocks total).two_pow_smul_mem hA hP) using 1
      exact funext fun z => by simp [pow_mul, ϖ_pow]; ring
    calc ((unif Ω).pr fun z => P z = (f z).val)
      _ ≤ (walk B m).pr (· ≤ (D * w : ℕ)) := by
          rw [← pr_unif_equiv e]
          exact (Law.pr_mono _ fun z eq => by rw [eq, hf, Int.cast_natCast, asSign, bitSign_eq_one_sub]).trans
            ((blocks total).pr_eq_sign_le hF)
      _ ≤ 1 / 2 + ((D * w : ℕ) + 1 / 2) * (1 / √(ρ * m)) := pr_walk_le (spread m hm) _
      _ ≤ _ := by
          rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq D.cast_nonneg, div_div_eq_mul_div, mul_one_div]
          gcongr 1 / 2 + ?_ / _
          push_cast
          linarith
  · intro P w k hw hP enough
    have hw : (1 : ℝ) ≤ D * w := one_le_mul_of_one_le_of_one_le hD (Nat.one_le_cast.2 hw)
    -- A part has `L = (10 D w)² / ρ` blocks.
    obtain ⟨L, hL⟩ : ∃ L : ℕ, ρ * L = (10 * (D * w)) ^ 2 :=
      ⟨50 * (D * w) ^ 2 * N, by push_cast; linear_combination 50 * ((D : ℝ) * w) ^ 2 * hN⟩
    have long (n) (hn : L ≤ n) : (walk B n).pr (|·| ≤ (2 * (D * w) : ℕ)) ≤ 1 / 2 := by
      have root : 10 * ((D : ℝ) * w) ≤ √(ρ * n) := Real.le_sqrt_of_sq_le (by rw [← hL]; gcongr)
      have pos : 1 ≤ n := Nat.pos_of_ne_zero fun zero => by simp [zero] at root; linarith
      exact pr_abs_walk_le_half (spread n pos) (by push_cast; linarith)
    have fits : k * L ≤ m := by
      rw [le_div_iff₀ (by positivity)] at enough
      exact_mod_cast le_of_mul_le_mul_left (show ρ * (k * L) ≤ ρ * m by rw [mul_left_comm, hL]; linarith) hρ
    have denominator : (ϖ D ^ (D * w) • fun z => (P (e z) : ℝ)) ∈ (blocks total).Λ := by
      simpa only [pow_mul, ϖ_pow] using (blocks total).two_pow_smul_mem hA hP
    rw [← pr_unif_equiv e]
    exact (Law.pr_mono _ fun z eq => by rw [eq, hf, Int.cast_natCast]).trans
      (AdaptedBasis.pr_eq_bit_le_half_pow (δ := step) _ (fun _ => rfl) (Nat.add_le_add_left (NeZero.pos D) _)
        denominator long fits)

end AC0OfParities
