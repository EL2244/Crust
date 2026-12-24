import RingLPN.Definitions
import Shared.Algebra.Hamming
import Shared.Complexity.Math.F2
import Shared.Probability.Basic

/-! # The ring `F₂[X] / (Xⁿ - 1)`

The monomials, the element `Φ`, parity and weight, and moving the positions. -/

noncomputable section
namespace RingLPN
open Complexity Filter Finset

instance (n : Nat.Primes) : Fact (n : ℕ).Prime := ⟨n.2⟩

theorem tendsto_primes : Tendsto (fun n : Nat.Primes => (n : ℕ)) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite

/-- What holds for all large numbers holds for all large primes. -/
theorem _root_.Filter.Eventually.primes {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n : Nat.Primes in cofinite, P n :=
  tendsto_primes.eventually h

attribute [scoped simp] CharTwo.add_self_eq_zero CharTwo.add_cancel_left CharTwo.add_cancel_right

variable {n : ℕ}

/-- The monomial `X ^ j`. -/
def mono (j : ZMod n) : R n := .single j 1

namespace R

instance : CharP (R n) 2 := charP_of_injective_algebraMap' F2 2

theorem ext {x y : R n} (h : ∀ j, x.coeff j = y.coeff j) : x = y := AddMonoidAlgebra.ext (Finsupp.ext h)

theorem coeff_mono (i j : ZMod n) : (mono j).coeff i = if i = j then 1 else 0 := by
  simp [mono, Finsupp.single_apply, eq_comm]

@[simp] theorem mono_zero : mono (0 : ZMod n) = 1 := AddMonoidAlgebra.one_def.symm

theorem mono_mul_mono (i j : ZMod n) : mono i * mono j = mono (i + j) := by simp [mono]

theorem mono_pow (j : ZMod n) (k : ℕ) : mono j ^ k = mono ((k : ZMod n) * j) := by simp [mono]

/-- Multiplication by a monomial is a rotation. -/
@[simp] theorem coeff_mono_mul (i : ZMod n) (x : R n) (j : ZMod n) : (mono i * x).coeff j = x.coeff (j - i) := by
  simp [mono, neg_add_eq_sub]

variable [NeZero n]

@[simp] theorem coeff_ofTable (f : ZMod n → F2) : ⇑(ofTable f).coeff = f := ofTable.symm_apply_apply f
@[simp] theorem ofTable_coeff (x : R n) : ofTable x.coeff = x := ofTable.apply_symm_apply x
@[simp] theorem coeff_Φ (j : ZMod n) : (Φ : R n).coeff j = 1 := rfl

theorem card_eq : Fintype.card (R n) = 2 ^ n := by simp [← Fintype.card_congr (ofTable (n := n))]

/-- The product is the cyclic convolution. -/
theorem coeff_mul (x y : R n) (j : ZMod n) : (x * y).coeff j = ∑ i, x.coeff i * y.coeff (j - i) := by
  simp [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype, neg_add_eq_sub]

/-! ## Parity, `Φ` and weight -/

@[simp] theorem parity_add (x y : R n) : (x + y).parity = x.parity + y.parity := sum_add_distrib
@[simp] theorem parity_zero : (0 : R n).parity = 0 := by simp [parity]
@[simp] theorem parity_mono (j : ZMod n) : (mono j).parity = 1 := by simp [parity, coeff_mono]
@[simp] theorem parity_one : (1 : R n).parity = 1 := parity_mono 0
@[simp] theorem parity_smul (c : F2) (x : R n) : (c • x).parity = c * x.parity := (mul_sum ..).symm

theorem sum_coeff_sub (x : R n) (i : ZMod n) : ∑ j, x.coeff (j - i) = x.parity := Equiv.sum_comp (Equiv.subRight i) x.coeff

@[simp] theorem parity_mul (x y : R n) : (x * y).parity = x.parity * y.parity := by
  rw [parity]
  simp only [coeff_mul]
  rw [sum_comm]
  simp only [← mul_sum, sum_coeff_sub, ← sum_mul]
  rfl

theorem mul_Φ (x : R n) : x * Φ = x.parity • Φ := ext fun j => by simp [coeff_mul, parity]

theorem parity_Φ (odd : Odd n) : (Φ : R n).parity = 1 := by simpa [parity] using odd.natCast_zmod_two

theorem modΦ_add_smul (x : R n) (c : F2) : (x + c • Φ).modΦ = x.modΦ := by
  rw [modΦ, modΦ, show (x + c • Φ : R n).coeff (-1) = x.coeff (-1) + c by simp, add_smul, add_add_add_comm,
    CharTwo.add_self_eq_zero, add_zero]

/-- For an odd prime `n`, the sum of two different monomials is a unit modulo `Φ`. -/
theorem binomial_dvd [Fact n.Prime] (odd : Odd n) {p q : ZMod n} (ne : p ≠ q) : mono p + mono q ∣ (Φ + 1 : R n) := by
  have first : mono p + mono q ∣ mono (p - q) + 1 := ⟨mono (-q), by simp [add_mul, mono_mul_mono, sub_eq_add_neg]⟩
  have all (j : ZMod n) : mono (p - q) + 1 ∣ mono j + 1 := by
    simpa [mono_pow, sub_ne_zero.2 ne, CharTwo.sub_eq_add (R := R n)] using
      sub_one_dvd_pow_sub_one (mono (p - q)) (j / (p - q)).val
  have sum : ∑ j : ZMod n, (mono j + 1) = Φ + 1 := ext fun i => by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp [sum_add_distrib, coeff_mono, odd.natCast_zmod_two]
  exact first.trans (sum ▸ dvd_sum fun j _ => all j)

theorem weight_eq_sum (x : R n) : x.weight = ∑ j, if x.coeff j = 1 then 1 else 0 := by
  rw [weight, hammingNorm, card_filter]
  exact sum_congr rfl fun j _ => by rcases F2.eq_zero_or_one (x.coeff j) with h | h <;> simp [h]

theorem weight_le (x : R n) : x.weight ≤ n := (card_le_univ _).trans_eq (ZMod.card n)
theorem weight_add_le (x y : R n) : (x + y).weight ≤ x.weight + y.weight := hammingNorm_add_le x.coeff y.coeff

theorem cast_weight (x : R n) : (x.weight : F2) = x.parity := by
  rw [weight_eq_sum, Nat.cast_sum]
  exact sum_congr rfl fun j _ => by rcases F2.eq_zero_or_one (x.coeff j) with h | h <;> simp [h]

/-! ## Moving the positions -/

/-- The element whose coefficient at `j` is that of `x` at `σ j`. -/
def reindex (σ : ZMod n → ZMod n) (x : R n) : R n := ofTable fun j => x.coeff (σ j)

@[simp] theorem coeff_reindex (σ : ZMod n → ZMod n) (x : R n) (j : ZMod n) : (x.reindex σ).coeff j = x.coeff (σ j) := rfl

theorem reindex_add (σ : ZMod n → ZMod n) (x y : R n) : (x + y).reindex σ = x.reindex σ + y.reindex σ := ext fun _ => rfl

/-! ## Random elements -/

theorem law_coeff : (law fun x : R n => ⇑x.coeff) = unif _ := law_bijective ofTable.symm.bijective
theorem law_ofTable : law (ofTable (n := n)) = unif _ := law_bijective ofTable.bijective

theorem map_ofTable (ψ : Law (R n)) : (ψ.map ofTable.symm).map ofTable = ψ :=
  Law.ext' fun g => by simp only [Law.ex_map, Equiv.apply_symm_apply]

/-- A coefficient of a uniform multiple of a nonzero element is a fair bit. -/
theorem pr_coeff_mul {x : R n} (nonzero : x ≠ 0) (b : F2) : ((unif (R n)).pr fun a => (a * x).coeff 0 = b) = 1 / 2 := by
  obtain ⟨j, hj⟩ : ∃ j, x.coeff j ≠ 0 := not_forall.1 fun zero => nonzero (ext zero)
  have uniform : (law fun a : R n => (a * x).coeff 0) = unif F2 :=
    law_of_surjective (.mk' (fun a : R n => (a * x).coeff 0) (by simp [add_mul])) fun c =>
      ⟨c • mono (-j), by simp [F2.eq_one_of_ne_zero hj]⟩
  simpa using pr_eq_of_unif uniform b

end R

/-! ## Samples -/

variable [NeZero n] {ι : Type} [Finite ι]

/-- The samples with the multipliers `a`, the secret `s` and the errors `e`. -/
def samplesOf (a : ι → R n) (s : R n) (e : ι → R n) : ι → R n × R n := fun i => (a i, a i * s + e i)

/-- All the errors can be drawn first, and then all the multipliers. -/
theorem iid_sample (ψ : Law (R n)) (s : R n) :
    (sample ψ s).iid ι = (ψ.iid ι).bind fun e => law fun a : ι → R n => samplesOf a s e := by
  refine Eq.trans ?_ (Law.bind_comm (unif (ι → R n)) (ψ.iid ι) fun a e => .pure (samplesOf a s e))
  rw [unif_fun]
  exact (Law.pi_bind _ _).trans (Law.bind_congr _ fun a => Law.pi_map _ _)

/-- Samples with uniform errors are uniform pairs. -/
theorem samples_unif (ℓ : ℕ) : samples ℓ (unif (R n)) = fun _ => unif (Samples n ℓ) := funext fun s => by
  rw [unif_fun, unif_prod]
  exact congrArg (Law.iid · (Fin ℓ)) (Law.bind_congr _ fun a => law_comp (law_add_left (a * s)) fun b => (a, b))

end RingLPN
