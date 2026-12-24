import RingLPN.Exact.Lift
import RingLPN.Exact.Theorem
import RingLPN.Exact.Weight
import RingLPN.Sparse.NormalForm
import Shared.LinearAlgebra.GrowthTactic

/-!
# Decision problems of HQC's form (Section 9)

An instance modulo `Φ` lifts to any prescribed parities. So a distinguisher of HQC's form is one for the normal form
modulo `Φ`, and Remark 9.1 and Theorem 8.1 apply to it.
-/

noncomputable section
namespace RingLPN
open Complexity Cryptography Exact

namespace Sparse
variable {n ℓ w : ℕ} [NeZero n]

/-- Lift a pair to the parities of a sample whose multiplier has parity `β` and whose secret and error have weight `w`. -/
def liftPair (w : ℕ) (β : F2) (p : R n × R n) : R n × R n := (lift β p.1, lift (β * w + w) p.2)

/-- Lift the samples to the prescribed parities and run `D`. -/
def lifted (w : ℕ) (β : Fin ℓ → F2) (D : Distinguisher n ℓ) : Distinguisher n ℓ := fun S => D fun i => liftPair w (β i) (S i)

/-- The first `t < n` coefficients of a uniform element are uniform, whatever its parity. -/
theorem withParity_map_first {t : ℕ} (lt : t < n) (β : F2) :
    ((withParity n β).map fun x (j : Fin t) => x.coeff j.val) = unif (Str t) := by
  have distinct {i j : ℕ} (hi : i < n) (hj : j < n) (eq : (i : ZMod n) = j) : i = j :=
    CharP.natCast_injOn_Iio (ZMod n) n hi hj eq
  rw [Cyclic.withParity_eq_law (R.parity_mono t), law_map,
    ← law_coordinates (σ := fun j : Fin t => (j.val : ZMod n)) fun i j eq => Fin.ext (distinct (by omega) (by omega) eq),
    ← law_comp R.law_coeff]
  exact law_congr fun x => funext fun j => by simp [R.coeff_mono, mt (distinct (j.2.trans lt) lt) j.2.ne]

variable (odd : Odd n) (β : Fin ℓ → F2) (D : Distinguisher n ℓ)
include odd

theorem lifted_modulo : Modulo Φ (lifted w β D) := fun S S' congruent => by
  have same (b : F2) {x y : R n} (h : Φ ∣ x - y) : lift b x = lift b y := by
    obtain ⟨z, hz⟩ := h
    rw [sub_eq_iff_eq_add'.1 hz, mul_comm, R.mul_Φ, lift_add_smul odd]
  exact congrArg D (funext fun i => Prod.ext (same _ (congruent i).1) (same _ (congruent i).2))

/-- Samples in normal form lift to samples of HQC's form, and uniform pairs lift to uniform pairs with HQC's parities. -/
theorem normalAdvantage_lifted (le : w ≤ n) :
    normalAdvantage (lifted w β D) (exactWeight n w) = advantage D (hqcSamples n w β) (hqcPairs n w β) := by
  have uniform (b : F2) : withParity n b = law (lift b) := Cyclic.withParity_eq_law (R.parity_Φ odd) b
  have real : hqcSamples n w β = (exactWeight n w).bind fun s =>
      (samples ℓ (exactWeight n w) s).map fun S i => liftPair w (β i) (S i) := by
    refine Law.bind_congr_support _ fun s hs =>
      .trans (congrArg _ (funext fun i => ?_)) (Law.pi_map _ fun i => liftPair w (β i))
    simp only [uniform, sample, law_bind, Law.bind_map, Law.map_map]
    refine (unif (R n)).bind_congr fun a => (exactWeight n w).map_congr_support fun e he => Prod.ext rfl ?_
    have eq := lift_mul_add odd (β i) s.parity a s e
    rwa [lift_parity, parity_of_exactWeight le hs, parity_of_exactWeight le he, eq_comm] at eq
  have random : hqcPairs n w β = law fun (S : Samples n ℓ) i => liftPair w (β i) (S i) := by
    simp only [hqcPairs, uniform, ← law_pair]
    exact (law_pi_eq_pi fun i => liftPair w (β i)).symm
  rw [real, random]
  rfl

/-- A distinguisher of HQC's form yields one for samples modulo `Φ` with a uniform secret. -/
theorem le_advantageModΦ [Fact n.Prime] (le : w ≤ n) : advantage D (hqcSamples n w β) (hqcPairs n w β) / 4 ≤
    advantageModΦ (normalForm (lift 1) (lifted w β D)) (exactWeight n w) := by
  have blind (S : Samples n (ℓ + 1)) :
      normalForm (lift 1) (lifted w β D) (reduce S) = normalForm (lift 1) (lifted w β D) S := by
    have remainder (x : R n) : Φ ∣ x.modΦ - x := ⟨x.coeff (-1) • 1, by simp [R.modΦ]⟩
    have product (x u : R n) : Φ ∣ x.modΦ * u - x * u := sub_mul _ _ u ▸ (remainder x).mul_right u
    simp only [normalForm, reduce, lift_modΦ odd]
    refine if_congr .rfl (lifted_modulo odd β D fun i => ⟨product .., ?_⟩) rfl
    simp only [eliminate, add_sub_add_comm]
    exact (remainder _).add (dvd_mul_sub_mul (product ..) (remainder _))
  have units : (unif (R n)).pr IsUnit ≤ (unif (R n)).pr fun a => IsUnit (lift 1 a) := Law.pr_mono _ fun a unit => by
    obtain ⟨u, hu⟩ := unit.exists_right_inv
    have one : a.parity = 1 := (F2.eq_zero_or_one _).resolve_left fun even => by simpa [even] using congrArg R.parity hu
    rwa [← one, lift_parity]
  rw [advantageModΦ, funext blind, advantage_normalForm (lifted_modulo odd β D)
    fun a => ⟨(a.parity + 1) • 1, by simp [lift, add_right_comm a]⟩, normalAdvantage_lifted odd β D le, div_eq_inv_mul,
    ← one_div]
  exact mul_le_mul_of_nonneg_right ((Cyclic.quarter_le_pr_isUnit odd).trans units) (abs_nonneg _)

end Sparse

open Sparse

/-- **Theorem 8.1 for problems of HQC's form.** -/
theorem hqc_form : HQCForm := fun c ℓ => by
  obtain ⟨C, M, pos, W, hW, solves⟩ := exact_weight (c + 1) (ℓ + 1)
  have efficient : ExactlyImplementable fun (p : Nat.Primes × ℕ × ℕ × (Fin ℓ → F2)) (D : Distinguisher p.1 ℓ) =>
      (W (p.1, p.2.1, p.2.2.1)).run (normalForm (lift 1) (lifted p.2.1 p.2.2.2 D)) := by
    intro α e Q _ O p D S hp hD hS
    unfold lifted liftPair lift
    ptime [hW.oSample]
  obtain ⟨W', hW', runs⟩ := efficient.exists_program (by ptime)
  refine ⟨C, M, pos, W', hW', ?_⟩
  have sparse : ∀ᶠ n : ℕ in Filter.atTop, c * √n ≤ n := by growth
  filter_upwards [solves, sparse.primes, (Filter.eventually_ge_atTop 4).primes]
    with n solves sparse four w v β D low high few noticeable
  rw [runs]
  refine solves w v _ low (high.trans (by gcongr; omega)) few <| le_trans ?_ <|
    le_advantageModΦ (n.2.odd_of_ne_two (by omega)) β D (mod_cast high.trans sparse)
  rw [pow_succ, ← div_div]
  exact div_le_div₀ (abs_nonneg _) noticeable four_pos (mod_cast four)

/-- **HQC's truncated problem.** -/
theorem truncation : Truncation := fun n t w β D lt => by
  have pairs : hqcTruncatedPairs n w t β = (hqcPairs n w β).map (truncate t) := Law.ext' fun g => by
    rw [hqcTruncatedPairs, ← withParity_map_first lt (β 1 * w + w), hqcPairs, Law.pi_finCons, Law.ex_prod, Law.ex_map,
      Law.ex_bind]
    refine Law.ex_congr _ fun p => .symm ?_
    exact Law.ex_pi_apply (fun i : Fin 1 => (withParity n (β i.succ)).prod (withParity n (β i.succ * w + w))) 0
      fun q => g (p, q.1, fun j => q.2.coeff j.val)
  rw [pairs]
  rfl

end RingLPN
