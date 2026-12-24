import RandomizedEncodings.Garbling.Perfect
import Shared.Algebra.Polynomial.Lagrange

/-! # Shamir's secret sharing, and one-time pads that cancel -/

noncomputable section

namespace RandomizedEncodings.Protocols

open Finset

/-- A linear secret sharing in which the parties can multiply two secrets, and a minority learns nothing. The share of
the party `q`, for the secret `s` and the coins `c`, is `s + ∑ i, matrix q i * c i`. -/
structure Sharing (K : Type) [Field K] (parties : ℕ) where
  coins : ℕ
  coins_le : coins ≤ parties
  matrix : Fin parties → Fin coins → K
  weight : Fin parties → K
  multiply : ∀ (s s' : K) (c c' : Fin coins → K),
    ∑ q, weight q * ((s + ∑ i, matrix q i * c i) * (s' + ∑ i, matrix q i * c' i)) = s * s'
  invisible : ∀ T : Finset (Fin parties), 2 * #T < parties →
    ∃ c : Fin coins → K, ∀ q ∈ T, 1 + ∑ i, matrix q i * c i = 0

variable {K I : Type} [Field K] {parties : ℕ} {T : Finset (Fin parties)}

open Polynomial in
/-- The shares are the values of a random polynomial whose degree is below half the number of parties. -/
theorem exists_sharing [Fintype K] (pos : 1 ≤ parties) (large : parties < Fintype.card K) :
    Nonempty (Sharing K parties) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin parties ↪ Kˣ) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_units]; omega)
  obtain ⟨point, distinct, nonzero⟩ : ∃ point : Fin parties → K, Function.Injective point ∧ ∀ q, point q ≠ 0 :=
    ⟨fun q => e q, Units.val_injective.comp e.injective, fun q => (e q).ne_zero⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (parties - 1) / 2 := ⟨_, rfl⟩
  let poly (s : K) (c : Fin t → K) : K[X] := C s + ∑ i : Fin t, C (c i) * X ^ (i + 1 : ℕ)
  have degree (s c) : (poly s c).natDegree ≤ t :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2)
  have value (s c x) : (poly s c).eval x = s + ∑ i : Fin t, x ^ (i + 1 : ℕ) * c i := by
    simp only [poly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, mul_comm (c _)]
  refine ⟨t, by omega, fun q i => point q ^ (i + 1 : ℕ),
    fun q => ∏ j ∈ univ.erase q, (0 - point j) / (point q - point j), fun s s' c c' => ?_, fun T hT => ?_⟩
  · have small : (poly s c * poly s' c').degree < #(univ : Finset (Fin parties)) :=
      mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt
        ((natDegree_mul_le_of_le (degree s c) (degree s' c')).trans_lt (by simp; omega)))
    have lagrange := Lagrange.eval_eq_sum distinct.injOn small 0
    simp only [eval_mul, value] at lagrange
    exact ((sum_congr rfl fun _ _ => mul_comm _ _).trans lagrange.symm).trans (by simp)
  · obtain ⟨p, hp, values⟩ := exists_mem_degreeLT_eval_eq (s := T) distinct.injOn fun q => -(point q)⁻¹
    refine ⟨fun i => p.coeff i, fun q hq => ?_⟩
    calc _ = 1 + p.eval (point q) * point q := by
          rw [eval_eq_sum_of_mem_degreeLT (degreeLT_mono (by omega : #T ≤ t) hp), sum_mul]
          exact congrArg _ (sum_congr rfl fun _ _ => by ring)
      _ = 0 := by simp [values q hq, nonzero q]

namespace Sharing

variable (sh : Sharing K parties)

/-- The share of the party `q`. -/
def share (s : K) (c : Fin sh.coins → K) (q : Fin parties) : K := s + ∑ i, sh.matrix q i * c i

/-- Every party shares a list of secrets. This is the sum of the shares that `q` gets for the position `i`. -/
def held (s : Fin parties → I → K) (c : Fin parties → I → Fin sh.coins → K) (q : Fin parties) (i : I) : K :=
  ∑ p, sh.share (s p i) (c p i) q

/-- It is a share of the sum of the secrets, so products of such sums can be reconstructed. -/
theorem sum_weight_mul {I' : Type} (s : Fin parties → I → K) (s' : Fin parties → I' → K) (c c') (i : I) (i' : I') :
    ∑ q, sh.weight q * (sh.held s c q i * sh.held s' c' q i') = (∑ p, s p i) * ∑ p, s' p i' := by
  have linear {I : Type} (s : Fin parties → I → K) (c q i) :
      sh.held s c q i = ∑ p, s p i + ∑ l, sh.matrix q l * ∑ p, c p i l := by
    simp only [held, share, sum_add_distrib, mul_sum]
    rw [sum_comm]
  simp only [linear]
  exact sh.multiply _ _ _ _

/-- The shares that a minority gets do not depend on the secrets of the others. -/
theorem hides (hT : 2 * #T < parties) {s s' : Fin parties → I → K} (h : ∀ p ∈ T, s p = s' p) :
    Matched fun c c' : Fin parties → I → Fin sh.coins → K =>
      (∀ p ∈ T, c p = c' p) ∧ ∀ q ∈ T, ∀ p i, sh.share (s p i) (c p i) q = sh.share (s' p i) (c' p i) q := by
  obtain ⟨c₀, invisible⟩ := sh.invisible T hT
  refine ⟨Equiv.addRight fun p i l => c₀ l * (s' p i - s p i), fun c => ⟨fun p hp => ?_, fun q hq p i => ?_⟩⟩
  · funext i l
    simp [h p hp]
  · show _ = s' p i + ∑ l, sh.matrix q l * (c p i l + c₀ l * (s' p i - s p i))
    simp only [share, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
    linear_combination (s p i - s' p i) * invisible q hq

end Sharing

/-- Each party adds the pads that it has sent and subtracts those that it has got. -/
def padded (y : Fin parties → I → K) (pad : Fin parties → Fin parties → I → K) (p : Fin parties) (i : I) : K :=
  y p i + (∑ q, pad p q i - ∑ q, pad q p i)

theorem sum_padded (y : Fin parties → I → K) (pad : Fin parties → Fin parties → I → K) (i : I) :
    ∑ p, padded y pad p i = ∑ p, y p i := by
  simp only [padded, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun p q => pad p q i), sub_self, add_zero]

/-- The padded values of the other parties reveal only their sum. -/
theorem padded_hides {honest : Fin parties} (hT : honest ∉ T) {y y' : Fin parties → I → K} (h : ∀ p ∈ T, y p = y' p)
    (sum : ∀ i, ∑ p, y p i = ∑ p, y' p i) :
    Matched fun pad pad' : Fin parties → Fin parties → I → K =>
      (∀ p q, p ∈ T ∨ q ∈ T → pad p q = pad' p q) ∧ padded y pad = padded y' pad' := by
  refine ⟨Equiv.addRight fun p q i => if q = honest then y p i - y' p i else 0, fun pad => ⟨?_, ?_⟩⟩
  · rintro p q (hp | hq) <;> funext i
    · simp [h p hp]
    · simp [ne_of_mem_of_not_mem hq hT]
  · funext p i
    have cancel : ∑ q, (if p = honest then y q i - y' q i else 0) = 0 := by split_ifs <;> simp [sum]
    show _ = y' p i + (∑ q, (pad p q i + if q = honest then y p i - y' p i else 0) -
      ∑ q, (pad q p i + if p = honest then y q i - y' q i else 0))
    rw [sum_add_distrib, sum_add_distrib, cancel, sum_ite_eq', ite_eq_left (mem_univ _), padded]
    ring

end RandomizedEncodings.Protocols
