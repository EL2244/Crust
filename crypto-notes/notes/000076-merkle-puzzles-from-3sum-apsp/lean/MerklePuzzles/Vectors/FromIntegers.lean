import MerklePuzzles.Cost.Parameters
import MerklePuzzles.Vectors.Carries

/-!
# From sums of integers to sums of vectors

The base of the digits is about `log n`, where the paper has `2 ^ √(log n)`. This is small enough that the field has
`n ^ o(1)` elements, and large enough that there are `n ^ o(1)` patterns of carries.
-/

noncomputable section
namespace MerklePuzzles
open Filter

/-- The vector for one of `K` integers `z` of absolute value at most `W`, when the carries in base `B` are `c`. We add
`W` to each integer, so that the target is `K W`. Each vector holds `K` times the digits of its integer, minus what
the digits of all `K` should add up to. -/
def digitVector {K d : ℕ} (q B W : ℕ) (c : Fin d → Fin K) (z : ℤ) (i : Fin d) : ZMod q :=
  (K * digit B (min (z + W).toNat (2 * K * W)) i + carry c i : ℕ) -
    (digit B (min (K * W) (2 * K * W)) i + B * carry c (i + 1) : ℕ)

/-- The integers add up to zero exactly if their vectors do, for some pattern of carries. -/
theorem sum_eq_zero_iff_digitVector {C : Type} [Fintype C] {K d q B W : ℕ} [Fact q.Prime] (card : Fintype.card C = K)
    (terms : 0 < K) (base : 2 ≤ B) (large : K * B ≤ q) (enough : 2 * K * W < B ^ d) {w : C → ℤ}
    (bound : ∀ l, |w l| ≤ W) : ∑ l, w l = 0 ↔ ∃ c : Fin d → Fin K, ∑ l, digitVector q B W c (w l) = 0 := by
  have range (l : C) : (w l + W).toNat ≤ 2 * K * W := by
    have := abs_le.1 (bound l)
    have : 2 * W ≤ 2 * K * W := Nat.mul_le_mul_right _ (by omega)
    omega
  have target : K * W ≤ 2 * K * W := Nat.mul_le_mul_right _ (by omega)
  have shifted : ∑ l, w l = 0 ↔ ∑ l, (w l + W).toNat = K * W := by
    have cast (l : C) : ((w l + W).toNat : ℤ) = w l + W := by have := abs_le.1 (bound l); omega
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
    simp only [cast]
    simp [Finset.sum_add_distrib, card]
  have unit : (K : ZMod q) ≠ 0 := fun zero => by
    have := congrArg ZMod.val zero
    rw [ZMod.val_cast_of_lt (by nlinarith), ZMod.val_zero] at this
    omega
  rw [shifted, sum_eq_iff_exists_carries (d := d) card terms (by omega) large (fun l => (range l).trans_lt enough)
    (target.trans_lt enough)]
  refine exists_congr fun c => Iff.trans (forall_congr' fun i => ?_) funext_iff.symm
  rw [← sub_eq_zero, ← mul_right_inj' unit, mul_zero, Finset.sum_apply]
  refine Eq.congr_left ?_
  simp only [digitVector, min_eq_left, range, target, Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
  ring

variable [Scale] (K : ℕ)

/-- The prime `q` for sums of `K` integers. It does not depend on how large the integers are. -/
def fieldSize (N : ℕ) : ℕ := leastPrime (K * (logScale N + 1))

instance (N : ℕ) : Fact (fieldSize K N).Prime := inferInstanceAs (Fact (leastPrime _).Prime)

instance : Small (fieldSize K) := inferInstanceAs (Small fun N => leastPrime (K * (logScale N + 1)))

/-- A number is `n ^ o(1)` if all its powers are below one polynomial. -/
theorem Small.of_pow_le {m B : ℕ → ℕ} (poly : Poly B) (le : ∀ k : ℕ, ∀ᶠ N in atTop, m N ^ k ≤ B N) : Small m := by
  obtain ⟨a, grows⟩ := poly
  refine ⟨le_rfl, fun b pos => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (a / b)
  rw [div_lt_iff₀ pos] at hk
  filter_upwards [le (k + 1), grows.le (b * (k + 1 : ℕ)) (by push_cast; linarith)] with N le bound
  rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast] at bound
  exact le_of_pow_le_pow_left₀ k.succ_ne_zero (by positivity) (le_trans (by exact_mod_cast le) bound)

variable [Model]

instance : Param (fieldSize K) := inferInstanceAs (Param fun N => leastPrime (K * (logScale N + 1)))

/-- **Integers become vectors.** There are `n ^ o(1)` ways to write an integer as a short vector, such that `K`
integers of absolute value at most `W` add up to zero exactly if their vectors do, in one of these ways. -/
theorem exists_vector_codes (terms : 0 < K) (W : ℕ → ℕ) [Param W] :
    ∃ (m d : ℕ → ℕ) (code : ∀ N, Fin (m N) × ℤ → Fin (d N) → ZMod (fieldSize K N)),
      Param m ∧ Small m ∧ Param d ∧ Small d ∧ Local code ∧
      ∀ N {C : Type} [Fintype C] (w : C → ℤ), Fintype.card C = K → (∀ l, |w l| ≤ W N) →
        (∑ l, w l = 0 ↔ ∃ c, ∑ l, code N (c, w l) = 0) := by
  have base (N : ℕ) : 2 ≤ logScale N + 1 := Nat.succ_le_succ (Nat.succ_pos _)
  obtain ⟨d, _, _, poly, enough⟩ : ∃ d : ℕ → ℕ, Param d ∧ Small d ∧ (Poly fun N => (logScale N + 1) ^ d N) ∧
      ∀ N, 2 * K * W N < (logScale N + 1) ^ d N :=
    let ⟨_, grows⟩ := Param.poly (m := fun N => 2 * K * W N)
    ⟨_, param_digitCount _ (fun N => 2 * K * W N) base, inferInstance, (grows.round_up _).poly,
      fun N => lt_pow_digitCount (base N) _⟩
  -- There are few patterns of carries, because the base outgrows every power of `K`.
  have : Few fun N => Fin (d N) → Fin K := ⟨.of_pow_le poly fun k => by
    filter_upwards [eventually_le_logScale (K ^ k)] with N large
    show (K ^ d N) ^ k ≤ _
    rw [← pow_mul, Nat.mul_comm (d N), pow_mul]
    exact Nat.pow_le_pow_left (by omega) _⟩
  have digits : Local fun N (p : ℕ × Fin (d N)) => digit (logScale N + 1) (min p.1 (2 * K * W N)) p.2 :=
    (Local.div_pow d (Param.poly (m := fun N => 2 * K * W N)) (fun _ _ => min_le_right ..) (fun _ p => p.2.2.le)
      (Local.id.fst.min (.param _)) (.param _) Local.id.snd.fin_val).mod (.param _)
  exact ⟨fun N => count (Fin (d N) → Fin K), d,
    fun N p i => digitVector (fieldSize K N) (logScale N + 1) (W N) (number.symm p.1 : Fin (d N) → Fin K) p.2 i,
    inferInstance, inferInstance, inferInstance, inferInstance, by unfold digitVector; locality,
    fun N C _ w card bound =>
      (sum_eq_zero_iff_digitVector card terms (base N) (le_leastPrime _) (enough N) bound).trans
        (number (J := Fin (d N) → Fin K)).symm.surjective.exists⟩

end MerklePuzzles
