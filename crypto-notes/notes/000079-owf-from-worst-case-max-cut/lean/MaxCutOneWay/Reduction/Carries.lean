import MaxCutOneWay.Background.Costs
import MerklePuzzles.Definitions.Algorithms
import MerklePuzzles.Vectors.Carries

/-!
# From integers to vectors (Section 3)

Write the weights in base `B` and guess the carries. A sum of `K` weights can then be checked digit by digit, modulo any
`q ≥ K B`. Each carry is less than `K`, so the guesses are few if `K` is a small power of `B`.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

/-- The vector for the term number `t`, given the carries `c`. We add `W` to every term, so that the target is `K W`.
The first term takes care of the carries and the target. -/
def digitVector {K W d : ℕ} (B q : ℕ) (c : Fin d → Fin K) (t : Fin K) (z : Bounded W) (i : Fin d) : ZMod q :=
  (digit B (z.val + W).toNat i : ZMod q) +
    if t.val = 0 then (carry c i : ZMod q) - (digit B (K * W) i + B * carry c (i + 1) : ℕ) else 0

/-- Integers add up to zero exactly if their vectors do, for some guess of the carries. -/
theorem sum_eq_zero_iff_digitVector {K W d B q : ℕ} (terms : 2 ≤ K) (base : 0 < B) (large : K * B ≤ q)
    (enough : K * W < B ^ d) (w : Fin K → Bounded W) :
    ∑ t, (w t).val = 0 ↔ ∃ c : Fin d → Fin K, ∑ t, digitVector B q c t (w t) = 0 := by
  have cast (t : Fin K) : (((w t).val + W).toNat : ℤ) = (w t).val + W := by have := abs_le.1 (w t).2; omega
  have range (t : Fin K) : ((w t).val + W).toNat < B ^ d := by
    have := abs_le.1 (w t).2
    have := Nat.mul_le_mul_right W terms
    omega
  have shifted : ∑ t, (w t).val = 0 ↔ ∑ t, ((w t).val + W).toNat = K * W := by
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
    simp only [cast]
    simp [Finset.sum_add_distrib]
  have : NeZero K := .of_gt terms
  have first (y : ZMod q) : (∑ t : Fin K, if t.val = 0 then y else 0) = y := by simp
  rw [shifted, sum_eq_iff_exists_carries (Fintype.card_fin K) (by omega) base large range enough]
  refine exists_congr fun c => Iff.trans (forall_congr' fun i => ?_) funext_iff.symm
  rw [← sub_eq_zero, Finset.sum_apply]
  simp only [digitVector, Finset.sum_add_distrib, first, Nat.cast_add, Nat.cast_sum, add_sub_assoc, Pi.zero_apply]

variable [Scale] [Model] {K B q W d : ℕ → ℕ} [Param K] [Param B] [Param W]

theorem local_digitVector [Param q] [∀ N, NeZero (q N)] [Param d] [Small d] :
    Local fun N (p : (Fin (d N) → Fin (K N)) × Fin (K N) × Bounded (W N)) =>
      digitVector (B N) (q N) p.1 p.2.1 p.2.2 := by
  have digits : Local fun N (p : Bounded (W N) × Fin (d N)) => digit (B N) (p.1.val + W N).toNat p.2 :=
    (Local.div_pow d (Param.poly : Poly fun N => 2 * W N) (fun _ p => by have := abs_le.1 p.1.2; omega)
      (fun _ p => p.2.2.le) (by locality) (.param B) Local.id.snd.fin_val).mod (.param B)
  have target : Local fun N (i : Fin (d N)) => digit (B N) (K N * W N) i :=
    (Local.div_pow d (Param.poly (m := fun N => K N * W N)) (fun _ _ => le_rfl) (fun _ i => i.2.le) (.param _)
      (.param B) Local.id.fin_val).mod (.param B)
  unfold digitVector
  locality

variable (K B W) in
/-- If `K ≤ B ^ θ`, then there are about `W ^ θ` guesses. -/
theorem exists_digits [Small K] [Small B] {θ ξ : ℝ} [weights : Grows W ξ] (base : ∀ N, 2 ≤ B N) (pos : 0 < θ)
    (few : ∀ᶠ N in atTop, (K N : ℝ) ≤ (B N : ℝ) ^ θ) :
    ∃ d, Param d ∧ Small d ∧ (∀ N, K N * W N < B N ^ d N) ∧ Count (fun N => Fin (d N) → Fin (K N)) (θ * ξ) := by
  have := weights.nonneg
  have sums : Grows (fun N => K N * W N) ξ := .infer
  exact ⟨fun N => digitCount (B N) (K N * W N), param_digitCount _ _ base, inferInstance,
    fun N => lt_pow_digitCount (base N) _,
    ⟨grows_of_le_rpow (sums.round_up B) pos (few.mono fun _ few => pow_le_pow_rpow few _)⟩⟩

end MaxCutOneWay
