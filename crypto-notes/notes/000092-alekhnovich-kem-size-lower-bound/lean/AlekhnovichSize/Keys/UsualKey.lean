import AlekhnovichSize.Statements
import AlekhnovichSize.Keys.UsualKey.Secrets
import Shared.Cryptography.Noise.SearchToDecision
import Shared.LinearAlgebra.GrowthTactic

/-!
# If decoding is hard, then the usual scheme is secure (Theorem 4.3, (ii) ⇒ (i))

The recipient is left with the noise `⟨ξ, f⟩`, whose bias is an inverse polynomial at the weight `c₀ √(n lg n)`. For security,
`z` is hard to find, so the key `y = z B + ξ` looks uniform. And `f` is hard to find, so for a uniform `y` the mask `⟨y, f⟩` looks
uniform. The paper treats `y` as one more row of the matrix; here that step is the Goldreich–Levin theorem itself.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Filter Matrix Real

namespace UsualKey
variable {k t S T : ℕ} {ε δ : ℝ}

/-- A ciphertext is a syndrome and one masked bit. -/
theorem ex_encrypt (B : Words k k) (y : Str (2 * k)) (b : F2) (φ : (Fin 1 → Str k × Str 1) → ℝ) :
    ((usualScheme k t).encrypt B (of fun _ => y) b).ex φ =
      (bernoulliBits _ (usualScheme k t).p).ex fun f => φ fun _ => (B *ᵥ f, fun _ => y ⬝ᵥ f + b) := by
  have single (μ : Law (Str k × Str 1)) : (μ.iid (Fin 1)).ex φ = μ.ex fun x => φ fun _ => x := by
    rw [← Law.ex_pi_apply (fun _ : Fin 1 => μ) 0]
    exact Law.ex_congr _ fun x => congrArg φ (funext fun i => congrArg x (Subsingleton.elim i 0))
  refine (single _).trans (Law.ex_congr (bernoulliBits _ _) fun f => ?_)
  show (φ fun _ => (B *ᵥ f, fun _ => y ⬝ᵥ f + b * 1)) = _
  rw [mul_one]

/-! ## Decryption -/

/-- The recipient's output is `b + ⟨ξ, f⟩`. -/
theorem correlation_eq (le : t ≤ 2 * k) : (usualScheme k t).correlation = (1 - 2 * (usualScheme k t).p) ^ t := by
  have given (z : Str k) (ξ B b) : (((usualScheme k t).encrypt B (of fun _ => z ᵥ* B + ξ) b).ex
      fun ct : Fin 1 → Str k × Str 1 => bitSign (b + ((ct 0).2 0 + z ⬝ᵥ (ct 0).1))) =
      (1 - 2 * (usualScheme k t).p) ^ hammingNorm ξ := by
    rw [← bias_bernoulli (usualScheme k t).p_nonneg ((usualScheme k t).p_le.trans (by norm_num))]
    refine (ex_encrypt ..).trans (Law.ex_congr _ fun f => congrArg bitSign ?_)
    simp only [add_dotProduct, dotProduct_mulVec]
    linear_combination F2.module_add_self (b + z ᵥ* B ⬝ᵥ f)
  calc _ = (unif (Str k)).ex fun _ => (fixedWeight (2 * k) t).ex fun _ => (unif (Words k k)).ex fun _ => (unif F2).ex fun _ =>
          (1 - 2 * (usualScheme k t).p) ^ t :=
        Law.ex_congr (unif (Str k)) fun z => Law.ex_congr_support (fixedWeight (2 * k) t) fun ξ hξ =>
          Law.ex_congr (unif (Words k k)) fun B => Law.ex_congr _ fun b =>
            (given z ξ B b).trans (by rw [(mem_support_fixedWeight le).1 hξ])
    _ = _ := by simp only [Law.ex_const]

theorem hasSize {W : ℕ} (pos : 0 < k) (le : 3 * (2 * k) ^ 5 ≤ W) : (usualScheme k t).HasSize W := by
  have := Nat.le_self_pow (n := 5) (by omega) (2 * k)
  refine ⟨by omega, show 1 ≤ W by omega, fun C hC => ?_⟩
  obtain ⟨z, -, hz⟩ := Law.mem_support_bind.1 hC
  obtain ⟨ξ, -, rfl⟩ := Law.mem_support_map.1 hz
  have keygen : HasCirc (fun B : Words k k => z ᵥ* B + ξ) (3 * ((2 * k) ^ 5 + 0)) := by circuit
  have decrypt : HasCirc (fun p : Words k k × (Fin 1 → Str k × Str 1) => (p.2 0).2 0 + z ⬝ᵥ (p.2 0).1)
    (3 * ((2 * k) ^ 5 + 0)) := by circuit
  exact ⟨((isProj_of.comp (IsProj.pi fun _ : Fin 1 => IsProj.id)).comp_circ keygen).mono le, decrypt.mono le⟩

/-- At the critical weight the two errors meet in `O(lg n)` positions, so the correlation is an inverse polynomial. -/
theorem isEfficient {c₀ : ℝ} (pos : 0 < c₀) :
    ∃ c, ∀ᶠ k in atTop, (usualScheme k (criticalWeight c₀ (2 * k))).IsEfficient k c := by
  obtain ⟨C, overlap⟩ := Asymptotics.IsBigO.bound
    (show (fun k : ℕ => 4 * (criticalWeight c₀ (2 * k) : ℝ) ^ 2 / k) =O[atTop] fun k : ℕ => log k by growth)
  obtain ⟨c, hc⟩ := exists_nat_ge C
  refine ⟨c + 6, ?_⟩
  filter_upwards [overlap, eventually_gt_atTop 0, show ∀ᶠ k : ℕ in atTop, 40 * criticalWeight c₀ (2 * k) ≤ k by growth,
    show ∀ᶠ k : ℕ in atTop, 3 * (2 * k) ^ 5 ≤ k ^ (c + 6) by growth,
    show ∀ᶠ k : ℕ in atTop, ((1 : ℕ) : ℝ) ≤ (c + 6 : ℕ) * logb 2 k by growth] with k overlap k0 sparse size short
  generalize criticalWeight c₀ (2 * k) = t at *
  refine ⟨short, hasSize k0 size, ?_⟩
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have lg : 0 ≤ log k := log_natCast_nonneg k
  rw [norm_of_nonneg (by positivity), norm_of_nonneg lg] at overlap
  have rate : (usualScheme k t).p * t ≤ t / k * t := mul_le_mul_of_nonneg_right (min_le_left ..) t.cast_nonneg
  rw [correlation_eq (by omega), ← exp_log (pow_pos k0' _), log_pow, one_div, ← Real.exp_neg]
  refine le_trans (exp_le_exp.2 ?_) (exp_neg_two_mul_le_one_sub_pow
    (by linarith [(usualScheme k t).p_nonneg]) (by linarith [(usualScheme k t).p_le]) t)
  push_cast
  linarith [mul_le_mul_of_nonneg_right hc lg, show (4 * t ^ 2 / k : ℝ) = 4 * (t / k * t) by ring]

/-! ## Security -/

private theorem ex_bitSign_le {X : Type} [Bits X] {μ ν : Law X} (h : μ ≈[S, ε] ν) {D : X → F2} (small : HasCirc D S) :
    (μ.ex fun x => bitSign (D x)) ≤ (ν.ex fun x => bitSign (D x)) + 2 * ε := by
  rw [Law.ex_bitSign, Law.ex_bitSign]
  linarith [(abs_le.1 (h D small)).1]

/-- Replace the key by a uniform word, and then the mask by a uniform bit. After that the message is independent of the view. -/
theorem hides_of_pseudorandom (key : (decoding (2 * k) k t).DecisionHard S ε)
    (mask : PseudorandomGiven ((syndromeDecoding k (bernoulliBits (Fin (2 * k)) (usualScheme k t).p)).bind fun p =>
      law fun y : Str (2 * k) => ((p.1, y), y ⬝ᵥ p.2)) S δ)
    (pos : 0 < k) (size : 10 * ((2 * k) ^ 5 + T) ≤ S) : (usualScheme k t).Hides T (2 * δ + 2 * ε) := by
  intro (guess : Words k k × Words 1 k × (Fin 1 → Str k × Str 1) → F2) (small : HasCirc guess T)
  let χ := bernoulliBits (Fin (2 * k)) (usualScheme k t).p
  let G (x : ((Words k k × Str k) × Str (2 * k)) × F2) := guess (x.1.1.1, of fun _ => x.1.2, fun _ => (x.1.1.2, fun _ => x.2))
  have hG : HasCirc G T := small.comp_proj (.prodMk (by fun_prop) (.prodMk (isProj_of.comp (by fun_prop)) (by fun_prop)))
  let score (b : F2) (B : Words k k) (y f : Str (2 * k)) := bitSign (b + G (((B, B *ᵥ f), y), y ⬝ᵥ f + b))
  have uniformKey (b f) :
      ((unif _).ex fun B => (unif _).ex fun z => (fixedWeight (2 * k) t).ex fun ξ => score b B (z ᵥ* B + ξ) f) ≤
        ((unif _).ex fun B => (unif _).ex fun y => score b B y f) + 2 * ε := by
    have := ex_bitSign_le key (D := fun p => b + G (((p.1ᵀ, p.1ᵀ *ᵥ f), p.2), p.2 ⬝ᵥ f + b)) (.mono (by circuit [hG]) size)
    simpa only [NoisyEquations.ex_sample, Law.ex_prod, decoding, ex_transpose, transpose_transpose, mulVec_transpose,
      vecMul_transpose] using this
  have uniformMask (b) : ((unif _).ex fun B => χ.ex fun f => (unif _).ex fun y => score b B y f) ≤
      ((unif _).ex fun B => χ.ex fun f => (unif _).ex fun y => (unif F2).ex fun u =>
        bitSign (b + G (((B, B *ᵥ f), y), u + b))) + 2 * δ :=
    ex_bitSign_le mask (D := fun x => b + G (x.1, x.2 + b)) (.mono (by circuit [hG]) size)
  have independent (x) : ((unif F2).ex fun b => (unif F2).ex fun u => bitSign (b + G (x, u + b))) = 0 := by
    simp only [fun b => ex_unif_comp (law_add_right b) fun u => bitSign (b + G (x, u))]
    simp [bitSign_add, Law.ex_const_mul, ex_unif_F2]
    ring
  calc _ = (unif _).ex fun z => (fixedWeight (2 * k) t).ex fun ξ => (unif _).ex fun B => (unif F2).ex fun b =>
          χ.ex fun f => score b B (z ᵥ* B + ξ) f :=
        Law.ex_congr (unif (Str k)) fun z => Law.ex_congr (fixedWeight (2 * k) t) fun ξ =>
          Law.ex_congr (unif (Words k k)) fun B => Law.ex_congr _ fun b => ex_encrypt ..
    _ ≤ ((unif F2).ex fun b => (unif _).ex fun B => χ.ex fun f => (unif _).ex fun y => score b B y f) + 2 * ε := by
        simpa only [Law.ex_add, Law.ex_const, Law.ex_comm (unif (Str k)), Law.ex_comm (fixedWeight (2 * k) t) χ,
          Law.ex_comm (fixedWeight (2 * k) t) (unif F2), Law.ex_comm (fixedWeight (2 * k) t) (unif (Words k k)),
          Law.ex_comm (unif (Words k k)) (unif F2), Law.ex_comm (unif (Words k k)) χ]
          using (unif F2).ex_mono fun b => χ.ex_mono (uniformKey b)
    _ ≤ 2 * δ + 2 * ε := by
        refine add_le_add (((unif F2).ex_mono uniformMask).trans_eq ?_) le_rfl
        simp only [Law.ex_add, Law.ex_comm (unif F2) (unif (Words k k)), Law.ex_comm (β := Str (2 * k)) (unif F2), independent,
          Law.ex_const, zero_add]

end UsualKey

open UsualKey in
/-- **Theorem 4.3, (ii) ⇒ (i).** -/
theorem usual_key_suffices : UsualKeySuffices := by
  intro c₀ (pos : 0 < c₀) hard
  refine ⟨isEfficient pos, fun c => (hard (24 * (c + 6))).mp ?_⟩
  -- The key and the mask will look uniform to circuits of size `N`, if decoding is hard for circuits of size `S`.
  let N (k : ℕ) := k ^ (c + 6)
  let S (k : ℕ) := k ^ (24 * (c + 6))
  have sizes : ∀ᶠ k : ℕ in atTop, 40 * criticalWeight c₀ (2 * k) ≤ k ∧ 2 * k ≤ N k ∧ 10 * ((2 * k) ^ 5 + k ^ c) ≤ N k ∧
      200 * ((2 * k) ^ 5 + N k ^ 23) ≤ S k ∧ 5 * ((2 * k) ^ 5 + glSize (2 * k) (N k) (N k)) ≤ S k := by
    simp only [N, S]
    growth
  have errors : ∀ᶠ k : ℕ in atTop, 4 * (1 / S k : ℝ) + 1 / 2 ^ k ≤ 1 / (N k : ℝ) ^ 23 ∧
      2 * glError (2 * k) (N k) ((2 * k + 1) * (1 / S k) + 2 * exp (-(criticalWeight c₀ (2 * k) / 4))) + 2 * (1 / N k) ≤
        1 / (k ^ c : ℕ) := by
    simp only [N, S]
    growth
  filter_upwards [eventually_gt_atTop 0, sizes, errors] with k k0 ⟨sparse, length, size, keySize, maskSize⟩ ⟨keyError, total⟩
    hard guess small
  generalize criticalWeight c₀ (2 * k) = t at *
  have rate : (usualScheme k t).p = t / k :=
    min_eq_left ((div_le_div_iff₀ (by positivity) (by norm_num)).2 (by exact_mod_cast (by omega : t * 40 ≤ 1 * k)))
  have key := NoisyEquations.SearchHard.decision (Unpredictable.mono (key_hard (hard.mono keySize le_rfl)) le_rfl keyError)
    (by omega) (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)
  have error := error_hard (hard.mono maskSize le_rfl) k0 (by omega)
  have mask := (error.mono (s' := glSize (Fintype.card (Fin (2 * k))) (N k) (N k)) (by simp) le_rfl).innerProduct (by omega)
  rw [← rate, Fintype.card_fin] at mask
  exact (hides_of_pseudorandom key mask k0 size guess small).trans total

end AlekhnovichSize
