import CipherToDecoding.Rates.FixedWeight
import Shared.Probability.Concentration.Binomial

/-!
# LPN and syndrome decoding

Lemma 14.3 and the end of the proof of Proposition 10.4. Independent noise is a mixture of noise of fixed weights, and a
code with few errors can be described by its parity checks.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix

/-- **Lemma 14.3.** Among very many samples, the fraction of wrong ones is nearly always close to the noise rate. -/
theorem ErrorRateHard.searchLPN {φ φ' : ℝ} (h : ErrorRateHard φ') (pos : 0 < φ) (lt : φ < φ') (one : φ < 1) :
    SearchLPN Polynomially fun k => (k : ℝ) ^ (-φ) := by
  intro c
  have lower : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) ^ φ' * ((k : ℝ) ^ (-φ) - 1 / k) := by growth
  have upper : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-φ) + 1 / k ≤ 1 / 2 := by growth
  have error : ∀ᶠ k : ℕ in atTop, 1 / (k : ℝ) ^ (c + 3) + 2 * Real.exp (-(2 * k)) ≤ 1 / (k : ℝ) ^ c := by growth
  filter_upwards [h (c + 3), lower, upper, error, eventually_gt_atTop 0] with k h lower upper error k_pos m hm
  have k_pos' : (0 : ℝ) < k := Nat.cast_pos.2 k_pos
  have η0 : 0 ≤ (k : ℝ) ^ (-φ) := by positivity
  have η1 : (k : ℝ) ^ (-φ) ≤ 1 := by linarith [one_div_pos.2 k_pos']
  have many : (k : ℝ) ≤ (k ^ (c + 3) : ℕ) * (1 / k) ^ 2 :=
    calc (k : ℝ) = (k ^ 3 : ℕ) * (1 / k) ^ 2 := by push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right k_pos (by omega))) (by positivity)
  have longer : k ^ c ≤ k ^ (c + 3) := Nat.pow_le_pow_right k_pos (by omega)
  rw [← Nat.cast_pow, ← Nat.cast_pow] at error
  generalize (k : ℝ) ^ (-φ) = η at *
  generalize k ^ (c + 3) = M at *
  have M_pos : 0 < M := Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.cast_zero, zero_mul] at many; linarith
  have M0 := Nat.cast_nonneg (α := ℝ) M
  have hard := lpn_of_decoding (typical := fun w : ℕ => |w - M * η| < M * (1 / k)) (fun w typical => by
    obtain ⟨above, below⟩ := abs_lt.1 typical
    refine h M w M_pos le_rfl ?_ ((Nat.cast_le (α := ℝ)).1 ?_)
    · linarith [mul_le_mul_of_nonneg_left lower M0, mul_le_mul_of_nonneg_left above.le (Real.rpow_nonneg k_pos'.le φ')]
    · push_cast
      linarith [mul_le_mul_of_nonneg_left upper M0]) (by positivity) η0 η1
  have tail := (hoeffding_binomial_abs η0 η1 M (one_div_pos.2 k_pos').le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith : _ ≤ -(2 * (k : ℝ)))) zero_le_two)
  simp only [not_lt] at hard
  rw [lpn_eq] at hard ⊢
  exact (hard.fewer (by simpa only [Fintype.card_fin] using le_trans hm longer)).mono longer (by linarith)

/-- If `φ ^ 2 > 1 - θ`, the syndromes of `N ^ θ` errors look uniform. We take a code of length `N` and dimension
`N ^ φ`, and some of its parity checks. -/
theorem ErrorRateHard.syndromes {φ c θ : ℝ} (h : ErrorRateHard φ) (hφ : φ ∈ Set.Ioo (1 / 2) 1) (hc : c ∈ Set.Ioo 0 1)
    (hθ : θ ∈ Set.Ioo 0 1) (enough : 1 < φ * φ + θ) : Polynomially fun N S ε => ∀ r ≤ ⌊c * N⌋₊ + 1,
      (syndromeDecoding r (fixedWeight N ⌊(N : ℝ) ^ θ⌋₊)).map Prod.fst ≈[S, ε] unif _ := by
  intro b
  obtain ⟨φ0, φ1⟩ := hφ
  obtain ⟨c0, c1⟩ := hc
  obtain ⟨θ0, θ1⟩ := hθ
  have wide : ∀ᶠ N : ℕ in atTop, N ≤ ⌊(N : ℝ) ^ φ⌋₊ ^ 2 := by growth
  have room : ∀ᶠ N : ℕ in atTop, 3 * ⌊(N : ℝ) ^ φ⌋₊ + ⌊c * N⌋₊ + 2 ≤ N := by growth
  have rate : ∀ᶠ N : ℕ in atTop, N ≤ (⌊(N : ℝ) ^ φ⌋₊ : ℝ) ^ φ * ⌊(N : ℝ) ^ θ⌋₊ := by growth
  have half : ∀ᶠ N : ℕ in atTop, 2 * ⌊(N : ℝ) ^ θ⌋₊ ≤ N := by growth
  have size : ∀ᶠ N : ℕ in atTop, N ^ b + 4 * N ^ 3 + 32 * N ^ 5 ≤ N ^ (b + 6) := by growth
  have error : ∀ᶠ N : ℕ in atTop, 1 / ((N ^ (b + 6) : ℕ) : ℝ) + 3 / 2 ^ ⌊(N : ℝ) ^ φ⌋₊ ≤ 1 / (N ^ b : ℕ) := by growth
  filter_upwards [(tendsto_of_le_pow wide).eventually (h (2 * (b + 6) * 23)), wide, room, rate, half, size, error]
    with N h wide room rate half size error r hr
  generalize ⌊(N : ℝ) ^ φ⌋₊ = k at *
  have long : N ≤ N ^ (b + 6) := Nat.le_self_pow (by omega) N
  have strong : (N ^ (b + 6)) ^ 23 ≤ k ^ (2 * (b + 6) * 23) := by rw [pow_mul k, pow_mul k]; gcongr
  generalize N ^ (b + 6) = T at *
  have search := (h N _ (by omega) ((long.trans (Nat.le_self_pow (by omega) T)).trans strong) rate half).mono strong
    (one_div_natCast_le (Nat.pow_pos (by omega)) strong)
  rw [Nat.cast_pow] at search
  exact Indist.mono (syndrome_pseudorandom (g := k) (NoisyEquations.SearchHard.decision search (by omega)
    (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)) (by omega) size) le_rfl error

theorem ex_cons {A : Type} [Finite A] [Nonempty A] {r : ℕ} (φ : (Fin (r + 1) → A) → ℝ) :
    (unif _).ex φ = (unif (Fin r → A)).ex fun x => (unif A).ex fun a => φ (Fin.cons a x) :=
  (congrArg (·.ex φ) (law_finCons id)).trans (Law.ex_comm _ _ _)

/-- Whoever finds the error can predict one more parity check. -/
theorem unpredictable_of_one_more_check {N r S T : ℕ} {ε : ℝ} {χ : Law (Str N)}
    (h : (syndromeDecoding (r + 1) χ).map Prod.fst ≈[T, ε] unif _) (size : S + 2 * N + 1 ≤ T) :
    Unpredictable (syndromeDecoding r χ) S (2 * ε) := by
  intro F hF
  let D (p : Matrix (Fin (r + 1)) (Fin N) F2 × Str (r + 1)) : F2 :=
    (fun j => p.1 0 j) ⬝ᵥ F (p.1.submatrix Fin.succ id, Fin.tail p.2) + p.2 0
  have circuit : HasCirc D T :=
    ((ringCirc_F2.dotProduct ((IsProj.pi fun j => Noise.isProj_entry IsProj.id.fst 0 j).hasCirc (s := 0))
      (hF.comp_proj ((IsProj.id.fst.submatrix Fin.succ id).prodMk IsProj.id.snd.tail))).op (· + ·)
      (((IsProj.apply 0).comp IsProj.id.snd).hasCirc (s := 0))).mono (by rw [Fintype.card_fin]; omega)
  have fair : (unif F2).pr (· = 1) = 1 / 2 := by simp [pr_unif_eq]
  have ideal : (unif _).pr (D · = 1) = 1 / 2 := by
    rw [pr_unif_prod]
    refine (Law.ex_congr _ fun H => (ex_cons _).trans ?_).trans (Law.ex_const _ _)
    exact (Law.ex_congr _ fun v => (pr_unif_comp (law_add_left (H 0 ⬝ᵥ F (H.submatrix Fin.succ id, v))) (· = 1)).trans
      fair).trans (Law.ex_const _ _)
  have check (e e' : Str N) : ((unif (Str N)).pr fun a => a ⬝ᵥ e' + a ⬝ᵥ e = 1) = if e' = e then 0 else 1 / 2 := by
    simp only [← dotProduct_add]
    split_ifs with same
    · exact Law.pr_eq_zero _ fun a => by simp [LinearBits.add_eq_zero.2 same]
    · exact (pr_unif_comp (Noise.law_dotProduct (mt LinearBits.add_eq_zero.1 same)) (· = 1)).trans fair
  have real : ((syndromeDecoding (r + 1) χ).map Prod.fst).pr (D · = 1) =
      (syndromeDecoding r χ).ex fun p => if F p.1 = p.2 then 0 else 1 / 2 :=
    (ex_cons (A := Str N) _).trans <| Law.ex_congr _ fun H => (Law.ex_comm _ χ _).trans <|
      Law.ex_congr _ fun e => check e (F (of H, of H *ᵥ e))
  have := (abs_le.1 (h D circuit)).1
  rw [real, ideal, Law.ex_ite] at this
  linarith

/-- Low-noise decoding is hard if every error rate `k ^ (-φ)` with `φ < 1` is. -/
theorem lowNoiseDecodingHard_of_errorRates (h : ∀ φ ∈ Set.Ioo (0 : ℝ) 1, ErrorRateHard φ) : LowNoiseDecodingHard := by
  have lpn : ∀ φ ∈ Set.Ioo (0 : ℝ) 1, SearchLPN Polynomially fun N => (N : ℝ) ^ (-φ) := fun φ hφ =>
    let ⟨φ', lt, one⟩ := exists_between hφ.2
    (h φ' ⟨hφ.1.trans lt, one⟩).searchLPN hφ.1 lt hφ.2
  have syndromes (c) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (θ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :=
    (h (1 - θ / 2) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩).syndromes ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ hc hθ
      (by linarith [mul_pos hθ.1 hθ.1])
  refine ⟨lpn, fun φ hφ => (lpn φ hφ).decision, fun c hc θ hθ b => ?_,
    fun c hc θ hθ => (syndromes c hc θ hθ).imp (.of_forall fun _ _ _ h => h _ (Nat.le_succ _))⟩
  have size : ∀ᶠ N : ℕ in atTop, N ^ b + 2 * N + 1 ≤ N ^ (b + 2) := by growth
  have error : ∀ᶠ N : ℕ in atTop, 2 * (1 / ((N ^ (b + 2) : ℕ) : ℝ)) ≤ 1 / (N ^ b : ℕ) := by growth
  filter_upwards [syndromes c hc θ hθ (b + 2), size, error] with N h size error
  exact (unpredictable_of_one_more_check (h _ le_rfl) size).mono le_rfl error

end CipherToDecoding.Rates
