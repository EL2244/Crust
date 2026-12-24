import LinearLength.Background.BoundedDifferences
import LinearLength.Parameters
import LinearLength.RankTest
import LinearLength.Scheme.Decryption.OneBlock

/-!
# Decryption works (Proposition 4.3)

The receiver applies the rank test to the weighted sums of the blocks. For the message `0`, those of the clean blocks
are equations with all coefficients `1`. At least `3 ψ M / 4` blocks are likely to be clean, so the corank is large.
For the message `1`, the weighted sums are uniform, so the corank is small.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Finset Real

variable {F : Type} [Field F] {n D : ℕ} {η γ σ : ℝ} {H : Hypergraph 15} {T : LinearCode F H.Edge}

/-- The weighted sums of all the blocks of the ciphertext `y`. -/
def Hypergraph.weightedSums (H : Hypergraph 15) (A : H.Unknown → GF n) (y : H.Edge → Line → GF n) : H.Edge → GF n :=
  fun e => weightedSum (A ∘ H.unknown e) (y e)

open Classical in
/-- The error of the scheme, with the two secrets drawn first, then the rest of the keys, and then the ciphertext. -/
theorem scheme_error_eq (message : F2) : (scheme (GF n) η H T).gen.ex ((scheme (GF n) η H T).error · message) =
    (unif (H.Unknown → GF n)).ex fun x => (unif (H.Unknown → GF n)).ex fun A =>
      (Law.pi fun e => Law.pi (drawEntry η (A ∘ H.unknown e))).ex fun drawn =>
        (Law.pi fun e => encryptBlock η message (x ∘ H.unknown e) fun i => (drawn e i).1).pr fun y =>
          (if ψ η * H.M / 4 ≤ corank T {e | Kept (drawn e)} (H.weightedSums A y) then 0 else 1) ≠ message := by
  rw [Law.ex_comm]
  refine Law.ex_congr (unif _) fun A => ?_
  rw [Law.ex_comm]
  refine Law.ex_congr (Law.pi _) fun drawn => Law.ex_congr (unif _) fun x => Law.pr_congr _ fun y => ?_
  exact not_congr (Option.some_inj.trans (by congr!))

/-! ## Decryption of `0` -/

open Classical in
/-- On the clean blocks the weighted sums have all coefficients `1`, so Lemma 3.2 (a) applies. -/
theorem card_clean_sub_le_corank [CharP F 2] (partite : H.IsPartite) (multipliers : H.HasMultipliers T γ σ)
    {A : H.Unknown → GF n} {drawn : H.Edge → Drawn (GF n)}
    (possible : drawn ∈ (Law.pi fun e => Law.pi (drawEntry η (A ∘ H.unknown e))).support)
    (x : H.Unknown → GF n) (y : H.Edge → Line → GF n) :
    #{e | Clean (x ∘ H.unknown e) (drawn e, y e)} - σ * H.M ≤ corank T {e | Kept (drawn e)} (H.weightedSums A y) := by
  obtain ⟨x', all_ones⟩ := partite.exists_all_ones A x
  refine corank_of_sums F n 15 H T γ σ multipliers _ _ x' _ (fun e clean => ?_) fun e clean => ?_
  · exact mem_filter.2 ⟨mem_univ e, (mem_filter.1 clean).2.1⟩
  · obtain ⟨kept, (correct : y e = _)⟩ := (mem_filter.1 clean).2
    rw [Hypergraph.weightedSums, correct]
    exact all_ones e _ (kept.fits (Law.mem_support_pi.1 possible e))

open Classical in
/-- Each block is clean with probability at least `7 ψ / 8`, so it is unlikely that only `3 ψ M / 4` of them are. -/
theorem pr_few_clean_le (nonneg : 0 ≤ η) (below : η < 1) (degree : H.DegreeAtMost D) (large : 6 ≤ n)
    (x : H.Unknown → GF n) :
    (H.choices fun e => runBlock η (x ∘ H.unknown e)).pr
      (fun run => #{e | Clean (x ∘ H.unknown e) (run e)} ≤ 3 / 4 * ψ η * H.M) ≤
        exp (-(2 * (ψ η / 8) ^ 2 / (15 * D + 1) * H.M)) := by
  have pos := ψ_pos below
  have field : (2 ^ 6 : ℝ) ≤ Fintype.card (GF n) := by
    exact_mod_cast (Nat.pow_le_pow_right two_pos large).trans GF.two_pow_le_card
  have usable : (7 / 8 : ℝ) ≤ 1 - 6 / Fintype.card (GF n) := by
    rw [le_sub_comm, div_le_iff₀ (by linarith)]
    linarith
  rw [show 3 / 4 * ψ η = 7 / 8 * ψ η - ψ η / 8 by ring]
  have likely (e : H.Edge) :=
    (mul_le_mul_of_nonneg_right usable pos.le).trans (le_pr_clean nonneg below.le (x ∘ H.unknown e))
  simpa only [Nat.cast_ofNat] using degree.pr_few_le likely (τ := ψ η / 8) (by positivity)

/-- The message `0` is decrypted correctly unless few blocks are clean. -/
theorem scheme_error_zero_le [CharP F 2] (nonneg : 0 ≤ η) (below : η < 1) (partite : H.IsPartite)
    (degree : H.DegreeAtMost D) (multipliers : H.HasMultipliers T γ (ψ η / 2)) (large : 6 ≤ n) :
    (scheme (GF n) η H T).gen.ex ((scheme (GF n) η H T).error · 0) ≤
      exp (-(2 * (ψ η / 8) ^ 2 / (15 * D + 1) * H.M)) := by
  rw [scheme_error_eq]
  refine Law.ex_le_const _ fun x => le_trans ?_ (pr_few_clean_le nonneg below degree large x)
  simp only [Hypergraph.choices, runBlock, Law.pi_bind, Law.pi_map, Law.pr_bind, Law.pr_map]
  refine Law.ex_mono _ fun A => Law.ex_mono_support _ fun drawn possible => Law.pr_mono _ fun y wrong => ?_
  have small := not_le.1 (mt (ite_eq_left ·) wrong)
  linarith [card_clean_sub_le_corank partite multipliers possible x y]

/-! ## Decryption of `1` -/

/-- The probability of an event that reads only the coordinates in `C` depends only on their laws. -/
theorem pr_pi_congr {E α : Type} [Finite E] {μ ν : E → Law α} {C : Set E} (same : C.EqOn μ ν) {B : (E → α) → Prop}
    (reads : DependsOn B C) : (Law.pi μ).pr B = (Law.pi ν).pr B := by
  obtain ⟨B, rfl⟩ := dependsOn_iff_exists_comp.1 reads
  have on_C (μ : E → Law α) : (Law.pi μ).pr (B ∘ C.domRestrict) = (Law.pi fun e : C => μ e).pr B :=
    congrArg (·.pr B) (Law.pi_map_comp μ Subtype.val_injective)
  rw [on_C, on_C, funext fun e : C => same e.2]

/-- Given the keys, the weighted sums are uniform on `C`, so their corank is that of a uniform word. -/
theorem pr_le_corank_encrypt_one {C : Finset H.Edge} {key : H.Edge → Fin 6 → KeyEntry (GF n)}
    (usable : ∀ e ∈ C, Usable (key e)) (A x : H.Unknown → GF n) (t : ℝ) :
    (Law.pi fun e => encryptBlock η 1 (x ∘ H.unknown e) (key e)).pr (fun y => t ≤ corank T C (H.weightedSums A y)) =
      (unif (H.Edge → GF n)).pr fun z => t ≤ corank T C z := by
  rw [unif_pi, ← pr_pi_congr (C := C)
    (fun e inside => map_weightedSum_encryptBlock_one (η := η) (usable e inside) (A ∘ H.unknown e) (x ∘ H.unknown e))
    fun _ _ agree => by rw [corank_congr agree], Law.pi_map, Law.pr_map]
  rfl

/-- The message `1` is decrypted correctly unless a uniform word has a large corank, so Lemma 3.2 (b) applies. -/
theorem scheme_error_one_le [Fintype F] (below : η < 1) (multipliers : H.HasMultipliers T γ σ)
    (enough : 2 * logb 2 (Fintype.card F) ≤ n * γ * (ψ η / 4)) :
    (scheme (GF n) η H T).gen.ex ((scheme (GF n) η H T).error · 1) ≤ 1 / Fintype.card F ^ H.M := by
  classical
  rw [scheme_error_eq]
  refine Law.ex_le_const _ fun x => Law.ex_le_const _ fun A => Law.ex_le_const _ fun drawn => ?_
  have pos : 0 < ψ η / 4 := by linarith [ψ_pos below]
  refine le_trans ?_ (corank_of_uniform F n 15 H T γ σ multipliers {e | Kept (drawn e)} _ pos enough)
  rw [← pr_le_corank_encrypt_one (η := η) (fun e kept => (mem_filter.1 kept).2.1) A x]
  exact Law.pr_mono _ fun y wrong => by linarith [of_not_not (mt (ite_eq_right ·) wrong)]

/-! ## Both messages -/

theorem Hypergraph.HasMultipliers.rate_le_one (multipliers : H.HasMultipliers T γ σ) (pos : 0 < H.M) : γ ≤ 1 :=
  (mul_le_iff_le_one_left (Nat.cast_pos.2 pos)).1 <|
    (multipliers.large univ).trans (Nat.cast_le.2 (dim_restricted_le_card T univ))

/-- **Proposition 4.3, decryption.** -/
theorem decryption_works : DecryptionWorks := by
  intro η D nonneg below
  have ψ_pos := ψ_pos below
  refine ⟨min (2 * (ψ η / 8) ^ 2 / (15 * D + 1)) (log 2), lt_min (by positivity) (log_pos one_lt_two), ?_⟩
  intro F _ _ _ H T γ γ_pos partite degree multipliers n enough message
  obtain empty | pos := H.M.eq_zero_or_pos
  · exact Law.ex_le_const _ fun _ => (Law.pr_le_one ..).trans (by simp [empty])
  have two_le : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [div_le_iff₀ (by positivity)] at enough
  obtain rfl | rfl := F2.eq_zero_or_one message
  · have large : (6 : ℝ) ≤ n := by
      have small : γ * ψ η ≤ 1 := mul_le_one₀ (multipliers.rate_le_one pos) ψ_pos.le (by linarith [ψ_le nonneg below])
      have one_le : 1 ≤ logb 2 (Fintype.card F) :=
        (le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by simpa using two_le)
      linarith [mul_le_of_le_one_right n.cast_nonneg small]
    refine (scheme_error_zero_le nonneg below partite degree multipliers (by exact_mod_cast large)).trans ?_
    gcongr
    exact min_le_left ..
  · calc _ ≤ (1 / Fintype.card F ^ H.M : ℝ) := scheme_error_one_le below multipliers (by linarith)
      _ ≤ 1 / 2 ^ H.M := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ zero_le_two two_le _)
      _ = exp (-(log 2 * H.M)) := by rw [exp_neg, mul_comm, exp_nat_mul, exp_log two_pos, one_div]
      _ ≤ _ := by gcongr; exact min_le_right ..

end LinearLength
