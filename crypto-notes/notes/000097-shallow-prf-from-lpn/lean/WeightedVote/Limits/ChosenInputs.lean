import Shared.Complexity.Math.Log2
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.OneWay.ListDecoding
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.Probability.Fourier.Chang
import WeightedVote.Limits.TopLevel

/-!
# The inputs of the vote must be random

This is the first paragraph of Section 3.4. On average over the key, the result leans toward each voter of the top level.
The votes at two different inputs are independent, so it does so for almost every single key. The algorithm of Goldreich
and Levin lists all parities toward which a function leans, and so it lists the secrets of the top level.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Finset

namespace ChosenInputs
variable {N R T ν : ℕ}

/-! ## Almost every key leans -/

/-- Two distinct nonzero inputs are linearly independent, so the votes at them are independent. -/
theorem law_votes_pair {x y : Str N} (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y) :
    (law fun σ : Fin R → Fin T → Str N => (fun r t => x ⬝ᵥ σ r t, fun r t => y ⬝ᵥ σ r t)) = unif _ := by
  have independent : LinearIndependent F2 ![x, y] := (LinearIndependent.pair_iff' hx).2 fun a => by
    obtain rfl | rfl := F2.eq_zero_or_one a <;> simp [hy.symm, ne]
  have votes := law_pi_unif fun _ : Fin R => law_pi_unif fun _ : Fin T =>
    Cube.law_dotProduct_of_linearIndependent independent
  let byInput : (Fin R → Fin T → Fin 2 → F2) ≃ (Fin R → Str T) × (Fin R → Str T) :=
    (Equiv.piCongrRight fun _ => .piComm _).trans ((Equiv.piComm _).trans (piFinTwoEquiv _))
  exact (law_comp votes byInput).trans (law_bijective byInput.bijective)

/-- For a typical key, an event about the votes is as frequent among the inputs as it is likely for coins. -/
theorem ex_frequency_sub_sq_le (E : (Fin R → Str T) → Prop) :
    ((unif (Fin R → Fin T → Str N)).ex fun σ =>
      (((unif (Str N)).pr fun x => E fun r t => x ⬝ᵥ σ r t) - (unif _).pr E) ^ 2) ≤ 3 / 2 ^ N := by
  classical
  let d (v : Fin R → Str T) : ℝ := (if E v then 1 else 0) - (unif _).pr E
  have mean : (unif _).ex d = 0 := by rw [Law.ex_sub, ← Law.pr_eq, Law.ex_const, sub_self]
  have small (v) : |d v| ≤ 1 := by
    have := (unif _).pr_nonneg E
    have := (unif _).pr_le_one E
    simp only [d]
    split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have covariance (p : Str N × Str N) :
      ((unif (Fin R → Fin T → Str N)).ex fun σ => d (fun r t => p.1 ⬝ᵥ σ r t) * d fun r t => p.2 ⬝ᵥ σ r t) ≤
        if p.1 = 0 ∨ p.2 = 0 ∨ p.2 = p.1 then 1 else 0 := by
    split_ifs with h
    · exact Law.ex_le_const _ fun σ => (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_one₀ (small _) (abs_nonneg _) (small _)
    · simp only [not_or] at h
      refine le_of_eq ((ex_unif_comp (law_votes_pair h.1 h.2.1 (Ne.symm h.2.2)) fun v => d v.1 * d v.2).trans ?_)
      rw [← unif_prod_unif, Law.ex_prod_mul, mean, mul_zero]
  calc _ = (unif (Fin R → Fin T → Str N)).ex fun σ => (unif (Str N × Str N)).ex fun p =>
        d (fun r t => p.1 ⬝ᵥ σ r t) * d fun r t => p.2 ⬝ᵥ σ r t := Law.ex_congr _ fun σ => by
        simp only [ex_unif_pair, Law.ex_const_mul, Law.ex_mul_const]
        rw [Law.ex_sub, ← Law.pr_eq, Law.ex_const, sq]
    _ ≤ (unif (Str N × Str N)).pr fun p => p.1 = 0 ∨ p.2 = 0 ∨ p.2 = p.1 := by
        rw [Law.ex_comm, Law.pr_eq]
        exact Law.ex_mono _ covariance
    _ ≤ 1 / 2 ^ N + (1 / 2 ^ N + 1 / 2 ^ N) := by
        have point (x : Str N) : (unif (Str N)).pr (· = x) = 1 / 2 ^ N := by simp [pr_unif_eq]
        refine (Law.pr_or_le _ _ _).trans (add_le_add ?_ ((Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_)))
        · exact ((pr_unif_fst (· = 0)).trans (point 0)).le
        · exact ((pr_unif_snd (· = 0)).trans (point 0)).le
        · rw [pr_unif_prod]
          exact Law.ex_le_const _ fun x => (point x).le
    _ = _ := by ring

/-- For almost every key, the vote is correlated with the parity of a given voter of the top level. -/
theorem pr_uncorrelated_le (t : Fin T) :
    ((unif _).pr fun σ => ¬1 / 16 / √T ≤ |agreement (vote N (R + 1) T σ) (σ (Fin.last R) t) - 1 / 2|) ≤
      768 * T / 2 ^ N := by
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 t.pos
  let frequency (σ : Fin (R + 1) → Fin T → Str N) := (unif (Str N)).pr fun x => FollowsTopVoter t fun r t => x ⬝ᵥ σ r t
  have opposite (σ) : agreement (vote N (R + 1) T σ) (σ (Fin.last R) t) = 1 - frequency σ :=
    have flip : ∀ a b : F2, a = b ↔ ¬(a = 1 ↔ sign b = 1) := by decide
    (Law.pr_congr _ fun _ => flip _ _).trans (Law.pr_not _ _)
  calc _ ≤ (unif _).pr fun σ =>
        (1 / 16 / √T) ^ 2 ≤ (frequency σ - (unif (Fin (R + 1) → Str T)).pr (FollowsTopVoter t)) ^ 2 := by
        refine Law.pr_mono _ fun σ weak => (pow_le_pow_left₀ (by positivity) ?_ 2).trans_eq (sq_abs _)
        rw [opposite, not_le, abs_lt] at weak
        have leans := (pr_followsTopVoter R t).1
        rw [show 1 / 8 / √(T : ℝ) = 2 * (1 / 16 / √T) by ring] at leans
        exact le_abs.2 (.inr (by linarith [weak.1]))
    _ ≤ 3 / 2 ^ N / (1 / 16 / √T) ^ 2 := (Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)).trans
        (div_le_div_of_nonneg_right (ex_frequency_sub_sq_le _) (by positivity))
    _ = _ := by
        rw [div_pow _ (√T), Real.sq_sqrt pos.le]
        field_simp
        norm_num

/-! ## Listing the parities toward which a function leans -/

/-- The candidates of `N` runs of the Goldreich–Levin decoder with the coins `ω`, one for each run and each guess. -/
def candidates (ω : Fin N → Str N × (Fin ν → Str N)) (O : Str N → F2) (i : Fin N × F2 × Str ν) : Str N :=
  glDecode O (ω i.1) i.2

/-- Each run finds a correlated parity at least half of the time. -/
theorem pr_not_candidate_le {O : Str N → F2} {s : Str N} {δ : ℝ} (pos : 0 < δ) (correlated : δ ≤ |agreement O s - 1 / 2|)
    (enough : N ≤ 2 * δ ^ 2 * 2 ^ ν) : ((unif _).pr fun ω => s ∉ Set.range (candidates (ν := ν) ω O)) ≤ 1 / 2 ^ N := by
  have once := (pr_not_mem_glDecode_le (ν := ν) pos correlated).trans
    (show _ ≤ (1 / 2 : ℝ) by rw [div_le_iff₀ (by positivity), Fintype.card_fin]; linarith)
  calc _ ≤ (unif (Fin N → Str N × (Fin ν → Str N))).pr fun ω => ∀ a, ¬∃ g, glDecode O (ω a) g = s :=
        Law.pr_mono _ fun ω missed a ⟨g, found⟩ => missed ⟨(a, g), found⟩
    _ ≤ (1 / 2) ^ N := by
        rw [pr_unif_forall fun ω : Str N × (Fin ν → Str N) => ¬∃ g, glDecode O ω g = s, Fintype.card_fin]
        exact pow_le_pow_left₀ (Law.pr_nonneg _ _) once N
    _ = _ := by rw [div_pow, one_pow]

/-- One choice of the coins finds the whole top level, for almost every key. -/
theorem exists_coins (R : ℕ) (enough : 128 * N * T ≤ 2 ^ ν) : ∃ ω,
    ((unif _).pr fun σ => ∃ t, σ (Fin.last R) t ∉ Set.range (candidates (ν := ν) ω (vote N (R + 1) T σ))) ≤
      769 * T ^ 2 / 2 ^ N := by
  classical
  have one (t : Fin T) : ((unif _).ex fun σ => (unif _).pr fun ω =>
      σ (Fin.last R) t ∉ Set.range (candidates (ν := ν) ω (vote N (R + 1) T σ))) ≤ 769 * T / 2 ^ N := by
    have one_le : (1 : ℝ) ≤ T := by exact_mod_cast t.pos
    have pos : (0 : ℝ) < T := by linarith
    have enough : (N : ℝ) ≤ 2 * (1 / 16 / √T) ^ 2 * 2 ^ ν := by
      rw [div_pow _ (√T), Real.sq_sqrt pos.le, show (2 * ((1 / 16) ^ 2 / T) * 2 ^ ν : ℝ) = 2 ^ ν / 128 / T by ring,
        le_div_iff₀ pos]
      linarith [show (128 * N * T : ℝ) ≤ 2 ^ ν by exact_mod_cast enough]
    calc _ ≤ (unif _).ex fun σ =>
          (if ¬1 / 16 / √T ≤ |agreement (vote N (R + 1) T σ) (σ (Fin.last R) t) - 1 / 2| then 1 else 0) + 1 / 2 ^ N := by
          refine Law.ex_mono _ fun σ => ?_
          split_ifs with correlated
          · exact (pr_not_candidate_le (by positivity) correlated enough).trans_eq (zero_add _).symm
          · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
      _ ≤ 768 * T / 2 ^ N + T / 2 ^ N := by
          rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
          exact add_le_add (pr_uncorrelated_le t) (div_le_div_of_nonneg_right one_le (by positivity))
      _ = _ := by ring
  obtain ⟨ω, best⟩ := (unif (Fin N → Str N × (Fin ν → Str N))).exists_le_ex fun ω =>
    (unif _).pr fun σ => ∃ t, σ (Fin.last R) t ∉ Set.range (candidates ω (vote N (R + 1) T σ))
  refine ⟨ω, best.trans ((Law.ex_comm _ _ _).trans_le ((Law.ex_mono _ fun σ => Law.pr_exists_le _ _).trans ?_))⟩
  rw [Law.ex_sum]
  refine (sum_le_sum fun t _ => one t).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Each bit of each candidate is the majority of `2 ^ ν` answers, some of them negated. -/
theorem hasOracleCirc_candidates (ω : Fin N → Str N × (Fin ν → Str N)) :
    HasOracleCirc (fun O (_ : Unit) => candidates ω O) (N * (2 * 2 ^ ν) * (N * (2 ^ ν + (2 ^ ν + 2) ^ 3 + 2 ^ ν))) := by
  have bit (point : Str ν → Str N) (flip : Str ν → F2) :
      HasOracleCirc (fun (O : Str N → F2) (_ : Unit) => majority fun c => O (point c) + flip c)
        (2 ^ ν + (2 ^ ν + 2) ^ 3 + 2 ^ ν) := by
    have ask : HasOracleCirc (fun (O : Str N → F2) (_ : Unit) c => O (point c)) _ :=
      .pi fun c => HasOracleCirc.query.comp_proj (IsProj.const (point c))
    have count : HasCirc (fun y : Str ν → F2 => majority fun c => y c + flip c) _ :=
      hasCirc_majority_of (fun c => IsProj.op (· + ·) (IsProj.apply c) (IsProj.const (flip c))) le_rfl
    simpa using count.hasOracleCirc.comp ask
  exact (HasOracleCirc.pi fun i => .pi fun j => bit _ _).mono (by simp)

end ChosenInputs

open ChosenInputs in
theorem top_level_exposed : TopLevelExposed := by
  obtain ⟨c, large⟩ : ∃ c : ℕ, 769 ≤ c := ⟨_, le_rfl⟩
  refine ⟨c, fun N R T => ?_⟩
  obtain ⟨ν, enough, few⟩ := exists_lt_two_pow_le (Nat.succ_pos (128 * N * T))
  obtain ⟨ω, finds⟩ := exists_coins (N := N) (T := T) (ν := ν) R (by omega)
  obtain ⟨M, hM⟩ : ∃ M, N + T + 2 = M := ⟨_, rfl⟩
  obtain ⟨two, hN, hT⟩ : 2 ≤ M ∧ N ≤ M ∧ T ≤ M := by omega
  have points : 2 ^ ν ≤ M ^ 11 := few.trans (show 2 * (128 * N * T + 1) ≤ _ by monomial_bound two)
  have room : M ^ 60 ≤ (N + T + 2) ^ c := hM ▸ Nat.pow_le_pow_right (by omega) (by omega)
  -- The candidates are padded with zeros to the stated length.
  obtain ⟨place⟩ : Nonempty (Fin N × F2 × Str ν ↪ Fin ((N + T + 2) ^ c)) :=
    Function.Embedding.nonempty_of_card_le <| by
      simpa using le_trans (show N * (2 * 2 ^ ν) ≤ M ^ 60 by monomial_bound two) room
  refine ⟨fun O => Function.extend place (candidates ω O) 0, ?_, ?_⟩
  · exact ((hasOracleCirc_candidates ω).proj (IsProj.extend place IsProj.id (IsProj.const 0))).mono
      (le_trans (by monomial_bound two) room)
  · refine le_trans (Law.pr_mono _ ?_) (finds.trans (by gcongr; exact_mod_cast large))
    exact fun σ ⟨t, missed⟩ => ⟨t, fun ⟨i, found⟩ => missed ⟨place i, (place.injective.extend_apply ..).trans found⟩⟩

end WeightedVote
