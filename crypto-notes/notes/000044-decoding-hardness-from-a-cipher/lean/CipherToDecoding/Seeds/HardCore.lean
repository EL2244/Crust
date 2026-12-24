import CipherToDecoding.Search.Lists
import Shared.Probability.Distance
import Shared.Probability.Duality.Minimax

/-!
# A hard core for key recovery from few pairs

The first half of Lemma 9.4. If every circuit misses the key with constant probability, then on some dense distribution
of instances and plaintexts it almost never finds it. Otherwise the minimax theorem gives a random circuit that has a
chance nearly everywhere, and many draws of it list the key. We take the distribution among the cases where the pairs
determine the key, so that the ciphertexts have nearly `n` bits of entropy.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Cryptography

variable {E : Cipher} (𝓛 : E.Ensemble)

/-- An instance with `n / 4` plaintexts. -/
abbrev Sample (E : Cipher) : Type := E.Instance × (Fin (E.n / 4) → Block E.n)

/-- An instance from the ensemble, with uniform plaintexts. -/
abbrev samples : Law (Sample E) := 𝓛.instances.prod (unif _)

/-- The matrices and the plaintexts. -/
abbrev Inputs (E : Cipher) : Type := (Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × (Fin (E.n / 4) → Block E.n)

/-- All the bits of the ciphertexts. -/
abbrev Outputs (E : Cipher) : Type := Fin (E.n / 4) × ZMod E.n → F2

/-- What the attacker sees apart from the ciphertexts. -/
def Sample.inputs (x : Sample E) : Inputs E := (E.entries x.1.2, x.2)

/-- The ciphertexts. -/
def Sample.outputs (x : Sample E) : Outputs E := fun p => E.encrypt x.1 (x.2 p.1) p.2

/-- Where the ciphertexts determine the key, they are as hard to guess as the key. -/
theorem pr_guess_outputs_le (g : Inputs E → Outputs E) :
    ((samples 𝓛).pr fun x => ¬Ambiguous x.1 x.2 ∧ g (Sample.inputs x) = Sample.outputs x) ≤ 1 / 2 ^ E.n := by
  rw [Law.pr_prod']
  refine Law.ex_le_const _ fun P => ?_
  rw [Cipher.Ensemble.instances, Law.pr_prod']
  refine Law.ex_le_const _ fun L => ?_
  by_cases some : ∃ K, g (E.entries L, P) = Sample.outputs ((K, L), P)
  · obtain ⟨K, hK⟩ := some
    refine (Law.pr_mono _ (E' := (· = K)) fun K' h => by_contra fun ne => h.1 ⟨K, Ne.symm ne, fun i => ?_⟩).trans
      (by simp [pr_unif_eq])
    exact funext fun a => congrFun (hK.symm.trans h.2) (i, a)
  · exact (Law.pr_eq_zero _ fun K h => some ⟨K, h.2⟩).trans_le (by positivity)

/-- Some `S * C` draws of a random candidate include a good one for nearly every `x` on which one draw has a chance
above `1 / S`. -/
theorem exists_list_of_chance {Ω A : Type} (μ : Law Ω) (ρ : Law A) (good : A → Ω → Prop) {S C : ℕ} (hS : 0 < S)
    (hC : 0 < C) : ∃ F : Fin (S * C) → A, (∀ r, F r ∈ ρ.support) ∧
      (μ.pr fun x => ∀ r, ¬good (F r) x) ≤ 1 / C + μ.pr fun x => ρ.pr (good · x) ≤ 1 / S := by
  have hC : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨F, hF, best⟩ := (ρ.iid (Fin (S * C))).exists_mem_le_ex fun F => μ.pr fun x => ∀ r, ¬good (F r) x
  rw [← Law.pr_prod _ _ fun p : (Fin (S * C) → A) × Ω => ∀ r, ¬good (p.1 r) p.2, Law.pr_prod'] at best
  refine ⟨F, Law.mem_support_pi.1 hF,
    best.trans (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun x chance => ?_)⟩
  have chance := (div_lt_iff₀' (by exact_mod_cast hS)).1 (not_le.1 chance)
  dsimp only
  rw [ρ.pr_iid_forall fun a => ¬good a x, Law.pr_not, Fintype.card_fin]
  refine (Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans ?_
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le hC (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith [mul_le_mul_of_nonneg_left chance.le hC.le]

/-- **The hard core.** Under some distribution of instances and plaintexts, circuits of size `S` find the key with
probability at most `1 / S`, and the ciphertexts have nearly `n` bits of entropy. -/
theorem exists_hard_core {c B C S : ℕ} {δ : ℝ} (bounded : E.Bounded c)
    (hard : Unpredictable (E.keyRecovery 𝓛.matrices (E.n / 4)) B (1 - δ)) (hC : 0 < C) (hS : 0 < S)
    (size : S * C * (2 * S + checkSize c E.n) ≤ B) (errors : 2 / C + 2 * ambiguity E.n < δ)
    (half : ambiguity E.n ≤ 1 / 2) :
    ∃ μ : Law (Sample E), Unpredictable (μ.map fun x => (view x.1 x.2, x.1.1)) S (1 / S) ∧
      ∀ g : Inputs E → Outputs E, (μ.pr fun x => g x.inputs = x.outputs) ≤ 2 * C / 2 ^ E.n := by
  classical
  have one_le : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have rare := pr_ambiguous_le 𝓛
  have likely : 1 / 2 ≤ (samples 𝓛).pr fun x => ¬Ambiguous x.1 x.2 := by rw [Law.pr_not]; linarith
  rcases minimax_dense ((samples 𝓛).cond fun x => ¬Ambiguous x.1 x.2) (δ := 1 / C) (by positivity)
    ((div_le_one (by linarith)).2 one_le) (fun F : E.View (E.n / 4) → Block E.n => HasCirc F S)
    (fun x F => if F (view x.1 x.2) = x.1.1 then 1 else 0) (1 / S) with ⟨μ, dense, secure⟩ | ⟨ρ, circ, wins⟩
  · refine ⟨μ, fun F hF => by rw [Law.pr_map, Law.pr_eq]; exact secure F hF, fun g => ?_⟩
    have below : 1 / C * (μ.pr fun x => g x.inputs = x.outputs) ≤ 1 / 2 ^ E.n / (1 / 2) := by
      refine le_trans ?_ (div_le_div₀ (by positivity) (pr_guess_outputs_le 𝓛 g) one_half_pos likely)
      rw [← Law.pr_cond (one_half_pos.trans_le likely), Law.pr_eq_sum, Law.pr_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => dense x
    rw [← le_div_iff₀' (by positivity)] at below
    exact below.trans_eq (by field_simp)
  -- otherwise a random circuit has a chance nearly everywhere, and a short list contains the key too often
  simp only [← Law.pr_eq] at wins
  have hopeless := (close_cond (samples 𝓛) fun x => ¬Ambiguous x.1 x.2).pr_le
    fun x => (ρ.pr fun F => F (view x.1 x.2) = x.1.1) ≤ 1 / S
  simp only [not_not] at hopeless
  obtain ⟨F, hF, missed⟩ := exists_list_of_chance (samples 𝓛) ρ (fun F x => F (view x.1 x.2) = x.1.1) hS hC
  have listed := pr_list_le 𝓛 bounded hard le_rfl le_rfl (fun r => circ _ (hF r)) (by rwa [Fintype.card_fin])
  rw [keyRecovery_eq, Law.pr_map] at listed
  simp only [← not_exists, Law.pr_not] at missed
  dsimp only at listed
  linarith [div_eq_mul_one_div (2 : ℝ) C]

end CipherToDecoding.Search
