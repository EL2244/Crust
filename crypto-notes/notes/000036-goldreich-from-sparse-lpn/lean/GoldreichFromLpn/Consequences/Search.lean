import GoldreichFromLpn.Checks.Hardness
import SparseSearchToDecision.Statements

/-! # From the search problem to the decision problem

This file restates Theorem 3.2 of the paper on search and decision (note 000035) in our terms. That paper rounds the number of samples
down, and we round it up, so we drop a few samples on the way in and on the way out. -/

namespace GoldreichFromLpn
open Complexity Cryptography Filter Shared
open SparseSearchToDecision (SparseLpnTheorem SearchHard NoiseRate hypergraphs recoveryProb deterministic IsKey)

variable {k : ℕ} {σ σ' : ℝ}

theorem recoveryProb_eq {n m : ℕ} [NeZero n] (η : ℝ) (A : Samples n m k → Str n) :
    recoveryProb (distinctTuples n m k) η (deterministic A) =
      (unif (Str n)).ex fun x => (lpnSamples k m η x).pr fun w => IsKey k x (A w) := by
  simp only [recoveryProb, plantedLocal_noisyXor, incidence_mulVec, Law.ex_bind]
  exact Law.ex_comm ..

theorem SparseLpnSearchHard.searchHard {η : ℕ → ℝ} (h : SparseLpnSearchHard k (fun n => ⌈(n : ℝ) ^ σ⌉₊) η) :
    SearchHard (hypergraphs k σ) η := fun c => (h c).mono fun n hard _ A circuit => by
  have le := Nat.floor_le_ceil ((n : ℝ) ^ σ)
  refine (recoveryProb_eq (η n) A).trans_le (le_of_eq_of_le (Law.ex_congr _ fun x => ?_)
    (hard _ (circuit.comp_proj (isProj_firstSamples le))))
  exact congrArg (Law.pr · fun w => IsKey k x (A w)) (lpnSamples_first le x).symm

/-- If the key is hard to find from `n ^ σ` samples, then the decision problem is hard with any smaller exponent. -/
theorem SparseLpnSearchHard.decision {δ : ℝ}
    (hard : SparseLpnSearchHard k (fun n => ⌈(n : ℝ) ^ σ⌉₊) fun n => (n : ℝ) ^ (-δ)) (terms : σ < k / 2) (hδ : 0 < δ)
    (searchToDecision : SparseLpnTheorem) (stretch : 1 < σ') (fewer : σ' < σ) :
    SparseLpnHard k (fun n => ⌈(n : ℝ) ^ σ'⌉₊) (fun n => (n : ℝ) ^ (-δ)) fun _ => 1 / 2 := by
  obtain ⟨τ, above, below⟩ := exists_between fewer
  obtain ⟨γ, hγ, rfl⟩ := exists_pos_add_of_lt' below
  obtain ⟨C, reduction⟩ := searchToDecision k τ γ (by linarith) (by linarith) hγ
  have rate : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-γ / 3) ≤ 1 - 2 * (n : ℝ) ^ (-δ) := by growth
  have looks := (reduction _ (rate.mono fun n h => ⟨by positivity, h⟩) hard.searchHard).1
  have large : ∀ᶠ n : ℕ in atTop, ⌈(n : ℝ) ^ σ'⌉₊ ≤ ⌊(n : ℝ) ^ τ⌋₊ ∧ C * (n : ℝ) ^ (2 * τ - k) ≤ 1 / 2 := by growth
  intro c
  filter_upwards [looks c, large] with n looks ⟨samples, advantage⟩ _
  exact (fewer_samples samples (lpn_iff_plantedLocal.2 looks)).mono le_rfl advantage

theorem SearchAssumption.decision (h : SearchAssumption σ) (searchToDecision : SparseLpnTheorem) (stretch : 1 < σ')
    (fewer : σ' < σ) : SparseLpnAssumption σ' :=
  let ⟨k, terms, δ, hδ, hard⟩ := h
  ⟨k, by exact_mod_cast (by linarith : (2 : ℝ) < k), δ, hδ, 1 / 2, one_half_lt_one,
    hard.decision terms hδ searchToDecision stretch fewer⟩

end GoldreichFromLpn
