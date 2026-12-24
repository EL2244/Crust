import OneQuantumParty.Decoys.Entropy

/-!
# The entropy of states of low rank

A state of rank at most `D` has entropy at most ln D. So a small part of low rank adds little entropy, whatever it is.
This gives a bound on the entropy that one step adds, in terms of ranks and not of the number of outcomes (Lemma 8.5).
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Matrix Shared.Quantum
open scoped ComplexOrder
variable {Z α : Type} [Fintype Z] [DecidableEq Z] {ρ τ : Op Z} {D T : ℝ}

theorem entropy_le_log_rank (hρ : ρ.PosSemidef) (rank : (ρ.rank : ℝ) ≤ D) (hD : 1 ≤ D) :
    entropy ρ ≤ ρ.trace.re * Real.log D := by
  by_cases zero : ρ.trace.re = 0
  · simp [eq_zero_of_re_trace hρ zero, entropy]
  have state : IsDensity (normalized ρ) := isDensity_normalize hρ zero
  have support := vonNeumannEntropy_le_logb_card_support state (univ.filter (state.isHermitian.eigenvalues · ≠ 0))
    (by simp)
  have card : ((univ.filter (state.isHermitian.eigenvalues · ≠ 0)).card : ℝ) ≤ D := by
    rw [← Fintype.card_subtype, ← state.isHermitian.rank_eq_card_non_zero_eigs]
    refine le_trans (Nat.cast_le.2 ?_) rank
    rw [normalized, ← Matrix.one_mul ρ, ← Matrix.smul_mul, Matrix.one_mul]
    exact rank_mul_le_right _ _
  rw [entropy_eq_trace_mul hρ zero]
  refine mul_le_mul_of_nonneg_left ?_ (re_trace_nonneg hρ)
  refine (mul_le_mul_of_nonneg_left support (Real.log_nonneg one_le_two)).trans ?_
  rw [mul_comm, Real.logb_mul_log one_lt_two]
  generalize (univ.filter (state.isHermitian.eigenvalues · ≠ 0)).card = m at card
  rcases m.eq_zero_or_pos with rfl | pos
  · simpa using Real.log_nonneg hD
  · exact Real.log_le_log (Nat.cast_pos.2 pos) card

/-- A mixture has at most the entropy of its parts and of the choice between them, which Gibbs' inequality bounds. -/
theorem entropy_add_le (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) (hT : 0 < T) :
    entropy (ρ + τ) ≤ entropy ρ + entropy τ + τ.trace.re * Real.log T + (ρ + τ).trace.re / T := by
  rcases (re_trace_nonneg (hρ.add hτ)).eq_or_lt with zero | pos
  · have := re_trace_nonneg hρ
    have := re_trace_nonneg hτ
    rw [trace_add, Complex.add_re] at zero
    simp [eq_zero_of_re_trace hρ (by linarith), eq_zero_of_re_trace hτ (by linarith), entropy]
  have mixing := mul_le_mul_of_nonneg_left
    (vonNeumannEntropy_sum_le (ρ := ![ρ, τ]) (Fin.forall_fin_two.2 ⟨hρ, hτ⟩)) (Real.log_nonneg one_le_two)
  have gibbs := Dominated.gibbs (p := ![ρ.trace.re, τ.trace.re]) (q := ![(ρ + τ).trace.re, (ρ + τ).trace.re / T])
    ⟨Fin.forall_fin_two.2 ⟨re_trace_nonneg hρ, re_trace_nonneg hτ⟩,
      Fin.forall_fin_two.2 ⟨pos.le, (div_pos pos hT).le⟩,
      Fin.forall_fin_two.2 ⟨fun zero => absurd zero pos.ne', fun zero => absurd zero (div_pos pos hT).ne'⟩⟩
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, Real.log_div pos.ne' hT.ne'] at mixing gibbs
  simp only [entropy]
  simp only [trace_add, Complex.add_re] at gibbs ⊢
  linarith

/-- A small part of low rank adds little entropy. -/
theorem entropy_add_le_of_rank (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) (rank : (τ.rank : ℝ) ≤ D) (hD : 1 ≤ D)
    (hT : 0 < T) : entropy (ρ + τ) ≤ entropy ρ + τ.trace.re * Real.log (T * D) + (ρ + τ).trace.re / T := by
  rw [Real.log_mul hT.ne' (one_pos.trans_le hD).ne']
  linarith [entropy_add_le hρ hτ hT, entropy_le_log_rank hτ rank hD]

theorem conj_add_conj_compl {P : Op Z} (hP : Pᴴ * P = P) : Pᴴ * P + (1 - P)ᴴ * (1 - P) = 1 := by
  have hermitian : Pᴴ = P := by rw [← hP, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP, hermitian]
  simp

theorem trace_conj_add {P : Op Z} (hP : Pᴴ * P = P) (ρ : Op Z) :
    (P * ρ * Pᴴ).trace.re + ((1 - P) * ρ * (1 - P)ᴴ).trace.re = ρ.trace.re := by
  rw [trace_mul_cycle, trace_mul_cycle (1 - P), ← Complex.add_re, ← trace_add, ← Matrix.add_mul,
    conj_add_conj_compl hP, Matrix.one_mul]

/-- A state of low rank that lies mostly in the range of a projection has about the entropy of that part. -/
theorem entropy_le_conj {P : Op Z} (hP : Pᴴ * P = P) (hρ : ρ.PosSemidef) (rank : (ρ.rank : ℝ) ≤ D) (hD : 1 ≤ D)
    (hT : 0 < T) :
    entropy ρ ≤ entropy (P * ρ * Pᴴ) + ((1 - P) * ρ * (1 - P)ᴴ).trace.re * Real.log (T * D) + ρ.trace.re / T := by
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose hρ
  have conj (K : Op Z) : K * (B * Bᴴ) * Kᴴ = K * B * (K * B)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  have split : (P * B)ᴴ * (P * B) + ((1 - P) * B)ᴴ * ((1 - P) * B) = Bᴴ * B := by
    have := congrArg (Bᴴ * · * B) (conj_add_conj_compl hP)
    simpa only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one] using this
  have := entropy_add_le_of_rank (posSemidef_conjTranspose_mul_self (P * B))
    (posSemidef_conjTranspose_mul_self ((1 - P) * B)) (D := D) (le_trans (Nat.cast_le.2 (by
      rw [rank_conjTranspose_mul_self, rank_self_mul_conjTranspose]
      exact rank_mul_le_right _ _)) rank) hD hT
  rwa [split, ← entropy_mul_conjTranspose, ← entropy_mul_conjTranspose, trace_mul_comm, trace_mul_comm Bᴴ, ← conj,
    ← conj] at this

/-- The projection onto the range of a Hermitian operator is that operator times its pseudoinverse. -/
theorem exists_range_projection (h : ρ.IsHermitian) : ∃ P A : Op Z, Pᴴ * P = P ∧ P * ρ = ρ ∧ P = ρ * A := by
  refine ⟨_, cfc (fun x : ℝ => x⁻¹) ρ, ?_, ?_, rfl⟩
  · rw [h.self_mul_cfc, ← star_eq_conjTranspose, (cfc_predicate _ _ : IsSelfAdjoint (cfc _ ρ)).star_eq, ← h.cfc_mul]
    exact _root_.cfc_congr fun x _ => by by_cases e : x = 0 <;> simp [e]
  · rw [h.self_mul_cfc, h.cfc_mul_self]
    exact (_root_.cfc_congr fun x _ => by by_cases e : x = 0 <;> simp [e]).trans h.cfc_id

/-- **Lemma 8.5.** Let a step lead from `ρ` to the random state `σ a`, and let all these states have rank at most `D`. If
on average nothing is lost in the range of the projection `E`, then the entropy rises by little more than ln D times the
weight of `ρ` outside that range. -/
theorem ex_entropy_le_of_rank {E : Op Z} (hE : Eᴴ * E = E) (hρ : ρ.PosSemidef) (rank : (ρ.rank : ℝ) ≤ D) (μ : Law α)
    {σ : α → Op Z} (hσ : ∀ a, (σ a).PosSemidef) (ranks : ∀ a, ((σ a).rank : ℝ) ≤ D)
    (trace : (averageState μ σ).trace.re = ρ.trace.re)
    (above : (E * averageState μ σ * Eᴴ - E * ρ * Eᴴ).PosSemidef) (hD : 1 ≤ D) (hT : 0 < T) :
    (μ.ex fun a => entropy (σ a)) ≤
      entropy ρ + ((1 - E) * ρ * (1 - E)ᴴ).trace.re * Real.log (T * D) + 2 * ρ.trace.re / T := by
  have kept : (E * ρ * Eᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same E
  obtain ⟨P, A, hP, fixes, range⟩ := exists_range_projection kept.1
  have hermitian {P : Op Z} (hP : Pᴴ * P = P) : Pᴴ = P := by rw [← hP, conjTranspose_mul, conjTranspose_conjTranspose]
  have inside : P * E = P := by
    have : Eᴴ * P = P := by
      conv_lhs => rw [range]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, ← range]
    simpa [hermitian hP] using congrArg conjTranspose this
  set mean := averageState μ σ
  let extra := P * (E * mean * Eᴴ - E * ρ * Eᴴ) * Pᴴ
  have split : P * mean * Pᴴ = E * ρ * Eᴴ + extra := by
    have fixes' : E * ρ * Eᴴ * Pᴴ = E * ρ * Eᴴ := by
      simpa only [conjTranspose_mul _ (E * ρ * Eᴴ), kept.1.eq] using congrArg conjTranspose fixes
    simp only [extra, Matrix.mul_sub, Matrix.sub_mul, fixes, fixes']
    rw [add_sub_cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inside, Matrix.mul_assoc _ Eᴴ, ← conjTranspose_mul,
      inside]
  have small : (extra.rank : ℝ) ≤ D := le_trans (Nat.cast_le.2 <| (rank_mul_le_left _ _).trans <|
    (rank_mul_le_left _ _).trans <| range ▸ (rank_mul_le_left _ _).trans <| (rank_mul_le_left _ _).trans
      (rank_mul_le_right _ _)) rank
  have average (K : Op Z) : K * mean * Kᴴ = averageState μ fun a => K * σ a * Kᴴ :=
    (hasKraus_conj K).map_averageState μ σ
  have traces (K : Op Z) : (μ.ex fun a => (K * σ a * Kᴴ).trace.re) = (K * mean * Kᴴ).trace.re := by
    simpa only [expectation_one_left, ← average] using (expectation_averageState 1 μ fun a => K * σ a * Kᴴ).symm
  have first := μ.ex_mono fun a => entropy_le_conj hP (hσ a) (ranks a) hD hT
  have total : (μ.ex fun a => (σ a).trace.re) = ρ.trace.re := by
    simpa only [expectation_one_left, ← trace] using (expectation_averageState 1 μ σ).symm
  rw [Law.ex_add, Law.ex_add, Law.ex_mul_const, Law.ex_div_const, traces, total] at first
  have concave := holevo_nonneg μ fun a => (hσ a).mul_mul_conjTranspose_same P
  rw [holevo, ← average, split] at concave
  have second := entropy_add_le_of_rank kept (above.mul_mul_conjTranspose_same P) small hD hT
  have measured := sum_entropy_conj_le (K := ![E, 1 - E]) (by simpa using conj_add_conj_compl hE) hρ
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one] at measured
  have rest := entropy_nonneg (hρ.mul_mul_conjTranspose_same (1 - E))
  have hmean : mean.PosSemidef := posSemidef_sum _ fun a _ => (hσ a).smul (μ.mass_nonneg a)
  have partsP := trace_conj_add hP mean
  have partsE := trace_conj_add hE ρ
  have outside := re_trace_nonneg (hmean.mul_mul_conjTranspose_same (1 - P))
  have within : (E * ρ * Eᴴ + extra).trace.re / T ≤ ρ.trace.re / T := by
    rw [← split]
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  rw [split, trace_add, Complex.add_re] at partsP
  have : ((1 - E) * ρ * (1 - E)ᴴ).trace.re = ((1 - P) * mean * (1 - P)ᴴ).trace.re + extra.trace.re := by linarith
  rw [this, add_mul, mul_div_assoc]
  linarith

end OneQuantumParty.Decoys
