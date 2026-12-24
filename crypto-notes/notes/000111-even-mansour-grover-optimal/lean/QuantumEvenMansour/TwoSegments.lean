import QuantumEvenMansour.TwoSegments.Worlds

/-! # The hybrid argument for two segments

We run the attacker in the ideal world and then apply Γ, which makes the lie true. Since Γ commutes with the attacker's own
operations and almost commutes with its queries, the result is close to the run in the real world. Since Γ preserves
lengths, the attacker accepts about as often in both. -/

namespace QuantumEvenMansour
open Equiv Finset Matrix Majority
open scoped BigOperators
variable {X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] {ℓ : ℕ}

/-- After `t` queries, some member of the approximation is close to the ideal state, and its image under Γ is close to the
real state. -/
theorem Approximation.follows {k : Key → Bool → ℕ → X} {R : Finset (Fin ℓ)} {s q t : ℕ} {ε γ : ℝ}
    (approx : Approximation k R s q ε γ) (odd : #R = 2 * s + 1) (hε : 0 ≤ ε) (E : Key → Perm X) {ι : Type} [Fintype ι]
    {ψ : (Bool × Fin ℓ → Perm X) → ι → ℝ} (run : Computable t ψ) (within : t ≤ q) :
    ∃ f, approx.Mem t f ∧ √(𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X, sqLen (f K P - ψ P)) ≤ t * ε ∧
      realDistance E (inReal k ψ) (madeTrue k R f) ≤ t * (ε + 5 * √γ) := by
  have odd' : #R % 2 = 1 := by omega
  have nonneg (ω : Sample Key ℓ X) := density_nonneg (E ω.1) ω.2.2
  induction run with
  | start t v hv =>
    refine ⟨fun _ _ => v, approx.start t v hv, by simpa using mul_nonneg t.cast_nonneg hε, ?_⟩
    rw [madeTrue_const odd']
    exact (distance_self _).trans_le (by positivity)
  | map M hM _ ih =>
    obtain ⟨f, mem, ideal, real⟩ := ih within
    refine ⟨_, approx.map M hM mem, le_trans ?_ ideal, le_trans ?_ real⟩
    · exact Real.sqrt_le_sqrt <| expect_le_expect fun K _ => expect_le_expect fun P _ => by rw [← mulVec_sub]; exact hM _
    · rw [madeTrue_mulVec fun _ => M]
      exact distance_mulVec_le nonneg (fun _ => hM) _ _
  | @query t ι _ ψ x φ hφ _ ih =>
    obtain ⟨f, mem, ideal, real⟩ := ih (by omega)
    obtain ⟨f', mem', close⟩ := approx.query x φ within hφ mem
    obtain ⟨p, total, small⟩ := approx.influence x within mem
    refine ⟨f', mem', ?_, ?_⟩
    · have old : √(𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X,
          sqLen (QuantumEvenMansour.query x φ (f K) P - QuantumEvenMansour.query x φ ψ P)) ≤ t * ε :=
        ideal.trans' <| Real.sqrt_le_sqrt <| expect_le_expect fun K _ => expect_le_expect fun P _ =>
          (congrArg sqLen (funext fun _ => (mul_sub _ _ _).symm)).trans_le
            (sqLen_mul_le (fun i => hφ i (answer P (x i))) (f K P - ψ P))
      have triangle := sqrt_expect_expect_sqLen_add_le (fun K P => f' K P - QuantumEvenMansour.query x φ (f K) P)
        fun K P => QuantumEvenMansour.query x φ (f K) P - QuantumEvenMansour.query x φ ψ P
      simp only [sub_add_sub_cancel] at triangle
      push_cast
      linarith
    · have old := (distance_mul_le nonneg (fun ω i => hφ i (answer (allRounds (k ω.1) ω.2.2) (x i))) _ _).trans real
      have commutes := realDistance_query_le (E := E) odd hφ total small
      have replace : realDistance E (madeTrue k R fun K => QuantumEvenMansour.query x φ (f K)) (madeTrue k R f') ≤ ε := by
        rw [realDistance_madeTrue odd']
        simpa only [sqLen_sub_comm (f' _ _)] using close
      refine ((realDistance_triangle _ _ _).trans
        (add_le_add ((realDistance_triangle _ _ _).trans (add_le_add old commutes)) replace)).trans_eq ?_
      push_cast
      ring

/-- **Proposition 8.4.** -/
theorem Approximation.secure {k : Key → Bool → ℕ → X} {R : Finset (Fin ℓ)} {s q : ℕ} {ε γ : ℝ}
    (approx : Approximation k R s q ε γ) (odd : #R = 2 * s + 1) (hε : 0 ≤ ε) :
    TwoSegmentsSecure k ℓ q (q * (2 * ε + 5 * √γ)) := by
  intro E ι κ _ _ ψ M run hM
  have odd' : #R % 2 = 1 := by omega
  obtain ⟨f, -, ideal, real⟩ := approx.follows odd hε E run le_rfl
  have close : realDistance E (inReal k ψ) (madeTrue k R fun _ => ψ) ≤ q * (2 * ε + 5 * √γ) := by
    have triangle := realDistance_triangle (E := E) (inReal k ψ) (madeTrue k R f) (madeTrue k R fun _ => ψ)
    rw [realDistance_madeTrue odd'] at triangle
    linarith
  have accepted : realDistance E (fun ω => inReal k (fun P => M ω.1 *ᵥ ψ P) ω) (madeTrue k R fun K P => M K *ᵥ ψ P) ≤
      q * (2 * ε + 5 * √γ) := by
    rw [madeTrue_mulVec M fun _ => ψ]
    exact (distance_mulVec_le (fun _ => density_nonneg _ _) (fun ω : Sample Key ℓ X => hM ω.1) _ _).trans close
  have triangle := realDistance_triangle (E := E) (fun ω => inReal k (fun P => M ω.1 *ᵥ ψ P) ω)
    (madeTrue k R fun K P => M K *ᵥ ψ P) (madeTrue k R fun _ _ => 0)
  rw [realDistance_madeTrue odd', madeTrue_const odd', realDistance_zero fun K P => M K *ᵥ ψ P] at triangle
  simp only [sub_zero] at triangle
  linarith

end QuantumEvenMansour
