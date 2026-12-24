import BlockCiphers.ShortWitnesses.Summation.MixturesOfPlantedMatrices
import BlockCiphers.ShortWitnesses.Summation.PartialSumsOfPolynomials

/-! The step that removes ρ variables from a sum is iterated until so few remain that a small circuit computes the
sum. A solver of the hint problem (`Solves`) then applies and is carried backwards along the iteration, with an
additive loss in size and error at each step (`Steps.iterate`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

/-- For each instance with sides k, at most n coordinates and size T, each two-sided coordinate is found. -/
def Solves (k : Sides) (lam n T S : ℕ) (η : ℝ) : Prop :=
  ∀ c : Coord, c.HasSides k → ∀ (D : Str) (g : D → (c.X → F2) → c.X → Key lam),
    HasCirc (fun p : D × _ => g p.1 p.2) T → len D ≤ T → Fintype.card c.X ≤ n → ∀ a, ¬c.one a → c.Finds g (· a) S η

/-- The queries are replaced by a circuit for P. -/
theorem Frame.Small.hasCirc {lam n B T T' : ℕ} {Pt K : Str} {F : Frame lam Pt K} (h : F.Small n B T) {P : Pt → K}
    (hP : HasCirc P T') : HasCirc (fun p : F.D × _ => F.g P p.1 p.2) (T + B * T') := by
  have answers : HasCirc (fun (p : F.D × (F.X.X → F2)) q => P (F.Q.point p.2 q)) (Fintype.card F.Q.Q * T') :=
    .pi_const fun q => hP.comp_proj ((F.Q.isProj_point q).comp IsProj.id.snd)
  have := h.circ.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk ((IsProj.id.snd.hasCirc (s := 0)).prodMk answers))
  exact this.mono (by simpa using Nat.mul_le_mul_right T' h.card_Q)

/-- After N steps, the circuit sums over the last r variables. When N ≥ 1, the bits of the answers are found. -/
theorem Steps.iterate {k : Sides} {lam s M h ρ y c g r n₁ T₁ T₀ S w : ℕ} {ε η : ℝ} (step : Steps k lam s ε M h ρ y c g)
    (hε : 0 ≤ ε) (solves : Solves k lam n₁ T₁ S η) (hw : (n₁ + y) ^ c ≤ w) (hM : w ≤ M) (hr : 2 ^ r ≤ y)
    (K : BinField h) (N : ℕ) : ∀ v, v = N * ρ + r → ∀ (σ : Type) [Fintype σ], Fintype.card σ + v ≤ y →
    ∀ P : (σ ⊕ Fin v → K) → K, DegLT P (2 ^ h) → HasCirc P T₀ →
    ∀ (F : Frame lam (K.pts σ) K.str) (n B T : ℕ), F.Small n B T → F.X.HasSides k → (∀ i ≤ N, g ^ i * B ≤ y) →
      n + N * y ^ c ≤ n₁ → T + N * w + y * (y * (T₀ + h)) ≤ T₁ → S + N * w ≤ s →
      ∀ o : F.X.X ⊕ F.Q.Q × Idx K, o.elim (fun a => ¬F.X.one a) (fun _ => 1 ≤ N) →
        F.X.Finds (F.g (sumOut K v P)) (F.ext (sumOut K v P) · o) (S + N * w) (η + N * w * ε) := by
  induction N with
  | zero =>
    rintro v rfl σ _ - P - circ F n B T small sides hB hn hT - (a | q) ho
    · have cost : B * (2 ^ (0 * ρ + r) * (T₀ + h)) ≤ y * (y * (T₀ + h)) :=
        Nat.mul_le_mul (by simpa using hB 0 le_rfl) (Nat.mul_le_mul_right _ (by simpa using hr))
      have := solves F.X sides F.D _ ((small.hasCirc (hasCirc_sumOut circ)).mono (by omega))
        (small.len_D.trans (by omega)) (small.card_X.trans (by omega)) a ho
      exact this.mono (by omega) (by simp)
    · exact absurd ho (by simp)
  | succ N ih =>
    intro v hv σ _ hσ P deg circ F n B T small sides hB hn hT hS o ho
    obtain rfl : v = ρ + (N * ρ + r) := by rw [hv, Nat.succ_mul]; omega
    rw [Nat.succ_mul] at hn hT hS
    have cost : (n + y) ^ c ≤ w :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.le_add_right _ _).trans hn) _) c).trans hw
    obtain ⟨F', ι, small', sides', two, transfer⟩ := step K σ (by omega) _ deg.regroup.sumOut
      F n B T _ small sides (by simpa using hB 0 (Nat.zero_le _)) rfl (cost.trans hM)
    have found := ih _ rfl (σ ⊕ Fin ρ) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) _ deg.regroup
      (circ.comp_proj isProj_regroup) F' _ _ _ small' sides'
      (fun i hi => by rw [← mul_assoc, ← pow_succ]; exact hB _ (by omega)) (by omega) (by omega) (by omega)
      (.inl (ι o)) (two o (by cases o; exacts [ho, trivial]))
    rw [sumOut_add]
    refine (transfer o _ _ (by omega) found).mono (by rw [Nat.succ_mul]; omega) ?_
    have : (((n + y) ^ c : ℕ) : ℝ) * ε ≤ w * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cost) hε
    rw [Nat.cast_succ]
    linarith

end Pke.Kdm
