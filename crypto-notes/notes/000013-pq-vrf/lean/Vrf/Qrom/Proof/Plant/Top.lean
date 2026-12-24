import Vrf.Qrom.Proof.Plant.Core
import Common.OracleGames.Proof.WholeTop
/-! # The planting lemma from the family bound -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Quantum.Reset
open scoped ENNReal
variable {Ω Z α β : Type} {V : Z → Type}

theorem fixedHost_ne {g g' : Table V} {z : Z} {u : Unit} : fixedHost g z u ≠ fixedHost g' z u ↔ g z ≠ g' z := by
  refine not_congr ⟨fun e => ?_, fun e => by simp only [fixedHost, e]⟩
  have := congrArg PMF.support e
  simpa [fixedHost] using this
theorem still_fixedHost (g : Table V) (a) : Still a (fixedHost g) := fun x _ _ => ⟨g x, rfl⟩
theorem fixed_same {p p' : Prog Z V α} (e : Same p p') (g : Table V) : fixed g p = fixed g p' := by
  rw [fixed_eq_law, fixed_eq_law, e]
theorem table_law (τ : PMF Ω) (tab : Ω → Table V) (p : Prog Z V α) : (Core.table τ tab).law p = τ.bind fun w => fixed (tab w) p := by
  refine congrArg τ.bind (funext fun w => ?_)
  induction p with
  | ret a => exact PMF.pure_map _ _
  | draw p k ih => exact (PMF.map_bind ..).trans (congrArg p.bind (funext ih))
  | ask x k ih => rw [fixed, ← ih, lawWith]; simp only [Core.table, PMF.pure_bind]

/-- Covering bounds a mean over draws by the weighted sum over triples. -/
theorem covered {τ : PMF Ω} {P : Planting Ω α} {win} (c : P.Covers τ win) (μ : Ω → PMF α) (M : Ω → ℝ≥0∞) :
    mean τ (fun w => mean (μ w) (fun y => ind (win w y)) * M w) ≤
      ∑' w, τ w * ∑' i, P.weight w i * (mean (μ (P.altered w i)) (fun y => ind (P.outputs w i y)) * M (P.altered w i)) := by
  calc _ = ∑' w', ∑' y, (τ w' * ind (win w' y)) * (μ w' y * M w') := by
        simp only [Common.mean, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => tsum_congr fun _ => by ring
    _ ≤ ∑' w', ∑' y, (∑' c : Ω × P.ι, τ c.1 * P.weight c.1 c.2 * ind (P.altered c.1 c.2 = w' ∧ P.outputs c.1 c.2 y)) *
        (μ w' y * M w') := by
        refine ENNReal.tsum_le_tsum fun w' => ENNReal.tsum_le_tsum fun y => mul_le_mul_left ?_ _
        by_cases h : win w' y
        · rw [ind_pos h, mul_one]; exact c w' y h
        · simp [ind_neg h]
    _ = ∑' c : Ω × P.ι, ∑' w', ∑' y, τ c.1 * P.weight c.1 c.2 * ind (P.altered c.1 c.2 = w' ∧ P.outputs c.1 c.2 y) *
        (μ w' y * M w') := by
        simp only [← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm (α := Ω × P.ι)]
        exact tsum_congr fun w' => ENNReal.tsum_comm
    _ = _ := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun w => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [tsum_eq_single (P.altered w i) fun w' h => by simp [ind_and, ind_neg h.symm]]
        simp only [Common.mean, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, true_and]
        exact tsum_congr fun _ => by ring

theorem plantFrom : PlantFrom := by
  intro Ω Z α V τ tab P win S t ψ o j q d h ε ε' h0 h0' c cov off keep load heap
  refine root_counts h0 h0' fun lam hl => (covered cov _ _).trans ?_
  have each (w) := family_form (a := all) (H₀ := fixedHost (tab w)) (H := fun i => fixedHost (tab (P.altered w i)))
    (w := P.weight w) (ε := ⨆ z, P.load tab w z) (still_fixedHost _ _) (fun z u => by
      simp only [fixedHost_ne]
      cases e : o z
      · exact (off w z (by simp [e])).le.trans zero_le
      · rw [Bool.toNat_true, Nat.cast_one, one_mul]; exact le_iSup (P.load tab w) z) c (φ := fun i y => ind (P.outputs w i y.1)) (ε' := ⨆ y, P.heap w y)
    (fun _ _ => ind_le_one _) (fun y => le_iSup (P.heap w) y.1) (ψ w) () hl
  have one (w) : ∑' i, P.weight w i * (mean (fixed (tab (P.altered w i)) (t.shadow (ψ (P.altered w i))))
      (fun y => ind (P.outputs w i y)) * .ofReal (mass (ψ (P.altered w i)))) ≤ _ :=
    (wsum_le fun i hi => le_of_eq (by
      rw [keep w i hi, Common.mean, fixed_mean]
      exact formed _ _ _ _ _ t _ _ q d h _ _ _ _ _ c fun f s u => law_reads (still_fixedHost _ all) u s)).trans (each w)
  refine (wsum_le fun w _ => one w).trans ?_
  simp only [wsum_add, wsum_mul, add_mul, mul_assoc (h : ℝ≥0∞)]
  unfold Common.mean at load heap
  gcongr

theorem plant : Plant := by
  rintro Ω Z α V τ tab P win p o j q d h ε ε' h0 h0' ⟨B, hB, same⟩ cov off load heap
  have main : wins τ tab p win ≤ (√(ε' + h * ε) + 2 * √(j * q * d * ε)) ^ 2 := by
    have := plantFrom Ω Z α V τ tab P win _ (B.tree ()) (fun _ => B.start) o j q d h ε ε' h0 h0' (hB.2 ()) cov off
      (fun _ _ _ => rfl) (by simpa [hB.1] using load) (by simpa [hB.1] using heap)
    simp only [hB.1, ENNReal.ofReal_one, mul_one] at this
    simp only [wins, fixed_same same]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) this
  refine ⟨main, fun n hn => main.trans ?_, fun verify sound => ?_⟩
  · rw [work_mul h0]
    gcongr
    linarith
  · rw [Env.Pr, table_law, ← mean_ind_true, Common.mean_bind]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (Common.mean_mono _ fun w hw => ?_)
    rw [bind_eq, fixed_bind', Common.mean_bind]
    refine Common.mean_mono _ fun y hy => ?_
    by_cases e : win w y
    · rw [ind_pos e]; exact mean_le_one _ ind_le_one
    · rw [mean_ind_true, (PMF.apply_eq_zero_iff _ _).2 fun m => e (sound w hw y hy m)]; exact zero_le
end Vrf.Qrom
