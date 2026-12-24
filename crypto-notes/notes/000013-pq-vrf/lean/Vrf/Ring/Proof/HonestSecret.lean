import Vrf.Ring.Proof.HonestHide
/-! # Theorem 1, part 3 -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal

theorem mean_unif_at {A B : Type} [Fintype (A → B)] [Finite A] [Fintype B] [Nonempty B] (a : A) (g : B → ℝ≥0∞) :
    mean (unif (A → B)) (fun f => g (f a)) = mean (unif B) g := by
  have := Fintype.ofFinite A
  refine (mean_unif_congr (Equiv.funSplitAt a B) fun y => g y.1).trans ?_
  rw [mean_unif_prod]; simp only [mean_const]
namespace Scheme
variable {W : Ideal.World} {K X M V α : Type} (S : Scheme W K X M V) {U : ℕ}
variable [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
omit [Fintype X] [Fintype V] [Nonempty V] in
theorem prfReal_eq (b : Bool) (p : S.Sim _ (Vals U X V) Prop) : prfReal S.F (S.inside b p) =
    (across fun ω k => mean (S.run (RE := Vals U X V) ω (S.vals ω k) b p) fun r => ind r.1).toReal := by
  rw [prfReal, world_pr, across]; congr 2; funext ω
  rw [fixed_seq]; show mean (PMF.bind (PMF.bind _ _) _) _ = _
  simp only [mean_bind, fixed, mean_pure]; congr 1; funext k
  rw [fixed_values]; exact (congrArg (mean · ind) (S.fixed_inside ω (RE := Vals U X V) (S.vals ω k) b p)).trans (mean_map ..)
/-- The mean over the tables and uniform values. -/
def blind (φ : W.Ω → (Fin U × Option X → V) → ℝ≥0∞) : ℝ≥0∞ := mean W.μ fun ω => mean (unif (Fin U × Option X → V)) (φ ω)
omit [Fintype K] [Nonempty K] in
theorem prfIdeal_eq (b : Bool) (p : S.Sim _ (Vals U X V) Prop) : prfIdeal (S.inside b p) =
    (blind fun ω f => mean (S.run (RE := Vals U X V) ω f b p) fun r => ind r.1).toReal := by
  rw [prfIdeal, world_pr, blind]; congr 2; funext ω
  rw [fixed_seq]; show mean (PMF.bind (PMF.bind _ _) _) _ = _
  simp only [mean_bind, fixed, mean_pure]; congr 1
  · congr!
  funext f
  rw [fixed_values]; exact (congrArg (mean · ind) (S.fixed_inside ω (RE := Vals U X V) f b p)).trans (mean_map ..)
omit [Nonempty K] in
/-- Uniform public keys have no opening, except with probability `U·|K|/|V|`. -/
theorem blind_open : (blind fun ω (f : Fin U × Option X → V) => ind (∃ i k, (S.F k none).val ω = f (i, none))) ≤
    ENNReal.ofReal (U * Fintype.card K / Fintype.card V) := by
  refine mean_le _ fun ω _ => ?_
  calc _ ≤ ∑ i : Fin U, mean (unif (Fin U × Option X → V)) fun f => ind (f (i, none) ∈ Set.range fun k => (S.F k none).val ω) :=
        (mean_ind_mono _ fun f _ ⟨i, k, e⟩ => ⟨i, Finset.mem_univ i, k, e⟩).trans (mean_ind_exists_le Finset.univ _ _)
    _ ≤ ∑ _i : Fin U, (Fintype.card K : ℝ≥0∞) / Fintype.card V := Finset.sum_le_sum fun i _ => by
        rw [mean_unif_at (i, none) fun v => ind (v ∈ Set.range fun k => (S.F k none).val ω)]
        refine mean_unif_set _ _ ?_
        rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_mul (by positivity)]
        simp [mul_div_assoc]
omit [Fintype K] [Nonempty K] in
theorem blind_le_one {φ : W.Ω → (Fin U × Option X → V) → ℝ≥0∞} (h : ∀ ω f, φ ω f ≤ 1) : blind φ ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ (h _)
omit [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] in
theorem run_prfR (A : S.Attacker U Prop) (ω : W.Ω) (f : Fin U × Option X → V) :
    mean (S.run (RE := Vals U X V) ω f true (S.simulated A >>= fun r => (r.2 ∨ ·) <$> S.opened r.1)) (fun r => ind r.1) =
    mean (lawWith (S.shade ω true f fun i => f (i, none)) (A fun i => f (i, none)) (first₀ S.Γ))
      fun r => ind (r.1 ∨ S.Opened ω (fun i => f (i, none)) r.2) := by
  simp only [run, mean_lawWith_seq, run_simulated, mean_map, mean_lawWith_map, run_opened, mean_pure]
omit [Fintype K] [Nonempty K] in
theorem ideal_eq (A : S.Attacker U Prop) (b : Bool) : S.ideal A = (blind fun ω f =>
    mean (lawWith (S.shade ω b f fun i => f (i, none)) (A fun i => f (i, none)) (first₀ S.Γ)) fun r => ind r.1).toReal := by
  rw [ideal, prfIdeal_eq]; congr 2; funext ω f
  simp only [run, mean_lawWith_map, run_simulated, mean_map]
  cases b
  · rfl
  · exact (mean_map ..).symm.trans ((congrArg (mean · ind) (S.shade_watch ..)).symm.trans (mean_map ..))
theorem secret_half (A : S.Attacker U Prop) :
    S.real A - S.ideal A ≤ S.Γ.slack S.env (S.zkR A) + prf S.F (S.prfR A) + U * Fintype.card K / Fintype.card V := by
  have h1 := S.zk_guessed A
  have h2 : prfReal S.F (S.prfR A) = _ := (S.prfReal_eq ..).trans (by simp only [run_prfR]; rfl)
  have h3 : prfIdeal (S.prfR A) ≤ S.ideal A + U * Fintype.card K / Fintype.card V := by
    rw [prfR, prfIdeal_eq, S.ideal_eq A true]
    refine toReal_le_add_ofReal (blind_le_one fun _ _ => mean_ind_le_one ..) (by positivity) (le_trans ?_ (add_le_add le_rfl S.blind_open))
    simp only [run_prfR, blind, ← mean_add]
    refine mean_mono _ fun ω _ => mean_mono _ fun f _ => ?_
    rw [← mean_add_const]
    refine mean_mono _ fun r _ => (ind_or_le ..).trans (add_le_add le_rfl (ind_mono fun ⟨i, h⟩ => ?_))
    obtain ⟨g, -, e⟩ := List.mem_map.1 h; exact ⟨i, _, e⟩
  have h4 := le_abs_self (prfReal S.F (S.prfR A) - prfIdeal (S.prfR A))
  rw [System.slack, zk_real, prf]; rw [← h2] at h1; linarith
theorem toReal_not {β γ : Type} (p : PMF β) (q : β → PMF γ) {δ : β → γ → Type} (l : ∀ b c, PMF (Prop × δ b c)) :
    (mean p fun b => mean (q b) fun c => mean (l b c) fun r => ind (¬ r.1)).toReal =
      1 - (mean p fun b => mean (q b) fun c => mean (l b c) fun r => ind r.1).toReal := by
  rw [eq_sub_iff_add_eq, ← ENNReal.toReal_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)]
  simp only [← mean_add, add_comm (ind (¬ _)), ind_add_ind_not, mean_const, ENNReal.toReal_one]
omit [Fintype X] [Fintype V] [Nonempty V] in
theorem real_flip (A : S.Attacker U Prop) : S.real (S.flip A) = 1 - S.real A := by
  simp only [real_eq, flip, mean_lawWith_map]; exact toReal_not ..
omit [Fintype K] [Nonempty K] in
theorem ideal_flip (A : S.Attacker U Prop) : S.ideal (S.flip A) = 1 - S.ideal A := by
  simp only [S.ideal_eq _ false, flip, mean_lawWith_map]; exact toReal_not ..
end Scheme
theorem secret : Secret := fun _ _ _ _ _ _ _ _ _ _ S _ A =>
  ⟨S.secret_half A, by have := S.secret_half (S.flip A); rw [S.real_flip, S.ideal_flip] at this; linarith⟩
end Vrf.Ring
