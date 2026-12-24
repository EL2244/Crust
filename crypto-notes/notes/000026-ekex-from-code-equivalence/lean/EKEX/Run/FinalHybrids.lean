import EKEX.Run.FinalSimulations
import EKEX.Run.RoundHybrids

/-! # The final phase does not show whose number is whose

Bob's last mask makes his code look new. After that the syndromes of the samples can be made uniform, one at a time. -/

noncomputable section
namespace EKEX.Parameters
open Matrix Run Schedule
variable {P : Parameters} (valid : P.Valid) {O : Observers} {T τ ε : ℝ}
include valid

theorem Valid.last_fits : 600 ≤ P.schedule.hullDim P.last ∧ 2 * P.schedule.hullDim P.last + 2 ≤ 4 + P.n P.last := by
  have := (valid.schedule.2.1 P.last le_rfl).2.1
  have := valid.high
  simp only [hullDim, Schedule.length] at *
  omega

/-- **The last mask.** -/
theorem Valid.last_mask (hides : O.HidesOrigin 37 T τ ε (P.schedule.length P.last) (P.schedule.hullDim P.last) 4) (x δ b w) :
    O.Indist (T - 2 * overhead) (4 * (slip + slip) + τ) (0 + ε)
      ((P.schedule.idealStage x δ P.last).bind fun s => (finalCode b (signsOf s.2.2) w s.2.1).map (s, ·))
      ((P.schedule.idealStage x δ P.last).bind fun s =>
        ((randomCode 37 _ (P.schedule.hullDim P.last)).bind (extended b)).map (s, ·)) := by
  simp -implicitDefEqProofs only [idealStage, freshOpened, Law.bind_bind]
  refine wired _ fun past _ => wired _ fun w₀ _ => ?_
  have high : P.schedule.roundLaw P.last 37 = (randomCode 37 _ (P.schedule.hullDim P.last)).map LinearCode.dual :=
    roundLaw_eq.trans (Law.map_congr _ fun _ => ite_eq_right (by have := valid.high; show ¬P.excess _ < 0; omega))
  have close := (close_mask_extended valid.last_fits.1 valid.last_fits.2 b <| carrying · w₀ w)
  have first := of_close (O := O) (T := T - 2 * overhead) <| (Close.bind (unif _) close).bind_left fun y =>
    (P.schedule.withBody P.last past (y.1.dual, opening (x P.last) w₀)).map (·, y.2)
  have second := prepared (T' := T - 2 * overhead) ((valid.schedule.2.1 _ le_rfl).mask_hides hides w₀ w)
    (valid.cheap_extended b past (opening (x P.last) w₀)) (by linarith)
  refine chain ((congrArg₂ (O.Indist _ _ _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp first)
    ((congrArg (O.Indist _ _ _ _) (Law.ext' fun φ => ?_)).mp second) <;>
    simp -implicitDefEqProofs only [high, maskedPair, withBody, finalCode, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law,
      signsOf_opening, LinearCode.dual_dual]
  · refine (Law.ex_comm ..).trans (Law.ex_congr _ fun X => (Law.ex_comm ..).trans ?_)
    exact Eq.trans (Law.ex_congr _ fun Y => Law.ex_comm ..) (Law.ex_comm ..)
  · simp only [push_signed, dual_flip, dual_restrict, LinearCode.dual_dual]
    exact Law.ex_comm ..
  · exact Law.ex_congr _ fun X => Eq.trans (Law.ex_congr _ fun Y => Law.ex_comm ..) (Law.ex_comm ..)

theorem Valid.close_extended (b) :
    Close (slip / 2 ^ 20) ((randomCode 37 _ (P.schedule.hullDim P.last)).bind (extended b)) P.lastLaw := by
  have fits := valid.last_fits
  have := (close_lengthen_hull (p := 37) (I := Fin 4 ⊕ Fin (P.n P.last)) (h := P.schedule.hullDim P.last) (e := 2)
    (by omega) (by simpa using fits.2) (by simp; omega)).map fun X => X.restrict (arrangement b)
  rwa [randomCode_restrict] at this

variable (hides : O.HidesNoise 37 T τ ε 4 (P.n P.last) (P.schedule.hullDim P.last) P.ℓ₁ P.ℓ₂)
include hides

/-- **One sample.** Alice's uniform `μ` lies on two coordinates at which the code may be taken to have been lengthened. -/
theorem Valid.one_sample (a : Bool) : O.Indist (T - overhead) (τ + 8 * (slip / 2 ^ 20)) ε
    (P.lastLaw.bind fun X => (P.realCoins a).bind fun c => law fun w => ((X, w), opened (X, w) c))
    (P.lastLaw.bind fun X => P.idealCoins.bind fun c => law fun w => ((X, w), opened (X, w) c)) := by
  refine nearby ?_ ((valid.close_extended !a).symm.bind_left _) ((valid.close_extended !a).symm.bind_left _)
  have syndrome (C : Code 37 (Fin 4 ⊕ Fin (P.n P.last))) (f z) (ψ : (Final (P.n P.last) → F) → ℝ) :
      ((unif _).ex fun μ => ψ (echelon ((lengthen C f).restrict (arrangement !a)) *ᵥ arrange (!a) μ (echelon C *ᵥ z))) =
        (unif _).ex fun μ => ψ (echelon ((lengthen C f).restrict (arrangement !a)) *ᵥ arrange (!a) μ z) := by
    rw [← ex_unif_comp (law_add_left fun i => -f i ⬝ᵥ (echelon C *ᵥ z - z))]
    refine Law.ex_congr _ fun μ => congrArg ψ (echelon_mulVec_eq_iff.2 ?_)
    rw [dual_restrict, lengthen, push, LinearCode.dual_dual, arrange_eq, arrange_eq]
    refine ⟨_, ⟨echelon C *ᵥ z - z, echelon_mulVec_eq_iff.1 (by simp), rfl⟩, funext fun i => ?_⟩
    rcases h : arrangement (!a) i with _ | _ <;> simp [extend, h, neg_add_eq_sub]
  have shorts (μ) (e : Fin (P.n P.last) → F) : arrange (!a) μ (Sum.elim 0 e) = Run.short a μ e := by cases a <;> rfl
  have uniform : (law fun y : (Fin 4 ⊕ Fin (P.n P.last) → F) × (Fin 2 → F) => arrange (!a) y.2 y.1) = unif _ := by
    simp only [arrange_eq]
    exact law_bijective (((Equiv.prodComm ..).trans (Equiv.sumArrowEquivProdArrow ..).symm).trans
      ((arrangement !a).symm.arrowCongr (.refl F))).bijective
  refine (congrArg₂ (O.Indist _ _ _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp
    (prepared hides (valid.cheap_sample !a) (sub_add_cancel T _).le) <;>
    simp -implicitDefEqProofs only [Observers.hints, realCoins, idealCoins, extended, commit, opened, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law,
      Law.ex_comm (unif _) (randomFrame _ _), Law.ex_comm (noise ..) (randomFrame _ _)] <;>
    refine Law.ex_congr _ fun C => Law.ex_congr _ fun f => Law.ex_congr _ fun e => ?_
  · simp only [← shorts]
    exact Eq.trans (Law.ex_congr _ fun w => syndrome C f _ fun s => φ (_, s, _)) (Law.ex_comm ..)
  · conv_rhs => rw [← ex_unif_comp uniform, ex_unif_pair]
    exact Law.ex_congr _ fun z => Eq.trans (Law.ex_congr _ fun w => syndrome C f z fun s => φ (_, s, _)) (Law.ex_comm ..)

/-- **All samples.** -/
theorem Valid.all_samples (E : P.Setting) (rounds : Law (P.schedule.Stage P.last 37)) (a : Bool) :
    O.Indist (T - 2 * overhead) (P.samples * (τ + 8 * (slip / 2 ^ 20))) (P.samples * ε)
      (E.run (P.realCoins a) fun _ => rounds.prod P.lastLaw) (E.run P.idealCoins fun _ => rounds.prod P.lastLaw) := by
  let shown (c : Fin P.samples → P.SampleCoins) := rounds.bind fun s => P.lastLaw.bind fun X => law fun w =>
    E.gate s (X, w) fun i => opened (X, w) (c i)
  let coins (k : ℕ) (i : Fin P.samples) := if i < k then P.idealCoins else P.realCoins a
  have hybrids (k) (le : k ≤ P.samples) : O.Indist (T - 2 * overhead) (k * (τ + 8 * (slip / 2 ^ 20))) (k * ε)
      ((Law.pi (coins 0)).bind shown) ((Law.pi (coins k)).bind shown) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_mul] using Run.of_eq rfl
    | succ k ih =>
      rw [Nat.cast_succ, add_one_mul, add_one_mul]
      refine chain (ih (by omega)) ?_
      have := wired (Law.pi (coins k)) fun c _ => wired rounds fun s _ =>
        prepared (T' := T - 2 * overhead) (valid.one_sample hides a) (valid.cheap_among E s c ⟨k, le⟩) (by linarith)
      have form (l) (same : ∀ j, j ≠ ⟨k, le⟩ → coins l j = coins k j) : ((Law.pi (coins k)).bind fun c => rounds.bind fun s =>
          (P.lastLaw.bind fun X => (coins l ⟨k, le⟩).bind fun c => law fun w => ((X, w), opened (X, w) c)).bind fun x =>
            .pure (E.gate s x.1 fun j => if j = ⟨k, le⟩ then x.2 else opened x.1 (c j))) = (Law.pi (coins l)).bind shown := by
        refine Law.ext' fun φ => ?_
        rw [Law.ex_bind, Law.ex_bind, ex_pi_off _ same, Law.ex_comm]
        simp -implicitDefEqProofs only [shown, Law.ex_bind, ex_law, Law.ex_pure, Function.update_apply, apply_ite (opened _)]
        exact Law.ex_congr _ fun c => Eq.trans (Law.ex_congr _ fun s => Law.ex_comm ..) (Law.ex_comm ..)
      rw [← form k fun _ _ => rfl, ← form (k + 1) fun j ne => if_congr (by have := Fin.val_ne_of_ne ne; dsimp only at this; omega) rfl rfl]
      simpa only [coins, lt_irrefl, Nat.lt_succ_self, ite_true, ite_false] using this
  have run (c) : (Law.pi fun _ => c).bind shown = E.run c fun _ => rounds.prod P.lastLaw := by
    refine Law.ext' fun φ => ?_
    simp -implicitDefEqProofs only [shown, Setting.run, Law.ex_bind, ex_law, Law.ex_map, Law.ex_prod]
    exact Eq.trans (Law.ex_congr _ fun c => Eq.trans (Law.ex_congr _ fun s => Law.ex_comm ..) (Law.ex_comm ..)) (Law.ex_comm ..)
  simpa only [coins, Nat.not_lt_zero, Fin.is_lt, ite_true, ite_false, run] using hybrids _ le_rfl

end EKEX.Parameters
