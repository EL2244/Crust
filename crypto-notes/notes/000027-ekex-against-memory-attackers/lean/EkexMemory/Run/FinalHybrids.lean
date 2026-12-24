import EkexMemory.Run.Simulations
import EKEX.Run.RoundHybrids

/-! # The final phase does not show whose coset is whose

Bob's last mask makes his code look new, and Alice's does the same for hers. After that the syndromes of the samples can be made
uniform, one at a time. (The paper hides only Bob's negations here. Hiding his whole code costs no more.) -/

noncomputable section
namespace EkexMemory
open Matrix EKEX EKEX.Run Schedule

theorem randomCode_signed {I : Type} [Coordinates I] {h : ℕ} (g : Signed I) :
    (randomCode 53 I h).map (push (signed g)) = randomCode 53 I h := by
  conv_rhs => rw [← randomCode_flip g.2, ← randomCode_restrict g.1, Law.map_map]
  exact Law.map_congr _ fun _ => push_signed g

/-- Masking the lengthened code is like lengthening the masked code. -/
theorem close_mask_extended {n h : ℕ} (large : 600 ≤ h) (le : 2 * h + 4 ≤ 8 + n) (a : Bool) (g : Mask n) :
    Close (slip + slip)
      ((randomCode 53 _ h).bind fun X => (extended a X).map fun Y => (X, push (signed (after _ g)) Y))
      ((randomCode 53 _ h).bind fun X => (extended a (push (signed (after _ g)) X)).map fun Y => (X, Y)) := by
  have close := (close_lengthen_hull (p := 53) (I := Fin 8 ⊕ Fin n) (h := h) (e := 4) (by omega) (by simpa) (by simp; omega)).mono slip_div_le
  let unmask (X : Code 53 (Fin 8 ⊕ Fin n)) := (Run.flip (after _ g).2 X).restrict (after (Fin 8) g).1.symm
  have inverse (X) : unmask (push (signed (after _ g)) X) = X := by simp only [unmask, push_signed, Run.flip_flip, restrict_symm]
  have arranged (L : Code 53 (Fin 4 ⊕ Fin 8 ⊕ Fin n)) :
      (push (signed (after _ (after _ g))) L).restrict (arrangement a) = push (signed (after _ g)) (L.restrict (arrangement a)) := by
    have (c : Fin 4 ⊕ Fin 8 ⊕ Fin n → 𝔽) : signed (after _ (after _ g)) c ∘ arrangement a = signed (after _ g) (c ∘ arrangement a) := by
      ext (k | i)
      · rcases h : places a k with _ | _ <;> simp [arrangement, after, signsAfter, h]
      · rfl
    ext y
    simp only [LinearCode.mem_restrict, mem_push_signed, exists_exists_and_eq_and, this]
  have shortened (L : Code 53 (Fin 4 ⊕ Fin 8 ⊕ Fin n)) :
      shorten (push (signed (after _ (after _ g))) L) = push (signed (after _ g)) (shorten L) := by
    ext c
    simp only [mem_shorten, push_signed, mem_flip, mem_restrict_equiv]
    exact iff_of_eq (congrArg (· ∈ L) (funext (Sum.rec (fun _ => mul_zero _) fun _ => rfl)))
  have left := close.map fun L => (shorten L, push (signed (after _ g)) (L.restrict (arrangement a)))
  have right := close.map fun L => (unmask (shorten L), L.restrict (arrangement a))
  rw [← randomCode_signed (after (Fin 8) g), ← randomCode_signed (after (Fin 4) (after (Fin 8) g))] at right
  simp only [Law.bind_map, Law.map_bind, Law.map_map, shorten_lengthen, arranged, shortened, inverse] at left right
  exact left.trans right.symm

namespace Parameters
variable {P : Parameters} {O : Observers} {T τ ε : ℝ}

theorem roundLaw_turn (s) : (P.schedule.roundLaw P.last 53).map (push (onValue (reflections s))) = P.schedule.roundLaw P.last 53 := by
  let g : Signed (P.schedule.Coord P.last) := ((turning s).1.sumCongr (.refl _), Sum.elim (turning s).2 fun _ => false)
  have : onValue (reflections s) = signed g :=
    LinearMap.ext fun z => funext (Sum.rec (congrFun (reflections_eq_signed s fun i => z (.inl i))) fun _ => (one_mul _).symm)
  conv_rhs => rw [roundLaw, ← codeLaw_flip g.2, ← codeLaw_restrict g.1, Law.map_map]
  exact Law.map_congr _ fun _ => this ▸ push_signed g

theorem bind_idealCodes (μ : Law (P.schedule.Stage P.last 53)) : μ.bind idealCodes = (μ.prod P.freshAnswer).prod P.lastLaw := rfl

variable (valid : P.Valid)
include valid

/-- The rest of a run is made from its codes by a small circuit. -/
theorem Valid.run_codes (E : P.Setting) (coins) {codes codes' : _ → Law (P.Answered × Code 53 (Twelve (P.n P.last)))}
    (alike : ∀ w, O.Indist T τ ε (codes w) (codes' w)) :
    O.Indist (T - overhead) τ ε (E.run coins codes) (E.run coins codes') :=
  wired _ fun w _ => wired _ fun c _ => prepared (alike w) (valid.cheap_gate E w c) (sub_add_cancel T _).le

theorem Valid.last_fits : 600 ≤ P.schedule.hullDim P.last ∧ 2 * P.schedule.hullDim P.last + 4 ≤ 8 + P.n P.last := by
  have := (valid.schedule.2.1 P.last le_rfl).2.1
  have := valid.high
  simp only [hullDim, Schedule.length] at *
  omega

section masks
variable (hides : O.HidesOrigin 53 T τ ε (P.schedule.length P.last) (P.schedule.hullDim P.last) 8)
include hides

/-- **Bob's last mask.** -/
theorem Valid.answer_hides (x ideal s) : O.Indist (T - 2 * overhead) τ ε
    ((P.schedule.idealStage x ideal P.last).bind fun stage => (answerLaw (reflections s) stage.2.1 (signsOf stage.2.2)).map (stage, ·))
    ((P.schedule.idealStage x ideal P.last).prod P.freshAnswer) := by
  simp only [Law.prod, idealStage, freshOpened, Law.bind_bind]
  refine wired _ fun past _ => wired _ fun w₀ _ => ?_
  have := wired (unif _) fun w _ => prepared (T' := T - 2 * overhead) ((valid.schedule.2.1 _ le_rfl).mask_hides hides w₀ w)
    (valid.cheap_answer past (opening (x P.last) w₀) (reflections s) w) (by linarith)
  refine (congrArg₂ (O.Indist _ _ _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp this
  · simp only [maskedPair, withBody, answerLaw, Law.ex_bind, Law.ex_map, ex_law, signsOf_opening]
    simp only [Law.ex_comm (unif _) (P.schedule.roundLaw ..), Law.ex_comm (unif _) (P.schedule.bodyOf ..)]
  · conv_rhs => arg 1; arg 2; rw [freshAnswer, ← roundLaw_turn s]
    simp only [withBody, Law.ex_bind, Law.ex_map, Law.ex_prod]
    refine (Law.ex_comm ..).trans (Law.ex_congr _ fun C => Eq.trans (Law.ex_congr _ fun w => Law.ex_comm ..) (Law.ex_comm ..))

/-- **Alice's last mask.** -/
theorem Valid.cosets_hide (stage : P.schedule.Stage P.last 53) (a w) : O.Indist (T - 2 * overhead) (τ + 12 * slip) ε
    (P.freshAnswer.bind fun A => (finalCode a w A).map ((stage, A), ·)) (idealCodes stage) := by
  simp only [idealCodes, freshAnswer, Law.bind_bind]
  refine wired _ fun w₀ _ => ?_
  have fits := valid.last_fits
  have high : P.schedule.roundLaw P.last 53 = (randomCode 53 _ (P.schedule.hullDim P.last)).map LinearCode.dual :=
    roundLaw_eq.trans (Law.map_congr _ fun _ => ite_eq_right (by have := valid.high; show ¬P.excess _ < 0; omega))
  have uniform : Close slip ((P.schedule.roundLaw P.last 53).bind fun C => extended a C.dual) P.lastLaw := by
    have := ((close_lengthen_hull (p := 53) (I := Fin 8 ⊕ Fin (P.n P.last)) (h := P.schedule.hullDim P.last) (e := 4)
      (by omega) (by simpa using fits.2) (by simp; omega)).mono slip_div_le).map fun X => X.restrict (arrangement a)
    rw [randomCode_restrict] at this
    simp only [high, Law.map_bind, LinearCode.dual_dual]
    exact this
  have first := (Close.bind (unif _) fun π => close_mask_extended fits.1 fits.2 a (carrying π w₀ w)).map
    fun y => ((stage, y.1.dual, w₀), y.2)
  have second := prepared (T' := T - 2 * overhead) ((valid.schedule.2.1 _ le_rfl).mask_hides hides w₀ w)
    (valid.cheap_extended stage a w₀) (by linarith)
  have third := Close.bind (P.schedule.roundLaw P.last 53) fun C => uniform.map ((stage, C, w₀), ·)
  refine weaken (chain (of_close ((congrArg₂ (Close _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp first))
    (chain second (of_close third))) le_rfl (by linarith) (by linarith) <;>
    simp only [high, maskedPair, finalCode, Law.ex_bind, Law.ex_map, ex_law, LinearCode.dual_dual]
  · exact (Law.ex_comm ..).trans (Law.ex_congr _ fun X => Law.ex_comm ..)
  · simp only [push_signed, dual_flip, dual_restrict, LinearCode.dual_dual]
    exact Law.ex_comm ..

/-- After ideal rounds, both codes of the final phase look new. -/
theorem Valid.codes_hide (x ideal) (s : Story P.last) (w) : O.Indist (T - 3 * overhead) (τ + (τ + 12 * slip)) (ε + ε)
    ((P.schedule.idealStage x ideal P.last).bind (realCodes s w)) ((P.schedule.idealStage x ideal P.last).bind idealCodes) := by
  obtain ⟨negated, turn⟩ : ∃ negated, s.bob.script.turn P.last = reflections negated := ⟨_, rfl⟩
  have answer := prepared (T' := T - 3 * overhead) (valid.answer_hides hides x ideal negated) (valid.cheap_finalCode s.a w) (by linarith)
  rw [Law.prod_bind, Law.bind_bind, ← turn] at answer
  simp only [Law.map_bind] at answer
  exact chain answer (wired _ fun stage _ => weaken (valid.cosets_hide hides stage s.a w) (by linarith [overhead_pos]) le_rfl le_rfl)

end masks

variable (hides : O.HidesNoise 53 T τ ε 12 (P.n P.last) (P.schedule.hullDim P.last + 4) P.ℓ₁ P.ℓ₂)
include hides

/-- **One sample.** With μ wired in, the part of Bob's vector on the marked coordinates is known, and can be added to a syndrome. -/
theorem Valid.one_sample (b) : O.Indist (T - overhead) τ ε
    (P.lastLaw.bind fun X => (P.realCoins b).bind fun c => law fun w => ((X, w), opened X w c.1 c.2))
    (P.lastLaw.bind fun X => P.idealCoins.bind fun c => law fun w => ((X, w), opened X w c.1 c.2)) := by
  have syndrome (X : Code 53 (Twelve (P.n P.last))) (z u) : echelon X *ᵥ (echelon X *ᵥ z + u) = echelon X *ᵥ (z + u) := by
    simp [mulVec_add]
  have shorts (μ) (e : Fin (P.n P.last) → 𝔽) : Sum.elim (0 : Fin 12 → 𝔽) e + EkexMemory.short b (μ, 0) = EkexMemory.short b (μ, e) :=
    funext (Sum.rec (fun _ => zero_add _) fun _ => add_zero _)
  refine (congrArg₂ (O.Indist _ _ _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp
    (wired (unif _) fun μ _ => prepared hides (valid.cheap_sample μ (EkexMemory.short b (μ, 0))) (sub_add_cancel T _).le) <;>
    simp only [Observers.hints, realCoins, idealCoins, commit, opened, syndrome, shorts, Law.ex_bind, Law.ex_map, Law.ex_prod,
      Law.ex_pure, ex_law]
  · exact Law.ex_comm ..
  · refine (Law.ex_comm ..).trans (Law.ex_congr _ fun X => Law.ex_congr _ fun μ => Law.ex_congr _ fun e => ?_)
    conv_rhs => rw [← ex_unif_comp (law_add_right (EkexMemory.short b (μ, 0)))]

/-- **All samples.** -/
theorem Valid.all_samples (E : P.Setting) (before : Law P.Answered) (b) : O.Indist (T - 2 * overhead) (P.samples * τ) (P.samples * ε)
    (E.run (P.realCoins b) fun _ => before.prod P.lastLaw) (E.run P.idealCoins fun _ => before.prod P.lastLaw) := by
  let shown (c : Fin P.samples → P.SampleCoins) := before.bind fun s => P.lastLaw.bind fun X => law fun w =>
    E.gate s (X, w) fun i => opened X w (c i).1 (c i).2
  let coins (k : ℕ) (i : Fin P.samples) := if i < k then P.idealCoins else P.realCoins b
  have hybrids (k) (le : k ≤ P.samples) :
      O.Indist (T - 2 * overhead) (k * τ) (k * ε) ((Law.pi (coins 0)).bind shown) ((Law.pi (coins k)).bind shown) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_mul] using Run.of_eq rfl
    | succ k ih =>
      rw [Nat.cast_succ, add_one_mul, add_one_mul]
      refine chain (ih (by omega)) ?_
      have := wired (Law.pi (coins k)) fun c _ => wired before fun s _ =>
        prepared (T' := T - 2 * overhead) (valid.one_sample hides b) (valid.cheap_among E s c ⟨k, le⟩) (by linarith)
      have same (l) (same : ∀ j, j ≠ ⟨k, le⟩ → coins l j = coins k j) : ((Law.pi (coins k)).bind fun c => before.bind fun s =>
          (P.lastLaw.bind fun X => (coins l ⟨k, le⟩).bind fun c => law fun w => ((X, w), opened X w c.1 c.2)).bind fun x =>
            .pure (E.gate s x.1 fun j => if j = ⟨k, le⟩ then x.2 else opened x.1.1 x.1.2 (c j).1 (c j).2)) =
          (Law.pi (coins l)).bind shown := by
        refine Law.ext' fun φ => ?_
        rw [Law.ex_bind, Law.ex_bind, ex_pi_off _ same, Law.ex_comm]
        simp only [shown, Law.ex_bind, ex_law, Law.ex_pure]
        refine Law.ex_congr _ fun c => (Law.ex_congr _ fun s => Law.ex_comm ..).trans ((Law.ex_comm ..).trans ?_)
        refine Law.ex_congr _ fun y => Law.ex_congr _ fun s => Law.ex_congr _ fun X => Law.ex_congr _ fun w => ?_
        exact congrArg (fun y => φ (E.gate s _ y)) (funext fun j => by rw [Function.update_apply]; split <;> rfl)
      rw [← same k fun _ _ => rfl, ← same (k + 1) fun j ne => if_congr (by have := Fin.val_ne_of_ne ne; dsimp only at this; omega) rfl rfl]
      simpa only [coins, lt_irrefl, Nat.lt_succ_self, ite_true, ite_false] using this
  have run (c) : (Law.pi fun _ => c).bind shown = E.run c fun _ => before.prod P.lastLaw := by
    refine Law.ext' fun φ => ?_
    simp only [shown, Setting.run, Law.ex_bind, ex_law, Law.ex_map, Law.ex_prod]
    exact Eq.trans (Law.ex_congr _ fun c => Eq.trans (Law.ex_congr _ fun s => Law.ex_comm ..) (Law.ex_comm ..)) (Law.ex_comm ..)
  simpa only [coins, Nat.not_lt_zero, Fin.is_lt, ite_true, ite_false, run] using hybrids _ le_rfl

end Parameters
end EkexMemory
