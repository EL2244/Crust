import OTThreshold.Privacy.And
import OTThreshold.Privacy.AnyAccuracy
import OTThreshold.Privacy.Embedding
import OTThreshold.Privacy.Xor

/-! # Differentially private computation (Theorem 15.2)

A function of both inputs contains AND or XOR on neighboring inputs, and restricting the protocol to those inputs keeps its
privacy and its accuracy. -/

noncomputable section
namespace OTThreshold.Privacy
open Complexity Cryptography Filter

variable {ℓ : ℕ} {φ : Str ℓ → Str ℓ → F2} {ψ : F2 → F2 → F2} {ε ρ : ℝ} {l : ℚ} {Z : Set (ℕ → Advice)}

/-- Empty advice is of no use to a test. -/
theorem against_noAdvice (h : PrivatelyComputable φ ε ρ) : PrivatelyComputableAgainst noAdvice φ ε ρ := by
  obtain ⟨π, hπ, h⟩ := h
  have empty {μ ν : ℕ → Law (View (Str ℓ))} (within : WithinFactor ε μ ν) :
      WithinFactor ε (fun κ => (μ κ).map (·, ([] : Advice))) fun κ => (ν κ).map (·, []) :=
    fun D hD => within (fun κ v => D κ (v, [])) (by efficient [hD.call])
  exact ⟨π, hπ, h, forall_eq.2
    ⟨fun x y y' near => empty (h.alice x y y' near), fun x x' y near => empty (h.bob x x' y near)⟩⟩

theorem IsPrivate.of_withinFactor {V : Type} [Coded V] {view : ℕ → F2 → Law V} (hε : 0 ≤ ε) (le : Real.exp ε ≤ l)
    (h : ∀ y y', y ≠ y' → WithinFactor ε (view · y) (view · y')) : IsPrivate l view := fun D hD y y' => by
  by_cases same : y = y'
  · exact same ▸ (LimsupLE.const 0).mono
      (fun _ => sub_nonpos.2 (le_mul_of_one_le_left (Law.pr_nonneg _ _) ((Real.one_le_exp hε).trans le))) le_rfl
  · obtain ⟨negl, negligible, within⟩ := h y y' same D hD
    refine (NegligibleOn.of_negligible negligible _).limsupLE.mono (fun κ => ?_) le_rfl
    linarith [within κ, mul_le_mul_of_nonneg_right le (((view κ y').bind (D κ)).pr_nonneg (· = 1))]

theorem exists_oneBit (h : PrivatelyComputableAgainst Z φ ε ρ) (embeds : Embeds ψ φ) (hε : 0 ≤ ε) (le : Real.exp ε ≤ l) :
    ∃ P : OneBit (View (Str ℓ)) l ρ ψ, ∀ z ∈ Z, P.Resists z := by
  obtain ⟨π, hπ, h, resists⟩ := h
  obtain ⟨ix, iy, s, nx, ny, value⟩ := embeds
  refine ⟨{
    views κ x y := (π κ).views (ix x) (iy y)
    outA κ v := (π κ).outA v + s
    outB κ v := (π κ).outB v + s
    efficientA := by efficient [hπ.outA.call]
    efficientB := by efficient [hπ.outB.call]
    generated k := (generated_coins fun _ => Str k).andThen hπ (x := fun _ r => ix (input r)) (y := fun _ r => iy (input r))
      (efficient_table _) (efficient_table _)
    common x y := by simpa using (NegligibleOn.of_negligible (h.common (ix x) (iy y)) .univ).limsupLE
    accurateA x y := .of_eventually <| along_le_atTop <| (h.accurate (ix x) (iy y)).mono fun κ right => by
      simp only [← value, ne_eq, add_left_inj, Law.pr_not]
      linarith
    alice x := .of_withinFactor hε le fun y y' ne => h.alice (ix x) _ _ (ny y y' ne)
    bob y := .of_withinFactor hε le fun x x' ne => h.bob _ _ (iy y) (nx x x' ne) }, fun z hz => ?_⟩
  exact ⟨fun x => .of_withinFactor hε le fun y y' ne => (resists z hz).1 (ix x) _ _ (ny y y' ne),
    fun y => .of_withinFactor hε le fun x x' ne => (resists z hz).2 _ _ (iy y) (nx x x' ne)⟩

/-- A strict bound on the accuracy survives a slight increase of the privacy factor to a rational one. -/
theorem exists_rational_factor {bound : ℝ → ℝ} (hε : 0 < ε) (continuous : ∀ l : ℝ, 0 < l → ContinuousAt bound l)
    (lt : bound (Real.exp ε) < ρ) : ∃ l : ℚ, 1 < l ∧ Real.exp ε ≤ l ∧ bound l < ρ := by
  obtain ⟨_, _, ⟨low, high⟩, near⟩ := ((continuous _ (Real.exp_pos ε)).eventually_lt_const lt).exists_Ioo_subset
  obtain ⟨l, above, below⟩ := exists_rat_btwn high
  exact ⟨l, mod_cast (Real.one_lt_exp_iff.2 hε).trans above, above.le, near ⟨low.trans above, below⟩⟩

theorem xorAccuracy_lt_andAccuracy {l : ℝ} (hl : 1 < l) : xorAccuracy l < andAccuracy l := by
  have pos : 0 < l := one_pos.trans hl
  refine sub_pos.1 ((div_pos (sub_pos.2 hl) (by positivity : 0 < (l + 1) ^ 3)).trans_eq ?_)
  rw [xorAccuracy, andAccuracy]
  field_simp
  ring

theorem andAccuracy_lt_nearlyBestAccuracy {l : ℝ} (hl : 1 < l) : andAccuracy l < nearlyBestAccuracy l := by
  have pos : 0 < l := one_pos.trans hl
  have gap := sub_pos.2 hl
  refine sub_pos.1 ((show 0 < (l - 1) * (l ^ 3 + l + 1) / (l * (l + 1) ^ 3 * (2 * l + 1)) by positivity).trans_eq ?_)
  rw [nearlyBestAccuracy, andAccuracy]
  field_simp
  ring

end Privacy

open Complexity Cryptography Privacy

/-- Part (i), against any advice. -/
theorem privacy_against_advice : PrivacyAgainstAdvice := fun ε ρ hε Z => by
  refine ⟨fun accurate h => ?_, fun ℓ φ both accurate h => ?_⟩
  · obtain ⟨l, hl, le, accurate⟩ := exists_rational_factor hε
      (fun _ _ => by unfold xorAccuracy; fun_prop (disch := positivity)) accurate
    obtain ⟨P, resists⟩ := exists_oneBit h embeds_xor hε.le le
    exact P.otExists_xor resists (by linarith) accurate
  · obtain ⟨l, hl, le, accurate⟩ := exists_rational_factor hε
      (fun _ _ => by unfold nearlyBestAccuracy; fun_prop (disch := positivity)) accurate
    have hl' : (1 : ℝ) < l := mod_cast hl
    rcases embeds_and_or_xor both with embeds | embeds <;> obtain ⟨P, resists⟩ := exists_oneBit h embeds hε.le le
    · exact P.otExists_and resists hl accurate
    · exact P.otExists_xor resists (by linarith)
        (((xorAccuracy_lt_andAccuracy hl').trans (andAccuracy_lt_nearlyBestAccuracy hl')).trans accurate)

/-- Part (ii). -/
theorem PrivatelyComputable.ioOTExists {ℓ : ℕ} {φ : Str ℓ → Str ℓ → F2} {ε ρ : ℝ} (h : PrivatelyComputable φ ε ρ)
    (both : DependsOnBoth φ) (hε : 0 < ε) (accurate : andAccuracy (Real.exp ε) < ρ) : IoOTExists := by
  obtain ⟨l, hl, le, accurate⟩ := exists_rational_factor hε
    (fun _ _ => by unfold andAccuracy; fun_prop (disch := positivity)) accurate
  rcases embeds_and_or_xor both with embeds | embeds <;>
    obtain ⟨P, resists⟩ := exists_oneBit (against_noAdvice h) embeds hε.le le
  · exact P.ioOTExists_and hl accurate
  · exact ⟨_, Set.infinite_univ,
      (P.otExists_xor resists (by linarith) ((xorAccuracy_lt_andAccuracy (mod_cast hl)).trans accurate)).otExistsOn⟩

/-- **Theorem 15.2.** -/
theorem privacy_needs_ot : PrivacyNeedsOT := fun ε ρ hε =>
  let ⟨xor, nearlyBest⟩ := privacy_against_advice ε ρ hε noAdvice
  ⟨fun accurate h => (xor accurate (against_noAdvice h)).otExistsOn, fun ℓ φ both h =>
    ⟨h.ioOTExists both hε, fun accurate => (nearlyBest ℓ φ both accurate (against_noAdvice h)).otExistsOn⟩⟩

end OTThreshold
