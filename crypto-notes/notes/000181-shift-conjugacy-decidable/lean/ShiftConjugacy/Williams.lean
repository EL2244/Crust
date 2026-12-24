import ShiftConjugacy.Williams.Step
import ShiftConjugacy.Williams.EdgeCodings
/-!
# Conjugacies and steps RS → SR

Williams' theorem, with the induced isomorphism followed along. This is the equivalence of (i) and (ii) in
Proposition 5.3. It lets the rest of the proof be about matrices.

A step gives a conjugacy by regrouping half-edges (`Williams/Step`). Conversely, a conjugacy gives one shift two Markov
codings (`Williams/EdgeCodings`), and state splittings lead from both to a common one (`Williams/MarkovCodings`).
-/
namespace ShiftConjugacy
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} {R : Matrix ι κ ℤ} {a : ℕ} {φ : ModuleIso A B}

/-- **Steps give a conjugacy**, which induces their product. -/
theorem Steps.exists_conjugacy {A' : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} (h : PositiveSteps A' B' R) :
    ∀ {A B}, A' = toInt A → B' = toInt B → ∃ φ : ModuleIso A B, HasMatrix φ R 0 ∧ Realizable φ := by
  induction h with
  | @step ι κ _ _ _ _ _ _ R S hR hS RS SR =>
    rintro A B rfl rfl
    obtain ⟨φ, hφ, -⟩ := IsShiftEquivalence.exists_iso (A := A) (B := B) (R := R) (S := S) (l := 1)
      (by rw [← RS, ← SR]; exact .step R S) 0
    obtain ⟨R, rfl⟩ := Nonneg.exists_nat hR
    obtain ⟨S, rfl⟩ := Nonneg.exists_nat hS
    obtain rfl : R * S = A := toInt_injective ((toInt_mul ..).trans RS)
    obtain rfl : S * R = B := toInt_injective ((toInt_mul ..).trans SR)
    exact ⟨φ, hφ, Regrouping.realizable hφ⟩
  | trans first _ ih ih' =>
    intro A C hA hC
    obtain ⟨B, hB⟩ := (Steps.nonneg first).2.1.exists_nat
    obtain ⟨φ, hφ, realizable⟩ := ih hA hB
    obtain ⟨ψ, hψ, realizable'⟩ := ih' hB hC
    have composite := hφ.trans hψ
    rw [add_zero] at composite
    exact ⟨_, composite, realizable.trans realizable'⟩

/-- Shifting by `a` places induces multiplication by t^a. -/
theorem HasMatrix.realizable_of_one {τ : ModuleIso A A} (hτ : HasMatrix τ 1 a) : Realizable τ := by
  refine ⟨_, isConjugacy_shiftBy A (-a), induces_iff.2 fun x s => ⟨s + a, ?_⟩⟩
  convert isBeamAt_ray (shiftBy A (-a) x) (s + a) using 1
  · refine Set.ext ((shiftBy A (-a)).surjective.forall.2 fun y => (shiftBy A (-a)).injective.mem_set_image.trans ?_)
    exact ⟨fun h i hi => h _ (by omega), fun h i hi => by simpa using h (a + i) (by omega)⟩
  · simp [rayClass, generator_eq, hτ _ _]

/-- So the power of t does not matter. -/
theorem HasMatrix.realizable (hφ : HasMatrix φ R a) (steps : PositiveSteps (toInt A) (toInt B) R) : Realizable φ := by
  obtain ⟨ψ, hψ, realizable⟩ := steps.exists_conjugacy rfl rfl
  obtain ⟨τ, hτ, -⟩ := (IsShiftEquivalence.pow (toInt A) 0 0).exists_iso a
  rw [pow_zero] at hτ
  convert hτ.realizable_of_one.trans realizable
  exact DFunLike.coe_injective (hφ.ext fun s v => by simpa using hτ.comp hψ s v)

open Markov in
/-- **The decomposition theorem.** A conjugacy gives X_B two Markov codings, by the edges of B and by those of A. They
have a common splitting, so steps lead from A to B, and the conjugacy induces their product. -/
theorem IsConjugacy.decompose {h : edgeShift A ≃ edgeShift B} (conjugacy : IsConjugacy h) :
    ∃ (R : Matrix ι κ ℤ) (a : ℕ) (φ : ModuleIso A B),
      PositiveSteps (toInt A) (toInt B) R ∧ HasMatrix φ R a ∧ IsOrderIso φ ∧ Induces h φ := by
  obtain ⟨⟨m, forward⟩, n, backward⟩ := conjugacy
  have own : CodingLeadsTo (edgeCoding (Equiv.refl (edgeShift B))) := by
    refine (leadsTo_edgeCoding _).1 ⟨_, 0, .pow (nonneg_toInt B) 0, fun x s => ⟨s, ?_⟩⟩
    rw [pow_zero, ← hasMatrix_id.generator]
    exact isBeamAt_ray x s
  have other : CodingLeadsTo (edgeCoding h.symm) := by
    refine (leadsTo_iff_of_windows (m := m) (n := n) (isMarkov_edgeCoding _) (isMarkov_edgeCoding _) ?_ ?_).2 own <;>
      simp only [window_eq_iff, edgeCoding, arcAt_eq_iff, Equiv.refl_apply]
    · exact fun w => by simpa using forward _ _ _ _ fun k hk => w k (abs_le.1 hk).1 (abs_le.1 hk).2
    · exact fun w => backward _ _ _ _ fun k hk => w k (abs_le.1 hk).1 (abs_le.1 hk).2
  obtain ⟨R, a, steps, classes⟩ := (leadsTo_edgeCoding _).2 other
  obtain ⟨φ, order, hφ⟩ := (Steps.isPositiveEquivalence steps).exists_orderIso a
  refine ⟨R, a, φ, steps, hφ, order, induces_iff.2 fun x s => ?_⟩
  unfold rayClass
  rw [hφ.generator, h.image_eq_preimage_symm]
  simpa only [Equiv.symm_apply_apply] using classes (h x) s

/-! ## Realizable isomorphisms -/

theorem Realizable.isOrderIso : Realizable φ → IsOrderIso φ := fun ⟨_, conjugacy, induces⟩ =>
  let ⟨_, _, _, _, _, order, induces'⟩ := conjugacy.decompose; induces'.unique induces ▸ order

theorem Realizable.refl : Realizable (LinearEquiv.refl _ _ : ModuleIso A A) := ⟨_, .refl, .refl⟩

theorem Realizable.symm : Realizable φ → Realizable φ.symm := fun ⟨h, conjugacy, induces⟩ => by
  obtain ⟨_, _, ψ, _, _, _, back⟩ := conjugacy.symm.decompose
  have inverse : ψ.trans φ = .refl _ _ := (back.trans induces).unique (h.symm_trans_self ▸ .refl)
  obtain rfl : ψ = φ.symm := LinearEquiv.ext fun v => φ.eq_symm_apply.2 (DFunLike.congr_fun inverse v)
  exact ⟨h.symm, conjugacy.symm, back⟩

/-- **Proposition 5.3, (i) ⇔ (ii).** An isomorphism is induced by a conjugacy if and only if it is a product of
elementary ones and a power of t. -/
theorem HasMatrix.realizable_iff (hφ : HasMatrix φ R a) (hR : toInt A * R = R * toInt B) :
    Realizable φ ↔ RealizableBySteps (toInt A) (toInt B) R := by
  refine ⟨fun ⟨h, conjugacy, induces⟩ => ?_, fun ⟨k, steps⟩ => (hφ.delay k).realizable (pow_intertwine hR k ▸ steps)⟩
  obtain ⟨R', b, ψ, steps, hψ, -, induces'⟩ := conjugacy.decompose
  obtain rfl := induces.unique induces'
  obtain ⟨i, j, same⟩ := hφ.eq_up_to_powers hψ hR steps.isEquivalence.AR
  rw [← realizableBySteps_pow_mul i, same, realizableBySteps_pow_mul]
  exact steps.realizable

/-- **Williams' theorem.** -/
theorem conjugate_iff_steps : Conjugate (edgeShift A) (edgeShift B) ↔ ∃ R, PositiveSteps (toInt A) (toInt B) R :=
  ⟨fun ⟨_, conjugacy⟩ => let ⟨R, _, _, steps, _⟩ := conjugacy.decompose; ⟨R, steps⟩,
    fun ⟨_, steps⟩ => let ⟨_, _, h, conjugacy, _⟩ := Steps.exists_conjugacy steps rfl rfl; ⟨h, conjugacy⟩⟩

end ShiftConjugacy
