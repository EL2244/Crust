import PolyMultipliers.NamedLevels
/-! Tools for multipliers drawn late. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I W O St Ch : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
  [Fintype Ch] {Dom : Finset B} {μ H : ℕ}

lemma rbr_scale {ι : Type} {A : Finset ι} {ℓ : ℕ} (hA : #A ≤ ℓ) {good : ι → O → Prop} (π : Proto O)
    (h : ∀ i ∈ A, π.RBR (good i)) : (π.times ℓ).RBR fun o => ∀ i ∈ A, good i o := by
  induction π with
  | done o => exact h
  | send _ _ ih => exact fun m => ih m fun i hi => h i hi m
  | coin ε C next ih =>
    have h' : ∀ i ∈ A, ∃ bad : C → Prop, Pr bad ≤ ε ∧ ∀ c, ¬ bad c → (next c).RBR (good i) := h
    choose! bad b1 b2 using h'
    refine ⟨fun c => ∃ i ∈ A, bad i c, (Pr_union A bad b1).trans ?_,
      fun c hc => ih c fun i hi => b2 i hi c fun hb => hc ⟨i, hi, hb⟩⟩
    push_cast
    gcongr

/-- the second polynomial for a denominator `n(σ) D` -/
theorem second_sound_masked (σ : Split B B I μ) {c d : ℕ} {n D : B[X]} {P : W → B[X]} (hn : n ≠ 0)
    (hc : n.natDegree ≤ c) (hD : D ≠ 0) (hd : D.natDegree ≤ d)
    (hP : ∀ i, (P i).degree < (μ * H + c * μ + d : ℕ)) (y : W × I → F) {h : F[X]} (hh : h.degree < H)
    (hne : rat h ≠ foldRat y fun j => σ.cmpRat (rat (P j.1) / rat (aeval σ.sg n * D)) j.2) :
    ∃ bad : Finset F, #bad ≤ H + c + d - 1 ∧ ∀ ζ ∉ bad, ∀ d' Φ Mu, Realises σ ζ y d' Φ Mu →
      ∀ g, Φ g = h.eval ζ → rat g ≠ ∑ i, rat (Mu i) * (rat (P i) / rat (aeval σ.sg n * D)) := by
  have hs := σ.aeval_ne hn
  obtain ⟨bad, b1, b2⟩ := second_sound σ (H := H + c) hD hd (fun i => by
      rw [mul_add, mul_comm μ c]; exact hP i)
    (φ := fun j => rat n * σ.cmpRat (rat (P j.1) / rat (aeval σ.sg n * D)) j.2) (fun i => by
      have := σ.asmRat_cmpRat (rat (P i) / rat (aeval σ.sg n * D))
      simp only [Split.asmRat, subst_eq σ.sg_pos, map_mul (substHom _), substHom_rat,
        mul_left_comm _ (rat (aeval σ.sg n)), ← mul_sum] at this ⊢
      have a := rat_ne hs
      have b := rat_ne hD
      rw [this, show rat (aeval σ.sg n * D) = rat (aeval σ.sg n) * rat D from map_mul _ _ _]
      field_simp)
    y (h := n.map (algebraMap B F) * h) (deg_mul_lt (natDegree_map_le.trans hc) hh le_rfl)
    fun e => hne (mul_left_cancel₀ (rat_ne (map_ne_zero (f := algebraMap B F) hn)) (by
      have hX : 0 < (X : F[X]).natDegree := by simp
      refine ((map_mul _ _ _).symm.trans e).trans ?_
      simp only [foldRat, subst_eq hX, map_mul (substHom _), substHom_rat, aeval_X_left_eq_map, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _))
  refine ⟨bad, by simpa using b1, fun ζ hζ d' Φ Mu hR g hg e => b2 ζ hζ d' Φ Mu hR
    (aeval σ.sg n * g) (by rw [hR.semi, hg, eval_mul, eval_map_algebraMap]) ?_⟩
  rw [rat_eq_iff (mul_ne_zero hs hD)] at e
  rw [rat_eq_iff hD, ← e]
  ring

variable [FiniteDimensional B F] (σ : Split B B I μ)
lemma mask_deg (ζ : F) : (aeval σ.sg (minpoly B ζ)).natDegree ≤ finrank B F * μ := by
  rw [natDegree_aeval, σ.deg]
  exact Nat.mul_le_mul_right _ (minpoly.natDegree_le _)

lemma mask_ne (ζ : F) : aeval σ.sg (minpoly B ζ) ≠ 0 := σ.aeval_ne (minpoly.ne_zero_of_finite B ζ)

lemma mask_root {ζ : F} (h : ζ ∉ Set.range (algebraMap B F)) (x : Dom) :
    ev (aeval σ.sg (minpoly B ζ)) x ≠ 0 := fun e =>
  h ⟨_, minpoly.root (IsIntegral.of_finite B ζ) (y := σ.sg.eval x.1) (by
    simpa [ev, ← comp_eq_aeval, eval_comp] using e)⟩

variable {σ} in
lemma Realises.late {ζ : F} {y : W × I → F} {t : ℕ} {Φ : B[X] → F} {Mu z : W → B[X]}
    (h : Realises σ ζ y (finrank B F * μ + t) Φ Mu) (hz : ∀ i, (z i).natDegree ≤ t) :
    Realises σ ζ y (finrank B F * μ + t) Φ fun i => Mu i + aeval σ.sg (minpoly B ζ) * z i :=
  ⟨h.add, h.semi, fun i => natDegree_add_le_of_degree_le (h.deg i)
    (natDegree_mul_le_of_le (mask_deg σ ζ) (hz i)), fun i u => by
      rw [add_mul, h.add, h.weight, mul_assoc, h.semi, minpoly.aeval, zero_mul, add_zero]⟩

lemma Frac.unmask {k δ d : ℕ} {S : Finset Dom} {U : W → Dom → B} {m D : B[X]} {P : W → B[X]}
    (h : Frac (k + δ) d S (fun i x => ev m x * U i x) D P) (m0 : m ≠ 0) (hm : m.natDegree ≤ δ) :
    Frac k (δ + d) S U (m * D) P :=
  ⟨mul_ne_zero m0 h.ne, natDegree_mul_le_of_le hm h.degD, fun i => add_assoc k δ d ▸ h.degP i,
    fun i x hx => by rw [← h.eq i x hx, ev_mul]; ring⟩

end PolyMultLevels
