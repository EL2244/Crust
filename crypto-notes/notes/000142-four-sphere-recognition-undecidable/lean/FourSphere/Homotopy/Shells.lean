import FourSphere.Homotopy.Equivalence

/-!
# Shells

A *shell* is what is left of a convex set when a ball around the origin is removed. It shrinks radially onto a sphere.
-/
namespace FourSphere

open Set Metric

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {A : Set (R n)} {r ρ ρ' : ℝ}

/-- The set `A` is a convex set less a closed ball around the origin, and it contains the sphere of radius `r`. -/
def IsShell (A : Set V) (r : ℝ) : Prop :=
  ∃ (K : Set V) (ρ : ℝ), Convex ℝ K ∧ 0 ≤ ρ ∧ ρ < r ∧ (∀ y, ‖y‖ = r → y ∈ K) ∧ ∀ y, y ∈ A ↔ y ∈ K ∧ ρ < ‖y‖

theorem isShell_outside (nonneg : 0 ≤ ρ) (lt : ρ < r) : IsShell {y : V | ρ < ‖y‖} r :=
  ⟨univ, ρ, convex_univ, nonneg, lt, by simp, by simp⟩

theorem isShell_between (nonneg : 0 ≤ ρ) (lt : ρ < r) (lt' : r < ρ') : IsShell {y : V | ρ < ‖y‖ ∧ ‖y‖ < ρ'} r :=
  ⟨ball 0 ρ', ρ, convex_ball _ _, nonneg, lt, fun y h => by simpa [h], by simp [and_comm]⟩

theorem isShell_ne_zero (pos : 0 < r) : IsShell {y : V | y ≠ 0} r := by simpa using isShell_outside (V := V) le_rfl pos

theorem isMap_normalize : IsMap (fun y : V => ‖y‖⁻¹ • y) {y | y ≠ 0} {u | ‖u‖ = 1} :=
  ⟨(continuous_norm.continuousOn.inv₀ fun _ h => norm_ne_zero_iff.2 h).smul continuousOn_id, fun y h =>
    (norm_smul_of_nonneg (by positivity) y).trans (inv_mul_cancel₀ (norm_ne_zero_iff.2 h))⟩

theorem isPathConnected_unitSphere (h : 2 ≤ n) : IsPathConnected {u : R n | ‖u‖ = 1} := by
  simpa [sphere] using isPathConnected_sphere (E := R n) (by rw [rank_fin_fun]; exact_mod_cast h) 0 zero_le_one

/-- A shell has the same fundamental group as the sphere. -/
theorem IsShell.isPiOneIso (h : IsShell A r) (two : 2 ≤ n := by omega) : IsPiOneIso (r • ·) {u : R n | ‖u‖ = 1} A := by
  obtain ⟨K, ρ, convex, nonneg, lt, sphere, mem⟩ := h
  have pos : 0 < r := nonneg.trans_lt lt
  have norm {u : R n} (hu : ‖u‖ = 1) : ‖r • u‖ = r := by rw [norm_smul_of_nonneg pos.le, hu, mul_one]
  have scale : IsMap (r • ·) {u : R n | ‖u‖ = 1} A :=
    .of_continuous (by fun_prop) fun u hu => (mem _).2 ⟨sphere _ (norm hu), by rwa [norm hu]⟩
  have normalize : IsMap (fun y : R n => ‖y‖⁻¹ • y) A {u | ‖u‖ = 1} :=
    isMap_normalize.comp (.inclusion fun y hy => norm_pos_iff.1 (nonneg.trans_lt ((mem y).1 hy).2))
  refine .of_homotopyInverse scale normalize
    (.of_eqOn (normalize.comp scale) fun u hu => by simp [norm hu, smul_smul, pos.ne']) ?_
    (.inl (isPathConnected_unitSphere two))
  refine IsMap.mapsHomotopic (K := fun a => (1 - a.1) • (r • ‖a.2‖⁻¹ • a.2) + a.1 • a.2) ⟨?_, ?_⟩ (by simp)
  · exact ((by fun_prop : Continuous fun a : ℝ × R n => 1 - a.1).continuousOn.smul
      ((scale.comp normalize).comp .snd).continuousOn).add (Continuous.continuousOn (by fun_prop))
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨hK, far⟩ := (mem y).1 hy
    have t₀ : 0 ≤ t := ht.1
    have t₁ : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have y₀ : 0 < ‖y‖ := nonneg.trans_lt far
    refine (mem _).2 ⟨convex (sphere _ (norm (normalize.mapsTo hy))) hK t₁ t₀ (by ring), ?_⟩
    calc ρ < (1 - t) * r + t * ‖y‖ := convex_Ioi ρ lt far t₁ t₀ (by ring)
      _ = ‖((1 - t) * (r * ‖y‖⁻¹) + t) • y‖ := by rw [norm_smul_of_nonneg (by positivity)]; field_simp
      _ = _ := by simp only [add_smul, mul_smul]

end FourSphere
