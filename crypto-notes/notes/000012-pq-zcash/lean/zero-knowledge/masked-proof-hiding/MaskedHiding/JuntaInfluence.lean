import MaskedHiding.QuantumResamplingDefs
import Reproof.Expectations
open Finset Classical
open scoped InnerProductSpace
noncomputable section
namespace MaskedHiding
open Reproofs Law

theorem filt_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (L : V →ₗ[ℂ] V) (hL : L.IsSymmetric) (D : ℕ → Submodule ℂ V) (h0 : ∀ v ∈ D 0, v = 0)
    (mono : ∀ c, D c ≤ D (c + 1)) (st : ∀ c, ∀ v ∈ D (c + 1), L v - (c : ℂ) • v ∈ D c) :
    ∀ c, ∀ v ∈ D c, (⟪v, L v⟫_ℂ).re ≤ ((c : ℝ) - 1) * ‖v‖ ^ 2 := by
  have nsq : ∀ y : V, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := fun y => inner_self_eq_norm_sq (𝕜 := ℂ) y
  have sm : ∀ (c : ℕ) (y : V), (⟪y, L y - (c : ℂ) • y⟫_ℂ).re = (⟪y, L y⟫_ℂ).re - c * ‖y‖ ^ 2 := by
    intro c y; rw [inner_sub_right, inner_smul_right, Complex.sub_re, ← nsq]; simp
  intro c
  induction c with
  | zero => intro v hv; simp [h0 v hv]
  | succ c ih =>
    intro v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := (D c).exists_add_mem_mem_orthogonal v
    have a : ⟪w, L (u + w) - (c : ℂ) • (u + w)⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (st c _ hv) hw
    have b : ⟪L u - (c : ℂ) • u, w⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (st c _ (mono c hu)) hw
    have b' : ⟪u, L w - (c : ℂ) • w⟫_ℂ = 0 := by
      rw [← b, inner_sub_right, inner_sub_left, hL, inner_smul_left, inner_smul_right]; simp
    have e : ⟪u + w, L (u + w) - (c : ℂ) • (u + w)⟫_ℂ = ⟪u, L u - (c : ℂ) • u⟫_ℂ := by
      rw [inner_add_left, a, add_zero, show L (u + w) - (c : ℂ) • (u + w)
        = (L u - (c : ℂ) • u) + (L w - (c : ℂ) • w) by rw [map_add, smul_add]; abel,
        inner_add_right, b', add_zero]
    have e1 := sm c (u + w)
    have e2 := sm c u
    rw [e, e2] at e1
    have := ih u hu
    push_cast
    nlinarith [sq_nonneg ‖u‖]

variable {W Pt Val : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Finite Pt] [Finite Val]
  [Nonempty Val]

def Junta (S : Finset Pt) (Φ : (Pt → Val) → W) : Prop := ∀ h h', (∀ x ∈ S, h x = h' x) → Φ h = Φ h'
/-- span of the functions that read fewer than c points -/
def Deg (c : ℕ) : Submodule ℂ ((Pt → Val) → W) :=
  Submodule.span ℂ {Φ | ∃ S : Finset Pt, S.card < c ∧ Junta S Φ}

theorem Deg.mono {c c' : ℕ} (h : c ≤ c') : Deg (W := W) (Pt := Pt) (Val := Val) c ≤ Deg c' :=
  Submodule.span_mono fun _ ⟨S, a, b⟩ => ⟨S, by omega, b⟩

theorem Deg.lin {c : ℕ} {D : Submodule ℂ ((Pt → Val) → W)} (F : ((Pt → Val) → W) →ₗ[ℂ] ((Pt → Val) → W))
    (h : ∀ S Φ, S.card < c → Junta S Φ → F Φ ∈ D) : ∀ Φ ∈ Deg c, F Φ ∈ D := fun Φ hΦ =>
  (Submodule.span_le (p := D.comap F)).mpr (by rintro _ ⟨S, a, b⟩; exact h S _ a b) hΦ

theorem Deg.pw {c : ℕ} {D : Submodule ℂ ((Pt → Val) → W)} (F : (Pt → Val) → W →ₗ[ℂ] W)
    (g : (Pt → Val) → Pt → Val)
    (h : ∀ S Φ, S.card < c → Junta S Φ → (fun h => F h (Φ (g h))) ∈ D) :
    ∀ Φ ∈ Deg c, (fun h => F h (Φ (g h))) ∈ D :=
  Deg.lin (LinearMap.pi fun h => (F h).comp (LinearMap.proj (g h))) h

theorem Junta.upd {S : Finset Pt} {Φ : (Pt → Val) → W} (h : Junta S Φ) (x y) :
    Junta (S.erase x) fun t => Φ (Function.update t x y) := fun t t' e => h _ _ fun z hz => by
  by_cases k : z = x
  · subst k; simp
  · simp [Function.update_of_ne k, e z (mem_erase.mpr ⟨k, hz⟩)]

theorem swap_upd (x : Pt) (G : (Pt → Val) → (Pt → Val) → ℝ) :
    ((unif (Pt → Val)).E fun h => (unif Val).E fun y => G h (Function.update h x y))
      = (unif (Pt → Val)).E fun h => (unif Val).E fun y => G (Function.update h x y) h := by
  have i : Function.Involutive fun p : (Pt → Val) × Val => (Function.update p.1 x p.2, p.1 x) :=
    fun p => by simp
  have := E_unif_equiv i.toPerm fun p => G p.1 (Function.update p.1 x p.2)
  rw [E_unif_prod, E_unif_prod] at this
  simpa using this.symm

def nn (Φ : (Pt → Val) → W) : ℝ := (unif (Pt → Val)).E fun h => ‖Φ h‖ ^ 2
def infl (x : Pt) (Φ : (Pt → Val) → W) : ℝ :=
  (unif (Pt → Val)).E fun h => (unif Val).E fun y => ‖Φ h - Φ (Function.update h x y)‖ ^ 2

theorem nn_nonneg (Φ : (Pt → Val) → W) : 0 ≤ nn Φ := E_nonneg _ fun _ => sq_nonneg _
theorem infl_nonneg (x) (Φ : (Pt → Val) → W) : 0 ≤ infl x Φ :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => sq_nonneg _
theorem nn_upd (x) (Φ : (Pt → Val) → W) :
    ((unif Val).E fun y => nn fun h => Φ (Function.update h x y)) = nn Φ := by
  unfold nn
  rw [← E_comm, swap_upd x fun _ t => ‖Φ t‖ ^ 2]; simp

theorem quad (a a' b b' : W) : ‖a - b'‖ ^ 2 + ‖a' - b‖ ^ 2
    ≤ ‖a - b‖ ^ 2 + ‖a' - b'‖ ^ 2 + ‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 := by
  have h := sq_nonneg ‖(a - a') - (b - b')‖
  simp only [norm_sub_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, map_sub] at h ⊢
  linarith

theorem nn_step (x) (Φ Ψ : (Pt → Val) → W) :
    ((unif Val).E fun y => nn fun h => Φ h - Ψ (Function.update h x y))
      ≤ nn (fun h => Φ h - Ψ h) + (infl x Φ + infl x Ψ) / 2 := by
  have a := swap_upd x fun t t' => ‖Φ t - Ψ t'‖ ^ 2
  have b := swap_upd x fun t _ => ‖Φ t - Ψ t‖ ^ 2
  have c := (unif (Pt → Val)).E_mono fun h => (unif Val).E_mono fun y =>
    quad (Φ h) (Φ (Function.update h x y)) (Ψ h) (Ψ (Function.update h x y))
  simp only [E_add, E_const] at b c
  unfold nn infl
  rw [← E_comm]
  linarith
end MaskedHiding
