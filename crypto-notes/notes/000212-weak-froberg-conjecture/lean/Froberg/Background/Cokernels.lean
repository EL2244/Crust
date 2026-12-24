import Froberg.Background.Dimension
import Froberg.Background.Series
/-!
# Cokernels of graded maps

A graded space is a family `G e` of finite-dimensional subspaces of some ambient vector space, which plays no
other role. This file defines the Hilbert series of the cokernel of a family of graded maps.
-/
noncomputable section
namespace Froberg
open Module Submodule
open PowerSeries (coeff coeff_mk)

variable {F M α : Type*} [Field F] [AddCommGroup M] [Module F M]

/-- The map `A` has degree `d`. -/
def Raises (G : ℕ → Submodule F M) (A : End F M) (d : ℕ) : Prop := ∀ e, ∀ b ∈ G e, A b ∈ G (e + d)

/-- The maps `x j` have degree one, and under them the space is generated in degree zero. -/
structure Generates {σ : Type*} (G : ℕ → Submodule F M) (x : σ → End F M) : Prop where
  raises : ∀ j, Raises G (x j) 1
  spans : ∀ e (E : Submodule F M), (∀ j, ∀ b ∈ G e, x j b ∈ E) → G (e + 1) ≤ E

/-- The sum ∑ᵢ Aᵢ G_{e - dᵢ} of the images, in degree `e`, of maps `A i` of degrees `d i`. -/
def images (G : ℕ → Submodule F M) (A : α → End F M) (d : α → ℕ) (e : ℕ) : Submodule F M :=
  span F {w | ∃ i c, c + d i = e ∧ ∃ b ∈ G c, A i b = w}

/-- The dimension of the cokernel of these maps in degree `e`. -/
def cokerDim (G : ℕ → Submodule F M) (A : α → End F M) (d : α → ℕ) (e : ℕ) : ℕ :=
  dimModulo (G e) (images G A d e)

/-- The Hilbert series of the cokernel. -/
def cokerSeries (G : ℕ → Submodule F M) (A : α → End F M) (d : α → ℕ) : PowerSeries ℝ :=
  .mk fun e => cokerDim G A d e

variable {G : ℕ → Submodule F M} {A : α → End F M} {d : α → ℕ} {e : ℕ}

@[simp] theorem coeff_cokerSeries : coeff e (cokerSeries G A d) = cokerDim G A d e := coeff_mk _ _

theorem Raises.mem {A : End F M} {d c : ℕ} (h : Raises G A d) {b : M} (hb : b ∈ G c) (he : c + d = e) :
    A b ∈ G e := he ▸ h c b hb

theorem Raises.add {A B : End F M} {d : ℕ} (hA : Raises G A d) (hB : Raises G B d) : Raises G (A + B) d :=
  fun e b hb => add_mem (hA e b hb) (hB e b hb)

theorem _root_.Commute.apply_comm {A B : End F M} (h : Commute A B) (b : M) : A (B b) = B (A b) :=
  LinearMap.congr_fun h.eq b

theorem mem_images (i : α) {c : ℕ} {b : M} (hb : b ∈ G c) (he : c + d i = e) : A i b ∈ images G A d e :=
  subset_span ⟨i, c, he, b, hb, rfl⟩

theorem images_le {E : Submodule F M} (h : ∀ i c, c + d i = e → ∀ b ∈ G c, A i b ∈ E) : images G A d e ≤ E :=
  span_le.2 fun _ ⟨i, c, he, b, hb, hw⟩ => hw ▸ h i c he b hb

/-- To see that a linear map sends the images into `E`, it suffices to look at one `A i` at a time. -/
theorem map_mem_of_mem_images {M' : Type*} [AddCommGroup M'] [Module F M'] (θ : M →ₗ[F] M') {E : Submodule F M'}
    {v : M} (hv : v ∈ images G A d e) (h : ∀ i c, c + d i = e → ∀ b ∈ G c, θ (A i b) ∈ E) : θ v ∈ E :=
  images_le (E := E.comap θ) h hv

theorem images_le_component (hA : ∀ i, Raises G (A i) (d i)) : images G A d e ≤ G e :=
  images_le fun i _ he _ hb => (hA i).mem hb he

/-- Maps of positive degree leave all of degree zero. -/
theorem cokerDim_zero [FiniteDimensional F (G 0)] (hd : ∀ i, 1 ≤ d i) : cokerDim G A d 0 = finrank F (G 0) :=
  dimModulo_eq_finrank fun _ _ hv =>
    (mem_bot F).1 (images_le (fun i c he => absurd (hd i) (by omega)) hv)

/-- Let a family consist of the maps `A (f l)` and one more, `A i`, which commutes with them. Then `A i` acts
on the cokernel C' of the others, with cokernel C, and so HS(C') ≤ HS(C) + z^dᵢ HS(C'). -/
theorem cokerSeries_omit_le [∀ e, FiniteDimensional F (G e)] {β : Type*} (f : β → α) (i : α)
    (cover : ∀ l, l = i ∨ ∃ l', f l' = l) (hA : ∀ l, Raises G (A l) (d l)) (comm : ∀ l, Commute (A i) (A (f l))) :
    cokerSeries G (A ∘ f) (d ∘ f) ≼ cokerSeries G A d + z ^ d i * cokerSeries G (A ∘ f) (d ∘ f) := by
  intro e
  have : FiniteDimensional F (images G A d e) := finiteDimensional_of_le (images_le_component hA)
  have spans : ∀ E : Submodule F M, images G (A ∘ f) (d ∘ f) e ≤ E →
      (∀ c, c + d i = e → ∀ b ∈ G c, A i b ∈ E) → images G A d e ≤ E := fun E hE hi =>
    images_le fun l c he b hb => by
      obtain rfl | ⟨l, rfl⟩ := cover l
      exacts [hi c he b hb, hE (mem_images (A := A ∘ f) l hb he)]
  have loss : dimModulo (images G A d e) (images G (A ∘ f) (d ∘ f) e) ≤
      if d i ≤ e then cokerDim G (A ∘ f) (d ∘ f) (e - d i) else 0 := by
    split_ifs with h
    · refine dimModulo_le_of_map (A i) (fun v _ hv => map_mem_of_mem_images _ hv fun l c he b hb => ?_)
        fun E hE hi => spans E hE fun c he b hb => hi b (by rwa [← he, Nat.add_sub_cancel])
      rw [Function.comp_apply, (comm l).apply_comm]
      exact mem_images (A := A ∘ f) l (hA i c b hb) (by omega)
    · exact (dimModulo_eq_zero_iff.2 (spans _ le_rfl fun c he => by omega)).le
  have := (dimModulo_le_add (G e) (images G A d e) _).trans (Nat.add_le_add_left loss _)
  simp only [map_add, PowerSeries.coeff_X_pow_mul', coeff_cokerSeries]
  exact_mod_cast this

end Froberg
