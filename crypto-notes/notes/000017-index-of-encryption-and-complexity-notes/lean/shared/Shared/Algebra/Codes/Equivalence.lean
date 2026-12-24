import Shared.Algebra.Codes.Dual

/-! # Equivalent codes

Both kinds of equivalence are equivalence relations. They preserve the dimension and the distance, and pass to the duals. -/

open Finset

namespace LinearCode

variable {F ι : Type*} [Field F] {C D E : LinearCode F ι}

theorem mem_restrict_perm {σ : Equiv.Perm ι} {y : ι → F} : y ∈ C.restrict σ ↔ y ∘ σ.symm ∈ C :=
  mem_restrict.trans ⟨fun ⟨c, hc, e⟩ => by subst e; simpa [Function.comp_def] using hc, fun h => ⟨_, h, by ext; simp⟩⟩

theorem permEquivalent_iff : C.PermEquivalent D ↔ ∃ σ : Equiv.Perm ι, C.restrict σ = D :=
  exists_congr fun σ => ⟨fun h => Submodule.ext fun y => by rw [mem_restrict_perm, h]; simp [Function.comp_def],
    fun h x => by rw [← h, mem_restrict_perm]; simp [Function.comp_def]⟩

theorem PermEquivalent.refl (C : LinearCode F ι) : C.PermEquivalent C := ⟨1, fun _ => Iff.rfl⟩

theorem PermEquivalent.symm : C.PermEquivalent D → D.PermEquivalent C
  | ⟨σ, h⟩ => ⟨σ.symm, fun x => by rw [h]; simp [Function.comp_def]⟩

theorem PermEquivalent.trans : C.PermEquivalent D → D.PermEquivalent E → C.PermEquivalent E
  | ⟨σ, h⟩, ⟨τ, h'⟩ => ⟨σ * τ, fun x => (h x).trans (h' _)⟩

theorem PermEquivalent.monomialEquivalent : C.PermEquivalent D → C.MonomialEquivalent D
  | ⟨σ, h⟩ => ⟨σ, 1, fun _ => one_ne_zero, fun x => by simpa [Function.comp_def] using h x⟩

theorem MonomialEquivalent.refl (C : LinearCode F ι) : C.MonomialEquivalent C := (PermEquivalent.refl C).monomialEquivalent

theorem MonomialEquivalent.symm : C.MonomialEquivalent D → D.MonomialEquivalent C
  | ⟨σ, a, ha, h⟩ => ⟨σ.symm, fun i => (a (σ.symm i))⁻¹, fun _ => inv_ne_zero (ha _), fun x => by rw [h]; simp [ha]⟩

theorem MonomialEquivalent.trans : C.MonomialEquivalent D → D.MonomialEquivalent E → C.MonomialEquivalent E
  | ⟨σ, a, ha, h⟩, ⟨τ, b, hb, h'⟩ =>
    ⟨σ * τ, fun i => b i * a (τ i), fun _ => mul_ne_zero (hb _) (ha _), fun x => by rw [h, h']; simp [mul_assoc]⟩

/-- Over `F₂` the two kinds of equivalence are the same. -/
theorem monomialEquivalent_iff_permEquivalent {C D : LinearCode (ZMod 2) ι} : C.MonomialEquivalent D ↔ C.PermEquivalent D := by
  refine ⟨fun ⟨σ, a, ha, h⟩ => ⟨σ, fun x => ?_⟩, PermEquivalent.monomialEquivalent⟩
  have one (i : ι) : a i = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (ha i)
  simpa [one, Function.comp_def] using h x

theorem MonomialEquivalent.dim_eq : C.MonomialEquivalent D → C.dim = D.dim
  | ⟨σ, a, ha, h⟩ => LinearEquiv.finrank_eq
    { toFun := fun x => ⟨_, (h x).1 x.2⟩
      invFun := fun y => ⟨fun i => (a (σ.symm i))⁻¹ * y.1 (σ.symm i), by rw [h]; simp [ha]⟩
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm]
      left_inv := fun x => by ext i; simp [ha]
      right_inv := fun y => by ext i; simp [ha] }

variable [Fintype ι]

theorem MonomialEquivalent.distanceAtLeast [DecidableEq F] {d : ℝ} (h : C.MonomialEquivalent D) (hC : C.DistanceAtLeast d) :
    D.DistanceAtLeast d := by
  obtain ⟨σ, a, ha, h⟩ := h.symm
  intro x hx h0
  have hw : hammingNorm (fun i => a i * x (σ i)) = hammingNorm x := by
    rw [← hammingNorm_comp_equiv σ x]; simp [hammingNorm, ha]
  exact hw ▸ hC _ ((h x).1 hx) (hammingNorm_pos_iff.1 (hw ▸ hammingNorm_pos_iff.2 h0))

theorem PermEquivalent.dual : C.PermEquivalent D → C.dual.PermEquivalent D.dual := by
  rintro ⟨σ, h⟩
  have dot (c x : ι → F) : (c ∘ σ) ⬝ᵥ (x ∘ σ) = c ⬝ᵥ x := Equiv.sum_comp σ fun i => c i * x i
  refine ⟨σ, fun x => ⟨fun hx y hy => ?_, fun hx c hc => dot c x ▸ hx _ ((h c).1 hc)⟩⟩
  obtain ⟨c, rfl⟩ : ∃ c, c ∘ σ = y := ⟨y ∘ σ.symm, by ext; simp⟩
  rw [dot, hx c ((h c).2 hy)]

theorem MonomialEquivalent.dual : C.MonomialEquivalent D → C.dual.MonomialEquivalent D.dual := by
  rintro ⟨σ, a, ha, h⟩
  have dot (c x : ι → F) : (fun i => a i * c (σ i)) ⬝ᵥ (fun i => (a i)⁻¹ * x (σ i)) = c ⬝ᵥ x :=
    Eq.trans (sum_congr rfl fun i _ => by have := ha i; dsimp only; field_simp) (Equiv.sum_comp σ fun i => c i * x i)
  refine ⟨σ, fun i => (a i)⁻¹, fun i => inv_ne_zero (ha i),
    fun x => ⟨fun hx y hy => ?_, fun hx c hc => dot c x ▸ hx _ ((h c).1 hc)⟩⟩
  obtain ⟨c, rfl⟩ : ∃ c : ι → F, (fun i => a i * c (σ i)) = y := ⟨fun i => (a (σ.symm i))⁻¹ * y (σ.symm i), by simp [ha]⟩
  rw [dot, hx c ((h c).2 hy)]

end LinearCode
