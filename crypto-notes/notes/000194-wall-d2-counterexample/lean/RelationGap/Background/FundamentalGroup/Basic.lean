import RelationGap.Definitions.Topology
import RelationGap.Background.FundamentalGroup.Cocycles

/-!
# Cocycles and the fundamental group

A cocycle defines a homomorphism on the fundamental group, and there is a tautological cocycle with values in the
fundamental group itself.
-/

noncomputable section

open Set

namespace RelationGap

variable {X Y Γ : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group Γ] {x y z w : X}

/-- A singular 1-simplex, as a path. -/
def _root_.Path.ofEdge (σ : C(Δ 1, X)) (h₀ : σ (vertex 0) = x) (h₁ : σ (vertex 1) = y) : Path x y :=
  ⟨σ.comp I.toSimplex, by simpa, by simpa⟩

@[simp] theorem _root_.Path.toEdge_ofEdge (σ : C(Δ 1, X)) (h₀ : σ (vertex 0) = x) (h₁ : σ (vertex 1) = y) :
    (Path.ofEdge σ h₀ h₁).toEdge = σ := ContinuousMap.ext fun s => congrArg σ (I.toSimplex_affine s)

/-! ## Loops as group elements -/

/-- The element of the fundamental group that a loop stands for. Mathlib composes loops from right to left, and we read
words from left to right, so we take the inverse of the homotopy class. -/
def loopClass (γ : Path x x) : FundamentalGroup X x := (FundamentalGroup.fromPath (.mk γ))⁻¹

theorem loopClass_surjective : Function.Surjective (loopClass (x := x)) :=
  (inv_surjective (G := FundamentalGroup X x)).comp Path.Homotopic.Quotient.mk_surjective

theorem loopClass_eq_iff {γ δ : Path x x} : loopClass γ = loopClass δ ↔ γ.Homotopic δ :=
  (inv_inj (G := FundamentalGroup X x)).trans Path.Homotopic.Quotient.eq

@[simp] theorem loopClass_refl : loopClass (.refl x) = 1 := inv_one (G := FundamentalGroup X x)

@[simp] theorem loopClass_symm (γ : Path x x) : loopClass γ.symm = (loopClass γ)⁻¹ := rfl

@[simp] theorem loopClass_trans (γ δ : Path x x) : loopClass (γ.trans δ) = loopClass γ * loopClass δ :=
  mul_inv_rev (FundamentalGroup.fromPath (.mk δ)) (FundamentalGroup.fromPath (.mk γ))

theorem map_loopClass_eq_one {f : C(X, Y)} {γ : Path x x} :
    FundamentalGroup.map f x (loopClass γ) = 1 ↔ (γ.map f.continuous).Homotopic (.refl _) := by
  rw [← loopClass_eq_iff, loopClass_refl, loopClass, map_inv]; rfl

/-- A cocycle defines a homomorphism on the fundamental group. -/
theorem IsCocycle.exists_hom {c : C(Δ 1, X) → Γ} (hc : IsCocycle univ c) (x : X) :
    ∃ φ : FundamentalGroup X x →* Γ, ∀ γ, φ (loopClass γ) = c γ.toEdge := by
  choose loop hloop using loopClass_surjective (x := x)
  have h (γ) : c (loop (loopClass γ)).toEdge = c γ.toEdge := hc.homotopic (loopClass_eq_iff.1 (hloop _))
  exact ⟨.mk' (fun g => c (loop g).toEdge) <| loopClass_surjective.forall₂.2 fun γ δ => by
    simp only [← loopClass_trans, h, hc.trans], h⟩

/-! ## The tautological cocycle -/

private theorem symm_trans_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    p.symm.trans (p.trans q) = q := by simp [← Path.Homotopic.Quotient.trans_assoc]

section PathConnected

open PathConnectedSpace (somePath)

variable [PathConnectedSpace X]

variable (x) in
/-- A path, closed up to a loop by chosen paths from `x` to its ends. -/
def closeUp (γ : Path y z) : FundamentalGroup X x := loopClass ((somePath x y).trans (γ.trans (somePath x z).symm))

theorem closeUp_congr {y' z' : X} {γ : Path y z} {δ : Path y' z'} (h : ∀ s, γ s = δ s) : closeUp x γ = closeUp x δ := by
  obtain rfl : y = y' := by simpa using h 0
  obtain rfl : z = z' := by simpa using h 1
  rw [DFunLike.ext γ δ h]

theorem closeUp_eq_iff {γ δ : Path y z} : closeUp x γ = closeUp x δ ↔ γ.Homotopic δ := by
  refine loopClass_eq_iff.trans ⟨fun h => ?_, fun h => .hcomp (.refl _) (h.hcomp (.refl _))⟩
  simpa [← Path.Homotopic.Quotient.eq, symm_trans_trans] using
    (Path.Homotopic.refl (somePath x y).symm).hcomp (h.hcomp (.refl (somePath x z)))

theorem closeUp_trans (γ : Path y z) (δ : Path z w) : closeUp x (γ.trans δ) = closeUp x γ * closeUp x δ := by
  rw [closeUp, closeUp, closeUp, ← loopClass_trans, loopClass_eq_iff, ← Path.Homotopic.Quotient.eq]
  simp [symm_trans_trans]

theorem exists_tautological (x : X) :
    ∃ c : C(Δ 1, X) → FundamentalGroup X x, IsCocycle univ c ∧ ∀ γ : Path x x, c γ.toEdge = loopClass γ := by
  let c (σ : C(Δ 1, X)) := closeUp x (.ofEdge σ rfl rfl)
  have hc : IsCocycle univ c := fun σ _ => by
    let side (i : Fin 3) := Path.ofEdge (face i) (face_vertex i 0) (face_vertex i 1)
    have h (i : Fin 3) : c (σ.comp (face i)) = closeUp x ((side i).map σ.continuous) := closeUp_congr fun _ => rfl
    rw [h, h, h]
    exact (closeUp_eq_iff.2 ((SimplyConnectedSpace.paths_homotopic (side 1) ((side 2).trans (side 0))).map σ)).trans
      ((congrArg (closeUp x) (Path.map_trans _ _ σ.continuous)).trans (closeUp_trans _ _))
  let k := loopClass (somePath x x)
  refine ⟨gauge (fun _ => k⁻¹) c, hc.gauge _, fun γ => ?_⟩
  have h₁ : c γ.toEdge = closeUp x γ :=
    closeUp_congr fun s => congrArg γ ((I.lineMap_eq 0 1 s).trans (Icc.convexComb_zero_one s))
  have h₂ : closeUp x γ = k * (loopClass γ * k⁻¹) := by rw [closeUp, loopClass_trans, loopClass_trans, loopClass_symm]
  rw [gauge, h₁, h₂]
  group

end PathConnected

/-! ## Homotopy invariance -/

open scoped ContinuousMap in
theorem HasFundamentalGroup.of_homotopyEquiv (e : X ≃ₕ Y) : HasFundamentalGroup X Γ → HasFundamentalGroup Y Γ := by
  rintro ⟨_, x, ⟨φ⟩⟩
  have track (y : Y) : Joined (e (e.symm y)) y := ⟨e.right_inv.some.evalAt y⟩
  have iso : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd ⟨x⟩
  refine ⟨⟨⟨e x⟩, fun a b => ((track a).symm.trans ?_).trans (track b)⟩, e x, ⟨iso.symm.trans φ⟩⟩
  exact ⟨(PathConnectedSpace.somePath _ _).map e.continuous⟩

end RelationGap
