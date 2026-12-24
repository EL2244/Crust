import CliqueCounting.Algorithm.Cost

/-!
# Dividing the parts into groups (the beginning of Section 4)

The `k` parts are divided into groups for `u`, `v`, `x`, the two pieces of `y`, and `z`. Every edge of a clique then lies within
one tuple or between two.
-/

namespace CliqueCounting

open Complexity.WordRAM Finset Model Sum

section
variable {R : Type} [CommRing R] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] {k n u x y₁ y₂ z : ℕ}
  (e : VertexPair k n → R)

/-- The edges that lead from the tuple `s`, whose vertices lie in the parts `f`, to later parts of the tuple `t`. -/
def forward (f : ι → Fin k) (g : κ → Fin k) (s : ι → Fin n) (t : κ → Fin n) : R :=
  ∏ i, ∏ j, if f i < g j then e ((f i, s i), (g j, t j)) else 1

/-- `[s]`, the product of the edges within a tuple. -/
def within (f : ι → Fin k) (s : ι → Fin n) : R := forward e f f s s

/-- `[s, t]`, the product of the edges between two tuples. -/
def between (f : ι → Fin k) (g : κ → Fin k) (s : ι → Fin n) (t : κ → Fin n) : R :=
  forward e f g s t * forward e g f t s

theorem within_elim (f : ι ⊕ ι' → Fin k) (s : ι → Fin n) (s' : ι' → Fin n) : within e f (Sum.elim s s') =
    within e (f <| inl ·) s * within e (f <| inr ·) s' * between e (f <| inl ·) (f <| inr ·) s s' := by
  simp only [within, between, forward, Fintype.prod_sum_type, prod_mul_distrib, elim_inl, elim_inr]
  ring

theorem between_elim (f : κ → Fin k) (g : ι ⊕ ι' → Fin k) (s : κ → Fin n) (t : ι → Fin n) (t' : ι' → Fin n) :
    between e f g s (Sum.elim t t') = between e f (g <| inl ·) s t * between e f (g <| inr ·) s t' := by
  simp only [between, forward, Fintype.prod_sum_type, prod_mul_distrib, elim_inl, elim_inr]
  ring

/-- The parts may have any names. -/
theorem cliqueSum_eq_sum_within [DecidableEq ι] (σ : ι ≃ Fin k) : cliqueSum e = ∑ s, within e σ s := by
  refine Fintype.sum_equiv (σ.symm.arrowCongr (.refl _)) _ _ fun a => ?_
  simp only [← filter_lt_eq_Ioi, prod_filter, ← σ.prod_comp]
  rfl

/-- The weights of the tuples, when `σ` assigns the parts to the groups. -/
def grouped (σ : Fin u ⊕ Fin u ⊕ Fin x ⊕ Fin y₁ ⊕ Fin y₂ ⊕ Fin z → Fin k) :
    Weights R (Fin u → Fin n) (Fin x → Fin n) ((Fin y₁ → Fin n) × (Fin y₂ → Fin n)) (Fin z → Fin n) :=
  let U i := σ (inl i)
  let V i := σ (inr (inl i))
  let X i := σ (inr (inr (inl i)))
  let Y₁ i := σ (inr (inr (inr (inl i))))
  let Y₂ i := σ (inr (inr (inr (inr (inl i)))))
  let Z i := σ (inr (inr (inr (inr (inr i)))))
  { x := within e X
    y y := within e Y₁ y.1 * within e Y₂ y.2 * between e Y₁ Y₂ y.1 y.2
    z := within e Z
    xy x y := between e X Y₁ x y.1 * between e X Y₂ x y.2
    xz := between e X Z
    yz y z := between e Y₁ Z y.1 z * between e Y₂ Z y.2 z
    uv u v := within e U u * within e V v * between e U V u v
    ux := between e U X
    vx := between e V X
    uy u y := between e U Y₁ u y.1 * between e U Y₂ u y.2
    vy v y := between e V Y₁ v y.1 * between e V Y₂ v y.2
    uz := between e U Z
    vz := between e V Z }

theorem cliqueSum_eq_Φ (σ : Fin u ⊕ Fin u ⊕ Fin x ⊕ Fin y₁ ⊕ Fin y₂ ⊕ Fin z ≃ Fin k) : cliqueSum e = (grouped e σ).Φ := by
  have split {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (F : (ι ⊕ κ → Fin n) → R) :
      ∑ a, F a = ∑ s, ∑ t, F (Sum.elim s t) :=
    ((Equiv.sumArrowEquivProdArrow ι κ (Fin n)).symm.sum_comp F).symm.trans (Fintype.sum_prod_type _)
  simp only [cliqueSum_eq_sum_within e σ, split, Weights.Φ, Weights.triangles, Fintype.sum_prod_type]
  iterate 6 refine sum_congr rfl fun _ _ => ?_
  simp only [within_elim, between_elim, Weights.T, Weights.A, Weights.B, grouped]
  ring

end

variable {α : ℝ} {R : ℕ → Type} [∀ n, CommRing (R n)] {M : Model α R} {k : ℕ} {e : ∀ n, VertexPair k n → R n}

/-- Each of these products takes `O(1)` operations. -/
theorem has_forward (he : M.Has e) {a b : ℕ} (f : Fin a → Fin k) (g : Fin b → Fin k) : M.Has₂ fun n => forward (e n) f g := by
  refine Has.prod _ fun i => .prod _ fun j => ?_
  by_cases lt : f i < g j
  · simp only [ite_eq_left lt]
    exact he.entry (Lookup.self.map fun h => by fast)
  · simpa only [ite_eq_right lt] using M.has_one

/-- The clique sum has the form (4.1), for any sizes of the groups. -/
theorem exists_weights (he : M.Has e) (u x y₁ y₂ z : ℕ) (total : 2 * u + x + y₁ + y₂ + z = k) :
    ∃ W : ∀ n, Weights (R n) (Fin u → Fin n) (Fin x → Fin n) ((Fin y₁ → Fin n) × (Fin y₂ → Fin n)) (Fin z → Fin n),
      M.HasWeights W ∧ ∀ n, cliqueSum (e n) = (W n).Φ := by
  have σ : Fin u ⊕ Fin u ⊕ Fin x ⊕ Fin y₁ ⊕ Fin y₂ ⊕ Fin z ≃ Fin k := Fintype.equivOfCardEq (by simp; omega)
  have inner {a} (f : Fin a → Fin k) : M.Has fun n => within (e n) f := (has_forward he f f).entry .self .self
  have outer {a b} (f : Fin a → Fin k) (g : Fin b → Fin k) : M.Has₂ fun n => between (e n) f g :=
    .mul (has_forward he f g) (has_forward he g f).entry
  exact ⟨fun n => grouped (e n) σ,
    { x := inner _, z := inner _, xz := outer .., ux := outer .., vx := outer .., uz := outer .., vz := outer ..
      y := .mul (.mul (inner _).entry (inner _).entry) (outer ..)
      uv := .mul (.mul (inner _).entry (inner _).entry) (outer ..)
      yz := .mul (outer ..).entry (outer ..).entry
      uy := .mul (outer ..).entry (outer ..).entry
      vy := .mul (outer ..).entry (outer ..).entry
      split := ⟨_, _, outer .., outer .., fun _ _ _ => rfl⟩ },
    fun n => cliqueSum_eq_Φ (e n) σ⟩

end CliqueCounting
