import EKEM.Background.Forms

/-! # Removing hyperbolic planes from a self-dual code

Let `W` be a self-orthogonal subspace. The codewords that are orthogonal to `W`, taken modulo `W`, form a code in
`W^⊥ / W`, which the paper calls `red`. It is self-dual if the original code is. A *frame* identifies `W^⊥` with
`V' × W`, for a standard space `V'`. -/

noncomputable section
namespace EKEM
open Module Submodule

variable {M V V' W : Type} [AddCommGroup M] [Module F M] [QuadraticSpace F M]
  [AddCommGroup V] [Module F V] [QuadraticSpace F V] [AddCommGroup V'] [Module F V'] [QuadraticSpace F V']
  [AddCommGroup W] [Module F W]

/-- The image of `j` is `W^⊥`, and `V'` is isometric to `W^⊥ / W`. -/
structure IsFrame (j : V' × W →ₗ[F] V) : Prop where
  form_eq : ∀ p q, form (j p) (j q) = form p.1 q.1
  eq_zero : ∀ u, j (0, u) = 0 → u = 0
  finrank_eq : finrank F V = finrank F V' + 2 * finrank F W

/-- The image of `Z ⊓ W^⊥` in `W^⊥ / W`. -/
def red (j : V' × W →ₗ[F] V) (Z : Submodule F V) : Submodule F V' := (Z.comap j).map (.fst F V' W)

omit [QuadraticSpace F V] [QuadraticSpace F V'] in
theorem mem_red {j : V' × W →ₗ[F] V} {Z : Submodule F V} {x : V'} : x ∈ red j Z ↔ ∃ u, j (x, u) ∈ Z := by simp [red]

variable (M) in
/-- The same frame beside another summand. -/
def widen (j : V' × W →ₗ[F] V) : (M × V') × W →ₗ[F] M × V where
  toFun p := (p.1.1, j (p.1.2, p.2))
  map_add' p q := Prod.ext rfl (j.map_add (p.1.2, p.2) (q.1.2, q.2))
  map_smul' c p := Prod.ext rfl (j.map_smul c (p.1.2, p.2))

namespace IsFrame
variable {j : V' × W →ₗ[F] V}

theorem injective (h : IsFrame j) : Function.Injective j := (injective_iff_map_eq_zero j).2 fun ⟨x, u⟩ zero => by
  obtain rfl : x = 0 := QuadraticSpace.nondegenerate x fun y => by simpa [zero] using (h.form_eq (x, u) (y, 0)).symm
  rw [h.eq_zero u zero]
  rfl

variable [Finite V] [Finite V'] [Finite W]

theorem widen [Finite M] (h : IsFrame j) : IsFrame (widen M j) where
  form_eq p q := congrArg (form p.1.1 q.1.1 + ·) (h.form_eq (p.1.2, p.2) (q.1.2, q.2))
  eq_zero u zero := h.eq_zero u (congrArg Prod.snd zero)
  finrank_eq := by rw [finrank_prod, finrank_prod, h.finrank_eq, add_assoc]

theorem ortho_range (h : IsFrame j) : (LinearMap.range j).ortho = LinearMap.range (j ∘ₗ .inr F V' W) := by
  refine (eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨u, rfl⟩ _ ⟨p, rfl⟩
    simp [h.form_eq]
  · have := (LinearMap.range j).finrank_add_finrank_ortho
    rw [LinearMap.finrank_range_of_inj h.injective, finrank_prod, h.finrank_eq] at this
    rw [LinearMap.finrank_range_of_inj (f := j ∘ₗ .inr F V' W) (h.injective.comp LinearMap.inr_injective)]
    omega

theorem selfDual_red (h : IsFrame j) {Z : Submodule F V} (hZ : Z.SelfDual) : (red j Z).SelfDual := by
  refine le_antisymm (fun x hx => ?_) fun x hx y hy => ?_
  · have : j (x, 0) ∈ (Z ⊓ LinearMap.range j).ortho := by
      rintro _ ⟨hp, p, rfl⟩
      exact (h.form_eq _ _).trans (hx _ (mem_red.2 ⟨p.2, hp⟩))
    rw [ortho_inf, hZ, h.ortho_range] at this
    obtain ⟨z, hz, _, ⟨u, rfl⟩, sum⟩ := mem_sup.1 this
    rw [eq_sub_of_add_eq sum, LinearMap.comp_apply, ← map_sub] at hz
    exact mem_red.2 ⟨-u, by simpa using hz⟩
  · obtain ⟨u, hu⟩ := mem_red.1 hx
    obtain ⟨v, hv⟩ := mem_red.1 hy
    exact (h.form_eq (y, v) (x, u)).symm.trans (hZ.form_eq_zero hv hu)

end IsFrame

/-! ## Spaces that have self-dual codes -/

variable (V) in
class Split : Prop where
  exists_selfDual : ∃ Z : Submodule F V, Z.SelfDual

theorem IsFrame.split [Finite V] [Finite V'] [Finite W] [Split V'] {j : V' × W →ₗ[F] V} (h : IsFrame j) : Split V := by
  obtain ⟨C, hC⟩ := Split.exists_selfDual (V := V')
  refine ⟨LinearMap.range (j ∘ₗ C.subtype.prodMap .id), selfDual_of_finrank ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact (h.form_eq _ _).trans (hC.form_eq_zero q.1.2 p.1.2)
  · rw [LinearMap.finrank_range_of_inj (f := j ∘ₗ C.subtype.prodMap .id)
      (h.injective.comp (Subtype.val_injective.prodMap Function.injective_id)), finrank_prod, h.finrank_eq,
      ← hC.finrank_eq, mul_add]

theorem six_mul_six : (6 : F) * 6 = -1 := by decide

/-- A shorter word can be written on some of the coordinates of a longer one. -/
theorem exists_isometric {ι ι' : Type} [Fintype ι] [Fintype ι'] (h : Fintype.card ι ≤ Fintype.card ι') :
    ∃ e : (ι → F) →ₗ[F] ι' → F, Function.Injective e ∧ ∀ x y, e x ⬝ᵥ e y = x ⬝ᵥ y := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let e : (ι → F) →ₗ[F] ι' → F := ∑ i, (LinearMap.proj i : (ι → F) →ₗ[F] F).smulRight (Pi.single (f i) 1)
  have dot (x y) : e x ⬝ᵥ e y = x ⬝ᵥ y := by
    simp [e, dotProduct_sum, Finset.sum_apply, Pi.single_apply]
    simp [dotProduct, mul_comm]
  exact ⟨e, QuadraticSpace.injective_of_form dot, dot⟩

/-- The words `(u, 6 u)` form a self-orthogonal code. -/
theorem exists_selfOrthogonal {N k : ℕ} (h : 2 * k ≤ N) : ∃ X : Code N, X ≤ X.ortho ∧ finrank F X = k := by
  obtain ⟨e, inj, dot⟩ := exists_isometric (ι := Fin k ⊕ Fin k) (ι' := Fin N) (by simp; omega)
  let double : (Fin k → F) →ₗ[F] Fin k ⊕ Fin k → F := .pi (Sum.elim .proj fun i => (6 : F) • .proj i)
  refine ⟨LinearMap.range (e ∘ₗ double), ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    refine (dot _ _).trans ?_
    have (x y : F) : 6 * x * (6 * y) = -(x * y) := by linear_combination x * y * six_mul_six
    simp [double, dotProduct, this]
  · rw [LinearMap.finrank_range_of_inj (f := e ∘ₗ double) fun u v eq => funext fun i => (congrFun (inj eq) (.inl i) :)]
    simp

theorem selfDual_horizontal : (LinearMap.ker (.snd F _ _ : Block →ₗ[F] Fin w → F)).SelfDual :=
  Submodule.ext fun y => ⟨fun h => funext fun i => by simpa [form_block, blockDot] using h (Pi.single i 1, 0) rfl,
    fun (h : y.2 = 0) x (hx : x.2 = 0) => by simp [form_block, blockDot, h, hx]⟩

instance : Split Word := by
  obtain ⟨X, le, dim⟩ := exists_selfOrthogonal (N := n) (k := half) (two_mul half).le
  exact ⟨_, (selfDual_of_finrank le (by simp [dim, two_mul])).prod (selfDual_horizontal.prod selfDual_horizontal)⟩

end EKEM
