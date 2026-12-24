import Froberg.Dual.Images
/-!
# Direct sums, and matrices of maps

A direct sum of copies of a space `T` is the space of functions `vectors W T`. It carries two kinds of maps: matrices
whose entries are combinations of given maps, and, when the copies are labelled by powers of t, maps that depend
polynomially on t.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

/-! ## Direct sums -/

theorem vectors_mono (W : Type) {T T' : Submodule F M} (h : T ≤ T') : vectors W T ≤ vectors W T' :=
  Submodule.pi_mono fun _ _ => h

theorem dim_vectors (W : Type) [Fintype W] (T : Submodule F M) [FiniteDimensional F T] :
    dim (vectors W T) = Fintype.card W * dim T := by
  rw [dim, finrank_vectors, Nat.cast_mul, dim]

theorem dim_vectors_fin (r : ℕ) (T : Submodule F M) [FiniteDimensional F T] : dim (vectors (Fin r) T) = r * dim T := by
  rw [dim_vectors, Fintype.card_fin]

theorem dim_prod (P : Submodule F M) (Q : Submodule F M') [FiniteDimensional F P] [FiniteDimensional F Q] :
    dim (P.prod Q) = dim P + dim Q := by
  rw [dim, finrank_submodule_prod, Nat.cast_add, dim, dim]

/-- Functions with values in `T` that vanish outside `J`. -/
def supportedOn {I : Type} (J : Finset I) (T : Submodule F M) : Submodule F (I → M) :=
  (vectors I T ⊓ .pi (↑J)ᶜ fun _ => ⊥).copy {φ | (∀ a, φ a ∈ T) ∧ ∀ a ∉ J, φ a = 0} (by ext; simp)

theorem mem_supportedOn {I : Type} {J : Finset I} {T : Submodule F M} {φ : I → M} :
    φ ∈ supportedOn J T ↔ (∀ a, φ a ∈ T) ∧ ∀ a ∉ J, φ a = 0 := Iff.rfl

open Classical in
/-- Such a function is given by its values on `J`. -/
noncomputable def supportedOnEquiv {I : Type} (J : Finset I) (T : Submodule F M) : supportedOn J T ≃ₗ[F] (J → T) where
  toFun φ a := ⟨φ.1 a, φ.2.1 a⟩
  invFun ψ := ⟨fun a => (if h : a ∈ J then ψ ⟨a, h⟩ else 0 : T), fun _ => SetLike.coe_mem _, fun a h => by simp [h]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by ext a; by_cases h : a ∈ J <;> simp [h, φ.2.2 a]
  right_inv ψ := by ext; simp

instance {I : Type} (J : Finset I) (T : Submodule F M) [FiniteDimensional F T] :
    FiniteDimensional F (supportedOn J T) := (supportedOnEquiv J T).symm.finiteDimensional

theorem dim_supportedOn {I : Type} (J : Finset I) (T : Submodule F M) [FiniteDimensional F T] :
    dim (supportedOn J T) = J.card * dim T := by
  simp [dim, (supportedOnEquiv J T).finrank_eq, finrank_pi_fintype]

/-! ## A map on every copy -/

/-- The map Id ⊗ f, which acts as `f` on every copy. -/
def diag (W : Type) (f : M →ₗ[F] M') : (W → M) →ₗ[F] (W → M') := f.compLeft W

@[simp] theorem diag_apply (W : Type) (f : M →ₗ[F] M') (φ : W → M) (w : W) : diag W f φ w = f (φ w) := rfl

theorem vectors_inf_ker (W : Type) (T : Submodule F M) (f : M →ₗ[F] M') :
    vectors W T ⊓ LinearMap.ker (diag W f) = vectors W (T ⊓ LinearMap.ker f) := by
  ext; simp [funext_iff, forall_and]

section
variable (W : Type)

theorem diag_pow_apply (f : End F M) (k : ℕ) (φ : W → M) (w : W) : (diag W f ^ k) φ w = (f ^ k) (φ w) :=
  (LinearMap.congr_fun (End.commute_pow_left_of_commute (f := .proj w) (g := diag W f) (g₂ := f) rfl k) φ).symm

theorem commute_diag {f g : End F M} (h : Commute f g) : Commute (diag W f) (diag W g) :=
  LinearMap.ext fun φ => funext fun w => h.apply_comm (φ w)

/-- The quotient of a direct sum is the direct sum of the quotients. -/
theorem moduloPowers_vectors {Λ : Type} (T : Submodule F M) (S : Finset Λ) (y : Λ → End F M) (k : Λ → ℕ) :
    moduloPowers (vectors W T) S (fun l => diag W (y l)) k = vectors W (moduloPowers T S y k) := by
  ext φ
  simp only [mem_moduloPowers, mem_vectors, funext_iff, diag_pow_apply, Pi.zero_apply]
  grind

end

/-! ## Matrices -/

/-- The matrix ∑ᵢ cᵢ ⊗ vᵢ, whose entries are linear forms in the maps `v i`. -/
def matrixOf {σ W W' : Type} [Fintype σ] [Fintype W] (c : σ → Matrix W' W F) (v : σ → M →ₗ[F] M') :
    (W → M) →ₗ[F] (W' → M') where
  toFun φ a := ∑ i, ∑ b, c i a b • v i (φ b)
  map_add' φ ψ := by ext; simp [Finset.sum_add_distrib]
  map_smul' t φ := by ext; simp [Finset.smul_sum, smul_comm t]

theorem matrixOf_apply {σ W W' : Type} [Fintype σ] [Fintype W] (c : σ → Matrix W' W F)
    (v : σ → M →ₗ[F] M') (φ : W → M) (a : W') : matrixOf c v φ a = ∑ i, ∑ b, c i a b • v i (φ b) := rfl

section
variable {σ W W' : Type} [Fintype σ] [Fintype W]

theorem matrixOf_mem (c : σ → Matrix W' W F) (v : σ → M →ₗ[F] M') {P : Submodule F M} {Q : Submodule F M'}
    (h : ∀ i, ∀ m ∈ P, v i m ∈ Q) {φ : W → M} (hφ : φ ∈ vectors W P) : matrixOf c v φ ∈ vectors W' Q :=
  mem_vectors.2 fun _ => sum_mem fun i _ => sum_mem fun b _ => Q.smul_mem _ (h i _ (mem_vectors.1 hφ b))

theorem commute_diag_matrixOf (c : σ → Matrix W W F) {v : σ → End F M} {f : End F M}
    (h : ∀ i, Commute f (v i)) : Commute (diag W f) (matrixOf c v) :=
  LinearMap.ext fun φ => funext fun a => by
    simp only [End.mul_apply, diag_apply, matrixOf_apply, map_sum, map_smul, (h _).apply_comm]

theorem matrixOf_add (c c' : σ → Matrix W' W F) (v : σ → M →ₗ[F] M') :
    matrixOf (c + c') v = matrixOf c v + matrixOf c' v :=
  LinearMap.ext fun φ => funext fun a => by
    simp only [LinearMap.add_apply, Pi.add_apply, matrixOf_apply, Matrix.add_apply, add_smul,
      Finset.sum_add_distrib]

theorem matrixOf_smul (t : F) (c : σ → Matrix W' W F) (v : σ → M →ₗ[F] M') : matrixOf (t • c) v = t • matrixOf c v :=
  LinearMap.ext fun φ => funext fun a => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, matrixOf_apply, Matrix.smul_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum]

end

/-! ## Polynomials in t -/

/-- The map ∑_b t^b Y_b, where t^b acts on functions by composition with `up b`. -/
def shiftSum {I β : Type} [Fintype β] (up : β → I → I) (Y : β → End F M) : End F (I → M) where
  toFun φ a := ∑ b, Y b (φ (up b a))
  map_add' φ ψ := by ext; simp [Finset.sum_add_distrib]
  map_smul' t φ := by ext; simp [Finset.smul_sum]

theorem shiftSum_apply {I β : Type} [Fintype β] (up : β → I → I) (Y : β → End F M) (φ : I → M) (a : I) :
    shiftSum up Y φ a = ∑ b, Y b (φ (up b a)) := rfl

/-- The transpose of Y(t) = Y₀ + ⋯ + t^g Y_g, on sequences of coefficients. -/
abbrev polyMap {g : ℕ} (Y : Fin (g + 1) → End F M) : End F (ℕ → M) :=
  shiftSum (fun (b : Fin (g + 1)) (a : ℕ) => a + b.1) Y

end Froberg.Dual
