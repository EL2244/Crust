import Froberg.Dual.Coordinates
/-!
# Matrices of linear forms, and tensor products

An endomorphism of degree one of a free module G is a matrix of linear forms. For any other module B, the tensor
product B ⊗_S G is a sum of copies of B, on which the same matrices act with the variables of B in their entries.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {n : ℕ} {G : ℕ → Submodule F M} {x : Fin n → End F M}

/-- In the coordinates `θ`, a map that commutes with the variables is a matrix of linear forms. The matrix is read
off in degree one. -/
theorem exists_matrixOf (h : IsGenerated G x) {r : ℕ} {θ : M →ₗ[F] (Fin r → (Fin n → ℕ) → F)}
    (hθ : Embeds G (fun s => vectors (Fin r) (ringComponent F n s)) θ)
    (hx : ∀ j m, θ (x j m) = diag (Fin r) (ringVar F n j) (θ m)) (f : End F M) :
    ∃ c : Fin n → Matrix (Fin r) (Fin r) F,
      IsLinearMatrix G x f → ∀ s, ∀ m ∈ G s, θ (f m) = matrixOf c (ringVar F n) (θ m) := by
  have hD := (isFree_ring (F := F) n).isGenerated
  obtain ⟨L, hL⟩ := exists_graded_leftInverse (hD.copies (Fin r)) hθ
  obtain ⟨δ, hδ⟩ := exists_basis_degree_one F n r
  obtain ⟨c, hc⟩ : ∃ c : Fin n → Matrix (Fin r) (Fin r) F,
      ∀ j a b, c j a b = θ (f (L (δ j b))) a 0 :=
    ⟨fun j a b => θ (f (L (δ j b))) a 0, fun _ _ _ => rfl⟩
  have hl := lowersDegree_matrixOf c hD.lowers
  refine ⟨c, fun hf s => ?_⟩
  induction s with
  | zero =>
    intro m hm
    rw [hf.1.1 m hm, map_zero, hl.1 _ (hθ 0 m hm).1]
  | succ s ih =>
    intro m hm
    have h1 : θ (f m) ∈ vectors (Fin r) (ringComponent F n s) := (hθ s _ (hf.1.2 s m hm)).1
    have h2 : matrixOf c (ringVar F n) (θ m) ∈ vectors (Fin r) (ringComponent F n s) := hl.2 s _ (hθ _ m hm).1
    cases s with
    | zero =>
      funext a μ
      by_cases hμ : ∑ i, μ i = 0
      · have e : θ (f (L (θ m))) a 0 = θ (f (L _)) a 0 :=
          congrArg (fun ψ => θ (f (L ψ)) a 0) (hδ (θ m) (hθ _ m hm).1)
        rw [hL _ m hm] at e
        rw [exponent_eq_zero hμ, matrixOf_ringVar_apply, e]
        simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, zero_add]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
      · rw [mem_ringComponent.1 (mem_vectors.1 h1 a) μ hμ, mem_ringComponent.1 (mem_vectors.1 h2 a) μ hμ]
    | succ s =>
      refine sub_eq_zero.1 ((hD.copies (Fin r)).generated s _ (Submodule.sub_mem _ h1 h2) fun j => ?_)
      rw [map_sub, ← hx, (hf.2 j).apply_comm, ih _ ((h.lowers j).2 _ m hm), hx,
        (commute_diag_matrixOf c (hD.commute j)).apply_comm, sub_self]

/-- **Lemma 5.2.** A free module is isomorphic to Sʳ, and its endomorphisms of degree one are matrices. -/
theorem IsFree.exists_matrices (h : IsFree G x) :
    ∃ (r : ℕ) (θ : M →ₗ[F] (Fin r → (Fin n → ℕ) → F)) (c : End F M → Fin n → Matrix (Fin r) (Fin r) F),
      (r : ℝ) = dim (G 0) ∧ Embeds G (fun s => vectors (Fin r) (ringComponent F n s)) θ ∧
      (∀ s, ∀ ψ ∈ vectors (Fin r) (ringComponent F n s), ∃ m ∈ G s, θ m = ψ) ∧
      ∀ f, IsLinearMatrix G x f → ∀ s, ∀ m ∈ G s, θ (f m) = matrixOf (c f) (ringVar F n) (θ m) := by
  obtain ⟨r, θ, hr, hθ, hx⟩ := h.isGenerated.exists_embedding
  choose c hc using exists_matrixOf h.isGenerated hθ hx
  refine ⟨r, θ, c, hr, hθ, fun s ψ hψ => ?_, hc⟩
  have onto : (G s).map θ = vectors (Fin r) (ringComponent F n s) := by
    refine eq_of_le_of_dim_le (Submodule.map_le_iff_le_comap.2 fun m hm => (hθ s m hm).1) ?_
    rw [dim_map_eq θ fun m hm => (hθ s m hm).2, dim_vectors_fin, dim_ringComponent, hr]
    exact h.le_dim s
  exact Submodule.mem_map.1 (onto.ge hψ)

/-- Matrices that commute on the component of degree two of a free module commute on every module. -/
theorem commute_matrixOf_of_degree_two {r : ℕ} {c c' : Fin n → Matrix (Fin r) (Fin r) F}
    (h : ∀ ψ ∈ vectors (Fin r) (ringComponent F n 2),
      matrixOf c (ringVar F n) (matrixOf c' (ringVar F n) ψ) =
        matrixOf c' (ringVar F n) (matrixOf c (ringVar F n) ψ))
    (hx : ∀ i j, Commute (x i) (x j)) : Commute (matrixOf c x : End F (Fin r → M)) (matrixOf c' x) := by
  obtain ⟨mono, mono_zero, mono_succ⟩ := exists_monomials hx
  refine LinearMap.ext fun φ => funext fun a => eval_apply_injective F (LinearMap.ext fun l => ?_)
  obtain ⟨ψ, hψ, e⟩ : ∃ ψ ∈ vectors (Fin r) (ringComponent F n 2),
      ∀ b i j, ψ b (0 + Pi.single i 1 + Pi.single j 1) = l (x i (x j (φ b))) :=
    ⟨fun b μ => if ∑ i, μ i = 2 then l (mono μ (φ b)) else 0, fun b _ =>
      mem_ringComponent.2 fun μ hμ => ite_eq_right hμ,
      fun b i j => (ite_eq_left (by rw [sum_add_single, sum_add_single]; simp)).trans
        (by rw [mono_succ, mono_succ, mono_zero])⟩
  have h1 := congrFun (congrFun (h ψ hψ) a) 0
  simp only [matrixOf_ringVar_apply, e] at h1
  rw [Dual.eval_apply, Dual.eval_apply]
  simpa only [End.mul_apply, matrixOf_apply, map_sum, map_smul, smul_eq_mul] using h1

/-- **The tensor product with a free module** G of rank `r`. Let the endomorphism `f` of G act on Bʳ = B ⊗_S G through
its matrix `c f`. Commuting endomorphisms still commute there. If B is generated by `r'` elements of degree zero,
then B ⊗_S G is a quotient of `r'` copies of G. -/
theorem exists_tensor (h : IsFree G x) :
    ∃ (r : ℕ) (c : End F M → Fin n → Matrix (Fin r) (Fin r) F), (r : ℝ) = dim (G 0) ∧
      (∀ f g, IsLinearMatrix G x f → IsLinearMatrix G x g → Commute f g →
        ∀ (B : Type u) [AddCommGroup B] [Module F B] (τ : Fin n → End F B), (∀ i j, Commute (τ i) (τ j)) →
          Commute (matrixOf (c f) τ : End F (Fin r → B)) (matrixOf (c g) τ)) ∧
      ∀ (B : Type u) [AddCommGroup B] [Module F B] (H : ℕ → Submodule F B) (τ : Fin n → End F B),
        IsGenerated H τ → ∃ (r' : ℕ) (Θ : (Fin r → B) →ₗ[F] (Fin r' → M)), (r' : ℝ) = dim (H 0) ∧
          Embeds (fun s => vectors (Fin r) (H s)) (fun s => vectors (Fin r') (G s)) Θ ∧
          ∀ f, IsLinearMatrix G x f →
            Intertwines (fun s => vectors (Fin r) (H s)) Θ (matrixOf (c f) τ) (diag (Fin r') f) := by
  obtain ⟨r, θ, c, hr, hθ, onto, hc⟩ := h.exists_matrices
  obtain ⟨L, hL⟩ := exists_graded_leftInverse ((isFree_ring (F := F) n).isGenerated.copies (Fin r)) hθ
  refine ⟨r, c, hr, fun f g hf hg hfg B _ _ τ hτ => commute_matrixOf_of_degree_two (fun ψ hψ => ?_) hτ,
    fun B _ _ H τ hH => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := onto 2 ψ hψ
    rw [← hc f hf 2 m hm, ← hc g hg 2 m hm, ← hc f hf 1 _ (hg.1.2 1 m hm),
      ← hc g hg 1 _ (hf.1.2 1 m hm), hfg.apply_comm]
  · obtain ⟨r', θ', hr', hθ', hx'⟩ := hH.exists_embedding
    obtain ⟨Θ, hΘ⟩ : ∃ Θ : (Fin r → B) →ₗ[F] (Fin r' → M), ∀ φ a, Θ φ a = L fun w => θ' (φ w) a :=
      ⟨LinearMap.pi fun a => L.comp (diag (Fin r) ((LinearMap.proj a).comp θ')), fun _ _ => rfl⟩
    have key : ∀ s, ∀ φ ∈ vectors (Fin r) (H s), ∀ a,
        Θ φ a ∈ G s ∧ θ (Θ φ a) = fun w => θ' (φ w) a := by
      intro s φ hφ a
      obtain ⟨m, hm, e⟩ := onto s (fun w => θ' (φ w) a) fun w hw => mem_vectors.1 (hθ' s _ (hφ w hw)).1 a
      rw [hΘ, ← e, hL s m hm]
      exact ⟨hm, rfl⟩
    refine ⟨r', Θ, hr', fun s φ hφ => ⟨fun a _ => (key s φ hφ a).1, fun h0 => ?_⟩,
      fun f hf => ⟨lowersDegree_matrixOf _ hH.lowers, fun s φ hφ => funext fun a => ?_⟩⟩
    · refine funext fun w => (hθ' s _ (mem_vectors.1 hφ w)).2 (funext fun a => ?_)
      have e := (key s φ hφ a).2
      rw [h0, Pi.zero_apply, map_zero] at e
      exact (congrFun e w).symm
    · obtain ⟨h1, h2⟩ := key s φ hφ a
      rw [diag_apply, ← hL _ _ (hf.1.mem h1), hc f hf s _ h1, h2, hΘ]
      refine congrArg L (funext fun w => ?_)
      simp only [matrixOf_apply, map_sum, LinearMap.map_smul, hx', Finset.sum_apply, Pi.smul_apply,
        diag_apply]

end Froberg.Dual
