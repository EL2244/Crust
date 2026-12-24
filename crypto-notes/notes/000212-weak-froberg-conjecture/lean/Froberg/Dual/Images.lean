import Froberg.Dual.Subspaces
/-!
# Images under the variables

A quotient module with a given component in degree b cannot be arbitrarily small in degree b - j. After
transposition, that component is a subspace `P`, and the quotient must keep the images of `P` under all products of
`j` variables.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
variable {σ σ' : Type}

/-! ## One degree lower -/

/-- The sum of the images of `P` under the maps `v i`. -/
noncomputable def lowerOnce {σ : Type} (v : σ → M →ₗ[F] M') (P : Submodule F M) : Submodule F M' :=
  ⨆ i, P.map (v i)

theorem mem_lowerOnce (v : σ → M →ₗ[F] M') {P : Submodule F M} (i : σ) {m : M} (h : m ∈ P) :
    v i m ∈ lowerOnce v P := Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem h)

theorem lowerOnce_le {v : σ → M →ₗ[F] M'} {P : Submodule F M} {Q : Submodule F M'}
    (h : ∀ i, ∀ m ∈ P, v i m ∈ Q) : lowerOnce v P ≤ Q :=
  iSup_le fun i => Submodule.map_le_iff_le_comap.2 (h i)

theorem lowerOnce_mono (v : σ → M →ₗ[F] M') {P Q : Submodule F M} (h : P ≤ Q) : lowerOnce v P ≤ lowerOnce v Q :=
  lowerOnce_le fun i _ hm => mem_lowerOnce v i (h hm)

theorem lowerOnce_bot (v : σ → M →ₗ[F] M') : lowerOnce v ⊥ = ⊥ := by simp [lowerOnce]

theorem lowerOnce_sup (v : σ → M →ₗ[F] M') (P Q : Submodule F M) :
    lowerOnce v (P ⊔ Q) = lowerOnce v P ⊔ lowerOnce v Q := by
  simp only [lowerOnce, Submodule.map_sup, iSup_sup_eq]

instance [Finite σ] (v : σ → M →ₗ[F] M') (P : Submodule F M) [FiniteDimensional F P] :
    FiniteDimensional F (lowerOnce v P) := Submodule.finiteDimensional_iSup _

/-! ## Several degrees lower -/

/-- The sum of the images of `P` under all products of `j` of the maps `v`. -/
noncomputable def lowerBy {σ : Type} (v : σ → End F M) : ℕ → Submodule F M → Submodule F M
  | 0, P => P
  | j + 1, P => lowerOnce v (lowerBy v j P)

theorem lowerBy_zero {σ : Type} (v : σ → End F M) (P : Submodule F M) : lowerBy v 0 P = P := rfl

theorem lowerBy_succ {σ : Type} (v : σ → End F M) (j : ℕ) (P : Submodule F M) :
    lowerBy v (j + 1) P = lowerOnce v (lowerBy v j P) := rfl

theorem lowerBy_succ' (v : σ → End F M) (j : ℕ) (P : Submodule F M) :
    lowerBy v (j + 1) P = lowerBy v j (lowerOnce v P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [lowerBy_succ, ih, ← lowerBy_succ]

theorem lowerBy_mono (v : σ → End F M) (j : ℕ) {P Q : Submodule F M} (h : P ≤ Q) : lowerBy v j P ≤ lowerBy v j Q := by
  induction j with
  | zero => exact h
  | succ j ih => exact lowerOnce_mono v ih

theorem lowerBy_bot (v : σ → End F M) (j : ℕ) : lowerBy v j ⊥ = ⊥ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [lowerBy_succ, ih, lowerOnce_bot]

theorem lowerBy_sup (v : σ → End F M) (j : ℕ) (P Q : Submodule F M) :
    lowerBy v j (P ⊔ Q) = lowerBy v j P ⊔ lowerBy v j Q := by
  induction j with
  | zero => rfl
  | succ j ih => rw [lowerBy_succ, ih, lowerOnce_sup, ← lowerBy_succ, ← lowerBy_succ]

instance [Finite σ] (v : σ → End F M) (j : ℕ) (P : Submodule F M) [FiniteDimensional F P] :
    FiniteDimensional F (lowerBy v j P) := by
  induction j with
  | zero => assumption
  | succ j ih => rw [lowerBy_succ]; infer_instance

/-- A sequence of subspaces, each of which is mapped into the next, contains the iterated images. -/
theorem lowerBy_le {v : σ → End F M} (H : ℕ → Submodule F M) {P : Submodule F M} (h0 : P ≤ H 0)
    (h : ∀ j i, ∀ m ∈ H j, v i m ∈ H (j + 1)) (j : ℕ) : lowerBy v j P ≤ H j := by
  induction j with
  | zero => exact h0
  | succ j ih => exact lowerOnce_le fun i m hm => h j i m (ih hm)

/-- More variables give larger images. -/
theorem lowerBy_le_of_subfamily {v : σ → End F M} {v' : σ' → End F M} (h : ∀ i, ∃ i', v i = v' i') (j : ℕ)
    (P : Submodule F M) : lowerBy v j P ≤ lowerBy v' j P :=
  lowerBy_le (fun j => lowerBy v' j P) le_rfl (fun j i m hm => by
    obtain ⟨i', e⟩ := h i
    rw [e]
    exact mem_lowerOnce v' i' hm) j

theorem pow_mem_lowerBy (v : σ → End F M) (i : σ) (j : ℕ) {P : Submodule F M} {m : M} (h : m ∈ P) :
    (v i ^ j) m ∈ lowerBy v j P := by
  induction j with
  | zero => rwa [pow_zero, End.one_apply]
  | succ j ih => rw [pow_succ', End.mul_apply]; exact mem_lowerOnce v i ih

/-- A map that intertwines `v` and `v'` on the iterated images of `P` commutes with taking these images. -/
theorem lowerBy_map_on {v : σ → End F M} {v' : σ → End F M'} {Θ : M →ₗ[F] M'} {P : Submodule F M}
    (h : ∀ j i, ∀ m ∈ lowerBy v j P, Θ (v i m) = v' i (Θ m)) (j : ℕ) :
    (lowerBy v j P).map Θ = lowerBy v' j (P.map Θ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lowerBy_succ, lowerBy_succ, ← ih]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (lowerOnce_le fun i m hm => ?_))
      (lowerOnce_le ?_)
    · rw [Submodule.mem_comap, h j i m hm]
      exact mem_lowerOnce v' i (Submodule.mem_map_of_mem hm)
    · rintro i _ ⟨m, hm, rfl⟩
      exact ⟨v i m, mem_lowerOnce v i hm, h j i m hm⟩

theorem lowerBy_map {v : σ → End F M} {v' : σ → End F M'} {Θ : M →ₗ[F] M'} (h : ∀ i m, Θ (v i m) = v' i (Θ m)) (j : ℕ)
    (P : Submodule F M) : (lowerBy v j P).map Θ = lowerBy v' j (P.map Θ) := lowerBy_map_on (fun _ i m _ => h i m) j

/-- The products of `j` of finitely many maps are again finitely many maps. -/
theorem exists_products {σ : Type} [Fintype σ] (v : σ → End F M) (j : ℕ) :
    ∃ (σ' : Type) (_ : Fintype σ') (L : σ' → End F M), ∀ P, lowerOnce L P = lowerBy v j P := by
  induction j with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => 1, fun P => le_antisymm (lowerOnce_le fun _ _ h => h)
      fun m h => mem_lowerOnce (fun _ : Unit => (1 : End F M)) () (P := P) h⟩
  | succ j ih =>
    obtain ⟨σ', _, L, hL⟩ := ih
    refine ⟨σ × σ', inferInstance, fun i => v i.1 * L i.2, fun P => ?_⟩
    rw [lowerBy_succ, ← hL]
    refine le_antisymm (lowerOnce_le fun i m hm => mem_lowerOnce v i.1 (mem_lowerOnce L i.2 hm))
      (lowerOnce_le fun i m hm => ?_)
    have : lowerOnce L P ≤ (lowerOnce (fun i : σ × σ' => v i.1 * L i.2) P).comap (v i) :=
      lowerOnce_le fun i' m hm => mem_lowerOnce (fun i : σ × σ' => v i.1 * L i.2) (i, i') hm
    exact this hm

end Froberg.Dual
