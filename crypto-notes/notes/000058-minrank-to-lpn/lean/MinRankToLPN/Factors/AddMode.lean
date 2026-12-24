import MinRankToLPN.Factors.Pad
import MinRankToLPN.Factors.Tables

/-!
# Adding a factor: the algebra (in place of Lemmas 10.2(a) and 10.3)

A binary table is substituted for the left factors of a pad with two modes. Each of its products gains the right factor of the pad, so
the result is a table with one more factor. The new mode gets the number 0.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K I B S R ι C : Type} [Field K] [Algebra F2 K] [Fintype I] [Fintype R] {g r r' u f v w : ℕ}

/-- The tensor product of the vectors `y u`. -/
def outer (y : Fin g → I → F2) (i : Fin g → I) : F2 := ∏ u, y u (i u)

theorem codeword_outer {V : Type} [AddCommGroup V] [Module F2 V] (T : (Fin (g + 1) → I) → V) (y : Fin (g + 1) → I → F2) :
    codeword T (outer y) = codeword (codeword (fun i i₀ => T (Fin.cons i₀ i)) (outer (Fin.tail y))) (y 0) := by
  rw [codeword, ← (Fin.consEquiv fun _ => I).sum_comp, Fintype.sum_prod_type]
  simp only [codeword, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, outer, Fin.prod_univ_succ, mul_smul]
  rfl

/-- The difference between the tensor of a table and its products. -/
def error (T : Table K g r I B S) (i : Fin (g + 1) → I) (c : (Fin (g + 1) → B) × S) : K :=
  T.tensor i c + ∑ ι, ∏ u, T.factor u ι (c.1 u) c.2 (i u)

/-- That difference, with all modes but the first contracted. -/
def residue (T : Table K g r I B S) (y : Fin g → I → F2) (c : (Fin (g + 1) → B) × S) : I → K :=
  codeword (fun i i₀ => error T (Fin.cons i₀ i) c) (outer y)

/-- The tables share their secrets, and the multilinear forms `W` vanish at all of these. -/
def VanishTogether (T : C → Table K g r I B S) (W : (Fin (g + 1) → I) → ι → F2) (v w : ℕ) : Prop :=
  ∃ (V : Fin (g + 1) → Submodule F2 (I → F2)) (J : Submodule K (I → K)), (∀ u, v ≤ finrank F2 (V u)) ∧ finrank K J ≤ w ∧
    (∀ y, (∀ u, y u ∈ V u) → codeword W (outer y) = 0) ∧
    ∀ j c y, (∀ u, y u ∈ V (Fin.succ u)) → residue (T j) y c ∈ vanishingOn K (V 0) ⊔ J

theorem VanishTogether.shareSecrets {copies : ℕ} {T : Fin copies → Table K g r I B S} {W : (Fin (g + 1) → I) → ι → F2}
    (h : VanishTogether T W v w) (small : w ≤ card I) : ShareSecrets T v w := by
  obtain ⟨V, J, large, hJ, -, mem⟩ := h
  obtain ⟨J', le, dim⟩ := J.exists_ge_finrank_eq hJ (by rwa [finrank_fintype_fun_eq_card])
  obtain ⟨b, -, rfl⟩ := J'.exists_linearIndependent_span_eq dim
  refine ⟨V 0, fun u => V u.succ, b, large 0, fun u => large _, fun j c y hy => ?_⟩
  obtain ⟨z₀, vanish, z, hz, eq⟩ := Submodule.mem_sup.1 (mem j c y hy)
  refine ⟨z, le hz, fun y₀ h₀ => (codeword_outer (error (T j) · c) (Fin.cons y₀ y)).trans ?_⟩
  rw [Fin.tail_cons, Fin.cons_zero, ← residue, ← eq, codeword_add_left, vanish y₀ h₀, zero_add]
  rfl

/-- For binary tables, a few more conditions on the secrets make the remainder zero. -/
theorem VanishTogether.exact {T : C → Table F2 g r I B S} {W : (Fin (g + 1) → I) → ι → F2} (h : VanishTogether T W (v + w) w) :
    ∃ V : Fin (g + 1) → Submodule F2 (I → F2), (∀ u, v ≤ finrank F2 (V u)) ∧
      ∀ y, (∀ u, y u ∈ V u) → codeword W (outer y) = 0 ∧ ∀ j, codeword (error (T j)) (outer y) = 0 := by
  obtain ⟨V, J, large, hJ, forms, mem⟩ := h
  refine ⟨fun u => V u ⊓ J.perp, fun u => (codimLE_perp hJ).le_finrank_inf (large u), fun y hy =>
    ⟨forms y fun u => (hy u).1, fun j => funext fun c => ?_⟩⟩
  obtain ⟨z₀, vanish, z, hz, eq⟩ := Submodule.mem_sup.1 (mem j c (Fin.tail y) fun u => (hy _).1)
  rw [codeword_at, codeword_outer, ← residue, ← eq, codeword_add_left, vanish _ (hy 0).1, zero_add]
  exact (codeword_eq_dotProduct z _).trans (Submodule.mem_perp.1 (hy 0).2 z hz)

/-- A tensor with two modes, read as one with `g + 1` modes. -/
def attach (T : (Fin g → I) → (Fin g → B) × S × B → I → K) (i : Fin (g + 1) → I) (c : (Fin (g + 1) → B) × S) : K :=
  T (Fin.tail i) (Fin.tail c.1, c.2, c.1 0) (i 0)

variable {unused : ℕ} (e : Fin r' ≃ (R × Fin r) ⊕ Fin unused)

/-- Each right factor `β` is put in front of each old product. The products are numbered by `e`. -/
def addFactor (β : S → R → B → I → K) (α : Fin (g + 1) → Fin r → B → S × R → I → F2) (u : Fin (g + 1 + 1)) (ι : Fin r') (b : B)
    (ℓ : S) (i : I) : K :=
  (e ι).elim (fun k => Fin.cons (α := fun _ => K) (β ℓ k.1 b i) (fun u => algebraMap F2 K (α u k.2 b (ℓ, k.1) i)) u) fun _ => 0

omit [Fintype I] [Fintype R] in
theorem isBit_addFactor (β : S → R → B → I → K) (α) {u : Fin (g + 1 + 1)} (hu : u ≠ 0) (ι b ℓ i) :
    IsBit (addFactor e β α u ι b ℓ i) := by
  obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero hu
  unfold addFactor IsBit
  rcases e ι with k | _
  · rcases F2.eq_zero_or_one (α u k.2 b (ℓ, k.1) i) with h | h <;> simp [h]
  · exact .inl rfl

/-- The table `T`, substituted in the pad `p` with the forms `U` and `P`. -/
def addMode (p : Pad K (Fin (g + 1) → I) (Fin (g + 1) → B) S B I u f R) (T : Table F2 g r I B (S × R))
    (U : (Fin (g + 1) → I) → Fin u → F2) (P : (Fin (g + 1) → I) → Fin f → I → F2) : Table K (g + 1) r' I B S :=
  ⟨attach (p.tensor U P T.tensor), addFactor e p.right T.factor⟩

/-- The new products cancel the old ones, so the new remainder is the pad with the old remainder substituted. -/
theorem residue_addMode (p : Pad K (Fin (g + 1) → I) (Fin (g + 1) → B) S B I u f R) (T U P y c) :
    residue (addMode e p T U P) y c = codeword (p.tensor U P (error T)) (outer y) (Fin.tail c.1, c.2, c.1 0) := by
  rw [codeword_at, residue]
  congr 1
  funext i i₀
  have products : ∑ ι, ∏ u, addFactor e p.right T.factor u ι (c.1 u) c.2 (Fin.cons (α := fun _ => I) i₀ i u) =
      ∑ k, (∑ ι, ∏ u, T.factor u ι (c.1 u.succ) (c.2, k) (i u)) • p.right c.2 k (c.1 0) i₀ := by
    rw [← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [addFactor, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ (n := g + 1), Fin.cons_zero,
      Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_prod, mul_comm]
  simp only [error, addMode, products, attach, Fin.tail_cons, Fin.cons_zero, Pad.tensor, Pi.add_apply, mix_apply,
    Finset.sum_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, Fin.tail]
  ring

/-- If the forms of the pads vanish at the old secrets and on a large subspace of the new mode, the new tables share their secrets. -/
theorem vanishTogether_addMode [Fintype C] {n : ℕ} {p : C → Pad K (Fin (g + 1) → I) (Fin (g + 1) → B) S B I u f R}
    (thin : ∀ j, (p j).Thin n w) {T : C → Table F2 g r I B (S × R)} {U : C → (Fin (g + 1) → I) → Fin u → F2}
    {P : C → (Fin (g + 1) → I) → Fin f → I → F2} {W : (Fin (g + 1) → I) → ι → I → F2}
    {V₀ : Submodule F2 (I → F2)} {V : Fin (g + 1) → Submodule F2 (I → F2)} (large₀ : v + card C * n ≤ finrank F2 V₀)
    (large : ∀ u, v ≤ finrank F2 (V u))
    (old : ∀ y, (∀ u, y u ∈ V u) → ∀ j, codeword (U j) (outer y) = 0 ∧ codeword (error (T j)) (outer y) = 0)
    (new : ∀ y, (∀ u, y u ∈ V u) → ∀ y₀ ∈ V₀,
      (∀ j q, codeword (P j) (outer y) q ⬝ᵥ y₀ = 0) ∧ ∀ k, codeword W (outer y) k ⬝ᵥ y₀ = 0) :
    VanishTogether (fun j => addMode e (p j) (T j) (U j) (P j)) (fun i k => W (Fin.tail i) k (i 0)) v (card C * w) := by
  choose N thin mem using thin
  obtain ⟨Z, J, hZ, hJ, le⟩ := IsThin.finset_sup thin Finset.univ
  refine ⟨Fin.cons (V₀ ⊓ Z) V, J, Fin.cases (hZ.le_finrank_inf large₀) large, hJ, fun y hy => funext fun k => ?_,
    fun j c y hy => ?_⟩
  · refine Eq.trans ?_ ((new (Fin.tail y) (fun u => hy u.succ) _ (hy 0).1).2 k)
    rw [codeword_at, codeword_outer, codeword_eq_dotProduct, codeword_at W]
    rfl
  · have := (p j).contract_mem (error (T j)) (mem j) (old y hy j).1 (fun y₀ h₀ => (new y hy y₀ h₀).1 j)
      (Fin.tail c.1, c.2, c.1 0)
    rw [(old y hy j).2, map_zero, Pi.zero_apply, add_zero, ← residue_addMode e] at this
    exact sup_le (le_sup_of_le_left (vanishingOn_anti (inf_le_left (b := Z)))) (((Finset.le_sup (Finset.mem_univ j)).trans le).trans
      (sup_le_sup_right (vanishingOn_anti inf_le_right) J)) this

end MinRankToLPN.Factors
