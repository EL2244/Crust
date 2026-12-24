import Shared.Algebra.Representations.Orthogonality

/-! # Maschke's theorem: a representation is an orthogonal sum of irreducible ones -/

noncomputable section

open Finset Matrix Module

namespace UnitaryRep

universe u

variable {G : Type u} {ι m n : Type*} [Group G] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {σ : UnitaryRep G m} {ρ : UnitaryRep G n} {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {φ : ∀ i, UnitaryRep G (d i)}

/-- A nonzero invariant subspace contains an irreducible one. -/
theorem IsInvariant.exists_irreducible {W : Submodule ℂ (n → ℂ)} (hW : ρ.IsInvariant W) (h0 : W ≠ ⊥) :
    ∃ (k : ℕ) (σ : UnitaryRep G (Fin k)), σ.IsIrreducible ∧ ∃ V ∈ intertwiners σ ρ, Vᴴ * V = 1 ∧ ∀ v, V *ᵥ v ∈ W := by
  induction hk : finrank ℂ W using Nat.strong_induction_on generalizing W with | _ k ih => ?_
  obtain ⟨σ, V, hV, hiso, hr⟩ := hW.exists_rep
  by_contra hno
  refine hno ⟨_, σ, ⟨⟨0, Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 h0)⟩, fun U hU => ?_⟩, V, hV, hiso,
    fun v => hr.le ⟨v, rfl⟩⟩
  by_contra! hne
  have hlt : finrank ℂ U < k := by simpa [hk] using Submodule.finrank_lt_finrank_of_lt hne.2.lt_top
  obtain ⟨k', τ, hτ, V', hV', hiso', hmem⟩ := ih _ ((Submodule.finrank_map_le V.mulVecLin U).trans_lt hlt) (hU.map hV)
    (fun h => hne.1 (eq_bot_iff.2 fun v hv => by
      have : V *ᵥ v = 0 := h.le ⟨v, hv, rfl⟩
      simpa [hiso] using congrArg (Vᴴ *ᵥ ·) this)) rfl
  exact hno ⟨k', τ, hτ, V', hV', hiso', fun v => hr.le (LinearMap.map_le_range (hmem v))⟩

/-- The copies of an irreducible representation in `ρ` can be chosen orthogonal. -/
theorem IsIrreducible.exists_isometries (hσ : σ.IsIrreducible) (ρ : UnitaryRep G n) {a : ℕ} (ha : multiplicity σ ρ = a) :
    ∃ V : Fin a → Matrix n m ℂ, (∀ k, V k ∈ intertwiners σ ρ) ∧ (∀ k l, (V k)ᴴ * V l = if k = l then 1 else 0) ∧
      ∀ T ∈ intertwiners σ ρ, ∃ c : Fin a → ℂ, T = ∑ k, c k • V k := by
  obtain ⟨U, hU, hr⟩ := exists_isometry_range_eq (ι := Fin a) (ρ.tensor σ.dual).invariants
    (by rw [Fintype.card_fin, ← ha, multiplicity_eq_finrank_invariants])
  have hm : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hσ.card_pos.ne'
  obtain ⟨s, hs⟩ : ∃ s : ℂ, star s * s = Fintype.card m :=
    ⟨(√(Fintype.card m) : ℝ), by simp [← Complex.ofReal_mul]⟩
  have hs0 : s ≠ 0 := right_ne_zero_of_mul (hs ▸ hm)
  have hmem (k) : s • of (fun x y => U (x, y) k) ∈ intertwiners σ ρ :=
    Submodule.smul_mem _ _ (mem_invariants_tensor_dual.1 (hr.le ⟨Pi.single k 1, mulVec_single_one U k⟩))
  refine ⟨_, hmem, fun k l => ?_, fun T hT => ?_⟩
  · have ht : ((of fun x y => U (x, y) k)ᴴ * of fun x y => U (x, y) l).trace = (Uᴴ * U) k l := by
      rw [mul_apply, Fintype.sum_prod_type, sum_comm]; rfl
    rw [hσ.eq_trace_smul_one (mul_mem_intertwiners (conjTranspose_mem_intertwiners (hmem k)) (hmem l)),
      conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, trace_smul, ht, hU, smul_eq_mul,
      mul_div_cancel_left₀ _ hm, one_apply]
    split_ifs <;> simp
  · obtain ⟨c, hc⟩ := hr.ge (mem_invariants_tensor_dual.2 hT)
    refine ⟨fun k => c k / s, Matrix.ext fun x y => (congrFun hc (x, y)).symm.trans ?_⟩
    rw [Matrix.sum_apply]
    show ∑ k, U (x, y) k * c k = _
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul]
    field_simp

variable [Fintype ι]

/-- **Maschke's theorem.** A representation is the orthogonal sum of `multiplicity (φ i) ρ` copies of each `φ i`. -/
theorem IsCompleteFamily.exists_isDecomposition (hφ : IsCompleteFamily φ) (ρ : UnitaryRep G n) {a : ι → ℕ}
    (ha : ∀ i, multiplicity (φ i) ρ = a i) : ∃ V, ρ.IsDecomposition (fun k : (i : ι) × Fin (a i) => φ k.1) V := by
  choose V hV horth hspan using fun i => (hφ.isIrreducible i).exists_isometries ρ (ha i)
  have hiso (i k) : (V i k)ᴴ * V i k = 1 := (horth i k k).trans (ite_eq_left rfl)
  have hne (p q : (i : ι) × Fin (a i)) (h : p ≠ q) : (V p.1 p.2)ᴴ * V q.1 q.2 = 0 := by
    obtain ⟨⟨i, k⟩, j, l⟩ := p, q
    by_cases hij : j = i
    · subst hij
      exact (horth j k l).trans (ite_eq_right fun e => h (by rw [e]))
    · exact (hφ.isIrreducible j).eq_zero_of_not_equivalent (hφ.isIrreducible i) (mt (hφ.eq_of_equivalent j i) hij)
        (mul_mem_intertwiners (conjTranspose_mem_intertwiners (hV i k)) (hV j l))
  refine ⟨fun p => V p.1 p.2, fun p => hV p.1 p.2, fun p => hiso p.1 p.2, hne, ?_⟩
  -- The projection `P` onto all the copies fixes every irreducible subspace, so its kernel is zero.
  generalize hP : ∑ p : (i : ι) × Fin (a i), V p.1 p.2 * (V p.1 p.2)ᴴ = P
  have hPV (i k) : P * V i k = V i k := by
    rw [← hP, Matrix.sum_mul, Fintype.sum_eq_single ⟨i, k⟩, Matrix.mul_assoc, hiso, Matrix.mul_one]
    exact fun p hp => by rw [Matrix.mul_assoc, hne p ⟨i, k⟩ hp, Matrix.mul_zero]
  have hPP : P * P = P := by
    nth_rewrite 2 [← hP]
    simp only [Matrix.mul_sum, ← Matrix.mul_assoc, hPV]
    exact hP
  have hmem : P ∈ intertwiners ρ ρ :=
    hP ▸ Submodule.sum_mem _ fun p _ => mul_mem_intertwiners (hV _ _) (conjTranspose_mem_intertwiners (hV _ _))
  have hker : LinearMap.ker P.mulVecLin = ⊥ := by
    by_contra h0
    obtain ⟨k, σ, hσ, W, hW, hWiso, hW0⟩ := (isInvariant_ker hmem).exists_irreducible h0
    obtain ⟨i, U, hU, -, hUU⟩ := hφ.complete k σ hσ
    obtain ⟨c, hc⟩ := hspan i _ (mul_mem_intertwiners hW hU)
    have hPW : P * W = 0 := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, zero_mulVec]; exact hW0 v
    have hWU : P * (W * U) = W * U := by simp only [hc, Matrix.mul_sum, Matrix.mul_smul, hPV]
    have hzero : 0 = W := by simpa [← Matrix.mul_assoc P, hPW, Matrix.mul_assoc W, hUU] using congrArg (· * Uᴴ) hWU
    have := hσ.nonempty
    simp [← hzero] at hWiso
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 (hker.le (show P *ᵥ _ = 0 from ?_))
  rw [one_mulVec, mulVec_sub, mulVec_mulVec, hPP, sub_self]

namespace IsDecomposition

variable {V : ∀ i, Matrix n (d i) ℂ} (h : ρ.IsDecomposition φ V)
include h

/-- A matrix is determined by what it does on the summands. -/
theorem eq_sum {A : Matrix n n ℂ} {B : ∀ i, Matrix (d i) (d i) ℂ} (hA : ∀ i, A * V i = V i * B i) :
    A = ∑ i, V i * B i * (V i)ᴴ := by
  simp only [← hA, Matrix.mul_assoc, ← Matrix.mul_sum, h.complete, mul_one]

theorem trace_eq_sum {A : Matrix n n ℂ} {B : ∀ i, Matrix (d i) (d i) ℂ} (hA : ∀ i, A * V i = V i * B i) :
    A.trace = ∑ i, (B i).trace := by
  rw [h.eq_sum hA, trace_sum]
  exact sum_congr rfl fun i _ => by rw [trace_mul_cycle, h.isometry, one_mul]

theorem apply_eq (g : G) : ρ g = ∑ i, V i * φ i g * (V i)ᴴ := h.eq_sum fun i => h.intertwines i g

theorem fourier_eq [Fintype G] (f : G → ℂ) : ρ.fourier f = ∑ i, V i * (φ i).fourier f * (V i)ᴴ :=
  h.eq_sum fun i => fourier_mul_of_mem_intertwiners f (h.intertwines i)

theorem character_eq (g : G) : ρ.character g = ∑ i, (φ i).character g := h.trace_eq_sum fun i => h.intertwines i g

theorem multiplicity_eq_sum [Fintype G] (σ : UnitaryRep G m) : multiplicity σ ρ = ∑ i, multiplicity σ (φ i) := by
  rw [← Nat.cast_inj (R := ℂ), Nat.cast_sum]
  simp only [multiplicity_eq, h.character_eq, Finset.sum_mul, ← sum_div]
  rw [sum_comm]

/-- Inner products add up over the summands. -/
theorem dotProduct_eq_sum (v w : n → ℂ) : star v ⬝ᵥ w = ∑ i, star ((V i)ᴴ *ᵥ v) ⬝ᵥ (V i)ᴴ *ᵥ w := by
  simp only [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, ← dotProduct_sum,
    ← sum_mulVec, h.complete, one_mulVec]

theorem equivalent {W : ∀ i, Matrix m (d i) ℂ} (h' : σ.IsDecomposition φ W) : σ.Equivalent ρ := by
  refine ⟨∑ i, V i * (W i)ᴴ, Submodule.sum_mem _ fun i _ =>
    mul_mem_intertwiners (h.intertwines i) (conjTranspose_mem_intertwiners (h'.intertwines i)), ?_, ?_⟩
  all_goals simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [← h'.complete, Matrix.sum_mul]
    simp only [Matrix.mul_sum]
    refine sum_congr rfl fun i _ => (Fintype.sum_eq_single i fun j hj => ?_).trans ?_
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V i)ᴴ, h.orthogonal i j hj.symm]; simp
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V i)ᴴ, h.isometry, Matrix.one_mul]
  · rw [← h.complete, Matrix.sum_mul]
    simp only [Matrix.mul_sum]
    refine sum_congr rfl fun i _ => (Fintype.sum_eq_single i fun j hj => ?_).trans ?_
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W i)ᴴ, h'.orthogonal i j hj.symm]; simp
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W i)ᴴ, h'.isometry, Matrix.one_mul]

end IsDecomposition

variable [Fintype G]

variable (G) in
/-- A finite group has finitely many irreducible representations, up to equivalence. -/
theorem exists_isCompleteFamily :
    ∃ (ι : Type u) (_ : Fintype ι) (d : ι → ℕ) (φ : ∀ i, UnitaryRep G (Fin (d i))), IsCompleteFamily φ := by
  let ι := {χ : G → ℂ // ∃ (k : ℕ) (σ : UnitaryRep G (Fin k)), σ.IsIrreducible ∧ σ.character = χ}
  choose d φ hirr hχ using fun i : ι => i.2
  have hinj (i j : ι) (h : (φ i).Equivalent (φ j)) : i = j := Subtype.ext (by rw [← hχ, ← hχ, h.character_eq])
  -- Orthogonal characters are linearly independent.
  have hli : LinearIndependent ℂ fun i => (φ i).character := linearIndependent_iff'.2 fun s c h i hi => by
    have h0 := congrArg (fun f : G → ℂ => ∑ g, f g * star ((φ i).character g)) h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc] at h0
    rw [sum_comm] at h0
    simp only [← Finset.mul_sum, sum_character_mul_star] at h0
    rw [sum_eq_single_of_mem i hi fun j _ hj => by
      simp [(hirr i).multiplicity_eq_zero (hirr j) (mt (hinj i j) hj.symm)]] at h0
    simpa [(hirr i).multiplicity_self] using h0
  have := hli.finite
  refine ⟨ι, Fintype.ofFinite ι, d, φ, hirr, hinj, fun k σ hσ => ⟨⟨_, k, σ, hσ, rfl⟩, ?_⟩⟩
  by_contra h
  exact one_ne_zero (hσ.multiplicity_self.symm.trans
    ((multiplicity_congr_left σ (hχ ⟨_, k, σ, hσ, rfl⟩)).symm.trans ((hirr _).multiplicity_eq_zero hσ h)))

/-- A representation is determined by its character. -/
theorem equivalent_iff_character_eq : σ.Equivalent ρ ↔ σ.character = ρ.character := by
  refine ⟨Equivalent.character_eq, fun h => ?_⟩
  obtain ⟨ι, _, d, φ, hφ⟩ := exists_isCompleteFamily G
  obtain ⟨V, hV⟩ := hφ.exists_isDecomposition ρ fun _ => rfl
  obtain ⟨W, hW⟩ := hφ.exists_isDecomposition σ fun i => multiplicity_congr_right (φ i) h
  exact hV.equivalent hW

/-- Unitary representations that are isomorphic are so by a unitary change of basis. -/
theorem equivalent_iff_nonempty_equiv : σ.Equivalent ρ ↔ Nonempty (σ.toRepresentation.Equiv ρ.toRepresentation) := by
  refine ⟨fun ⟨U, hU, h₁, h₂⟩ => ⟨(intertwinersEquiv σ ρ ⟨U, hU⟩).ofBijective ?_⟩,
    fun ⟨e⟩ => equivalent_iff_character_eq.2 (by simpa using Representation.char_iso e)⟩
  exact (Function.bijective_iff_has_inverse (f := U.mulVec)).2 ⟨Uᴴ.mulVec, fun v => by simp [h₁], fun v => by simp [h₂]⟩

omit [Fintype ι] in
/-- A complete family has every irreducible representation, however it is given. -/
theorem IsCompleteFamily.exists_equiv (hφ : IsCompleteFamily φ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ G V) [τ.IsIrreducible] :
    ∃ i, Nonempty ((φ i).toRepresentation.Equiv τ) := by
  obtain ⟨σ, ⟨e⟩⟩ := τ.exists_unitaryRep
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have hσ : σ.IsIrreducible := by
    rw [isIrreducible_iff_multiplicity_self, multiplicity_eq_finrank_intertwiningMap, ← Nat.cast_inj (R := ℂ),
      ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank, ← Representation.char_iso e,
      Representation.card_inv_mul_sum_char_mul_char_eq_finrank, Representation.IsIrreducible.finrank_intertwiningMap_self]
  exact (hφ.complete _ σ hσ).imp fun i h => (equivalent_iff_nonempty_equiv.1 h).map (·.trans e.symm)

end UnitaryRep
