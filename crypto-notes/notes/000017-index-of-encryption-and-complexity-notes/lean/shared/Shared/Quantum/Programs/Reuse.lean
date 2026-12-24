import Shared.Quantum.Programs.Measuring

/-! # Using one stored state many times

A quantum state cannot be copied, so a stored state must survive being used. It does if each use is a measurement whose outcome is
almost certain. The squares of the errors then add, not the errors themselves. This is Gao's quantum union bound, and we prove it
through one invariant: a use moves no vector away from the stored state by more than its own squared error. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
open scoped Kronecker
variable {W α β O T T' : Type} [Register W] [Register α] [Register β] [Register O] [Register T] [Register T']
  {τ : Ket W} {δ δ' : ℝ}

/-- `K` moves no vector away from `τ` by more than `δ`, in squared distance. -/
def Steady (δ : ℝ) (τ : Ket W) (K : Op W) : Prop := ∀ χ, normSq (K *ᵥ χ - τ) ≤ normSq (χ - τ) + δ

theorem Steady.mul {K K' : Op W} (h : Steady δ τ K) (h' : Steady δ' τ K') : Steady (δ + δ') τ (K * K') := fun χ => by
  rw [← mulVec_mulVec]; linarith [h (K' *ᵥ χ), h' χ]

theorem Steady.mean {K : O → Op W} (h : ∀ o, Steady δ τ (K o)) : Steady δ τ ((Fintype.card O : ℂ)⁻¹ • ∑ o, K o) := fun χ => by
  have pos : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos
  have : ((Fintype.card O : ℂ)⁻¹ • ∑ o, K o) *ᵥ χ - τ = (Fintype.card O : ℂ)⁻¹ • ∑ o, (K o *ᵥ χ - τ) := by
    rw [smul_mulVec, sum_mulVec]; ext w; simp [mul_sub]
  have nonneg := (normSq_nonneg _).trans (h (Classical.arbitrary O) χ)
  rw [this, ← Real.sqrt_le_sqrt_iff nonneg, ← norm₂_eq_sqrt, norm₂_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ pos]
  exact (norm₂_sum_le _ _).trans
    ((Finset.sum_le_sum fun o _ => (norm₂_eq_sqrt _).trans_le (Real.sqrt_le_sqrt (h o χ))).trans (by simp))

/-- The invariant at `τ / 2` shows that `τ` itself is almost kept. -/
theorem Steady.overlap {K : Op W} (h : Steady δ τ K) (unit : IsState τ) : 1 - 2 * δ ≤ (braket (K *ᵥ τ) τ).re := by
  have half := h ((2⁻¹ : ℂ) • τ)
  have apart := normSq_nonneg (K *ᵥ τ - τ)
  simp only [mulVec_smul, normSq_sub, normSq_smul, braket_smul_left, unit.braket_self, unit.normSq_eq] at half apart
  norm_num at half
  linarith

/-- What `V` does to the stored register, when its other input is `φ` and its other output is found to be `ψ`. -/
def pass (V : Matrix (W × β) (W × α) ℂ) (φ : Ket α) (ψ : Ket β) : Op W :=
  of fun w w' => ∑ b, ∑ a, star (ψ b) * V (w, b) (w', a) * φ a

theorem pass_mulVec (V : Matrix (W × β) (W × α) ℂ) (φ : Ket α) (ψ : Ket β) (χ : Ket W) (w : W) :
    (pass V φ ψ *ᵥ χ) w = braket ψ fun b => (V *ᵥ tensor χ φ) (w, b) := by
  simp only [pass, mulVec, dotProduct, braket_def, of_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, tensor_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pass_sum_smul (V : Matrix (W × β) (W × α) ℂ) (z : ℂ) (φ : O → Ket α) (ψ : Ket β) :
    pass V (z • ∑ o, φ o) ψ = z • ∑ o, pass V (φ o) ψ := by
  ext w w'
  simp only [pass, of_apply, Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (.univ : Finset O))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pass_sum_smul' (V : Matrix (W × β) (W × α) ℂ) (z : ℂ) (φ : Ket α) (ψ : O → Ket β) :
    pass V φ (z • ∑ o, ψ o) = star z • ∑ o, pass V φ (ψ o) :=
  ext_ket fun w => funext fun w' => by
    simp only [smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, pass_mulVec, braket_smul_left, braket_sum_left, smul_eq_mul]

variable [Model] {c c' : ℝ}

/-- Two uses, one after the other. -/
theorem Runs.twice {V : Oracle → Matrix (W × β) (W × α) ℂ} {V' : Oracle → Matrix (W × T') (W × T) ℂ} (h : Runs c V) (h' : Runs c' V') :
    ∃ U : Oracle → Matrix (W × β × T') (W × α × T) ℂ, Runs (c + c') U ∧
      ∀ H φ ψ φ' ψ', pass (U H) (tensor φ φ') (tensor ψ ψ') = pass (V H) φ ψ * pass (V' H) φ' ψ' := by
  have aside (γ : Type) [Register γ] := (IsWiring.refl (α := W).prod (.comm (α := α) (β := γ))).trans IsWiring.assoc.symm
  refine ⟨fun H => of fun y x => ∑ w, V H (y.1, y.2.1) (w, x.2.1) * V' H (w, y.2.2) (x.1, x.2.2),
    ((((h'.kronecker runs_one).rewire (aside T') (aside T)).andThen ((h.kronecker runs_one).rewire IsWiring.assoc.symm
      IsWiring.assoc.symm)).mono (by linarith)).congr fun H => ?_, fun H φ ψ φ' ψ' => ?_⟩
  · ext y x; simp [mul_apply, Fintype.sum_prod_type, one_apply]
  · ext w w'
    simp only [pass, of_apply, mul_apply, Fintype.sum_prod_type, tensor_apply, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    symm
    iterate 4 refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)
    exact Finset.sum_congr rfl fun _ _ => by rw [star_mul]; ring

/-- Many uses: the invariant adds up, and an output that one use cannot give does not appear. -/
theorem Runs.often {V : Oracle → Matrix (W × β) (W × α) ℂ} (h : Runs c V) (l : ℕ) :
    ∃ U : Oracle → Matrix (W × (Fin l → β)) (W × (Fin l → α)) ℂ, Runs (l * c) U ∧ ∀ H (φ : Fin l → Ket α) (ψ : Fin l → Ket β),
      (∀ τ (δ : Fin l → ℝ), (∀ i, Steady (δ i) τ (pass (V H) (φ i) (ψ i))) → Steady (∑ i, δ i) τ (pass (U H) (product φ) (product ψ))) ∧
      ∀ i, pass (V H) (φ i) (ψ i) = 0 → pass (U H) (product φ) (product ψ) = 0 := by
  induction l with
  | zero =>
    have none : IsWiring (α := Fin 0 → α) (β := Fin 0 → β)
        ⟨fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩ :=
      ⟨⟨(·.1.elim0), (·.1.elim0), (·.1.elim0), (·.1.elim0)⟩, (·.1.elim0)⟩
    refine ⟨_, (IsWiring.refl.prod none).runs.mono (by simp), fun H φ ψ => ⟨fun τ δ _ χ => ?_, (·.elim0)⟩⟩
    rw [show pass _ _ _ = 1 by ext w w'; simp [pass, product, basisMap_apply, one_apply, eq_iff_true_of_subsingleton]]
    simp
  | succ l ih =>
    obtain ⟨U', runs', ih⟩ := ih
    obtain ⟨U, runs, hU⟩ := h.twice runs'
    refine ⟨_, (runs.rewire (IsWiring.refl.prod .uncons) (IsWiring.refl.prod .uncons)).mono (by push_cast; linarith), fun H φ ψ => ?_⟩
    obtain ⟨steady, zero⟩ := ih H (fun i => φ i.succ) fun i => ψ i.succ
    rw [show pass _ (product φ) (product ψ) = pass (V H) (φ 0) (ψ 0) * pass (U' H) (product fun i => φ i.succ) (product fun i => ψ i.succ) by
      rw [← hU]
      ext w w'
      exact Fintype.sum_equiv (Fin.consEquiv fun _ => β).symm _ _ fun y => Fintype.sum_equiv (Fin.consEquiv fun _ => α).symm _ _ fun x => by
        simp only [product, Fin.prod_univ_succ]; rfl]
    exact ⟨fun τ δ each => by rw [Fin.sum_univ_succ]; exact (each 0).mul (steady τ _ fun i => each i.succ),
      Fin.cases (fun e => by rw [e, zero_mul]) fun i e => by rw [zero i e, mul_zero]⟩

/-- **The quantum union bound,** for a circuit that is applied to one stored state and many inputs in turn. -/
theorem Runs.reuse {V : Oracle → Matrix (W × β) (W × α) ℂ} (h : Runs c V) (l : ℕ) :
    ∃ p : Program (W × (Fin l → α)) (W × (Fin l → β)), p.cost ≤ l * c ∧
      (∀ H τ (φ : Fin l → Ket α) (ψ : Fin l → Ket β) (δ : Fin l → ℝ), IsState τ → (∀ i, IsState (φ i)) → (∀ i, IsState (ψ i)) →
        (∀ i, Steady (δ i) τ (pass (V H) (φ i) (ψ i))) →
          p.Sends H (2 * √(∑ i, δ i)) (state τ ⊠ all fun i => state (φ i)) (state τ ⊠ all fun i => state (ψ i))) ∧
      ∀ H (φ : Ket α) (E : β → Prop), (∀ b, ¬E b → pass (V H) φ (ket b) = 0) →
        p.Sends H 0 (anything ⊠ all fun _ => state φ) (anything ⊠ all fun _ => among E) := by
  obtain ⟨U, runs, hU⟩ := h.often l
  refine ⟨.of runs, le_rfl, fun H τ φ ψ δ unit hφ hψ steady => ?_, fun H φ E never => ?_⟩
  · simp only [← state_product, ← state_tensor]
    have input := unit.tensor (isState_product hφ)
    refine Program.sends_of_near runs input ?_
    have overlap := ((hU H φ ψ).1 τ δ steady).overlap unit
    rw [show braket (pass (U H) (product φ) (product ψ) *ᵥ τ) τ = braket (U H *ᵥ tensor τ (product φ)) (tensor τ (product ψ)) by
      rw [braket_def, braket_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [pass_mulVec, star_braket, braket_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by rw [tensor_apply]; ring] at overlap
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity), norm₂_eq_sqrt, normSq_sub, (runs.isIsometry H).normSq_mulVec,
      input.normSq_eq, (unit.tensor (isState_product hψ)).normSq_eq]
    exact Real.sqrt_le_sqrt (by linarith)
  · refine Program.sends_of _ fun χ hχ => ?_
    rw [← state_product] at hχ
    obtain ⟨χ, rfl⟩ := hχ.exists_tensor
    rw [← among_true, all_among, among_and, holds_among]
    rintro ⟨w, y⟩ outside
    obtain ⟨i, hi⟩ : ∃ i, ¬E (y i) := by simpa using outside
    have := pass_mulVec (U H) (product fun _ => φ) (product fun i => ket (y i)) χ w
    rw [(hU H (fun _ => φ) fun i => ket (y i)).2 i (never (y i) hi), product_ket, braket_ket_left, zero_mulVec] at this
    exact this.symm

end Shared.Quantum
