import QuantumEntropy.Systems.Allows

/-!
# Moving systems across a cut (Figure 2)

An operator moves the cut S to the cut T if it is a sum of terms Lₖ ⊗ Rₖ, where Lₖ maps the systems S to the systems T, Rₖ maps
the complement of S to the complement of T, and ‖∑ Lₖ† Lₖ‖ ‖∑ Rₖ† Rₖ‖ ≤ 1. Such an operator passes bounds on Schmidt
coefficients from one cut to the other.

The last theorem of this file is the heart of the equality test: a marginal has this form, because its ket and its bra can be
expanded in different ways.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {S T U : Finset α} {C C' : Op (Config d)}

section Coordinates
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

/-- C = ∑ Lₖ ⊗ Rₖ, from the coordinates `f`, `g` to the coordinates `f'`, `g'`. The matrix `L` is the Lₖ stacked, so its squared
norm is ‖∑ Lₖ† Lₖ‖. -/
def Separable (C : Op (Config d)) (f : Config d → A) (g : Config d → B) (f' : Config d → A') (g' : Config d → B') : Prop :=
  ∃ (K : Type) (_ : Fintype K) (L : Matrix (K × A') A ℂ) (R : Matrix (K × B') B ℂ),
    L.opNorm * R.opNorm ≤ 1 ∧ ∀ x y, C x y = ∑ k, L (k, f' x) (f y) * R (k, g' x) (g y)

/-- `C` moves the cut `S` to the cut `T`. -/
def Moves (C : Op (Config d)) (S T : Finset α) : Prop := Separable C S.restrict Sᶜ.restrict T.restrict Tᶜ.restrict

variable {f : Config d → A} {g : Config d → B} {f' : Config d → A'} {g' : Config d → B'}

private theorem Separable.relabel {A₂ B₂ A₂' B₂' : Type} [Fintype A₂] [Fintype B₂] [Fintype A₂'] [Fintype B₂']
    {f₂ : Config d → A₂} {g₂ : Config d → B₂} {f₂' : Config d → A₂'} {g₂' : Config d → B₂'} (hS : IsCut S f g)
    (hT : IsCut T f' g') (hS₂ : IsCut S f₂ g₂) (hT₂ : IsCut T f₂' g₂') :
    Separable C f g f' g' → Separable C f₂ g₂ f₂' g₂' := by
  rintro ⟨K, _, L, R, small, eq⟩
  obtain ⟨a, rfl⟩ := hS₂.left.exists_equiv hS.left
  obtain ⟨b, rfl⟩ := hS₂.right.exists_equiv hS.right
  obtain ⟨a', rfl⟩ := hT₂.left.exists_equiv hT.left
  obtain ⟨b', rfl⟩ := hT₂.right.exists_equiv hT.right
  exact ⟨K, inferInstance, L.submatrix ((Equiv.refl K).prodCongr a') a, R.submatrix ((Equiv.refl K).prodCongr b') b,
    by rwa [opNorm_submatrix_equiv, opNorm_submatrix_equiv], eq⟩

theorem moves_iff (hS : IsCut S f g) (hT : IsCut T f' g') : Moves C S T ↔ Separable C f g f' g' :=
  ⟨Separable.relabel (isCut_restrict d S) (isCut_restrict d T) hS hT,
    Separable.relabel hS hT (isCut_restrict d S) (isCut_restrict d T)⟩

end Coordinates

/-! ## Rules -/

theorem Moves.compl (h : Moves C S T) : Moves C Sᶜ Tᶜ := by
  obtain ⟨K, _, L, R, small, eq⟩ := h
  exact (moves_iff (isCut_restrict d S).symm (isCut_restrict d T).symm).2
    ⟨K, inferInstance, R, L, (mul_comm _ _).trans_le small, fun x y => (eq x y).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩

/-- A contraction on one side leaves the cut where it is. -/
theorem ActsOn.moves (hC : ActsOn C S) (small : C.opNorm ≤ 1) : Moves C S S := by
  obtain ⟨M, rfl⟩ := hC
  rw [(isCut_restrict d S).opNorm_lift] at small
  have single {A : Type} [Fintype A] (M : Op A) : (M.submatrix (Prod.snd : Unit × A → A) id).opNorm ≤ M.opNorm :=
    opNorm_submatrix_le M (fun _ _ => Prod.ext rfl) Function.injective_id
  exact ⟨Unit, inferInstance, M.submatrix Prod.snd id, (1 : Op (ConfigOn d Sᶜ)).submatrix Prod.snd id,
    mul_le_one₀ ((single M).trans small) (opNorm_nonneg _) ((single _).trans opNorm_one_le),
    fun x y => by rw [Fintype.sum_unique]; rfl⟩

theorem Moves.mul (second : Moves C' T U) (first : Moves C S T) : Moves (C' * C) S U := by
  obtain ⟨K, _, L, R, small, eq⟩ := first
  obtain ⟨K', _, L', R', small', eq'⟩ := second
  have compose {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (L' : Matrix (K' × Z) Y ℂ) (L : Matrix (K × Y) X ℂ) :
      (of fun (p : (K × K') × Z) x => ∑ y, L' (p.1.2, p.2) y * L (p.1.1, y) x).opNorm ≤ L'.opNorm * L.opNorm :=
    le_trans (opNorm_submatrix_le (of fun (p : K × K' × Z) x => ∑ y, L' p.2 y * L (p.1, y) x)
      (f := fun p : (K × K') × Z => (p.1.1, p.1.2, p.2)) (by rearranges) Function.injective_id) (opNorm_chain_le L L')
  refine ⟨K × K', inferInstance, _, _, (mul_le_mul (compose L' L) (compose R' R) (opNorm_nonneg _) (by positivity)).trans ?_,
    fun x y => ?_⟩
  · rw [mul_mul_mul_comm]
    exact mul_le_one₀ small' (by positivity) small
  · simp only [Matrix.mul_apply, eq, eq', of_apply, Finset.sum_mul_sum, ← (isCut_restrict d T).sum_eq]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) sum_comm
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

/-! ## A move passes on the bounds -/

theorem Moves.sumSchmidt_le (h : Moves C S T) (φ : Ket (Config d)) : sumSchmidt (C *ᵥ φ) T ≤ sumSchmidt φ S := by
  obtain ⟨K, _, L, R, small, eq⟩ := h
  have := Classical.decEq K
  obtain ⟨M, rfl⟩ := (isCut_restrict d S).exists_matrix φ
  have image : C *ᵥ ofMatrix S.restrict Sᶜ.restrict M =
      ofMatrix T.restrict Tᶜ.restrict (of fun a b => ∑ k, (L * (M * Rᵀ)) (k, a) (k, b)) := by
    ext x
    simp only [mulVec, dotProduct, eq, ofMatrix, of_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul,
      ← (isCut_restrict d S).sum_eq]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  rw [image, (isCut_restrict d S).sumSchmidt_eq, (isCut_restrict d T).sumSchmidt_eq]
  calc _ ≤ (L * (M * Rᵀ)).traceNorm := traceNorm_partialTrace_le _
    _ ≤ L.opNorm * (M.traceNorm * Rᵀ.opNorm) := (traceNorm_mul_le_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (traceNorm_mul_le_mul_opNorm _ _) (opNorm_nonneg L))
    _ = L.opNorm * R.opNorm * M.traceNorm := by rw [opNorm_transpose]; ring
    _ ≤ M.traceNorm := mul_le_of_le_one_left (traceNorm_nonneg M) small

/-- By duality, the opposite move passes on a bound on the largest coefficient. -/
theorem Moves.maxSchmidt_le (h : Moves Cᴴ T S) (φ : Ket (Config d)) : maxSchmidt (C *ᵥ φ) T ≤ maxSchmidt φ S := by
  refine maxSchmidt_le_of_forall maxSchmidt_nonneg fun χ => ?_
  rw [braket_mulVec_right]
  exact (re_braket_le_schmidt _ φ S).trans (mul_le_mul_of_nonneg_left (h.sumSchmidt_le χ) maxSchmidt_nonneg)

/-! ## A marginal moves cuts

Below, a set `D` of systems is divided into P, M and Q, and M is to cross from the side of Q to the side of P. The sets P′ and
Q′ are the partners of P and Q. -/

section
variable {P M Q P' Q' E I I' : Type} [Fintype P] [Fintype M] [Fintype Q] [Fintype P'] [Fintype Q'] [Fintype E] [Fintype I]
  [Fintype I']

/-- Equation (5.4) with Lemma 4.3. The ket is ∑ᵢ uⁱ ⊗ wⁱ with uⁱ on QQ′, the bra is ∑ⱼ ûʲ ⊗ ŵʲ with ûʲ on P′P, and P′, Q′ and the
environment E are traced out. -/
private theorem exists_decomposition (u : Matrix (Q × Q') I ℂ) (w : Matrix I (P' × (P × M) × E) ℂ) (u' : Matrix (P' × P) I' ℂ)
    (w' : Matrix I' ((M × Q) × Q' × E) ℂ) :
    ∃ (L : Matrix ((I × I' × E) × P × M) P ℂ) (R : Matrix ((I × I' × E) × Q) (M × Q) ℂ),
      L.opNorm ≤ (of fun p' (c : I × (P × M) × E) => w c.1 (p', c.2)).opNorm * (stack u').opNorm ∧
      R.opNorm ≤ (stack u).opNorm * (of fun mq (c : (I' × E) × Q') => w' c.1.1 (mq, c.2, c.1.2)).opNorm ∧
      ∀ p m q p₀ mq₀, ∑ c : P' × Q' × E, (u * w) (q, c.2.1) (c.1, (p, m), c.2.2) * star ((u' * w') (c.1, p₀) (mq₀, c.2)) =
        ∑ k, L (k, p, m) p₀ * R (k, q) mq₀ := by
  have left := opNorm_chain_le ((stack u')ᴴᵀ.submatrix (Equiv.prodComm I' P') (Equiv.refl P))
    (of fun p' (c : I × (P × M) × E) => w c.1 (p', c.2))ᵀ
  have right := opNorm_chain_le (of fun mq (c : (I' × E) × Q') => w' c.1.1 (mq, c.2, c.1.2))ᴴ (stack u)
  rw [opNorm_submatrix_equiv, opNorm_transpose, opNorm_transpose, opNorm_conjTranspose] at left
  rw [opNorm_conjTranspose] at right
  refine ⟨_, _,
    (opNorm_submatrix_le _ (f := fun k : (I × I' × E) × P × M => (k.1.2.1, k.1.1, k.2, k.1.2.2)) (by rearranges)
      Function.injective_id).trans left,
    (opNorm_submatrix_le _ (f := fun k : (I × I' × E) × Q => (k.1.2, k.2, k.1.1)) (by rearranges)
      Function.injective_id).trans right, fun p m q p₀ mq₀ => ?_⟩
  simp only [Matrix.mul_apply, star_sum, submatrix_apply, of_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun ((p', q', e), i, j) => ((i, j, e), p', q'), fun ((i, j, e), p', q') => ((p', q', e), i, j),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun ((p', q', e), i, j) => ?_
  simp only [Equiv.coe_fn_mk, transpose_apply, conjTranspose_apply, of_apply, stack, Equiv.prodComm_apply, Prod.swap,
    Equiv.refl_apply, id, star_mul']
  ring

/-- A decomposition on the systems `D` is one on the whole space, whichever side the other systems are on. -/
private theorem moves_of_local {D : Finset α} {p : Config d → P} {m : Config d → M} {q : Config d → Q} {o : Config d → E}
    [DecidableEq E] (sub : S ⊆ T) (within : T \ S ⊆ D) (hp : Reads p (D ∩ S)) (hm : Reads m (T \ S)) (hq : Reads q (D \ T))
    (ho : Reads o Dᶜ) (L : Matrix (I × P × M) P ℂ) (R : Matrix (I × Q) (M × Q) ℂ) (small : L.opNorm * R.opNorm ≤ 1) :
    (∀ x y, C x y = if o x = o y then ∑ k, L (k, p x, m x) (p y) * R (k, q x) (m y, q y) else 0) → Moves C S T := by
  obtain ⟨A, _, _, a, ha⟩ := exists_reads d (S \ D)
  obtain ⟨B, _, _, b, hb⟩ := exists_reads d (S ∪ D)ᶜ
  have old := isCut S (hp.pair ha) ((hm.pair hq).pair hb)
  have new := isCut T ((hp.pair hm).pair ha) (hq.pair hb)
  have others : Reads (fun x => (a x, b x)) Dᶜ := (ha.pair hb).congr (by sets)
  refine fun eq => (moves_iff old new).2 ⟨I, inferInstance,
    (L ⊗ₖ (1 : Op A)).submatrix (fun k => ((k.1, k.2.1), k.2.2)) id,
    (R ⊗ₖ (1 : Op B)).submatrix (fun k => ((k.1, k.2.1), k.2.2)) id,
    (mul_le_mul ?_ ?_ (opNorm_nonneg _) (opNorm_nonneg _)).trans small, fun x y => ?_⟩
  · exact (opNorm_submatrix_le _ (by rearranges) Function.injective_id).trans (opNorm_kronecker_one_le L)
  · exact (opNorm_submatrix_le _ (by rearranges) Function.injective_id).trans (opNorm_kronecker_one_le R)
  · simp only [eq, ho.eq_iff, ← others.eq_iff]
    by_cases ea : a x = a y <;> by_cases eb : b x = b y <;> simp [Matrix.one_apply, ea, eb]

end

/-- **Steps 2 and 3 of Proposition 5.1.** Let γ = F φ = G χ, where `F` ties the systems Q = D ∖ T to their partners and `G` ties
P = D ∩ S to theirs. Then the marginal of γ on `D`, scaled up by 2ᶜ, moves the cut `S` to the larger cut `T`. -/
theorem moves_reduced {D P' Q' : Finset α} (sub : S ⊆ T) (within : T \ S ⊆ D) (outside : Disjoint D (P' ∪ Q'))
    (apart : Disjoint P' Q') {F G : Op (Config d)} {γ φ χ : Ket (Config d)} {k₁ k₂ h₁ h₂ c : ℝ}
    (ket : γ = F *ᵥ φ) (hF : ActsOn F (D \ T ∪ Q')) (allowsF : Allows F (D \ T) k₁) (flat₁ : MinEntropyGE φ P' h₁)
    (bra : γ = G *ᵥ χ) (hG : ActsOn G (P' ∪ D ∩ S)) (allowsG : Allows G P' k₂) (flat₂ : MinEntropyGE χ (D \ S) h₂)
    (scale : 2 * c + k₁ + k₂ ≤ h₁ + h₂) : Moves ((2 ^ c : ℝ) • reduced γ D) S T := by
  rw [reduced, congrArg₂ ketbra ket bra]
  clear ket bra
  obtain ⟨P, _, _, p, hp⟩ := exists_reads d (D ∩ S)
  obtain ⟨M, _, _, m, hm⟩ := exists_reads d (T \ S)
  obtain ⟨Q, _, _, q, hq⟩ := exists_reads d (D \ T)
  obtain ⟨_, _, _, p', hp'⟩ := exists_reads d P'
  obtain ⟨_, _, _, q', hq'⟩ := exists_reads d Q'
  obtain ⟨E, _, _, e, he⟩ := exists_reads d (D ∪ P' ∪ Q')ᶜ
  have cutF := isCut (D \ T ∪ Q') (hq.pair hq') (hp'.pair ((hp.pair hm).pair he))
  have cutG := isCut (P' ∪ D ∩ S) (hp'.pair hp) ((hm.pair hq).pair (hq'.pair he))
  have cut₁ := isCut P' hp' (cutF.left.pair ((hp.pair hm).pair he))
  have cut₂ := isCut (D \ S) (hm.pair hq) ((cutG.left.pair he).pair hq')
  have cutD := isCut D (hp.pair (hm.pair hq)) (hp'.pair (hq'.pair he))
  have apartF : Disjoint (D \ T) Q' := by sets
  have apartG : Disjoint P' (D ∩ S) := by sets
  obtain ⟨u, rfl⟩ := cutF.actsOn_iff.1 hF
  obtain ⟨w, rfl⟩ := cutF.exists_matrix φ
  obtain ⟨u', rfl⟩ := cutG.actsOn_iff.1 hG
  obtain ⟨w', rfl⟩ := cutG.exists_matrix χ
  obtain ⟨L, R, normL, normR, eq⟩ := exists_decomposition u w u' w'
  replace normL := sq_le_two_rpow_of_le_mul (opNorm_nonneg L) normL ((cut₁.minEntropyGE_iff _).1 flat₁)
    (allowsG.opNorm_stack_le hp' hp cutG.right apartG) le_rfl
  replace normR := sq_le_two_rpow_of_le_mul (opNorm_nonneg R) normR (allowsF.opNorm_stack_le hq hq' cutF.right apartF)
    ((cut₂.minEntropyGE_iff _).1 flat₂) le_rfl
  refine moves_of_local sub within hp hm hq cutD.right ((2 ^ c : ℝ) • L) R ?_ fun x y => ?_
  · rw [opNorm_real_smul, abs_of_pos (two_rpow_pos c), ← sq_le_one_iff₀ (by positivity), ← Real.rpow_zero 2]
    exact sq_le_two_rpow_of_le_mul (by positivity) le_rfl
      (sq_le_two_rpow_of_le_mul (by positivity) le_rfl ((sq _).trans (two_rpow_mul c c)).le normL le_rfl) normR (by linarith)
  · have marginal := cutD.traceOut_ketbra (of fun a b => (u * w) (a.2.2, b.2.1) (b.1, (a.1, a.2.1), b.2.2))
      (of fun a b => (u' * w') (b.1, a.1) (a.2, b.2))
    rw [cutF.lift_mulVec, cutG.lift_mulVec]
    refine (congrArg (fun N : Op (Config d) => (2 ^ c : ℝ) • N x y) marginal).trans ?_
    simp only [lift_apply, Matrix.smul_apply, smul_mul_assoc, ← smul_sum, ← eq, smul_ite, smul_zero]
    rfl

end QuantumEntropy
