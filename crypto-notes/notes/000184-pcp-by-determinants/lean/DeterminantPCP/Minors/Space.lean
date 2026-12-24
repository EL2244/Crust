import DeterminantPCP.Statements
import DeterminantPCP.Curve.SquareCode
import DeterminantPCP.Directions.Evading

/-!
# The points and the directions

Lemma 6.4(a, b). The space is the span of the matrices `uₐ uₐᵀ`, and their multiples are its directions. A linear equation in
the entries of `u uᵀ` is a quadratic equation in `u`, so few of the directions satisfy it.

The algorithm needs the space in coordinates. These are the diagonal entries, together with as many of the other entries as are
linearly independent on the space. The latter are the paper's forms `ζ`.
-/

noncomputable section

namespace DeterminantPCP

open Matrix

variable {F ι σ κ : Type} [Field F]

/-- A linear form in the entries of `u uᵀ` is a quadratic form in `u`. -/
def onSquares (β : Matrix σ σ F →ₗ[F] F) : QuadraticForm F (σ → F) :=
  LinearMap.BilinMap.toQuadraticMap ((vecMulVecBilin F F).compr₂ β)

/-- A nonzero linear form on the span of the `uₐ uₐᵀ` is a quadratic form that is nonzero on some `uₐ`. -/
theorem exists_quadraticForm_of_ne_zero (u : ι → σ → F)
    {β : Submodule.span F (Set.range fun a => vecMulVec (u a) (u a)) →ₗ[F] F} (hβ : β ≠ 0) :
    ∃ Q : QuadraticForm F (σ → F),
      (∀ a, β ⟨vecMulVec (u a) (u a), Submodule.subset_span ⟨a, rfl⟩⟩ = Q (u a)) ∧ ∃ a, Q (u a) ≠ 0 := by
  obtain ⟨β', rfl⟩ := β.exists_extend
  refine ⟨onSquares β', fun _ => rfl, not_forall.1 fun vanishes => hβ (LinearMap.ext fun M => ?_)⟩
  exact (Submodule.span_le (p := LinearMap.ker β')).2 (Set.range_subset_iff.2 vanishes) M.2

variable [DecidableEq σ]

/-- The matrix with coordinates `x`. The entry at a position `p` off the diagonal is the combination `B p` of the coordinates
in `κ`. -/
def toMatrix (B : σ × σ → κ → F) [Fintype κ] (x : σ ⊕ κ → F) : Matrix σ σ F :=
  of fun i j => if i = j then x (.inl i) else ∑ k, B (i, j) k * x (.inr k)

/-- The entry of `uₐ uₐᵀ` at `p`, with the diagonal replaced by zeros. -/
def offDiagonal (u : ι → σ → F) (p : σ × σ) (a : ι) : F := if p.1 = p.2 then 0 else u a p.1 * u a p.2

/-- The entries at the positions `pos k` are a basis for the entries off the diagonal, and `B` expresses all of these in it. -/
structure AreCoordinates [Fintype κ] (u : ι → σ → F) (pos : κ → σ × σ) (B : σ × σ → κ → F) : Prop where
  independent : LinearIndependent F fun k => offDiagonal u (pos k)
  spanning : ∀ p a, ∑ k, B p k * offDiagonal u (pos k) a = offDiagonal u p a

/-- The coordinates of `uₐ uₐᵀ`. -/
def generator (u : ι → σ → F) (pos : κ → σ × σ) (a : ι) : σ ⊕ κ → F :=
  Sum.elim (fun i => u a i * u a i) fun k => offDiagonal u (pos k) a

/-- The direction `c uₐ uₐᵀ`. -/
def direction (u : ι → σ → F) (pos : κ → σ × σ) (ω : ι × F) : σ ⊕ κ → F := fun k => ω.2 * generator u pos ω.1 k

variable [Fintype κ] {u : ι → σ → F} {pos : κ → σ × σ} {B : σ × σ → κ → F} {δ : ℝ}

/-- The directions have rank one. -/
theorem AreCoordinates.rank_direction (h : AreCoordinates u pos B) [Fintype σ] (ω : ι × F) :
    (toMatrix B (direction u pos ω)).rank ≤ 1 := by
  convert rank_vecMulVec_le (ω.2 • u ω.1) (u ω.1) using 2
  ext i j
  simp only [toMatrix, direction, generator, of_apply, Sum.elim_inr, mul_left_comm (B _ _), ← Finset.mul_sum, h.spanning]
  by_cases same : i = j <;> simp [same, offDiagonal, vecMulVec_apply, mul_assoc]

variable [Fintype ι]

/-- There are few coordinates. -/
theorem AreCoordinates.card_le (h : AreCoordinates u pos B) : Fintype.card κ ≤ Fintype.card ι := by
  simpa using h.independent.fintype_card_le_finrank

variable [Fintype F] [Nonempty ι] [Fintype σ]

/-- If few of some vectors lie in any hyperplane through the origin, then few of their multiples lie in any hyperplane. -/
theorem evading_multiples {X : Type} [AddCommGroup X] [Module F X] (g : ι → X)
    (few : ∀ β : X →ₗ[F] F, β ≠ 0 → (unif ι).pr (fun a => β (g a) = 0) ≤ δ) :
    Evading F (law fun ω : ι × F => ω.2 • g ω.1) (1 / Fintype.card F + δ) := by
  intro β hβ b
  rw [pr_law, pr_unif_prod]
  refine ((unif ι).ex_le_add_pr (bad := fun a => β (g a) = 0) (c := 1 / Fintype.card F) (by simp)
    (fun _ => Law.pr_le_one _ _) fun a ha => ?_).trans (by linarith [few β hβ])
  rw [← pr_unif_eq (b / β (g a))]
  exact Law.pr_mono _ fun c hc => (eq_div_iff ha).2 (by simpa using hc)

omit [Fintype F] in
/-- The generators span the whole space of coordinates. -/
theorem AreCoordinates.eq_zero (h : AreCoordinates u pos B) (code : IsSquareCode u δ) {β : (σ ⊕ κ → F) →ₗ[F] F}
    (vanishes : ∀ a, β (generator u pos a) = 0) : β = 0 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : σ ⊕ κ → F, ∀ x, β x = ∑ k, x k * b k := ⟨_, fun x => β.pi_apply_eq_sum_univ x⟩
  simp only [hb, Fintype.sum_sum_type, generator, Sum.elim_inl, Sum.elim_inr] at vanishes
  have on_diagonal (i : σ) : b (.inl i) = 0 := by
    obtain ⟨a, ha⟩ := code.basis i
    have off (p : σ × σ) : offDiagonal u p a = 0 := by
      simp only [offDiagonal, ha, Pi.single_apply]
      split_ifs <;> simp_all
    simpa [off, ha, Pi.single_apply] using vanishes a
  have off_diagonal : ∀ k, b (.inr k) = 0 := Fintype.linearIndependent_iff.1 h.independent _ <|
    funext fun a => by simpa [on_diagonal, Finset.sum_apply, mul_comm] using vanishes a
  exact LinearMap.ext fun x => by simp [hb, on_diagonal, off_diagonal]

/-- **Lemma 6.4(b).** The directions are evading. -/
theorem AreCoordinates.evading (h : AreCoordinates u pos B) (code : IsSquareCode u δ) :
    Evading F (law (direction u pos)) (1 / Fintype.card F + δ) := by
  let read : Matrix σ σ F →ₗ[F] σ ⊕ κ → F :=
    { toFun M := Sum.elim (fun i => M i i) fun k => if (pos k).1 = (pos k).2 then 0 else M (pos k).1 (pos k).2
      map_add' M N := by ext (i | k) <;> simp [ite_add_ite]
      map_smul' c M := by ext (i | k) <;> simp }
  exact evading_multiples (generator u pos) fun β hβ =>
    code.distance (onSquares (β ∘ₗ read)) (not_forall.1 fun vanishes => hβ (h.eq_zero code vanishes))

/-- The same space, without coordinates. -/
theorem IsSquareCode.exists_subspace (code : IsSquareCode u δ) :
    ∃ (V : Submodule F (Matrix σ σ F)) (H : Law V), Module.finrank F V ≤ Fintype.card ι ∧ (∀ x, diagonal x ∈ V) ∧
      Evading F H (1 / Fintype.card F + δ) ∧ ∀ h ∈ H.support, h.val.rank ≤ 1 := by
  let V := Submodule.span F (Set.range fun a => vecMulVec (u a) (u a))
  let g (a : ι) : V := ⟨_, Submodule.subset_span ⟨a, rfl⟩⟩
  refine ⟨V, _, finrank_range_le_card _, fun x => ?_, evading_multiples g fun β hβ => ?_, fun h hh => ?_⟩
  · choose a ha using code.basis
    have : diagonal x = ∑ i, x i • (g (a i)).val := by
      ext i j
      by_cases same : i = j <;> simp [g, ha, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, same]
    exact this ▸ V.sum_mem fun i _ => V.smul_mem _ (g _).2
  · obtain ⟨Q, same, nonzero⟩ := exists_quadraticForm_of_ne_zero u hβ
    exact (Law.pr_congr _ fun a => (same a).congr_left).trans_le (code.distance Q nonzero)
  · obtain ⟨⟨a, c⟩, rfl⟩ := mem_support_law.1 hh
    simpa [g] using rank_vecMulVec_le (c • u a) (u a)

end DeterminantPCP
