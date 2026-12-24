import DualDistance.Explicit.Group
import DualDistance.Explicit.IncidenceGraph

/-!
# The explicit system has no short cycle

Lemma 5.1. A cycle through `j` equations would give a product of `j` matrices `σ_d(t, w)` that equals `I`. But in such a
product, the coefficient of `z ^ j` is a product of matrices of rank one, in which no row is orthogonal to the next
column.

A `Word` is a reduced word of the free product: no letter is the identity, and consecutive letters have different
directions.
-/

noncomputable section
namespace DualDistance
open Finset Matrix Monoid.CoprodI Polynomial SimpleGraph

/-! ## Trails spell words -/

section Words
variable {ι U G : Type} [Group U] [Group G] {σ : ι → U →* G} (S : CosetSystem σ) {m : ℕ}

/-- A trail from one equation to another spells a reduced word, with one letter for each variable that it passes. -/
theorem CosetSystem.exists_word {e e' : Fin S.M} (walk : S.incidenceGraph.Walk (.inl e) (.inl e'))
    (trail : walk.IsTrail) :
    ∃ word : Word fun _ : ι => U, 2 * word.toList.length = walk.length ∧
      S.equation e * lift σ word.prod = S.equation e' ∧
      ∀ d, word.fstIdx = some d → s(.inr (S.var d (S.equation e)), .inl e) ∈ walk.edges := by
  induction length : walk.length using Nat.strongRec generalizing e with | ind n ih
  obtain _ | @⟨_, _ | x, _, hx, rest⟩ := walk
  · exact ⟨.empty, length, by simp, by simp [Word.fstIdx]⟩
  · exact hx.elim
  obtain _ | @⟨_, next | _, _, hnext, rest⟩ := rest
  case cons.inr => exact hnext.elim
  simp only [Walk.isTrail_cons, Walk.edges_cons, Walk.length_cons] at trail length
  obtain ⟨word, half, product, head⟩ := ih _ (by omega) rest trail.1.1 rfl
  obtain ⟨d, rfl⟩ := S.mem_vars.1 hx
  obtain ⟨d', same⟩ := S.mem_vars.1 hnext
  obtain ⟨rfl, p, hp⟩ := S.var_eq_var.1 same
  have turns : word.fstIdx ≠ some d := fun first => trail.1.2 (by simpa only [← same] using head d first)
  have moves : p ≠ 1 := by
    rintro rfl
    exact trail.2 (by simp [show e = next by simpa using hp])
  exact ⟨.cons (i := d) p word turns moves, by simp; omega, by simpa [← mul_assoc, hp] using product, by simp⟩

/-- If no short reduced word is a relation, then the system of cosets has no short cycle. -/
theorem CosetSystem.noShortCycle_of_words
    (free : ∀ word : Word fun _ : ι => U, word.toList.length ≤ m → lift σ word.prod = 1 → word.toList = []) :
    S.NoShortCycle m := by
  refine (Nat.cast_lt.2 (2 * m).lt_succ_self).trans_le (le_egirth.2 fun v c cycle => Nat.cast_le.2 ?_)
  obtain ⟨e, he⟩ : ∃ e, .inl e ∈ c.support := by
    obtain e | x := v
    · exact ⟨e, c.start_mem_support⟩
    obtain _ | @⟨_, e | _, _, adj, _⟩ := c
    exacts [by simp at cycle, ⟨e, by simp⟩, adj.elim]
  obtain ⟨word, length, product, -⟩ := S.exists_word (c.rotate _ he) (cycle.rotate he).isTrail
  rw [Walk.length_rotate] at length
  by_contra! short
  rw [free word (by omega) (by simpa using product)] at length
  simpa [← length] using cycle.three_le_length

end Words

namespace Explicit
variable {F : Type} {r m : ℕ} [Field F]

/-! ## The leading coefficient of a word -/

/-- The row of each factor, multiplied by the column of the next, is its `w`. -/
theorem row_dotProduct_column {d d' : Fin 3} (ne : d' ≠ d) (p : Curve F r) : row d p ⬝ᵥ column d' = p.w := by
  have : (direction d 0 * direction d' 1 + direction d 1 * direction d' 0 : F) = 1 := by
    fin_cases d <;> fin_cases d' <;> first | exact absurd rfl ne | simp [direction]
  simp [row, column, mul_assoc, ← mul_add, this]

variable [Fintype F] [SquareField F r]

/-- The product of the coefficients of `z` in the factors of a word. -/
def leading (word : Word fun _ : Fin 3 => Curve F r) : Matrix (Fin 3) (Fin 3) F :=
  (word.toList.map fun a => vecMulVec (column a.1) (row a.1 a.2)).prod

/-- A row passes through the factors one by one, and picks up a nonzero `w` at each. -/
theorem leading_ne_zero (word : Word fun _ : Fin 3 => Curve F r) : leading word ≠ 0 := by
  have passes (d : Fin 3) (turns : word.fstIdx ≠ some d) (p : Curve F r) (hp : p ≠ 1) :
      row d p ᵥ* leading word ≠ 0 := by
    induction word using Word.consRecOn generalizing d p with
    | empty =>
      obtain ⟨d', ne⟩ := exists_ne d
      refine fun zero => Curve.w_ne_zero hp ?_
      rw [← row_dotProduct_column ne, show row d p = 0 by simpa [leading] using zero, zero_dotProduct]
    | cons d' p' rest turns' hp' ih =>
      rw [leading, Word.cons_toList, List.map_cons, List.prod_cons, ← vecMul_vecMul, vecMul_vecMulVec,
        row_dotProduct_column (by simpa using turns), smul_vecMul]
      exact smul_ne_zero (Curve.w_ne_zero hp) (ih d' turns' p' hp')
  obtain ⟨d, turns⟩ := (by decide : ∀ first : Option (Fin 3), ∃ d, first ≠ some d) word.fstIdx
  obtain ⟨p, hp⟩ := exists_ne (1 : Curve F r)
  exact fun zero => passes d turns p hp (by simp [zero])

/-- No reduced word with at most `m` letters is a relation of `G`. -/
theorem eq_nil_of_prod_eq_one (word : Word fun _ : Fin 3 => Curve F r) (short : word.toList.length ≤ m)
    (relation : lift (move F r m) word.prod = 1) : word.toList = [] := by
  -- Before it is truncated, the product is a polynomial in `z` whose coefficients are matrices.
  let factor (a : Σ _ : Fin 3, Curve F r) : (Matrix (Fin 3) (Fin 3) F)[X] :=
    C (vecMulVec (column a.1) (row a.1 a.2)) * X + C (1 + upper (a.2.t • direction a.1))
  let truncate : (Matrix (Fin 3) (Fin 3) F)[X] →ₐ[F] Matrix (Fin 3) (Fin 3) (Truncated F m) :=
    (AdjoinRoot.mkₐ _).mapMatrix.comp matPolyEquiv.symm.toAlgHom
  have letter (a) : truncate (factor a) = matrix (move F r m a.1 a.2) := by
    simp only [factor, matrix_move, σ_eq]
    generalize 1 + upper (a.2.t • direction a.1 : Fin 2 → F) = A
    simp only [truncate, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_add matPolyEquiv.symm,
      map_mul matPolyEquiv.symm, matPolyEquiv_symm_C, matPolyEquiv_symm_X]
    ext
    simp [-X_mul_C]
    ring
  have top : (word.toList.map factor).prod.coeff word.toList.length = leading word := by
    simpa [factor, leading, Function.comp_def, coeff_one] using
      coeff_list_prod_of_natDegree_le (word.toList.map factor) 1 (List.forall_mem_map.2 fun _ _ => natDegree_linear_le)
  have same : truncate (word.toList.map factor).prod = truncate 1 := by
    simpa [Word.prod, map_list_prod, Function.comp_def, letter] using congrArg matrix relation
  by_contra nonempty
  refine leading_ne_zero word (Matrix.ext fun i j => ?_)
  simpa [truncate, Truncated.coeffs_mk, top, coeff_one, nonempty, -map_one] using
    congrArg (fun A => Truncated.coeffs (A i j) ⟨_, Nat.lt_succ_of_le short⟩) same

/-- Each `H_d` has `r ^ 3` elements. -/
theorem move_injective (hm : 1 ≤ m) (d : Fin 3) : Function.Injective (move F r m d) :=
  (injective_iff_map_eq_one _).2 fun p hp => by_contra fun ne =>
    List.cons_ne_nil _ _ (eq_nil_of_prod_eq_one (.cons (i := d) p .empty nofun ne) hm (by simpa using hp))

/-! ## Lemma 5.1 -/

variable (S : Unrolled F r m)

/-- **Lemma 5.1, the girth.** The incidence graph has no cycle through `m` or fewer equations. -/
theorem noShortCycle : S.NoShortCycle m := S.noShortCycle_of_words eq_nil_of_prod_eq_one

/-- **Lemma 5.1, the dual distance.** A parity check contains each of its variables at least twice, so a walk inside it
always has two ways to go on. -/
theorem dualDistanceAtLeast (hm : 2 ≤ m) : S.DualDistanceAtLeast (2 ^ (m / 2)) := by
  refine System.dualDistanceAtLeast_of_unique fun T nonempty small => by_contra fun check => small.not_gt ?_
  have twice (x) (h : (S.star x ∩ T).Nonempty) : 1 < #(S.star x ∩ T) :=
    lt_of_le_of_ne h.card_pos fun once => check ⟨x, by
      simpa [System.star, System.vars, and_comm] using card_eq_one_iff_existsUnique.1 once.symm⟩
  exact_mod_cast (noShortCycle S).pow_lt_card_of_stars (k := 2) hm S.hasArity nonempty twice

/-- A walk through all the equations has `2 (r ^ 3 - 1)` ways to go on. -/
theorem pow_lt_M (hm : 2 ≤ m) : (2 * (r ^ 3 - 1)) ^ (m / 2) < S.M := by
  refine ((noShortCycle S).pow_lt_card_of_stars (T := univ) hm S.hasArity ⟨S.equation.symm 1, mem_univ _⟩
    fun x nonempty => ?_).trans_eq (card_fin _)
  rw [inter_univ, S.card_star, ← Curve.card (F := F)]
  exact Nat.sub_one_lt Fintype.card_ne_zero

/-- **Lemma 5.1, the size.** -/
theorem size_bounds (hm : 2 ≤ m) : 2 ^ (m / 2) < S.M ∧ S.M ≤ (r ^ 2) ^ (9 * (m + 1)) := by
  have : 2 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (SquareField.two_le F) 3
  exact ⟨(Nat.pow_le_pow_left (by omega) _).trans_lt (pow_lt_M S hm), S.M_eq.trans_le card_group_le⟩

end Explicit
end DualDistance
