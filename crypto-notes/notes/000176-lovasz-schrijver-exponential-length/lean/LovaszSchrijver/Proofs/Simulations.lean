import LovaszSchrijver.Proofs.Lines
import Shared.ProofSystems.LovaszSchrijver.Basic
import Shared.ProofSystems.CuttingPlanes.Basic

/-!
# LS_bc contains LS₊ and cutting planes, and is sound

A refutation in LS₊ or in semantic cutting planes is, line for line, a refutation in LS_bc that uses only the empty
context. LS_bc refutes only unsatisfiable formulas, even with any of the three stronger rules.
-/

noncomputable section

namespace LSLowerBound.BranchAndCut
open ProofSystems MvPolynomial Finset
variable {V : Type} {Φ : CNF V}

/-- A line of LS₊, as a line of LS_bc. -/
def ofPolynomial (p : MvPolynomial V ℝ) : Line V := .everywhere fun x => eval (cubePoint x) p

/-- A line of cutting planes, as a line of LS_bc. -/
def ofInequality [Fintype V] (I : CuttingPlanes.Inequality V) : Line V :=
  .everywhere fun x => ∑ v, (I.coeff v : ℝ) * cubePoint x v - I.bound

theorem ofInequality_linear [Fintype V] (I : CuttingPlanes.Inequality V) : (ofInequality I).Linear :=
  Line.everywhere_linear ((HasDegreeLEIn.sum fun v _ => .const_mul _ (.coord v)).sub (.const _))

theorem ofInequality_nonneg [Fintype V] {I : CuttingPlanes.Inequality V} {x : V → Bool} :
    0 ≤ (ofInequality I).f x ↔ I.Holds x := by
  have cast (v : V) : (cubePoint x v : ℝ) = (x v).toInt := by cases h : x v <;> simp [cubePoint, h]
  simp only [ofInequality, Line.everywhere, CuttingPlanes.Inequality.Holds, sub_nonneg, cast]
  exact_mod_cast Iff.rfl

variable [DecidableEq V]

/-- A product of literals needs no premises. -/
theorem Infers.literals {l : Line V} (ws : List (Literal V)) (h : ∀ x, l.f x = (ws.map (literal · x)).prod) :
    Infers Φ [] l :=
  .product ws [] (fun _ => 1) (by simp) (by simp) (.const 1) fun x _ => by simp [h]

/-! ## LS₊ -/

theorem Infers.ofPolynomial {ps : List (MvPolynomial V ℝ)} {f : MvPolynomial V ℝ}
    (h : LovaszSchrijver.InfersPlus Φ ps f) : Infers Φ (ps.map ofPolynomial) (ofPolynomial f) := by
  have value (p : MvPolynomial V ℝ) (x) : (BranchAndCut.ofPolynomial p).f x = eval (cubePoint x) p := rfl
  have lit (w : Literal V) (x) : eval (cubePoint x) (LovaszSchrijver.literal w) = literal w x :=
    LovaszSchrijver.eval_literal w
  cases h with
  | square affine => exact .product [] [] _ (by simp) (by simp) (.of_eval affine) fun x _ => by simp [value]
  | ls h =>
    cases h with
    | clause hC => exact .clause hC fun x _ => by simp [value, lit]
    | bound w => exact .literals [w] fun x => by simp [value, lit]
    | sq_ge v | sq_le v =>
      exact .literals [(v, true), (v, false)] fun x => by cases h : x v <;> simp [value, literal, cubePoint, h]
    | combine terms nonneg =>
      have := Infers.sum (Φ := Φ) (l := BranchAndCut.ofPolynomial (terms.map fun t => C t.1 * t.2).sum)
        (terms.map fun t => (t.1, BranchAndCut.ofPolynomial t.2))
        (List.forall_mem_map.2 fun t ht => ⟨nonneg t ht, Line.everywhere_serves _ _⟩)
        fun x _ => by simp [value, map_list_sum, Function.comp_def]
      simpa [Function.comp_def] using this
    | multiply w affine =>
      exact .product [w] [_] (fun _ => 1) (by simp)
        (List.forall_mem_singleton.2 ⟨Line.everywhere_linear (.of_eval affine), Line.everywhere_serves _ _⟩) (.const 1)
        fun x _ => by simp [value, lit, Line.everywhere]

/-- A refutation in LS₊ is one in LS_bc. -/
theorem Refutation.ofPlus {lines : List (MvPolynomial V ℝ)} (h : LovaszSchrijver.RefutationPlus Φ lines) :
    Refutation Φ (lines.map ofPolynomial) :=
  ⟨h.1.map _ fun _ _ rule => ⟨_, .ofPolynomial rule, List.Subset.refl _⟩,
    List.mem_map.2 ⟨_, h.2, by simp [ofPolynomial, Line.everywhere, contradiction]⟩⟩

/-! ## Cutting planes -/

theorem ofInequality_ofClause [Fintype V] (A : Clause V) (x : V → Bool) :
    (ofInequality (CuttingPlanes.ofClause A)).f x = ∑ w ∈ A.toFinset, literal w x - 1 := by
  rw [show A.toFinset = univ.filter (· ∈ A) by ext; simp, sum_filter, Fintype.sum_prod_type]
  simp only [ofInequality, Line.everywhere, CuttingPlanes.ofClause]
  push_cast
  rw [sub_sub_eq_add_sub, ← sum_add_distrib]
  refine congrArg (· - 1) (sum_congr rfl fun v _ => ?_)
  cases h : x v <;> simp [cubePoint, literal, h]

theorem Infers.ofInequality [Fintype V] {ps : List (CuttingPlanes.Inequality V)} {I : CuttingPlanes.Inequality V}
    (h : CuttingPlanes.SemanticInfers Φ ps I) : Infers Φ (ps.map ofInequality) (ofInequality I) := by
  cases h with
  | implied h =>
    exact .cut (ofInequality_linear _) (ofInequality_linear _) (ofInequality_linear _) (Line.everywhere_serves _ _)
      (Line.everywhere_serves _ _) fun x _ => by simpa only [ofInequality_nonneg] using h x
  | given h =>
    cases h with
    | clause hC => exact .clause hC fun x _ => ofInequality_ofClause _ x
    | nonneg v =>
      refine .literals [(v, true)] fun x => ?_
      simp [BranchAndCut.ofInequality, Line.everywhere, literal, show cubePoint x v = if x v then (1 : ℝ) else 0 from rfl]
    | le_one v =>
      have (x : V → Bool) : -cubePoint x v + 1 = literal (v, false) x := by cases h : x v <;> simp [cubePoint, literal, h]
      exact .literals [(v, false)] fun x => by simpa [BranchAndCut.ofInequality, Line.everywhere] using this x

/-- A refutation in cutting planes, even with the semantic rule, is one in LS_bc. -/
theorem Refutation.ofCuttingPlanes [Fintype V] {lines : List (CuttingPlanes.Inequality V)}
    (h : CuttingPlanes.SemanticRefutation Φ lines) : Refutation Φ (lines.map ofInequality) :=
  ⟨h.1.map _ fun _ _ rule => ⟨_, .ofInequality rule, List.Subset.refl _⟩,
    List.mem_map.2 ⟨_, h.2, by simp [ofInequality, Line.everywhere, contradiction, CuttingPlanes.contradiction]⟩⟩

/-! ## Soundness -/

/-- The line is true at `x`, or `x` lies outside its context. -/
def Line.TrueAt (l : Line V) (x : V → Bool) : Prop := x ∈ l.points → 0 ≤ l.f x

variable {ps : List (Line V)} {l : Line V} {x : V → Bool}

theorem BranchAny.sound (h : BranchAny ps l) (premises : ∀ p ∈ ps, p.TrueAt x) : l.TrueAt x := by
  obtain ⟨v, -, zero, one⟩ := h
  have of_case (p : Line V) (hp : p.TrueAt x) {b} (h : p.IsCase l v b) (value : x v = b) : l.TrueAt x :=
    fun mem => (hp (h.covers mem value).1).trans_eq (h.covers mem value).2
  cases value : x v
  exacts [of_case _ (premises _ (by simp)) zero value, of_case _ (premises _ (by simp)) one value]

omit [DecidableEq V] in
theorem MultiplyAny.sound (h : MultiplyAny ps l) (premises : ∀ p ∈ ps, p.TrueAt x) : l.TrueAt x := by
  obtain ⟨w, serves, is⟩ := h
  exact fun mem => (is mem).ge.trans' (mul_nonneg (literal_nonneg w x) (premises _ (.head _) (serves.mem_points mem)))

omit [DecidableEq V] in
theorem RoundAny.sound (h : RoundAny ps l) (premises : ∀ p ∈ ps, p.TrueAt x) : l.TrueAt x := by
  obtain ⟨p, c, serves, was, is⟩ := h
  intro mem
  have := (premises _ (.head _) (serves.mem_points mem)).trans_eq (was (serves.mem_points mem))
  exact (is mem).ge.trans' (sub_nonneg.2 (Int.cast_le.2 (Int.ceil_le.2 (sub_nonneg.1 this))))

theorem Infers.sound (h : Infers Φ ps l) (holds : Φ.Holds x) (premises : ∀ p ∈ ps, p.TrueAt x) : l.TrueAt x := by
  intro mem
  have nonneg (p) (hp : p ∈ ps) (serves : p.Serves l) : 0 ≤ p.f x := premises p hp (serves.mem_points mem)
  cases h with
  | clause hC is => exact (is mem).ge.trans' (clause_nonneg (holds _ hC))
  | product ws _ g _ factors _ is =>
    refine (is mem).ge.trans' (mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _))
    · exact List.prod_nonneg (List.forall_mem_map.2 fun w _ => literal_nonneg w x)
    · exact List.prod_nonneg (List.forall_mem_map.2 fun p hp => nonneg p hp (factors p hp).2)
  | sum terms h is =>
    exact (is mem).ge.trans' (List.sum_nonneg (List.forall_mem_map.2 fun t ht =>
      mul_nonneg (h t ht).1 (nonneg _ (List.mem_map_of_mem ht) (h t ht).2)))
  | cut _ _ _ servesP servesQ implied => exact implied x mem (nonneg _ (by simp) servesP) (nonneg _ (by simp) servesQ)
  | branch v _ free zero one => exact (BranchAny.intro v free zero one).sound premises mem

/-- **Soundness** of LS_bc with any one of the stronger rules. -/
theorem RefutationWith.sound {rule : List (Line V) → Line V → Prop} (hrule : rule ∈ [RoundAny, MultiplyAny, BranchAny])
    {lines : List (Line V)} (h : RefutationWith rule Φ lines) : ¬Φ.Satisfiable := by
  rintro ⟨x, holds⟩
  have step (ps l) (h : Infers Φ ps l ∨ rule ps l) : (∀ p ∈ ps, p.TrueAt x) → l.TrueAt x := by
    obtain h | h := h
    · exact h.sound holds
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
      obtain rfl | rfl | rfl := hrule <;> exact h.sound
  exact neg_one_lt_zero.not_ge (h.1.forall_mem step _ h.2 (by simp [contradiction, Line.points]))

/-- **Soundness** of LS_bc. -/
theorem Refutation.sound {lines : List (Line V)} (h : Refutation Φ lines) : ¬Φ.Satisfiable :=
  RefutationWith.sound (.head _) ⟨h.1.mono fun _ _ => .inl, h.2⟩

end LSLowerBound.BranchAndCut
