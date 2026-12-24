import LovaszSchrijver.Explicit.Formulas
import LovaszSchrijver.StrongerRules.Derives
import Shared.Algebra.MvPolynomial.Cube

/-!
# Counting only linear lines (Section 3.2)

A step from linear lines to a linear line adds up quadratic functions. By Carathéodory's theorem it needs only `O(m²)` of
them, where `m` is the number of variables, and each is one line of LS_bc.
-/

noncomputable section

namespace LSLowerBound.BranchAndCut.LinearLines
open ProofSystems Finset
variable {V : Type} {premises : List ((V → Bool) → ℝ)} {g : (V → Bool) → ℝ}

theorem Term.smul (h : Term premises g) {a : ℝ} (ha : 0 ≤ a) : Term premises (a • g) := by
  cases h with
  | product c ws mem linear hc short =>
    convert Term.product (a * c) ws mem linear (mul_nonneg ha hc) short using 1
    exact funext fun x => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  | square affine =>
    convert Term.square (affine.const_mul √a) using 1
    exact funext fun x => by simp [mul_pow, Real.sq_sqrt ha]

theorem Term.degree (h : Term premises g) : HasCubeDegreeLE g 2 := by
  cases h with
  | product c ws _ linear _ short =>
    exact (((StrongerRules.degree_product ws).mono short).const_mul c).mul linear
  | square affine => exact affine.pow 2

theorem sum_mem_convexHull {terms : List ((V → Bool) → ℝ)} (h : ∀ g ∈ terms, Term premises g) :
    terms.sum ∈ convexHull ℝ {g | Term premises g} := by
  induction terms with
  | nil =>
    refine subset_convexHull _ _ ?_
    convert Term.square (premises := premises) (.const 0) using 1
    exact iff_of_eq (congrArg _ (funext fun _ => by simp))
  | cons g terms ih =>
    rw [List.forall_mem_cons] at h
    have double : (2 : ℝ) • terms.sum ∈ convexHull ℝ {g | Term premises g} := by
      have := Set.smul_mem_smul_set (a := (2 : ℝ)) (ih h.2)
      rw [← convexHull_smul] at this
      refine convexHull_mono ?_ this
      rintro _ ⟨f, hf, rfl⟩
      exact hf.smul zero_le_two
    have := convex_convexHull ℝ _ (subset_convexHull ℝ {g | Term premises g} (h.1.smul zero_le_two)) double
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_smul] using this

/-- By Carathéodory's theorem, a step needs no more terms than the dimension of the space of quadratic functions, plus
one. -/
theorem exists_few_terms [Fintype V] {terms : List ((V → Bool) → ℝ)} (h : ∀ g ∈ terms, Term premises g) :
    ∃ few : List ((V → Bool) → ℝ), (∀ g ∈ few, Term premises g) ∧ few.sum = terms.sum ∧
      few.length < (Fintype.card V + 2) ^ 2 := by
  classical
  obtain ⟨ι, _, z, w, sub, independent, pos, -, total⟩ := eq_pos_convex_span_of_mem_convexHull (sum_mem_convexHull h)
  have term (i) : Term premises (z i) := sub ⟨i, rfl⟩
  refine ⟨univ.toList.map fun i => w i • z i, List.forall_mem_map.2 fun i _ => (term i).smul (pos i).le,
    by rw [sum_map_toList, total], ?_⟩
  have inside : vectorSpan ℝ (Set.range z) ≤ lowDegreeIn (cubePoint : (V → Bool) → V → ℝ) 2 := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (term i).degree (term j).degree
  have dimension := independent.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_mono inside))
  rw [finrank_lowDegreeIn_cubePoint] at dimension
  simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right] at dimension
  rw [List.length_map, length_toList, card_univ]
  nlinarith [Nat.choose_le_pow (Fintype.card V) 2]

variable [DecidableEq V] {Φ : CNF V}

/-- A term is one line of LS_bc. -/
theorem Term.infers (h : Term premises g) :
    ∃ ps ⊆ premises.map Line.everywhere, BranchAndCut.Infers Φ ps (.everywhere g) := by
  cases h with
  | product c ws mem linear hc _ =>
    exact ⟨[_], by simpa using ⟨_, mem, rfl⟩, .product ws [.everywhere _] (fun _ => √c) (by simp)
      (List.forall_mem_singleton.2 ⟨Line.everywhere_linear linear, Line.everywhere_serves _ _⟩) (.const _) fun x _ => by
        simp only [Line.everywhere, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Real.sq_sqrt hc]
        ring⟩
  | square affine => exact ⟨[], by simp, .product [] [] _ (by simp) (by simp) affine fun x _ => by simp [Line.everywhere]⟩

/-- On `m` variables, each step expands into `O(m²)` lines of LS_bc. -/
theorem Refutation.expand [Fintype V] {lines : List ((V → Bool) → ℝ)} (h : Refutation Φ lines) :
    ∃ more, BranchAndCut.Refutation Φ more ∧ more.length ≤ (Fintype.card V + 2) ^ 2 * lines.length := by
  suffices step : _ from
    (h.1.simulate Line.everywhere _ step).imp fun _ ⟨valid, has, short⟩ => ⟨⟨valid, has _ h.2⟩, short⟩
  intro ps f rule old valid known
  have one {l} (infers : BranchAndCut.Infers Φ [] l) : ∃ new, Derivation (BranchAndCut.Infers Φ) new ∧ old ⊆ new ∧ l ∈ new ∧
      new.length ≤ old.length + (Fintype.card V + 2) ^ 2 :=
    ⟨l :: old, valid.cons infers (by simp), by simp, by simp, Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _⟩
  cases rule with
  | clause hC => exact one (.clause hC fun _ _ => rfl)
  | bound w => exact one (.literals [w] fun x => by simp [Line.everywhere])
  | lift terms each _ =>
    obtain ⟨few, each, total, short⟩ := exists_few_terms each
    have products : Derivation (BranchAndCut.Infers Φ) (few.map Line.everywhere ++ old) := by
      clear total short
      induction few with
      | nil => exact valid
      | cons g few ih =>
        rw [List.forall_mem_cons] at each
        obtain ⟨qs, sub, infers⟩ := each.1.infers (Φ := Φ)
        exact (ih each.2).cons infers
          (List.subset_append_of_subset_right _ fun l hl => List.forall_mem_map.2 known l (sub hl))
    have sum := BranchAndCut.Infers.sum (Φ := Φ) (l := .everywhere terms.sum) (few.map fun g => (1, Line.everywhere g))
      (List.forall_mem_map.2 fun g _ => ⟨zero_le_one, Line.everywhere_serves _ _⟩)
      fun x _ => by simp [Line.everywhere, ← total, Pi.list_sum_apply, Function.comp_def]
    exact ⟨_, products.cons sum (by simp [Function.comp_def]), by simp, by simp, by simp; omega⟩

end LSLowerBound.BranchAndCut.LinearLines

namespace LSLowerBound.BranchAndCut.LinearLines
open ProofSystems MvPolynomial
variable {V : Type} {premises more : List ((V → Bool) → ℝ)} {f g : (V → Bool) → ℝ}

/-- The function is a sum of terms. -/
def Lifted (premises : List ((V → Bool) → ℝ)) (f : (V → Bool) → ℝ) : Prop :=
  ∃ terms : List ((V → Bool) → ℝ), (∀ g ∈ terms, Term premises g) ∧ terms.sum = f

theorem Term.mono (h : Term premises g) (sub : premises ⊆ more) : Term more g := by
  cases h with
  | product c ws mem linear hc short => exact .product c ws (sub mem) linear hc short
  | square affine => exact .square affine

theorem Lifted.mono (h : Lifted premises f) (sub : premises ⊆ more) : Lifted more f :=
  h.imp fun _ => .imp_left fun each g hg => (each g hg).mono sub

theorem Term.lifted (h : Term premises g) (eq : ∀ x, g x = f x) : Lifted premises f :=
  ⟨[g], by simpa using h, by simpa using funext eq⟩

theorem Lifted.combine (terms : List (ℝ × ((V → Bool) → ℝ))) (h : ∀ t ∈ terms, 0 ≤ t.1 ∧ Lifted premises t.2) :
    Lifted premises (terms.map fun t => t.1 • t.2).sum := by
  induction terms with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons t terms ih =>
    obtain ⟨⟨nonneg, first, each, total⟩, rest⟩ := List.forall_mem_cons.1 h
    obtain ⟨others, each', total'⟩ := ih rest
    exact ⟨first.map (t.1 • ·) ++ others,
      List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun g hg => (each g hg).smul nonneg, each'⟩,
      by rw [List.sum_append, ← List.smul_sum, total, total', List.map_cons, List.sum_cons]⟩

variable [DecidableEq V] {Φ : CNF V}

/-- The linear lines of a refutation in LS₊ form a refutation in this sense. -/
theorem Refutation.ofPlus {lines : List (MvPolynomial V ℝ)} (h : LovaszSchrijver.RefutationPlus Φ lines) :
    ∃ kept, Refutation Φ kept ∧ kept.length ≤ lines.countP fun p => p.totalDegree ≤ 1 := by
  let value (p : MvPolynomial V ℝ) (x : V → Bool) : ℝ := eval (cubePoint x) p
  have lit (w : Literal V) (x) : eval (cubePoint x) (LovaszSchrijver.literal w) = literal w x :=
    LovaszSchrijver.eval_literal w
  suffices ∃ kept, Derivation (Infers Φ) kept ∧ (kept.length ≤ lines.countP fun p => p.totalDegree ≤ 1) ∧
      ∀ p ∈ lines, Lifted kept (value p) ∧ (p.totalDegree ≤ 1 → value p ∈ kept) by
    obtain ⟨kept, valid, short, has⟩ := this
    have : value (-1) = fun _ => -1 := funext fun x => by simp [value]
    exact ⟨kept, ⟨valid, this ▸ (has _ h.2).2 (by simp)⟩, short⟩
  obtain ⟨h, -⟩ := h
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, nofun⟩
  | @cons earlier ps f _ rule sub ih =>
    obtain ⟨kept, valid, short, has⟩ := ih
    have keep (linear : f.totalDegree ≤ 1) {qs} (infers : Infers Φ qs (value f)) (known : qs ⊆ kept) :
        ∃ kept, Derivation (Infers Φ) kept ∧ (kept.length ≤ (f :: earlier).countP fun p => p.totalDegree ≤ 1) ∧
          ∀ p ∈ f :: earlier, Lifted kept (value p) ∧ (p.totalDegree ≤ 1 → value p ∈ kept) :=
      ⟨_, valid.cons infers known, by simpa [linear] using short, List.forall_mem_cons.2
        ⟨⟨(Term.product 1 [] (.head _) (.of_eval linear) zero_le_one (by simp)).lifted (by simp [value]), fun _ => .head _⟩,
          fun p hp => (has p hp).imp (·.mono (by simp)) fun mem linear => .tail _ (mem linear)⟩⟩
    have lift (lifted : Lifted kept (value f)) :
        ∃ kept, Derivation (Infers Φ) kept ∧ (kept.length ≤ (f :: earlier).countP fun p => p.totalDegree ≤ 1) ∧
          ∀ p ∈ f :: earlier, Lifted kept (value p) ∧ (p.totalDegree ≤ 1 → value p ∈ kept) := by
      by_cases linear : f.totalDegree ≤ 1
      · obtain ⟨terms, each, total⟩ := lifted
        exact keep linear (total ▸ .lift terms each (total ▸ .of_eval linear)) (List.Subset.refl _)
      · exact ⟨kept, valid, by simpa [linear] using short, List.forall_mem_cons.2 ⟨⟨lifted, fun h => (linear h).elim⟩, has⟩⟩
    cases rule with
    | square affine => exact lift ((Term.square (.of_eval affine)).lifted fun x => by simp [value])
    | ls rule =>
      cases rule with
      | @clause A hA =>
        refine keep (LovaszSchrijver.totalDegree_ofClause A) (qs := []) ?_ (by simp)
        convert Infers.clause hA using 1
        exact funext fun x => by simp [value, lit]
      | bound w =>
        refine keep (LovaszSchrijver.totalDegree_literal w) (qs := []) ?_ (by simp)
        convert Infers.bound w using 1
        exact funext (lit w)
      | sq_ge v | sq_le v => exact lift ⟨[], nofun, funext fun x => by cases h : x v <;> simp [value, cubePoint, h]⟩
      | combine terms nonneg =>
        refine lift ?_
        convert Lifted.combine (terms.map fun t => (t.1, value t.2))
          (List.forall_mem_map.2 fun t ht => ⟨nonneg t ht, (has _ (sub (List.mem_map_of_mem ht))).1⟩) using 1
        exact funext fun x => by simp [value, map_list_sum, Pi.list_sum_apply, Function.comp_def]
      | multiply w linear =>
        exact lift ((Term.product 1 [w] ((has _ (sub (.head _))).2 linear) (.of_eval linear) zero_le_one (by simp)).lifted
          fun x => by simp [value, lit])

end LSLowerBound.BranchAndCut.LinearLines

namespace LSLowerBound
open ProofSystems

theorem many_linear_lines : ManyLinearLines := by
  refine fun t => ⟨(Fintype.card (Slot t) + 2) ^ 2, fun V E _ _ _ G d h setting charge odd lines refutation => ?_⟩
  have : Nonempty V := by
    by_contra empty
    simp [not_nonempty_iff.1 empty] at odd
  have := Fintype.ofInjective _ (Var.name_injective (E := E) (t := t))
  have few : Fintype.card (Var E t) ≤ Fintype.card E * Fintype.card (Slot t) :=
    (Fintype.card_le_of_injective _ Var.name_injective).trans_eq (Fintype.card_prod ..)
  obtain ⟨more, refutes, short⟩ := refutation.expand
  have long := (setting.needsMoreLines splitsVariables_assignment
    fun _ => exists_vertex_of_mem_liftedTseitin).branchAndCut more refutes
  obtain ⟨-, -, -, -, -, -, edges, -⟩ := setting.exists_sizes
  generalize Fintype.card E = n at *
  generalize Fintype.card (Slot t) = s at *
  refine Nat.lt_of_mul_lt_mul_left (a := n) ?_
  calc n * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ n.lt_two_pow_self.le
    _ = 4 ^ n := (mul_pow 2 2 n).symm
    _ < _ := long.trans_le short
    _ ≤ (n * (s + 2)) ^ 2 * lines.length := by gcongr; nlinarith
    _ = _ := by ring

end LSLowerBound
