import Mathlib
import Shared.ProofSystems.Frege.Depth
import Shared.ProofSystems.Frege.Shoenfield

/-!
# Tests of Frege systems

This file tests `Frege.System`, `System.Complete`, `IsClause`, `proofSize`, `distinctSubformulas`, `depth` and `alternations`. It shows
which lists of rules are systems and which are complete, gives the values for small formulas, and proves that the two measures of
depth can differ by any amount on a formula but give the same lower bounds up to two levels and a square.
-/

namespace ProofSystems.Sanity.ProofSystemsFrege

open Frege Frege.Formula
variable {V : Type}

/-! ## Systems -/

/-- The fragment of Hilbert's system for implication: the schemes K and S, and modus ponens. -/
def hilbert : System :=
  [⟨[], imp (var 0) (imp (var 1) (var 0)), fun x _ => by cases h : x 0 <;> simp [eval, h]⟩,
   ⟨[], imp (imp (var 0) (imp (var 1) (var 2))) (imp (imp (var 0) (var 1)) (imp (var 0) (var 2))), fun x _ => by
      cases h : x 0 <;> cases h' : x 1 <;> cases h'' : x 2 <;> simp [eval, h, h', h'']⟩,
   ⟨[var 0, imp (var 0) (var 1)], var 1, fun x hx => by
      revert hx; cases h : x 0 <;> cases h' : x 1 <;> simp [eval, h, h']⟩]

/-- The textbook proof of `A → A` has five lines, in which `A` occurs 23 times. -/
theorem hilbert_proves_identity (A : Formula V) :
    ∃ lines, hilbert.Proof (imp A A) lines ∧ lines.length = 5 ∧ proofSize lines = 23 * A.size + 18 := by
  have K (B C : Formula V) : hilbert.Infers (fun _ => False) [] (imp B (imp C B)) :=
    System.Infers.rule (r := hilbert[0]) ([B, C].getD · B) (by simp [hilbert])
  have S (B C D : Formula V) : hilbert.Infers (fun _ => False) [] (imp (imp B (imp C D)) (imp (imp B C) (imp B D))) :=
    System.Infers.rule (r := hilbert[1]) ([B, C, D].getD · B) (by simp [hilbert])
  have MP (B C : Formula V) : hilbert.Infers (fun _ => False) [B, imp B C] C :=
    System.Infers.rule (r := hilbert[2]) ([B, C].getD · B) (by simp [hilbert])
  refine ⟨_, ⟨.cons (.cons (.cons (.cons (.cons .nil (K A (imp A A)) (by simp)) (S A (imp A A) A) (by simp))
    (MP (imp A (imp (imp A A) A)) (imp (imp A (imp A A)) (imp A A))) (by simp)) (K A A) (by simp)) (MP (imp A (imp A A)) (imp A A)) (by simp), .head _⟩,
    rfl, ?_⟩
  simp [size]; omega

/-- A `System` need not be complete. The empty one refutes only the empty clause, so a lower bound has content because it
is stated for every system, and these include complete ones (`shoenfield_complete`). -/
theorem empty_system_refutes {Φ : CNF V} {lines : List (Formula V)} (h : System.Refutation [] Φ lines) : [] ∈ Φ := by
  obtain ⟨ps, hr, -⟩ := h.1.exists_premises _ h.2
  generalize hA : Formula.const false = A at hr
  cases hr with
  | rule _ h => cases h
  | hypothesis h =>
    obtain ⟨C, hC, clause⟩ := h
    subst hA
    rcases clause with ⟨rfl, -⟩ | h
    · exact hC
    · obtain ⟨⟨v, _ | _⟩, -, e⟩ := List.mem_map.1 ((h (.const false)).1 (by simp [disjuncts])) <;> cases e

/-- The empty system is not complete. -/
theorem not_complete_nil (basis : List Connective) : ¬System.Complete [] basis := fun h => by
  obtain ⟨lines, hd, mem, -⟩ := h.derives [] (.or (.not (var 0)) (var 0)) (by simp [Over, h.not_mem, h.or_mem])
    fun x _ => by simp [Formula.eval]
  obtain ⟨ps, hr, -⟩ := hd.exists_premises _ mem
  generalize Formula.or (.not (var 0)) (var 0) = A at hr
  cases hr with
  | hypothesis h => cases h
  | rule _ h => cases h

/-- Renaming a variable in a line is not sound, so a `System` has no rule of substitution. -/
theorem no_substitution_rule : ¬∃ r : Rule, r.premises = [var 0] ∧ r.conclusion = var 1 := by
  rintro ⟨⟨_, _, sound⟩, rfl, rfl⟩
  simpa [eval] using sound (· == 0)

/-- A clause may be written in any order, with any parentheses and repetitions, but with no literal added or left out. -/
theorem isClause_examples :
    (or (or (var 1) (not (var 0))) (var 1)).IsClause [(0, false), (1, true)] ∧
    ¬(or (var 1) (or (not (var 0)) (var 2))).IsClause [(0, false), (1, true)] ∧ ¬(var 1).IsClause [(0, false), (1, true)] ∧
    ¬(imp (var 0) (var 1)).IsClause [(0, false), (1, true)] := by
  refine ⟨.inr fun B => by simp [disjuncts, literal]; tauto, ?_, ?_, ?_⟩ <;> rintro (⟨h, -⟩ | h) <;> try simp at h
  · simpa [disjuncts, literal] using h (var 2)
  · simpa [disjuncts, literal] using h (not (var 0))
  · simpa [disjuncts, literal] using h (var 1)

/-- **A complete system refutes every unsatisfiable CNF even if 0 is not among its connectives,** because the letters of a rule
may be replaced by any formula. So lower bounds on refutations are not empty for such a system. -/
theorem refutes_without_zero {F : System} {basis : List Connective} (hF : F.Complete basis) {Φ : CNF ℕ}
    (h : ¬Φ.Satisfiable) : ∃ lines, F.Refutation Φ lines := by
  by_cases empty : [] ∈ Φ
  · exact ⟨[const false], .cons .nil (.hypothesis ⟨[], empty, .inl ⟨rfl, rfl⟩⟩) (by simp), .head _⟩
  have inBasis (Γ : List (Formula ℕ)) (ne : Γ ≠ []) (h : ∀ A ∈ Γ, A.Over basis) : (bigOr Γ).Over basis := by
    fun_induction bigOr Γ <;> simp_all [Over, hF.or_mem]
  -- Shift the variables, derive the fresh variable 0, and substitute back.
  let up : ℕ → Formula ℕ := fun v => var (v + 1)
  let down : ℕ → Formula ℕ := fun v => if v = 0 then const false else var (v - 1)
  obtain ⟨lines, hd, mem, -⟩ := hF.derives (Φ.map fun C => (ofClause C).subst up) (var 0)
    (List.forall_mem_cons.2 ⟨trivial, List.forall_mem_map.2 fun C hC => Over.subst
      (inBasis _ (by rintro e; exact empty (List.map_eq_nil_iff.1 e ▸ hC))
        (List.forall_mem_map.2 fun l _ => over_literal hF.not_mem l)) fun _ => trivial⟩)
    fun x hx => (h ⟨fun v => x (v + 1), fun C hC => ((isClause_ofClause C).eval_iff _).1 (by
      simpa [up, eval] using hx _ (List.mem_map_of_mem hC))⟩).elim
  refine ⟨lines.map (subst down), System.derivation_subst down hd fun A hA => ?_, List.mem_map.2 ⟨_, mem, rfl⟩⟩
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
  exact ⟨C, hC, by simpa [up, down, subst] using isClause_ofClause C⟩

/-- Completeness asks for ¬ and ∨, so a system written with ¬ and → alone is not covered by the upper bounds. -/
theorem not_complete_without_or (F : System) : ¬F.Complete [.not, .imp] := fun h => by simpa using h.or_mem

/-! ## Depth and size -/

/-- Hand values: a clause, a CNF, a DNF, a conjunction written with ¬ and ∨, and an implication. -/
theorem depth_examples :
    (or (var 0) (or (not (var 1)) (var 2))).depth = 1 ∧
    (and (and (or (var 0) (var 1)) (var 2)) (or (not (var 0)) (var 3))).depth = 2 ∧
    (or (and (var 0) (var 1)) (or (var 2) (and (var 3) (var 4)))).depth = 2 ∧
    (not (or (not (or (var 0) (var 1))) (not (or (var 2) (var 3))))).depth = 2 ∧
    (imp (and (var 0) (var 1)) (var 2)).depth = 2 ∧ (imp (and (var 0) (var 1)) (var 2)).alternations = 1 := by decide

/-- Sizes and depths of small formulas: a clause, a CNF in either bracketing, a chain of implications, and implications
whose premise is an implication or a conjunction. -/
theorem small_formulas :
    let x : Formula ℕ := var 0
    let y : Formula ℕ := var 1
    let C := (x.or y.not).or x
    C.size = 6 ∧ C.depth = 1 ∧ (C.and (C.and C)).depth = 2 ∧ ((C.and C).and C).depth = 2 ∧
      (x.imp (y.imp (x.imp y))).depth = 1 ∧ ((x.imp y).imp x).depth = 2 ∧ ((x.imp y).imp x).alternations = 2 ∧
      ((x.and y).imp x).depth = 2 ∧ ((x.and y).imp x).alternations = 1 := by
  decide

/-- With ¬, ∨ and constants, the depth of a disjunction is exactly one more than the largest depth of its disjuncts. -/
theorem depth_or_le_iff {A B : Formula V} (h : (or A B).Over [.const false, .const true, .not, .or]) (d : ℕ) :
    (or A B).depth ≤ d + 1 ↔ ∀ C ∈ (or A B).disjuncts, C.depth ≤ d := by
  suffices ∀ A : Formula V, A.Over [.const false, .const true, .not, .or] →
      ((if A.isOr then A.depth else A.depth + 1) ≤ d + 1 ↔ ∀ C ∈ A.disjuncts, C.depth ≤ d) from this _ h
  intro A hA
  induction A with
  | or A B ihA ihB =>
    rw [disjuncts, List.forall_mem_append, ← ihA hA.2.1, ← ihB hA.2.2]
    exact Nat.max_le
  | imp => simp [Over] at hA
  | _ => simp [isOr, disjuncts]

/-- A clause of `n + 1` variables in which a double negation follows each ∨. -/
def brokenClause : ℕ → Formula ℕ
  | 0 => var 0
  | n + 1 => or (var (n + 1)) (not (not (brokenClause n)))

/-- The two conventions can differ without bound: double negations break a clause into many layers for `depth`, and not for
`alternations`. -/
theorem depth_gap (n : ℕ) : (brokenClause (n + 1)).depth = n + 1 ∧ (brokenClause (n + 1)).alternations = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨ih, ih'⟩ := ih
    constructor
    · rw [brokenClause, depth, depth, depth, depth, ih]; simp [isOr]
    · have : ((brokenClause (n + 1)).pushNot true).isOr = true := rfl
      rw [alternations] at ih' ⊢
      rw [brokenClause]
      simp only [pushNot, Bool.not_true, Bool.not_false, ↓reduceIte, depth, this, ih']
      simp [literal, isOr, depth]

/-- The two conventions agree once the negations are at the variables. -/
theorem alternations_pushNot (A : Formula V) (sign : Bool) : (A.pushNot sign).alternations = (A.pushNot sign).depth := by
  suffices (A.pushNot sign).pushNot true = A.pushNot sign from congrArg depth this
  induction A generalizing sign <;> cases sign <;> simp_all [pushNot, literal]

/-- `distinctSubformulas` is the size of the set of subformulas. -/
theorem distinctSubformulas_eq_card [DecidableEq V] (lines : List (Formula V)) :
    distinctSubformulas lines = (lines.flatMap subformulas).toFinset.card := by
  have general : ∀ n (l : List (Formula V)), l.length ≤ n → l.eraseDups.length = l.toFinset.card := by
    intro n
    induction n with
    | zero => intro l h; simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
    | succ n ih =>
      rintro (_ | ⟨a, l⟩) h
      · simp
      · rw [List.eraseDups_cons, List.length_cons, ih _ ((List.length_filter_le _ _).trans (by simpa using h)),
          ← Finset.card_insert_of_notMem (a := a) (by simp)]
        congr 1; ext b; by_cases e : b = a <;> simp [e]
  exact general _ _ le_rfl

/-- Repeated parts count once: a formula of 15 symbols with 4 distinct subformulas. -/
theorem distinctSubformulas_example :
    let A := and (var 0) (var 0); let B := and A A
    proofSize [and B B] = 15 ∧ distinctSubformulas [and B B] = 4 := by decide

/-- Substituting variables and constants does not change the shape of a formula. -/
private theorem shape_subst {W : Type} {σ : W → Formula V} (atoms : ∀ w, (∃ v, σ w = var v) ∨ σ w = const false) (A : Formula W) :
    (A.subst σ).size = A.size ∧ (A.subst σ).depth = A.depth ∧ (A.subst σ).isOr = A.isOr ∧ (A.subst σ).isAnd = A.isAnd ∧
      (A.subst σ).disjuncts = A.disjuncts.map (subst σ) ∧ (A.subst σ).subformulas = A.subformulas.map (subst σ) := by
  induction A with
  | var w => rcases atoms w with ⟨v, h⟩ | h <;> simp [subst, h, size, depth, isOr, isAnd, disjuncts, subformulas]
  | const b => simp [subst, size, depth, isOr, isAnd, disjuncts, subformulas]
  | not A ih => simp [subst, size, depth, isOr, isAnd, disjuncts, subformulas, ih]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩ <;> simp only [subst, size, depth, disjuncts, subformulas, ihA, ihB, List.map_cons,
      List.map_append, List.map_nil]

/-- **Further variables do not help.** A refutation that uses them gives one that does not, with the same size, no greater
depth and no more distinct subformulas. -/
theorem frege_further_variables {W : Type} [DecidableEq V] [DecidableEq W] (f : V ↪ W) {F : System} {Φ : CNF V}
    {lines : List (Formula W)} (h : F.Refutation (Φ.map fun C => C.map fun l => (f l.1, l.2)) lines) :
    ∃ new, F.Refutation Φ new ∧ proofSize new = proofSize lines ∧ distinctSubformulas new ≤ distinctSubformulas lines ∧
      ∀ d, (∀ A ∈ lines, A.depth ≤ d) → ∀ A ∈ new, A.depth ≤ d := by
  obtain ⟨σ, atoms, inverse⟩ :
      ∃ σ : W → Formula V, (∀ w, (∃ v, σ w = var v) ∨ σ w = const false) ∧ ∀ v, σ (f v) = var v := by
    classical
    exact ⟨fun w => if h : ∃ v, f v = w then var h.choose else const false, fun w => by dsimp only; split <;> simp,
      fun v => by simp⟩
  have literals (l : Literal V) : (literal (f l.1, l.2)).subst σ = literal l := by
    obtain ⟨v, _ | _⟩ := l <;> simp [literal, subst, inverse]
  refine ⟨lines.map (subst σ), ⟨System.derivation_subst σ h.1 ?_, List.mem_map.2 ⟨_, h.2, rfl⟩⟩, ?_, ?_, ?_⟩
  · rintro A ⟨_, mem, clause⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 mem
    refine ⟨C, hC, clause.imp (fun h => by simp_all [subst]) fun h B => ?_⟩
    simp only [shape_subst atoms, List.mem_map, h, exists_exists_and_eq_and, literals]
  · simp [proofSize, Function.comp_def, shape_subst atoms]
  · rw [distinctSubformulas_eq_card, distinctSubformulas_eq_card]
    refine le_trans (Finset.card_le_card fun B => ?_) (Finset.card_image_le (f := subst σ))
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_image]
    rintro ⟨_, ⟨A, hA, rfl⟩, hB⟩
    rw [(shape_subst atoms A).2.2.2.2.2] at hB
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hB
    exact ⟨D, ⟨A, hA, hD⟩, rfl⟩
  · intro d hd
    simpa [shape_subst atoms] using hd

/-! ## From lower bounds for `depth` to lower bounds for `alternations` -/

private def opposite (P N : Formula V) : Formula V := and (or P N) (or (not P) (not N))

private def bothSigns (A : Formula V) : Formula V := opposite (A.pushNot true) (A.pushNot false)

private def split : Formula ℕ → Bool → Formula ℕ
  | var v, sign => var (if sign then 2 * v else 2 * v + 1)
  | const b, sign => const (b == sign)
  | .not A, sign => split A (!sign)
  | .and A B, sign => (if sign then Formula.and else Formula.or) (split A sign) (split B sign)
  | .or A B, sign => (if sign then Formula.or else Formula.and) (split A sign) (split B sign)
  | imp A B, sign => (if sign then Formula.or else Formula.and) (split A (!sign)) (split B sign)

private theorem eval_split {x : ℕ → Bool} (A : Formula ℕ) (h : ∀ v ∈ A.vars, x (2 * v + 1) = !x (2 * v)) (sign : Bool) :
    (split A sign).eval x = (A.eval (fun v => x (2 * v)) == sign) := by
  induction A generalizing sign <;> cases sign <;> simp_all [split, eval, vars, or_imp, forall_and]

private theorem subst_split (σ : ℕ → Formula V) (A : Formula ℕ) (sign : Bool) :
    (split A sign).subst (fun i => (σ (i / 2)).pushNot (i % 2 = 0)) = (A.subst σ).pushNot sign := by
  induction A generalizing sign with
  | var v => cases sign <;> simp [split, subst, Nat.mul_add_div, Nat.mul_add_mod]
  | _ => cases sign <;> simp [split, subst, pushNot, *]

private def splitRule (r : Rule) : Rule where
  premises := r.premises.map (split · true) ++
    ((r.conclusion :: r.premises).flatMap vars).map fun v => opposite (var (2 * v)) (var (2 * v + 1))
  conclusion := split r.conclusion true
  sound x hx := by
    have signs (A) (hA : A ∈ r.conclusion :: r.premises) (v) (hv : v ∈ A.vars) : x (2 * v + 1) = !x (2 * v) := by
      have := hx _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨A, hA, hv⟩)))
      revert this
      simp only [opposite, eval]
      cases x (2 * v) <;> cases x (2 * v + 1) <;> simp
    rw [eval_split _ (signs _ (.head _)), beq_true]
    exact r.sound _ fun B hB => by
      simpa [eval_split _ (signs B (.tail _ hB))] using hx _ (List.mem_append_left _ (List.mem_map_of_mem hB))

private def signRule (premises : List (Formula ℕ)) (P N : Formula ℕ)
    (sound : ∀ a b c d : Bool, (∀ B ∈ premises, B.eval ([a, b, c].getD · d) = true) →
      (opposite P N).eval ([a, b, c].getD · d) = true := by decide)
    (few : ∀ B ∈ opposite P N :: premises, ∀ v ∈ B.vars, v ≤ 3 := by decide) : Rule where
  premises := premises
  conclusion := opposite P N
  sound x hx := by
    have same (B) (hB : B ∈ opposite P N :: premises) : B.eval x = B.eval ([x 0, x 1, x 2].getD · (x 3)) :=
      eval_congr fun v hv => by have := few B hB v hv; interval_cases v <;> rfl
    rw [same _ (.head _)]
    exact sound _ _ _ _ fun B hB => same B (.tail _ hB) ▸ hx B hB

private def signRules : System :=
  let first := opposite (var 0) (var 1); let second := opposite (var 2) (var 3)
  [signRule [] (var 0) (not (var 0)), signRule [] (const true) (const false), signRule [] (const false) (const true),
    signRule [first] (var 1) (var 0), signRule [first, second] (and (var 0) (var 2)) (or (var 1) (var 3)),
    signRule [first, second] (or (var 0) (var 2)) (and (var 1) (var 3)),
    signRule [first, second] (or (var 1) (var 2)) (and (var 0) (var 3))]

private theorem derive_bothSigns {G : System} (hG : signRules ⊆ G) {H : Formula V → Prop} (A : Formula V) :
    Derivation (G.Infers H) (A.subformulas.map bothSigns) := by
  have use (i : Fin 7) (B C : Formula V) := System.Infers.rule (Hypothesis := H) (r := signRules.get i)
    ([B.pushNot true, B.pushNot false, C.pushNot true].getD · (C.pushNot false)) (hG (List.get_mem ..))
  have two {B C : Formula V} : [bothSigns B, bothSigns C] ⊆ (B.subformulas ++ C.subformulas).map bothSigns := by
    simp only [List.cons_subset, List.nil_subset, and_true]
    exact ⟨List.mem_map_of_mem (List.mem_append_left _ B.mem_subformulas_self),
      List.mem_map_of_mem (List.mem_append_right _ C.mem_subformulas_self)⟩
  induction A with
  | var v => exact .cons .nil (use 0 (var v) (var v)) (List.Subset.refl _)
  | const b =>
    cases b
    · exact .cons .nil (use 2 (const false) (const false)) (List.Subset.refl _)
    · exact .cons .nil (use 1 (const false) (const false)) (List.Subset.refl _)
  | not B ih => exact .cons ih (use 3 B B) (List.cons_subset.2 ⟨List.mem_map_of_mem B.mem_subformulas_self, by simp⟩)
  | and B C ihB ihC => exact .cons (List.map_append ▸ ihB.append ihC) (use 4 B C) two
  | or B C ihB ihC => exact .cons (List.map_append ▸ ihB.append ihC) (use 5 B C) two
  | imp B C ihB ihC => exact .cons (List.map_append ▸ ihB.append ihC) (use 6 B C) two

private theorem depth_pushNot_false (A : Formula V) : (A.pushNot false).depth = (A.pushNot true).depth ∧
    (A.pushNot false).isOr = (A.pushNot true).isAnd ∧ (A.pushNot false).isAnd = (A.pushNot true).isOr := by
  induction A with
  | var | const => exact ⟨rfl, rfl, rfl⟩
  | not A ih => exact ⟨ih.1.symm, ih.2.2.symm, ih.2.1.symm⟩
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    refine ⟨?_, rfl, rfl⟩
    simp only [pushNot, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, depth, ihA, ihB]

private theorem alternations_le_of_mem {A B : Formula V} (h : B ∈ A.subformulas) : B.alternations ≤ A.alternations := by
  induction A with
  | var | const => exact (List.mem_singleton.1 h).symm ▸ le_rfl
  | not A ih => exact (List.mem_cons.1 h).elim (· ▸ le_rfl) fun h => (ih h).trans (depth_pushNot_false A).1.ge
  | and A C ihA ihC =>
    exact (List.mem_cons.1 h).elim (· ▸ le_rfl) fun h => le_trans ((List.mem_append.1 h).elim
      (fun h => le_max_of_le_left (ihA h)) fun h => le_max_of_le_right (ihC h)) (le_depth_and _ _)
  | or A C ihA ihC =>
    exact (List.mem_cons.1 h).elim (· ▸ le_rfl) fun h => le_trans ((List.mem_append.1 h).elim
      (fun h => le_max_of_le_left (ihA h)) fun h => le_max_of_le_right (ihC h)) (le_depth_or _ _)
  | imp A C ihA ihC =>
    exact (List.mem_cons.1 h).elim (· ▸ le_rfl) fun h => le_trans ((List.mem_append.1 h).elim
      (fun h => le_max_of_le_left ((ihA h).trans (depth_pushNot_false A).1.ge)) fun h => le_max_of_le_right (ihC h))
      (le_depth_or _ _)

private theorem size_pushNot_le (A : Formula V) (sign : Bool) : (A.pushNot sign).size ≤ 2 * A.size := by
  induction A generalizing sign with
  | var | const => cases sign <;> simp [pushNot, literal, size]
  | not A ih => have := ih (!sign); simp only [pushNot, size]; omega
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    have := ihA true; have := ihA false; have := ihB sign
    cases sign <;> simp [pushNot, size] <;> omega

private theorem mem_subformulas_subst {W : Type} (σ : W → Formula V) {A : Formula W} {v : W} (h : v ∈ A.vars) :
    σ v ∈ (A.subst σ).subformulas := by
  induction A with
  | var => exact List.mem_singleton.1 h ▸ mem_subformulas_self _
  | const => simp [vars] at h
  | not _ ih => exact .tail _ (ih h)
  | and _ _ ih ih' | or _ _ ih ih' | imp _ _ ih ih' => exact .tail _ (List.mem_append.2 ((List.mem_append.1 h).imp ih ih'))

private theorem isClause_pushNot {A : Formula V} {C : Clause V} (h : A.IsClause C) : A.pushNot true = A := by
  rcases h with ⟨-, rfl⟩ | h
  · rfl
  replace h : ∀ B ∈ A.disjuncts, B.pushNot true = B := fun B hB => by
    obtain ⟨⟨v, _ | _⟩, -, rfl⟩ := List.mem_map.1 ((h B).1 hB) <;> rfl
  induction A with
  | or A B ihA ihB =>
    rw [disjuncts, List.forall_mem_append] at h
    simp [pushNot, ihA h.1, ihB h.2]
  | _ => exact h _ (.head _)

/-- **A lower bound that holds for all systems at `depth` `d + 2` also holds, up to a square in the size, for `d`
`alternations`.** The negations
are moved to the variables, and the rules are rewritten with two letters for each letter. -/
theorem depth_simulates_alternations (F : System) : ∃ G : System, ∀ {V : Type} {Φ : CNF V} {lines : List (Formula V)} {d : ℕ},
    F.Refutation Φ lines → (∀ A ∈ lines, A.alternations ≤ d) →
      ∃ new, G.Refutation Φ new ∧ (∀ A ∈ new, A.depth ≤ d + 2) ∧ proofSize new ≤ 15 * proofSize lines ^ 2 := by
  refine ⟨signRules ++ F.map splitRule, fun {V Φ lines d} h shallow => ?_⟩
  obtain ⟨hd, last⟩ := h
  have main (base) (hbase : Derivation ((signRules ++ F.map splitRule).Infers fun A => ∃ C ∈ Φ, A.IsClause C) base)
      (signs : ∀ A ∈ lines, ∀ B ∈ A.subformulas, bothSigns B ∈ base) :
      Derivation ((signRules ++ F.map splitRule).Infers fun A => ∃ C ∈ Φ, A.IsClause C) (lines.map (·.pushNot true) ++ base) := by
    clear last shallow
    induction hd with
    | nil => exact hbase
    | cons _ step sub ih =>
      replace ih := ih fun A hA => signs A (.tail _ hA)
      cases step with
      | hypothesis h =>
        obtain ⟨C, hC, clause⟩ := h
        exact ih.cons (.hypothesis ⟨C, hC, by simpa only [isClause_pushNot clause] using clause⟩) (by simp)
      | @rule r σ hr =>
        have step := System.Infers.rule (Hypothesis := fun A => ∃ C ∈ Φ, A.IsClause C)
          (fun i => (σ (i / 2)).pushNot (i % 2 = 0)) (List.mem_append_right signRules (List.mem_map_of_mem (f := splitRule) hr))
        simp only [splitRule, subst_split] at step
        refine ih.cons step fun B hB => ?_
        simp only [List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_apply, subst_split] at hB
        rcases hB with ⟨A, hA, rfl⟩ | ⟨v, hv, rfl⟩
        · exact List.mem_append_left _ (List.mem_map_of_mem (sub (List.mem_map_of_mem hA)))
        · obtain ⟨A, hA, hv⟩ := List.mem_flatMap.1 hv
          have := signs (A.subst σ) ((List.mem_cons.1 hA).elim (· ▸ .head _) fun hA => .tail _ (sub (List.mem_map_of_mem hA)))
            _ (mem_subformulas_subst σ hv)
          exact List.mem_append_right _ (by simpa [bothSigns, opposite, subst, Nat.mul_add_div, Nat.mul_add_mod] using this)
  have base : Derivation ((signRules ++ F.map splitRule).Infers fun A => ∃ C ∈ Φ, A.IsClause C)
      ((lines.flatMap subformulas).map bothSigns) := by
    clear main hd last shallow
    induction lines with
    | nil => exact .nil
    | cons A _ ih => simpa using (derive_bothSigns (List.subset_append_left _ _) A).append ih
  refine ⟨_, ⟨main _ base fun A hA B hB => List.mem_map_of_mem (List.mem_flatMap.2 ⟨A, hA, hB⟩),
    List.mem_append_left _ (List.mem_map.2 ⟨_, last, rfl⟩)⟩, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun A hA =>
      (shallow A hA).trans (Nat.le_add_right _ _), List.forall_mem_map.2 fun B hB => ?_⟩, ?_⟩
  · obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hB
    have pos : (B.pushNot true).depth ≤ d := (alternations_le_of_mem hB).trans (shallow A hA)
    have neg := (depth_pushNot_false B).1.trans_le pos
    have a := depth_or_le (B.pushNot true) (B.pushNot false)
    have b := depth_or_le (B.pushNot true).not (B.pushNot false).not
    have c := depth_and_le (or (B.pushNot true) (B.pushNot false)) (or (B.pushNot true).not (B.pushNot false).not)
    rw [show ∀ C : Formula V, C.not.depth = C.depth from fun _ => rfl, show ∀ C : Formula V, C.not.depth = C.depth from
      fun _ => rfl] at b
    unfold bothSigns opposite
    omega
  · have first : proofSize (lines.map (·.pushNot true)) ≤ 2 * proofSize lines := by
      clear main hd last shallow base
      induction lines with
      | nil => simp
      | cons A _ ih => have := size_pushNot_le A true; simp only [List.map_cons, proofSize_cons]; omega
    have count : (lines.flatMap subformulas).length = proofSize lines := by simp [proofSize]
    have second := proofSize_le (lines := (lines.flatMap subformulas).map bothSigns) (s := 13 * proofSize lines)
      (List.forall_mem_map.2 fun B hB => by
        obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hB
        have small : B.size ≤ A.size := by
          clear hA
          induction A <;> simp only [subformulas] at hB <;> grind [size]
        have := size_le_proofSize hA
        have := size_pushNot_le B true
        have := size_pushNot_le B false
        have := B.size_pos
        simp only [bothSigns, opposite, size]
        omega)
    rw [List.length_map, count] at second
    rw [proofSize_append]
    nlinarith [Nat.le_mul_self (proofSize lines)]

end ProofSystems.Sanity.ProofSystemsFrege
