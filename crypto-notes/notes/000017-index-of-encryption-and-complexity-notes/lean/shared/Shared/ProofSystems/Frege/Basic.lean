import Shared.ProofSystems.FregeComplete
/-!
# Substitution and soundness in Frege systems

The main facts are `System.Proof.tautology` and `System.Refutation.unsatisfiable`.
-/
namespace ProofSystems.Frege
variable {U V W : Type}

namespace Formula

@[simp] theorem eval_subst (x : W → Bool) (σ : V → Formula W) (A : Formula V) :
    (A.subst σ).eval x = A.eval fun v => (σ v).eval x := by
  induction A <;> simp_all [subst, eval]

@[simp] theorem subst_subst (σ : U → Formula V) (τ : V → Formula W) (A : Formula U) :
    (A.subst σ).subst τ = A.subst fun u => (σ u).subst τ := by
  induction A <;> simp_all [subst]

@[simp] theorem subst_var (A : Formula V) : A.subst var = A := by
  induction A <;> simp_all [subst]

theorem size_pos (A : Formula V) : 0 < A.size := by cases A <;> simp [size]

theorem size_subst_le {σ : V → Formula W} {s : Nat} (hs : 0 < s) (h : ∀ v, (σ v).size ≤ s) (A : Formula V) :
    (A.subst σ).size ≤ A.size * s := by
  induction A <;> simp only [subst, size, Nat.add_mul, Nat.one_mul, h] <;> omega

theorem Over.subst {basis} {σ : V → Formula W} {A : Formula V} (hA : A.Over basis) (h : ∀ v, (σ v).Over basis) :
    (A.subst σ).Over basis := by
  induction A <;> simp_all [Formula.subst, Over]

theorem Over.mono {basis basis'} {A : Formula V} (hA : A.Over basis) (h : basis ⊆ basis') : A.Over basis' := by
  have : ∀ c ∈ basis, c ∈ basis' := fun _ hc => h hc
  induction A <;> simp_all [Over]

/-- The variables of a formula, one for each occurrence. -/
def vars : Formula V → List V
  | var v => [v]
  | const _ => []
  | not A => A.vars
  | and A B | or A B | imp A B => A.vars ++ B.vars

theorem subst_congr {σ τ : V → Formula W} {A : Formula V} (h : ∀ v ∈ A.vars, σ v = τ v) : A.subst σ = A.subst τ := by
  induction A <;> simp_all [subst, vars]

theorem eval_congr {x y : V → Bool} {A : Formula V} (h : ∀ v ∈ A.vars, x v = y v) : A.eval x = A.eval y := by
  induction A <;> simp_all [eval, vars]

@[simp] theorem eval_literal (x : V → Bool) (l : Literal V) : (literal l).eval x = true ↔ x l.1 = l.2 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [literal, eval]

theorem eval_iff_disjuncts (x : V → Bool) (A : Formula V) : A.eval x = true ↔ ∃ B ∈ A.disjuncts, B.eval x = true := by
  induction A with
  | or A B ihA ihB => simp only [eval, disjuncts, Bool.or_eq_true, ihA, ihB, List.mem_append, or_and_right, exists_or]
  | _ => simp [disjuncts]

/-- A clause means the same when it is written as a formula. -/
theorem IsClause.eval_iff {A : Formula V} {C : Clause V} (h : A.IsClause C) (x : V → Bool) :
    A.eval x = true ↔ C.Holds x := by
  rcases h with ⟨rfl, rfl⟩ | h
  · simp [eval, Clause.Holds]
  · rw [eval_iff_disjuncts]
    constructor
    · rintro ⟨B, hB, hx⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ((h B).1 hB)
      exact ⟨l, hl, (eval_literal x l).1 hx⟩
    · rintro ⟨l, hl, hx⟩
      exact ⟨_, (h _).2 (List.mem_map_of_mem hl), (eval_literal x l).2 hx⟩

theorem IsClause.congr {A : Formula V} {C C' : Clause V} (h : A.IsClause C) (same : ∀ l, l ∈ C ↔ l ∈ C') :
    A.IsClause C' := by
  simpa only [IsClause, List.eq_nil_iff_forall_not_mem, List.mem_map, same] using h

/-- The disjunction of a list, with the parentheses to the right. The empty disjunction is 0. -/
def bigOr : List (Formula V) → Formula V
  | [] => const false
  | [A] => A
  | A :: B :: Γ => or A (bigOr (B :: Γ))

theorem eval_bigOr (x : V → Bool) (Γ : List (Formula V)) : (bigOr Γ).eval x = Γ.any (eval x) := by
  fun_induction bigOr Γ <;> simp_all [eval]

theorem disjuncts_bigOr {Γ : List (Formula V)} (h : Γ ≠ []) : (bigOr Γ).disjuncts = Γ.flatMap disjuncts := by
  fun_induction bigOr Γ <;> simp_all [disjuncts]

theorem size_bigOr_le (Γ : List (Formula V)) : (bigOr Γ).size ≤ (Γ.map size).sum + Γ.length + 1 := by
  fun_induction bigOr Γ <;> simp_all [size] <;> omega

theorem over_bigOr {basis} (h0 : .const false ∈ basis) (hor : .or ∈ basis) {Γ : List (Formula V)}
    (h : ∀ A ∈ Γ, A.Over basis) : (bigOr Γ).Over basis := by
  fun_induction bigOr Γ <;> simp_all [Over]

/-- One way to write a clause as a formula. -/
def ofClause (C : Clause V) : Formula V := bigOr (C.map literal)

@[simp] theorem disjuncts_literal (l : Literal V) : (literal l).disjuncts = [literal l] := by
  rcases l with ⟨v, _ | _⟩ <;> rfl

theorem size_literal_le (l : Literal V) : (literal l).size ≤ 2 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [literal, size]

theorem over_literal {basis} (h : .not ∈ basis) (l : Literal V) : (literal l).Over basis := by
  rcases l with ⟨v, _ | _⟩ <;> simp [literal, Over, h]

theorem disjuncts_ofClause {C : Clause V} (h : C ≠ []) : (ofClause C).disjuncts = C.map literal := by
  rw [ofClause, disjuncts_bigOr (by simpa using h)]
  clear h
  induction C <;> simp_all

theorem isClause_ofClause (C : Clause V) : (ofClause C).IsClause C := by
  by_cases h : C = []
  · exact .inl ⟨h, by rw [h]; rfl⟩
  · exact .inr fun B => by rw [disjuncts_ofClause h]

theorem size_ofClause_le (C : Clause V) : (ofClause C).size ≤ 3 * C.length + 1 := by
  have h : ((C.map literal).map size).sum ≤ 2 * C.length := by
    induction C with
    | nil => simp
    | cons l C ih => have := size_literal_le l; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have := size_bigOr_le (C.map literal)
  rw [List.length_map] at this
  unfold ofClause; omega

end Formula

/-! ## Size -/

@[simp] theorem proofSize_nil : proofSize ([] : List (Formula V)) = 0 := rfl

@[simp] theorem proofSize_cons (A : Formula V) (lines) : proofSize (A :: lines) = A.size + proofSize lines := rfl

@[simp] theorem proofSize_append (Γ Δ : List (Formula V)) : proofSize (Γ ++ Δ) = proofSize Γ + proofSize Δ := by
  simp [proofSize]

theorem length_le_proofSize (lines : List (Formula V)) : lines.length ≤ proofSize lines := by
  induction lines with
  | nil => simp
  | cons A _ ih => have := A.size_pos; simp; omega

theorem size_le_proofSize {A : Formula V} {lines} (h : A ∈ lines) : A.size ≤ proofSize lines := by
  induction h <;> simp <;> omega

theorem proofSize_le {lines : List (Formula V)} {s} (h : ∀ A ∈ lines, A.size ≤ s) :
    proofSize lines ≤ lines.length * s := by
  induction lines <;> simp_all [Nat.add_mul] <;> omega

/-! ## Soundness -/

variable {F : System} {H : Formula V → Prop} {lines : List (Formula V)}

/-- An assignment that satisfies the hypotheses satisfies every line. -/
theorem System.sound (h : Derivation (F.Infers H) lines) {x : V → Bool} (hx : ∀ A, H A → A.eval x = true) :
    ∀ A ∈ lines, A.eval x = true := by
  induction h with
  | nil => simp
  | cons _ step sub ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    cases step with
    | hypothesis h => exact hx _ h
    | @rule r σ _ =>
      rw [Formula.eval_subst]
      exact r.sound _ fun B hB => by simpa using ih _ (sub (List.mem_map_of_mem hB))

theorem System.Proof.tautology {A : Formula V} (h : F.Proof A lines) : A.Tautology :=
  fun _ => System.sound h.1 nofun A h.2

theorem System.Refutation.unsatisfiable {Φ : CNF V} (h : F.Refutation Φ lines) : ¬Φ.Satisfiable := fun ⟨x, hx⟩ =>
  nomatch System.sound h.1 (x := x) (fun _ ⟨C, hC, hA⟩ => (hA.eval_iff x).2 (hx C hC)) _ h.2

/-- A substitution instance of a derivation is a derivation. -/
theorem System.derivation_subst {H' : Formula W → Prop} (τ : V → Formula W) (h : Derivation (F.Infers H) lines)
    (hH : ∀ A, H A → H' (A.subst τ)) : Derivation (F.Infers H') (lines.map (.subst τ)) := by
  induction h with
  | nil => exact .nil
  | cons _ step sub ih =>
    refine .cons ih ?_ (List.map_subset (Formula.subst τ) sub)
    cases step with
    | hypothesis h => exact .hypothesis (hH _ h)
    | rule σ hr => simpa [Function.comp_def] using System.Infers.rule (Hypothesis := H') (fun i => (σ i).subst τ) hr

end ProofSystems.Frege
