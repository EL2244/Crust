import Superquadratic.Definitions.Tseitin
/-!
# Small tautologies and modus ponens

The upper bounds are proved in a convenient Frege system: every tautology of at most k symbols is an axiom scheme, and the
only rule is modus ponens. `Imitation.lean` carries its proofs over to any complete system.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege
variable {V W : Type} {k k' s s' t t' : ℕ}

scoped infix:65 " ⇔ " => Superquadratic.iff

/-- An instance of a tautology of at most k symbols. -/
def IsAxiom (k : ℕ) (A : Formula V) : Prop :=
  ∃ (ι : Type) (C : Formula ι) (σ : ι → Formula V), C.Tautology ∧ C.size ≤ k ∧ C.subst σ = A

/-- A has a proof with at most t lines, each of at most s symbols. -/
inductive Provable (k s : ℕ) : ℕ → Formula ℕ → Prop
  | ax {t A} : IsAxiom k A → A.size ≤ s → 0 < t → Provable k s t A
  | mp {t t₁ t₂ A B} : Provable k s t₁ (A ⇒ B) → Provable k s t₂ A → t₁ + t₂ < t → Provable k s t B

theorem Provable.size_le {A : Formula ℕ} (h : Provable k s t A) : A.size ≤ s := by
  induction h with
  | ax _ size => exact size
  | mp _ _ _ ih => rw [Formula.size] at ih; omega

theorem Provable.mono {A : Formula ℕ} (h : Provable k s t A) (hs : s ≤ s') (ht : t ≤ t') : Provable k s' t' A := by
  induction h generalizing t' with
  | ax isAxiom size pos => exact .ax isAxiom (size.trans hs) (by omega)
  | mp _ _ lt ih₁ ih₂ => exact .mp (ih₁ le_rfl) (ih₂ le_rfl) (by omega)

theorem IsAxiom.mono {A : Formula V} (h : IsAxiom k A) (hk : k ≤ k') : IsAxiom k' A :=
  let ⟨ι, C, σ, valid, size, eq⟩ := h
  ⟨ι, C, σ, valid, size.trans hk, eq⟩

theorem size_le_size_subst {C : Formula V} {v : V} (σ : V → Formula W) (h : v ∈ C.vars) :
    (σ v).size ≤ (C.subst σ).size := by
  induction C <;> simp only [Formula.vars, Formula.subst, Formula.size] at * <;> grind

/-! ## Schemes that are checked by their truth tables -/

/-- The letters in which schemes are written. -/
abbrev X (i : Fin 6) : Formula (Fin 6) := .var i

/-- Replaces the letter `X i` by the ith formula of the list. -/
abbrev fill (C : Formula (Fin 6)) (args : List (Formula V)) : Formula V := C.subst fun i => args.getD i.val (.const false)

/-- A tautology of at most 100 symbols. -/
abbrev IsScheme (C : Formula (Fin 6)) : Prop :=
  C.size ≤ 100 ∧ ∀ a b c d e f : Bool, C.eval (fun i => [a, b, c, d, e, f].getD i.val false) = true

theorem isAxiom_fill (C : Formula (Fin 6)) (args : List (Formula V)) (h : IsScheme C := by decide +kernel) :
    IsAxiom 100 (fill C args) := by
  refine ⟨_, C, _, fun x => ?_, h.1, rfl⟩
  have table : x = fun i : Fin 6 => [x 0, x 1, x 2, x 3, x 4, x 5].getD i false := by funext i; fin_cases i <;> rfl
  exact table ▸ h.2 ..

theorem size_fill_le (C : Formula (Fin 6)) {args : List (Formula V)} (pos : 0 < s) (h : ∀ A ∈ args, A.size ≤ s) :
    (fill C args).size ≤ C.size * s := by
  refine Formula.size_subst_le pos (fun i => ?_) C
  rw [List.getD_eq_getElem?_getD]
  cases hi : args[i.val]? with
  | none => exact pos
  | some A => exact h A (List.mem_of_getElem? hi)

theorem Provable.scheme (C : Formula (Fin 6)) (args : List (Formula ℕ)) (hk : 100 ≤ k) (pos : 0 < s)
    (sizes : ∀ A ∈ args, A.size ≤ s) (h : IsScheme C := by decide +kernel) : Provable k (k * s) 1 (fill C args) :=
  .ax ((isAxiom_fill C args h).mono hk) ((size_fill_le C pos sizes).trans (Nat.mul_le_mul_right _ (h.1.trans hk)))
    Nat.one_pos

/-! ## The binary connectives, treated together -/

inductive Op | and | or | imp

instance : Fintype Op := derive_fintype% _

@[simp] def Op.apply : Op → Formula V → Formula V → Formula V
  | .and => .and
  | .or => .or
  | .imp => .imp

theorem Op.size_apply (op : Op) (A B : Formula V) : (op.apply A B).size = A.size + B.size + 1 := by cases op <;> rfl

theorem Op.vars_apply (op : Op) (A B : Formula V) : (op.apply A B).vars = A.vars ++ B.vars := by cases op <;> rfl

theorem Op.subformulas_apply (op : Op) (A B : Formula V) :
    (op.apply A B).subformulas = op.apply A B :: (A.subformulas ++ B.subformulas) := by
  cases op <;> rfl

@[elab_as_elim] theorem Op.induction {P : Formula V → Prop} (var : ∀ v, P (.var v)) (const : ∀ c, P (.const c))
    (not : ∀ A, P A → P ∼A) (binary : ∀ (op : Op) A B, P A → P B → P (op.apply A B)) (A : Formula V) : P A :=
  Formula.rec var const not (binary .and) (binary .or) (binary .imp) A

theorem size_iff (A B : Formula V) : (A ⇔ B).size = 2 * A.size + 2 * B.size + 5 := by
  simp only [iff, Formula.size]; omega

/-- The name X₀ of a negation is equivalent to it, if the name X₁ of its part X₂ is equivalent to that part. -/
abbrev nameNot : Formula (Fin 6) := X 0 ⇔ ∼(X 1) ⇒ X 1 ⇔ X 2 ⇒ X 0 ⇔ ∼(X 2)

/-- The same for a binary connective. -/
abbrev nameBinary (op : Op) : Formula (Fin 6) :=
  X 0 ⇔ op.apply (X 1) (X 3) ⇒ X 1 ⇔ X 2 ⇒ X 3 ⇔ X 4 ⇒ X 0 ⇔ op.apply (X 2) (X 4)

theorem isScheme_nameBinary (op : Op) : IsScheme (nameBinary op) := by cases op <;> decide +kernel

end Superquadratic.UpperBounds
