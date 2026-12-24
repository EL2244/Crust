import DepthHierarchy.Definitions.BoundedArithmetic
/-!
# What the formulas say

In any structure, the bounded quantifiers and the induction axioms mean what they should.
-/
namespace DepthHierarchy.Arithmetic
open FirstOrder Language Structure BoundedFormula
variable {M : Type} [language.Structure M] {n i j : ℕ} {p : Bool}

section
variable (v : Empty ⊕ Fin n → M) (s t : Term n)

@[simp] theorem realize_S : t.S.realize v = funMap (L := language) .succ ![t.realize v] := Term.realize_functions_apply₁
@[simp] theorem realize_half : t.half.realize v = funMap (L := language) .half ![t.realize v] := Term.realize_functions_apply₁
@[simp] theorem realize_len : t.len.realize v = funMap (L := language) .len ![t.realize v] := Term.realize_functions_apply₁

@[simp] theorem realize_add : (s + t).realize v = funMap (L := language) .add ![s.realize v, t.realize v] :=
  Term.realize_functions_apply₂

@[simp] theorem realize_mul : (s * t).realize v = funMap (L := language) .mul ![s.realize v, t.realize v] :=
  Term.realize_functions_apply₂

@[simp] theorem realize_smash : (s.smash t).realize v = funMap (L := language) .smash ![s.realize v, t.realize v] :=
  Term.realize_functions_apply₂

@[simp] theorem realize_zero : (0 : Term n).realize v = funMap (L := language) .zero ![] :=
  congrArg (funMap (L := language) .zero) (Subsingleton.elim _ _)

@[simp] theorem realize_one : (1 : Term n).realize v = (Term.S 0).realize v := rfl
@[simp] theorem realize_two : (2 : Term n).realize v = (Term.S 1).realize v := rfl

end

variable {e : Empty → M} {v : Fin n → M} {x : M} {t : Term n} {φ : Formula (n + 1)}

/-- A term does not depend on a variable for which room has just been made. -/
@[simp high] theorem realize_liftAt_snoc : (t.liftAt 1 n).realize (Sum.elim e (Fin.snoc v x)) = t.realize (Sum.elim e v) := by
  rw [Term.realize_liftAt]
  congr 1 with (_ | k) <;> simp [show Fin.castAdd 1 = Fin.castSucc (n := n) from rfl]

@[simp] theorem realize_allLE :
    (allLE t φ).Realize e v ↔ ∀ x, RelMap (L := language) .le ![x, t.realize (Sum.elim e v)] → φ.Realize e (Fin.snoc v x) := by
  simp [allLE, Term.le, leSymb]

@[simp] theorem realize_plugIn : (plugIn φ t).Realize e v ↔ φ.Realize e (Fin.snoc v (t.realize (Sum.elim e v))) := by
  simp [plugIn]

theorem realize_inductionAxiom : (inductionAxiom φ).Realize e v ↔
    (φ.Realize e (Fin.snoc v (funMap (L := language) .zero ![])) →
      (∀ x, φ.Realize e (Fin.snoc v x) → φ.Realize e (Fin.snoc v (funMap (L := language) .succ ![x]))) →
      ∀ x, φ.Realize e (Fin.snoc v x)) := by
  have skip (x y : M) : (φ.liftAt 1 n).Realize e (Fin.snoc (Fin.snoc v x) y) ↔ φ.Realize e (Fin.snoc v y) := by
    rw [realize_liftAt_one n.le_succ]
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    cases k using Fin.lastCases <;> simp
  simp [inductionAxiom, skip]

theorem model_T₂_iff : M ⊨ T₂ i ↔ (∀ φ ∈ basic, ∀ v : Fin 4 → M, φ.Realize Empty.elim v) ∧
    ∀ n (φ : Formula (n + 1)), IsSigma i φ → ∀ v : Fin n → M, (inductionAxiom φ).Realize Empty.elim v := by
  rw [T₂, Theory.model_union_iff, Theory.model_iff, Theory.model_iff, Subsingleton.elim (Empty.elim : Empty → M) default]
  refine and_congr ⟨fun h φ hφ => realize_alls.1 (h _ ⟨φ, hφ, rfl⟩), ?_⟩
    ⟨fun h n φ hφ => realize_alls.1 (h _ ⟨n, φ, hφ, rfl⟩), ?_⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact realize_alls.2 (h φ hφ)
  · rintro h _ ⟨n, φ, hφ, rfl⟩
    exact realize_alls.2 (h n φ hφ)

theorem ProvesTotal.exists_solution {Q : Formula 2} (total : ProvesTotal i Q) [M ⊨ T₂ i] (b : M) :
    ∃ y, Q.Realize Empty.elim ![b, y] := by
  have : Nonempty M := ⟨b⟩
  simpa using realize_ex.1 (total.realize_boundedFormula M (v := Empty.elim) (xs := ![]) b)

/-- The axioms of BASIC are open formulas. -/
theorem basic_isQF : ∀ φ ∈ basic, φ.IsQF := by
  simp only [basic, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
  and_intros <;> repeat first | trivial | exact .of_isAtomic (by constructor) | exact .falsum | apply IsQF.imp

theorem InClass.mono {φ : Formula n} (h : InClass i p φ) (hij : i ≤ j) : InClass j p φ := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.up

protected theorem InClass.not {φ : Formula n} (h : InClass i (!p) φ) : InClass i p ∼φ := h.imp .bot

end DepthHierarchy.Arithmetic
