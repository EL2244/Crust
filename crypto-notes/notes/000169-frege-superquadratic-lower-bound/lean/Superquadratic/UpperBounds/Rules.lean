import Superquadratic.UpperBounds.Calculus
/-!
# The rules for the connectives

Each is one small tautology and modus ponens.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege
variable [Budget] {V : Type} {Γ : Context V} {A A' B B' C : Formula V} {c d e : ℕ}

/-- If C then A else B. -/
def branch (C A B : Formula V) : Formula V := C ⋏ A ⋎ ∼C ⋏ B

namespace Sized

theorem var {v : V} : Sized d (.var v) := ⟨atomSize_pow_pos d⟩
theorem const {a : Bool} : Sized d (.const a : Formula V) := ⟨atomSize_pow_pos d⟩

protected theorem fill (P : Formula (Fin 6)) {args : List (Formula V)} (h : ∀ A ∈ args, Sized d A)
    (size : P.size ≤ 100 := by decide) : Sized (d + 1) (fill P args) :=
  ⟨(size_fill_le P (atomSize_pow_pos d) fun A hA => (h A hA).size_le).trans
    (mul_atomSize_pow_le (by have := le_atomSize; omega) d)⟩

theorem and (hA : Sized d A) (hB : Sized d B) : Sized (d + 1) (A ⋏ B) :=
  .fill (X 0 ⋏ X 1) (args := [A, B]) (by simp [*])

theorem or (hA : Sized d A) (hB : Sized d B) : Sized (d + 1) (A ⋎ B) :=
  .fill (X 0 ⋎ X 1) (args := [A, B]) (by simp [*])

theorem imp (hA : Sized d A) (hB : Sized d B) : Sized (d + 1) (A ⇒ B) :=
  .fill (X 0 ⇒ X 1) (args := [A, B]) (by simp [*])

theorem iff (hA : Sized d A) (hB : Sized d B) : Sized (d + 1) (A ⇔ B) :=
  .fill (X 0 ⇔ X 1) (args := [A, B]) (by simp [*])

theorem sum {α : Type} (l : List α) {f : α → Formula V} (h : ∀ a, Sized d (f a)) :
    Sized (d + l.length) ((l.map f).foldr plus (.const false)) := by
  induction l with
  | nil => exact .const
  | cons a l ih => exact .fill (plus (X 0) (X 1)) (args := [f a, _]) (by simpa using ⟨(h a).mono, ih⟩)

theorem of_iff (h : Sized d (A ⇔ B)) : Sized d A := ⟨by have := h.size_le; rw [size_iff] at this; omega⟩

end Sized

namespace Derives

/-- An instance of a tautology. -/
theorem scheme [NeZero c] (P : Formula (Fin 6)) (args : List (Formula V)) (sized : ∀ A ∈ args, Sized d A)
    (h : IsScheme P := by decide +kernel) : Γ ⊢[c, d + 1] fill P args :=
  ax (isAxiom_fill P args h) le_ruleSize (.fill P sized h.1)

/-- A short argument is also within any larger allowance. -/
theorem lift [NeZero c] (h : Γ ⊢[1, d] A) : Γ ⊢[c, d] A := h.raise (by have := NeZero.pos c; omega)

theorem mp (h : Γ ⊢[c, d] A ⇒ B) (hA : Γ ⊢[c, e] A) : Γ ⊢[c, max d e + 1] B :=
  (mp_add h.mono hA.mono : Γ ⊢[_, max d e] B).absorb 1 (by have := h.cost_pos; have := le_breadth; nlinarith)

/-- An axiom with three premises. -/
theorem rule₃ {k : ℕ} {A₁ A₂ A₃ : Formula V} (h : IsAxiom k (A₁ ⇒ A₂ ⇒ A₃ ⇒ B)) (hk : k + 2 ≤ ruleSize)
    (h₁ : Γ ⊢[c, d] A₁) (h₂ : Γ ⊢[c, d] A₂) (h₃ : Γ ⊢[c, d] A₃) (sized : Sized d B) : Γ ⊢[c, d + 4] B := by
  have : NeZero c := ⟨h₁.cost_pos.ne'⟩
  have step : Γ ⊢[c, d + 1] A₁ ⇒ A₂ ⇒ A₃ ⇒ B :=
    ax h hk (.fill (X 0 ⇒ X 1 ⇒ X 2 ⇒ X 3) (args := [A₁, A₂, A₃, B]) (by simp [h₁.sized, h₂.sized, h₃.sized, sized]))
  exact (((step.mp h₁).mp h₂).mp h₃).mono

/-- The inference from P to a consequence Q that has no new letters. -/
theorem infer (P Q : Formula (Fin 6)) (args : List (Formula V)) (h : Γ ⊢[c, d] fill P args)
    (valid : IsScheme (P ⇒ Q) ∧ ∀ i ∈ Q.vars, i ∈ P.vars := by decide +kernel) : Γ ⊢[c, d + 2] fill Q args := by
  have : NeZero c := ⟨h.cost_pos.ne'⟩
  have size (R : Formula (Fin 6)) (hR : ∀ i ∈ R.vars, i ∈ P.vars) : (fill R args).size ≤ R.size * atomSize ^ d := by
    have := atomSize_pow_pos d
    induction R with
    | var i =>
      exact ((size_le_size_subst (fun i => fill (X i) args) (hR i (.head _))).trans h.sized.size_le).trans_eq (one_mul _).symm
    | _ => clear h valid; simp only [fill, Formula.vars, Formula.subst, Formula.size, add_mul] at *; grind
  have step : Γ ⊢[c, d + 1] fill (P ⇒ Q) args := ax (isAxiom_fill _ args valid.1) le_ruleSize
    ⟨(size (P ⇒ Q) (List.forall_mem_append.2 ⟨fun _ => id, valid.2⟩)).trans
      (mul_atomSize_pow_le (valid.1.1.trans (le_trans (by omega) le_atomSize)) d)⟩
  exact (mp step h).mono

theorem and (hA : Γ ⊢[c, d] A) (hB : Γ ⊢[c, e] B) : Γ ⊢[c, max d e + 3] A ⋏ B := by
  have : NeZero c := ⟨hA.cost_pos.ne'⟩
  have step : Γ ⊢[c, max d e + 1] A ⇒ B ⇒ A ⋏ B :=
    scheme (X 0 ⇒ X 1 ⇒ X 0 ⋏ X 1) [A, B] (by simpa using ⟨hA.sized.mono, hB.sized.mono⟩)
  exact ((step.mp hA).mp hB).mono

theorem left (h : Γ ⊢[c, d] A ⋏ B) : Γ ⊢[c, d + 2] A := infer (X 0 ⋏ X 1) (X 0) [A, B] h
theorem right (h : Γ ⊢[c, d] A ⋏ B) : Γ ⊢[c, d + 2] B := infer (X 0 ⋏ X 1) (X 1) [A, B] h

theorem resolve (h : Γ ⊢[c, d] A ⋎ B) (hn : Γ ⊢[c, e] ∼A) : Γ ⊢[c, max d e + 5] B :=
  infer ((X 0 ⋎ X 1) ⋏ ∼(X 0)) (X 1) [A, B] (h.and hn)

theorem excluded_middle (sized : Sized e A) (yes : Γ.assume A ⊢[1, e] A → Γ.assume A ⊢[c, d] B)
    (no : Γ.assume ∼A ⊢[1, e + 1] ∼A → Γ.assume ∼A ⊢[c, d] B) (le : e < d := by omega) : Γ ⊢[c, d + 6] B :=
  (infer ((X 0 ⇒ X 1) ⋏ (∼(X 0) ⇒ X 1)) (X 1) [A, B]
    ((suppose sized yes).and (suppose (.fill ∼(X 0) (args := [A]) (by simpa)) no))).mono

theorem contradiction (h : Γ ⊢[c, d] A) (hn : Γ ⊢[c, e] ∼A) : Γ ⊢[c, max d e + 5] .const false :=
  infer (X 0 ⋏ ∼(X 0)) (.const false) [A] (h.and hn)

/-! ## Equivalences -/

theorem refl [NeZero c] (h : Sized d A) : Γ ⊢[c, d + 1] A ⇔ A := scheme (X 0 ⇔ X 0) [A] (by simpa)

theorem symm (h : Γ ⊢[c, d] A ⇔ B) : Γ ⊢[c, d + 2] B ⇔ A := infer (X 0 ⇔ X 1) (X 1 ⇔ X 0) [A, B] h

theorem trans (h : Γ ⊢[c, d] A ⇔ B) (h' : Γ ⊢[c, e] B ⇔ C) : Γ ⊢[c, max d e + 5] A ⇔ C :=
  infer ((X 0 ⇔ X 1) ⋏ (X 1 ⇔ X 2)) (X 0 ⇔ X 2) [A, B, C] (h.and h')

theorem replace (h : Γ ⊢[c, d] A ⇔ B) (hA : Γ ⊢[c, e] A) : Γ ⊢[c, max d e + 5] B :=
  infer ((X 0 ⇔ X 1) ⋏ X 0) (X 1) [A, B] (h.and hA)

theorem not_congr (h : Γ ⊢[c, d] A ⇔ B) : Γ ⊢[c, d + 2] ∼A ⇔ ∼B := infer (X 0 ⇔ X 1) (∼(X 0) ⇔ ∼(X 1)) [A, B] h

section
variable (hA : Γ ⊢[c, d] A ⇔ A') (hB : Γ ⊢[c, d] B ⇔ B')
include hA hB

theorem and_congr : Γ ⊢[c, d + 5] A ⋏ B ⇔ A' ⋏ B' :=
  (infer ((X 0 ⇔ X 1) ⋏ (X 2 ⇔ X 3)) (X 0 ⋏ X 2 ⇔ X 1 ⋏ X 3) [A, A', B, B'] (hA.and hB)).mono

theorem or_congr : Γ ⊢[c, d + 5] A ⋎ B ⇔ A' ⋎ B' :=
  (infer ((X 0 ⇔ X 1) ⋏ (X 2 ⇔ X 3)) (X 0 ⋎ X 2 ⇔ X 1 ⋎ X 3) [A, A', B, B'] (hA.and hB)).mono

theorem imp_congr : Γ ⊢[c, d + 5] (A ⇒ B) ⇔ (A' ⇒ B') :=
  (infer ((X 0 ⇔ X 1) ⋏ (X 2 ⇔ X 3)) ((X 0 ⇒ X 2) ⇔ (X 1 ⇒ X 3)) [A, A', B, B'] (hA.and hB)).mono

theorem iff_congr : Γ ⊢[c, d + 5] (A ⇔ B) ⇔ (A' ⇔ B') :=
  (infer ((X 0 ⇔ X 1) ⋏ (X 2 ⇔ X 3)) ((X 0 ⇔ X 2) ⇔ (X 1 ⇔ X 3)) [A, A', B, B'] (hA.and hB)).mono

theorem plus_congr : Γ ⊢[c, d + 7] plus A B ⇔ plus A' B' := (iff_congr hA hB).not_congr

end

/-! ## Branches -/

theorem branch_true (h : Γ ⊢[1, d] C) (hA : Sized e A) (hB : Sized e B) : Γ ⊢[1, max d e + 9] branch C A B ⇔ A :=
  (infer (X 0 ⋏ (X 1 ⇔ X 1) ⋏ (X 2 ⇔ X 2)) (branch (X 0) (X 1) (X 2) ⇔ X 1) [C, A, B]
    (h.and ((refl hA).and (refl hB)))).mono

theorem branch_false (h : Γ ⊢[1, d] ∼C) (hA : Sized e A) (hB : Sized e B) : Γ ⊢[1, max d e + 9] branch C A B ⇔ B :=
  (infer (∼(X 0) ⋏ (X 1 ⇔ X 1) ⋏ (X 2 ⇔ X 2)) (branch (X 0) (X 1) (X 2) ⇔ X 2) [C, A, B]
    (h.and ((refl hA).and (refl hB)))).mono

end Derives
end Superquadratic.UpperBounds
