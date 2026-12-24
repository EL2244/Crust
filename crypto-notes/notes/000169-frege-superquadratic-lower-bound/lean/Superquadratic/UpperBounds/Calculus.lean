import Superquadratic.UpperBounds.Hilbert
/-!
# Natural deduction with costs

`Γ ⊢[c, d] A` says that A follows from the assumptions Γ in about c · breadth^d lines, whose formulas are not much larger
than the assumptions and atomSize^d. In the application, `breadth` is polylogarithmic and `atomSize` is polynomial. So
`⊢[1, d]` is a short argument, `⊢[N, d]` is a pass through all the addresses, and the value of the constant d does not
matter. This file has the five basic rules, from which all the others are derived.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege

/-- The scales on which costs are measured. -/
class Budget where
  /-- Tautologies up to this size are axioms. -/
  ruleSize : ℕ
  /-- The length of the conjunctions and disjunctions that count as short. -/
  breadth : ℕ
  /-- The size of the formulas that count as much as a variable. -/
  atomSize : ℕ
  le_ruleSize : 102 ≤ ruleSize
  ruleSize_le : ruleSize ≤ breadth
  breadth_le : breadth ≤ atomSize
export Budget (ruleSize breadth atomSize le_ruleSize ruleSize_le breadth_le)

/-- The conjunction of the current assumptions, and the numbers under which the variables appear in the proof. -/
structure Context (V : Type) where
  assumptions : Formula ℕ
  number : V → ℕ

variable {V : Type} {Γ : Context V} {A B : Formula V} {c c' d d' : ℕ}

def rename (number : V → ℕ) (A : Formula V) : Formula ℕ := A.subst fun v => .var (number v)

@[simp] theorem size_rename (number : V → ℕ) (A : Formula V) : (rename number A).size = A.size := by
  induction A <;> simp_all [rename, Formula.subst, Formula.size]

def Context.assume (Γ : Context V) (A : Formula V) : Context V := ⟨Γ.assumptions ⋏ rename Γ.number A, Γ.number⟩

theorem Context.size_assume : (Γ.assume A).assumptions.size = Γ.assumptions.size + A.size + 1 := by
  simp [assume, Formula.size]

variable [Budget]

theorem le_breadth : 102 ≤ breadth := le_ruleSize.trans ruleSize_le
theorem le_atomSize : 102 ≤ atomSize := le_breadth.trans breadth_le
theorem breadth_pos : 0 < breadth := by have := le_breadth; omega
theorem atomSize_pos : 0 < atomSize := by have := le_atomSize; omega
theorem atomSize_pow_pos (d : ℕ) : 0 < atomSize ^ d := Nat.pow_pos atomSize_pos

theorem mul_atomSize_pow_le {k : ℕ} (h : k ≤ atomSize) (d : ℕ) : k * atomSize ^ d ≤ atomSize ^ (d + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ h

/-- A has at most atomSize^d symbols. -/
structure Sized (d : ℕ) (A : Formula V) : Prop where
  size_le : A.size ≤ atomSize ^ d

theorem Sized.mono (h : Sized d A) (hd : d ≤ d' := by omega) : Sized d' A :=
  ⟨h.size_le.trans (Nat.pow_le_pow_right atomSize_pos hd)⟩

/-- The line "assumptions → A" has a proof of the stated cost. -/
structure Derives (c d : ℕ) (Γ : Context V) (A : Formula V) : Prop where
  sized : Sized d A
  provable : Provable ruleSize (ruleSize * (Γ.assumptions.size + atomSize ^ d)) (3 * (c * breadth ^ d))
    (Γ.assumptions ⇒ rename Γ.number A)

@[inherit_doc] scoped notation:40 Γ:41 " ⊢[" c ", " d "] " A:41 => Derives c d Γ A

namespace Derives

theorem of_le (h : Γ ⊢[c, d] A) (hd : d ≤ d') (hc : c * breadth ^ d ≤ c' * breadth ^ d') : Γ ⊢[c', d'] A :=
  ⟨h.sized.mono hd, h.provable.mono (by have := Nat.pow_le_pow_right atomSize_pos hd; gcongr _ * (_ + ?_)) (by omega)⟩

theorem mono (h : Γ ⊢[c, d] A) (hd : d ≤ d' := by omega) : Γ ⊢[c, d'] A :=
  h.of_le hd (Nat.mul_le_mul_left c (Nat.pow_le_pow_right breadth_pos hd))

theorem raise (h : Γ ⊢[c, d] A) (hc : c ≤ c') : Γ ⊢[c', d] A := h.of_le le_rfl (Nat.mul_le_mul_right _ hc)

/-- A power of the breadth can be moved from the first index to the second. -/
theorem absorb (h : Γ ⊢[c, d] A) (e : ℕ) (hc : c ≤ c' * breadth ^ e) : Γ ⊢[c', d + e] A :=
  h.of_le (by omega) (by rw [add_comm, pow_add, ← mul_assoc]; exact Nat.mul_le_mul_right _ hc)

theorem cost_pos (h : Γ ⊢[c, d] A) : 0 < c := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  obtain ⟨-, -, lt⟩ | ⟨-, -, lt⟩ := h.provable <;> simp at lt

/-- **Axioms.** -/
theorem ax [NeZero c] {k : ℕ} (h : IsAxiom k A) (hk : k + 2 ≤ ruleSize) (sized : Sized d A) : Γ ⊢[c, d] A := by
  refine ⟨sized, .ax ?_ ?_ (Nat.mul_pos (by omega) (Nat.mul_pos (NeZero.pos c) (Nat.pow_pos breadth_pos)))⟩
  · obtain ⟨ι, C, σ, valid, size, rfl⟩ := h
    refine ⟨Option ι, .var none ⇒ C.subst fun v => .var (some v),
      fun v => v.elim Γ.assumptions fun v => rename Γ.number (σ v), fun x => ?_, ?_, ?_⟩
    · simp [Formula.eval, Formula.eval_subst, valid _]
    · have := Formula.size_subst_le (σ := fun v : ι => .var (some v)) Nat.one_pos (fun _ => le_rfl) C
      simp only [Formula.size]; omega
    · simp only [rename, Formula.subst, Formula.subst_subst, Option.elim]
  · have := sized.size_le
    have := atomSize_pow_pos d
    refine le_trans ?_ (Nat.mul_le_mul_right _ le_ruleSize)
    rw [Formula.size, size_rename]; omega

/-- **Modus ponens**, with its exact cost. -/
theorem mp_add (h : Γ ⊢[c, d] A ⇒ B) (hA : Γ ⊢[c', d] A) : Γ ⊢[c + c' + 1, d] B := by
  have size : A.size + B.size + 1 ≤ _ := h.sized.size_le
  have := Nat.pow_pos (n := d) breadth_pos
  have step := Provable.scheme (s := Γ.assumptions.size + atomSize ^ d) ((X 0 ⇒ X 1 ⇒ X 2) ⇒ (X 0 ⇒ X 1) ⇒ X 0 ⇒ X 2)
    [Γ.assumptions, rename Γ.number A, rename Γ.number B] (le_trans (by omega) le_ruleSize) (by omega) (by simp; omega)
  exact ⟨⟨by omega⟩, (step.mp h.provable (Nat.lt_succ_self _)).mp hA.provable (by simp only [add_mul]; omega)⟩

/-- **The newest assumption.** -/
theorem assumption (h : Sized d A) : Γ.assume A ⊢[1, d] A := by
  have := Nat.pow_pos (n := d) breadth_pos
  have size := Γ.size_assume (A := A)
  exact ⟨h, (Provable.scheme (s := (Γ.assume A).assumptions.size + atomSize ^ d) (X 0 ⋏ X 1 ⇒ X 1)
    [Γ.assumptions, rename Γ.number A] (le_trans (by omega) le_ruleSize) (by omega) (by simp; omega)).mono le_rfl (by omega)⟩

/-- **Weakening.** -/
theorem weaken (h : Γ ⊢[c, d] B) : Γ.assume A ⊢[c, d + 1] B := by
  refine absorb (c := c + 1) ?_ 1 (by have := h.cost_pos; have := le_breadth; nlinarith)
  have := h.sized.size_le
  have := Nat.pow_pos (n := d) breadth_pos
  have size := Γ.size_assume (A := A)
  have step := Provable.scheme (s := (Γ.assume A).assumptions.size + atomSize ^ d) ((X 0 ⇒ X 2) ⇒ X 0 ⋏ X 1 ⇒ X 2)
    [Γ.assumptions, rename Γ.number A, rename Γ.number B] (le_trans (by omega) le_ruleSize) (by omega) (by simp; omega)
  exact ⟨h.sized, step.mp (h.provable.mono (Nat.mul_le_mul_left _ (by omega)) le_rfl) (by simp only [add_mul]; omega)⟩

/-- **The deduction rule.** The argument for B is handed the new assumption. -/
theorem suppose (sized : Sized d' A) (h : Γ.assume A ⊢[1, d'] A → Γ.assume A ⊢[c, d] B) (hd : d' ≤ d := by omega) :
    Γ ⊢[c, d + 1] A ⇒ B := by
  replace h := h (assumption sized)
  have := h.sized.size_le
  have := (sized.mono hd).size_le
  have := atomSize_pow_pos d
  have := mul_atomSize_pow_le le_atomSize d
  have size := Γ.size_assume (A := A)
  have pos := Nat.mul_pos h.cost_pos (Nat.pow_pos (n := d) breadth_pos)
  have step := Provable.scheme (s := Γ.assumptions.size + atomSize ^ (d + 1)) ((X 0 ⋏ X 1 ⇒ X 2) ⇒ X 0 ⇒ X 1 ⇒ X 2)
    [Γ.assumptions, rename Γ.number A, rename Γ.number B] (le_trans (by omega) le_ruleSize) (by omega) (by simp; omega)
  refine ⟨⟨by rw [Formula.size]; omega⟩, step.mp (h.provable.mono (Nat.mul_le_mul_left _ (by omega)) le_rfl) ?_⟩
  have := Nat.mul_le_mul_left (c * breadth ^ d) le_breadth
  rw [pow_succ, ← mul_assoc c]; omega

end Derives
end Superquadratic.UpperBounds
