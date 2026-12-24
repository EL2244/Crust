import Superquadratic.Tautologies.Tseitin
import Superquadratic.UpperBounds.Quantifiers
/-!
# Undoing Tseitin's encoding inside a proof

Assume that the encoding is false. The disjunction is balanced, so a short argument denies any one term. Then each variable
is equivalent to its subformula, and each constraint holds.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege Derives
variable {V : Type} {c d : ℕ}

/-- No assumptions. -/
def Context.empty : Context ℕ := ⟨.const true, id⟩

theorem rename_id (A : Formula ℕ) : rename id A = A := Formula.subst_var A

/-- The assumption that the encoding of the constraints is false. -/
def denying [DecidableEq V] (cs : List (Formula V)) : Context V :=
  ⟨(Context.empty.assume ∼(tseitin cs)).assumptions, fun v => (cs.flatMap Formula.subformulas).idxOf (.var v)⟩

theorem over_tseitin [DecidableEq V] {cs : List (Formula V)} (h : cs ≠ []) : (tseitin cs).Over [.not, .and, .or] := by
  have terms : ∀ D ∈ (tseitin cs).disjuncts, D.Over [.not, .and, .or] := fun D hD => by
    cases shortTerm_of_mem_violations (disjuncts_tseitin h ▸ hD) <;> simp [Formula.Over, Formula.over_literal]
  revert terms
  induction tseitin cs with
  | or A B ihA ihB => exact fun h => ⟨by simp, (List.forall_mem_append.1 h).imp ihA ihB⟩
  | _ => exact fun h => h _ (.head _)

variable [Budget]

theorem Derives.not_disjunct {Γ : Context V} {A D : Formula V} (h : Γ ⊢[1, d] ∼A) (shallow : nesting A ≤ breadth)
    (hD : D ∈ A.disjuncts) : Γ ⊢[1, d + 3] ∼D := by
  suffices ∀ c, Sized d A → Γ ⊢[c, d + 1] ∼A → Γ ⊢[c + nesting A * 2, d + 1] ∼D from
    absorb_chain (this 1 ⟨Nat.le_of_succ_le h.sized.size_le⟩ h.mono) Nat.one_pos shallow
  clear h shallow
  induction A with
  | or A B ihA ihB =>
    intro c sized h
    have parts := Sized.parts (op := .or) sized
    obtain hD | hD := List.mem_append.1 hD
    · exact (ihA hD _ (parts _ (by simp)) (mp_add (scheme (c := 1) (∼(X 0 ⋎ X 1) ⇒ ∼(X 0)) _ parts) h)).raise
        (by simp only [nesting]; omega)
    · exact (ihB hD _ (parts _ (by simp)) (mp_add (scheme (c := 1) (∼(X 0 ⋎ X 1) ⇒ ∼(X 1)) _ parts) h)).raise
        (by simp only [nesting]; omega)
  | _ => obtain rfl := List.mem_singleton.1 hD; exact fun c _ h => h.raise (by omega)

/-- If none of the faults of a gate holds, then its variable has the right value. -/
theorem Derives.gate {Γ : Context ℕ} (name : Formula V → ℕ) (op : Op) {A B : Formula V}
    (h : ∀ D ∈ faults (fun C a => .literal (name C, a)) (op.apply A B), Γ ⊢[1, 4] ∼D) :
    Γ ⊢[1, 18] .var (name (op.apply A B)) ⇔ op.apply (.var (name A)) (.var (name B)) := by
  have : Short [false, true] := .of_le (by decide)
  let value (a b : Bool) := (op.apply (.var a) (.var b)).eval id
  have none := all_intro (l := [false, true]) fun a => all_intro (l := [false, true]) fun b =>
    h (.literal (name A, a) ⋏ .literal (name B, b) ⋏ .literal (name (op.apply A B), !value a b)) (by
      cases op <;> exact List.mem_flatMap.2 ⟨a, by simp, List.mem_map.2 ⟨b, by simp, rfl⟩⟩)
  have := infer (Γ := Γ) (c := 1) (d := 16)
    (all [false, true] fun a => all [false, true] fun b => ∼(.literal (1, a) ⋏ .literal (2, b) ⋏ .literal (0, !value a b)))
    (X 0 ⇔ op.apply (X 1) (X 2)) [.var (name (op.apply A B)), .var (name A), .var (name B)]
    (by cases op <;> exact none) (by clear none; cases op <;> decide +kernel +revert)
  cases op <;> exact this

/-- If no subformula of C has a fault, then the variable of C is equivalent to C. -/
theorem Derives.name_iff {Γ : Context ℕ} (name : Formula V → ℕ) (C : Formula V) (sized : C.size ≤ atomSize)
    (h : ∀ A ∈ C.subformulas, ∀ D ∈ faults (fun C a => .literal (name C, a)) A, Γ ⊢[1, 4] ∼D) :
    Γ ⊢[5 * C.size, 18] .var (name C) ⇔ rename (name ∘ .var) C := by
  have small {A : Formula V} (h : A.size ≤ atomSize) : Sized 17 (rename (name ∘ .var) A) :=
    Sized.mono (d := 1) ⟨by simpa⟩
  induction C using Op.induction with
  | var v => exact (refl (c := 1) (d := 17) .var).raise (by simp [Formula.size])
  | const a =>
    have fault := h _ (.head _) _ (.head _)
    cases a
    · exact (infer ∼(X 0) (X 0 ⇔ .const false) [.var _] fault).lift.mono (c := 5)
    · exact (infer ∼∼(X 0) (X 0 ⇔ .const true) [.var _] fault).lift.mono (c := 5)
  | not A ih =>
    rw [Formula.subformulas, List.forall_mem_cons] at h
    have size : A.size ≤ atomSize := Nat.le_of_succ_le sized
    have own := infer (∼(∼(X 1) ⋏ ∼(X 0)) ⋏ ∼(X 1 ⋏ X 0)) (X 0 ⇔ ∼(X 1)) [.var (name ∼A), .var (name A)]
      ((h.1 _ (.head _)).and (h.1 _ (.tail _ (.head _))))
    have step := scheme (Γ := Γ) (c := 1) (d := 17) nameNot [.var (name ∼A), .var (name A), rename (name ∘ .var) A]
      (by simp [Sized.var, small size])
    exact ((step.mp_add own.mono).mp_add (ih size h.2)).raise (by rw [Formula.size]; omega)
  | binary op A B ihA ihB =>
    rw [Op.subformulas_apply, List.forall_mem_cons, List.forall_mem_append] at h
    rw [Op.size_apply] at sized ⊢
    have step := scheme (Γ := Γ) (c := 1) (d := 17) (nameBinary op)
      [.var (name (op.apply A B)), .var (name A), rename (name ∘ .var) A, .var (name B), rename (name ∘ .var) B]
      (by simp [Sized.var, small (A := A) (by omega), small (A := B) (by omega)]) (isScheme_nameBinary op)
    have own := gate name op h.1
    cases op <;>
      exact (((step.mp_add own).mp_add (ihA (by omega) h.2.1)).mp_add (ihB (by omega) h.2.2)).raise (by omega)

variable [DecidableEq V] {cs : List (Formula V)}

/-- **If the encoding is false, a short argument gives any one constraint.** -/
theorem derives_constraint {C : Formula V} (hC : C ∈ cs) (small : C.size ≤ breadth)
    (shallow : nesting (tseitin cs) ≤ breadth) (size : (tseitin cs).size < atomSize) : denying cs ⊢[1, 100] C := by
  have term {D} (hD : D ∈ violations cs) : Context.empty.assume ∼(tseitin cs) ⊢[1, 4] ∼D :=
    (assumption (d := 1) ⟨by rwa [pow_one]⟩).not_disjunct shallow (disjuncts_tseitin (List.ne_nil_of_mem hC) ▸ hD)
  have named := (name_iff ((cs.flatMap Formula.subformulas).idxOf ·) C (small.trans breadth_le)
    fun A hA D hD => term (mem_violations.2 ⟨C, hC, .inr ⟨A, hA, hD⟩⟩)).absorb (c' := 1) 2
      (by have := le_breadth; nlinarith)
  have holds := (named.replace (infer ∼∼(X 0) (X 0) [.var _] (term (mem_violations.2 ⟨C, hC, .inl rfl⟩)))).mono (d' := 100)
  exact ⟨⟨(size_rename ..).ge.trans holds.sized.size_le⟩, rename_id (rename _ C) ▸ holds.provable⟩

/-- So a refutation of the constraints is a proof of the encoding. -/
theorem provable_tseitin (h : denying cs ⊢[c, d] .const false) (size : (tseitin cs).size < atomSize) :
    Provable ruleSize (atomSize ^ (d + 6)) (c * breadth ^ (d + 5)) (tseitin cs) := by
  have refuted : Context.empty.assume ∼(tseitin cs) ⊢[c, d] .const false := ⟨.const, h.provable⟩
  have proved : Context.empty ⊢[c, d + 4] tseitin cs := infer (∼(X 0) ⇒ .const false) (X 0) [tseitin cs]
    (suppose (d' := 1) (d := d + 1) ⟨by rwa [pow_one]⟩ fun _ => refuted.mono)
  have line : Provable _ (ruleSize * (1 + atomSize ^ (d + 4))) _ (.const true ⇒ rename id (tseitin cs)) := proved.provable
  rw [rename_id] at line
  have := atomSize_pow_pos (d + 4)
  have : _ ≤ atomSize ^ (d + 5) := mul_atomSize_pow_le le_atomSize (d + 4)
  refine (line.mp (Provable.scheme (.const true) [] (le_trans (by omega) le_ruleSize) (by omega) (by simp))
    (Nat.lt_succ_self _)).mono ?_ ?_
  · exact (Nat.mul_le_mul_left _ (by omega)).trans (mul_atomSize_pow_le (ruleSize_le.trans breadth_le) (d + 5))
  · have := Nat.mul_pos h.cost_pos (Nat.pow_pos (n := d + 4) breadth_pos)
    have := Nat.mul_le_mul_left (c * breadth ^ (d + 4)) le_breadth
    rw [pow_succ _ (d + 4), ← mul_assoc c]; omega

end Superquadratic.UpperBounds
