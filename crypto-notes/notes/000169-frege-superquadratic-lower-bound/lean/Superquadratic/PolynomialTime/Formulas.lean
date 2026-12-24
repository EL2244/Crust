import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Complexity.PolyTime.Calculus.MoreNumbers
import Superquadratic.Definitions.Tseitin
/-!
# Building formulas and taking them apart in polynomial time

`PTime e f` is the library's statement that a machine computes `f a` from the code `e a` in polynomial time. The rules
here teach the tactic `polytime` about formulas.
-/
namespace Superquadratic
open ProofSystems.Frege Complexity

section
variable {V : Type} [Coded V] (A B : Formula V)

theorem size_code_not : (enc ∼A).size = (enc A).size + 6 := by
  show (enc 2).size + (enc A).size + 1 = _; rw [size_enc_nat]; omega
theorem size_code_and : (enc (A ⋏ B)).size = (enc A).size + (enc B).size + 9 := by
  show (enc 3).size + ((enc A).size + (enc B).size + 1) + 1 = _; rw [size_enc_nat]; omega
theorem size_code_or : (enc (A ⋎ B)).size = (enc A).size + (enc B).size + 11 := by
  show (enc 4).size + ((enc A).size + (enc B).size + 1) + 1 = _; rw [size_enc_nat]; omega
theorem size_code_imp : (enc (A ⇒ B)).size = (enc A).size + (enc B).size + 13 := by
  show (enc 5).size + ((enc A).size + (enc B).size + 1) + 1 = _; rw [size_enc_nat]; omega

end

variable {α : Type} {e : α → Tree} {V β : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (β a)] {A B : ∀ a, Formula (V a)}

@[ptime] theorem ptime_var {v : ∀ a, V a} (h : PTime e v) : PTime e fun a => Formula.var (v a) := h.tagged 0
@[ptime] theorem ptime_const {c : α → Bool} (h : PTime e c) : PTime e fun a => (.const (c a) : Formula (V a)) := h.tagged 1
@[ptime] theorem ptime_not (h : PTime e A) : PTime e fun a => ∼(A a) := h.tagged 2
@[ptime] theorem ptime_and (h : PTime e A) (h' : PTime e B) : PTime e fun a => A a ⋏ B a := (h.pair h').tagged 3
@[ptime] theorem ptime_or (h : PTime e A) (h' : PTime e B) : PTime e fun a => A a ⋎ B a := (h.pair h').tagged 4
@[ptime] theorem ptime_imp (h : PTime e A) (h' : PTime e B) : PTime e fun a => A a ⇒ B a := (h.pair h').tagged 5

@[ptime] theorem ptime_iff (h : PTime e A) (h' : PTime e B) : PTime e fun a => iff (A a) (B a) :=
  ptime_and (ptime_or (ptime_not h) h') (ptime_or (ptime_not h') h)

/-- A case distinction on the main connective. -/
theorem ptime_cases {f : ∀ a, Formula (V a) → β a} (h : PTime e A)
    (var : PTime (ext e V) fun p => f p.1 (.var p.2))
    (const : PTime (ext e fun _ => Bool) fun p => f p.1 (.const p.2))
    (not : PTime (ext e fun a => Formula (V a)) fun p => f p.1 ∼p.2)
    (and : PTime (ext e fun a => Formula (V a) × Formula (V a)) fun p => f p.1 (p.2.1 ⋏ p.2.2))
    (or : PTime (ext e fun a => Formula (V a) × Formula (V a)) fun p => f p.1 (p.2.1 ⋎ p.2.2))
    (imp : PTime (ext e fun a => Formula (V a) × Formula (V a)) fun p => f p.1 (p.2.1 ⇒ p.2.2)) :
    PTime e fun a => f a (A a) := by
  have tag (a) (B : Formula (V a)) : ∃ t, enc B = tagged B.ctorIdx t := by cases B <;> exact ⟨_, rfl⟩
  have tag_eq {a n t} {B : Formula (V a)} (h : enc B = tagged n t) : B.ctorIdx = n :=
    (tag a B).elim fun _ h' => (tagged_inj.1 (h'.symm.trans h)).1
  have step {D : α → Type} [∀ a, Coded (D a)] (n : ℕ) (c : ∀ a, D a → Formula (V a))
      (hf : PTime (ext e D) fun p => f p.1 (c p.1 p.2)) (code : ∀ a d, enc (c a d) = tagged n (enc d))
      (onto : ∀ a (B : Formula (V a)), B.ctorIdx = n → ∃ d, B = c a d) : PFrom (n + 1) e A f → PFrom n e A f :=
    PFrom.step (c := fun p : Σ a, D a => c p.1 p.2) h hf.restrict ⟨fun _ => code _ _, fun a B _ h => onto a B (tag_eq h)⟩
  refine PFrom.all (step 0 (fun _ v => .var v) var (fun _ _ => rfl) ?_ <|
    step 1 (fun _ c => .const c) const (fun _ _ => rfl) ?_ <|
    step 2 (fun _ B => ∼B) not (fun _ _ => rfl) ?_ <|
    step 3 (fun a (p : Formula (V a) × Formula (V a)) => p.1 ⋏ p.2) and (fun _ _ => rfl) ?_ <|
    step 4 (fun a (p : Formula (V a) × Formula (V a)) => p.1 ⋎ p.2) or (fun _ _ => rfl) ?_ <|
    step 5 (fun a (p : Formula (V a) × Formula (V a)) => p.1 ⇒ p.2) imp (fun _ _ => rfl) ?_ <|
    .stop fun a B ⟨n, _, le, h⟩ => by rw [← tag_eq h] at le; cases B <;> simp [Formula.ctorIdx] at le)
    fun a B => ⟨_, tag a B⟩
  all_goals intro a B; cases B <;> simp [Formula.ctorIdx]

/-- Joining a list of formulas by a connective that adds c to the length of the code. -/
theorem ptime_join {op : ∀ a, Formula (V a) → Formula (V a) → Formula (V a)} {l : ∀ a, List (Formula (V a))} {c : ℕ}
    (size : ∀ a A B, (enc (op a A B)).size = (enc A).size + (enc B).size + c) (hl : PTime e l) (hA : PTime e A)
    (step : PTime (ext (ext e fun a => Formula (V a)) fun p => Formula (V p.1)) fun p => op p.1.1 p.2 p.1.2) :
    PTime e fun a => (l a).foldr (op a) (A a) := by
  refine PTime.listRec (σ := fun a l => l.foldr (op a) (A a)) (fun _ _ _ => rfl) hl hA step
    (((PBound.const (c + 1)).mul hl.size).add hA.size) fun a rest suffix => ?_
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size_enc_le_of_sublist suffix.sublist)) _)
  clear suffix
  induction rest with
  | nil => exact Nat.le_add_left _ _
  | cons B rest ih =>
    rw [List.foldr_cons, size, size_enc_cons]
    linarith [Nat.zero_le (c * (enc B).size)]

variable {l : ∀ a, List (β a)} {f : ∀ a, β a → Formula (V a)}

@[ptime] theorem ptime_all (hl : PTime e l) (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => all (l a) (f a) :=
  ptime_join (fun _ => size_code_and) (hl.map hf) (ptime_const (.const _)) (by polytime)

@[ptime] theorem ptime_any (hl : PTime e l) (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => any (l a) (f a) :=
  ptime_join (fun _ => size_code_or) (hl.map hf) (ptime_const (.const _)) (by polytime)

/-- A sum of a constant number of bits. -/
theorem ptime_sum {ι : Type} [Coded ι] {l : List ι} {f : ∀ a, ι → Formula (V a)}
    (hf : PTime (ext e fun _ => ι) fun p => f p.1 p.2) : PTime e fun a => (l.map (f a)).foldr plus (.const false) := by
  induction l with
  | nil => exact ptime_const (.const _)
  | cons i l ih => exact ptime_not (ptime_iff (PTime.subst (f := f) (i := fun _ => i) hf (.const i)) ih)

end Superquadratic
