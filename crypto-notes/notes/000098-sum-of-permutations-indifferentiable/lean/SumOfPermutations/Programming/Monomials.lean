import SumOfPermutations.Programming.Programmable
import SumOfPermutations.Simulator.Polynomials

/-!
# Drawing a random monomial in constant time

The unknowns of a monomial are kept on a stack. Two stacks cannot be joined in constant time, so a program never
multiplies two monomials. It multiplies a given monomial by a random one, pushing one unknown at a time.
-/

noncomputable section
namespace SumOfPermutations
open Blank (blank)
variable {ι : Type 1} [Family ι] {A B U : ι → Type} [Data A] [Data B] [Data U] [Blank U]

/-! ## Stacks -/

/-- The cells of a stack, from the bottom up. -/
def cells {α : Type} (blank : α) : List α → ℕ → α
  | [] => fun _ => blank
  | top :: rest => Function.update (cells blank rest) rest.length top

theorem cells_of_le {α : Type} (blank : α) : ∀ (l : List α) {j : ℕ}, l.length ≤ j → cells blank l j = blank
  | [], _, _ => rfl
  | _ :: rest, _, le => (Function.update_of_ne (Nat.ne_of_gt le) ..).trans (cells_of_le blank rest (Nat.le_of_succ_le le))

/-- A stack is its height and a table of its cells. -/
def stackCode (i : ι) (l : List (U i)) : ℕ × (ℕ → U i) := (l.length, cells (blank i) l)

instance Data.stack : Data fun i => List (U i) := .via stackCode

namespace Elementary
variable {l : ∀ i, A i → List (U i)}

theorem nil : Elementary fun i (_ : A i) => ([] : List (U i)) := encode stackCode ((nat 0).pair blank.newByNumber)

theorem cons {u : ∀ i, A i → U i} (hu : Elementary u) (h : Elementary l) : Elementary fun i a => u i a :: l i a :=
  have code := decode stackCode h
  encode stackCode ((code.fst.add_const 1).pair (code.snd.writeNumber code.fst hu))

theorem isEmpty (h : Elementary l) : Elementary fun i a => (l i a).isEmpty :=
  ((decode stackCode h).fst.lt (nat 1)).congr fun i a => by cases l i a <;> simp [stackCode]

theorem head (h : Elementary l) : Elementary fun i a => (l i a).headD (Blank.blank i) :=
  have code := decode stackCode h
  (code.snd.readNumber (code.fst.sub (nat 1))).congr fun i a => by cases l i a <;> simp [stackCode, cells]

theorem tail (h : Elementary l) : Elementary fun i a => (l i a).tail := by
  have code := decode stackCode h
  refine encode stackCode (((code.fst.sub (nat 1)).pair (code.snd.writeNumber (code.fst.sub (nat 1)) blank)).congr
    fun i a => ?_)
  obtain _ | ⟨top, rest⟩ := l i a
  · exact Prod.ext rfl (Function.update_eq_self ..).symm
  · exact Prod.ext rfl ((Function.update_idem ..).trans (Function.update_eq_self_iff.2 (cells_of_le _ rest le_rfl).symm)).symm

end Elementary

/-! ## Polynomials -/

/-- One program multiplies any monomial by a random monomial of `p i a`, in constant time. -/
structure Pushable (p : ∀ i, A i → Poly (U i)) : Prop where
  push : Drawable fun i (r : A i × Monomial (U i)) => (p i r.1).map (·.mul r.2)

namespace Pushable
variable {p p' : ∀ i, A i → Poly (U i)} {c : ∀ i, A i → ℝ}

theorem drawable (h : Pushable p) : Drawable p :=
  (h.push.comp (Elementary.id.pair ((Elementary.const true).pair .nil))).congr fun i a => by simp [Monomial.mul]

theorem congr (h : Pushable p) (same : ∀ i a, p' i a = p i a) : Pushable p' := by rwa [funext₂ same]

protected theorem bind {μ : ∀ i, A i → Law (B i)} {k : ∀ i, A i → B i → Poly (U i)} (h : Drawable μ)
    (next : Pushable fun i (r : A i × B i) => k i r.1 r.2) : Pushable fun i a => (μ i a).bind (k i a) :=
  ⟨(h.comp Elementary.id.fst).bind (k := fun i (r : A i × Monomial (U i)) b => (k i r.1 b).map (·.mul r.2))
    (next.push.comp ((Elementary.id.fst.fst.pair Elementary.id.snd).pair Elementary.id.fst.snd))⟩

protected theorem ite {P : ∀ i, A i → Prop} {dec : ∀ i a, Decidable (P i a)} (h : Elementary fun i a => decide (P i a))
    (yes : Pushable p) (no : Pushable p') : Pushable fun i a => if P i a then p i a else p' i a :=
  ⟨(Drawable.ite (h.comp Elementary.id.fst) yes.push no.push).congr fun i r => by split_ifs <;> rfl⟩

protected theorem one : Pushable fun i (_ : A i) => (.one : Poly (U i)) :=
  ⟨Elementary.id.snd.pure.congr fun i r => by simp [Poly.one, Monomial.mul]⟩

protected theorem var {u : ∀ i, A i → U i} (h : Elementary u) : Pushable fun i a => .var (u i a) :=
  ⟨(Elementary.id.snd.fst.pair ((h.comp Elementary.id.fst).cons Elementary.id.snd.snd)).pure.congr fun i r => by
    simp [Poly.var, Monomial.mul]⟩

protected theorem neg (h : Pushable p) : Pushable fun i a => .neg (p i a) :=
  ⟨(h.push.comp (Elementary.id.fst.pair (Elementary.id.snd.fst.not.pair Elementary.id.snd.snd))).congr fun i ⟨a, sign, _⟩ =>
    (p i a).map_congr fun ⟨sign', _⟩ => by cases sign <;> cases sign' <;> rfl⟩

protected theorem mul (h : Pushable p) (h' : Pushable p') : Pushable fun i a => (p i a).mul (p' i a) := by
  refine ⟨(h'.push.bind (k := fun i r m => (p i r.1).map (·.mul m))
    (h.push.comp (Elementary.id.fst.fst.pair Elementary.id.snd))).congr fun i r => Law.ext' fun φ => ?_⟩
  have signs : ∀ a b c : Bool, ((a == b) == c) = (a == (b == c)) := by decide
  simp only [Poly.mul, Law.ex_map, Law.ex_bind, Monomial.mul, signs, List.append_assoc]
  exact Law.ex_comm ..

protected theorem mix (hc : Drawable fun i a => coin (c i a)) (h : Pushable p) (h' : Pushable p') :
    Pushable fun i a => .mix (c i a) (p i a) (p' i a) :=
  have skip : Elementary fun i (r : (A i × Bool) × Monomial (U i)) => (r.1.1, r.2) := by program
  .bind hc (.ite (Elementary.id.snd.same (.const true)) ⟨h.push.comp skip⟩ ⟨h'.push.comp skip⟩)

protected theorem blend (x y : ℚ) (h : Pushable p) (h' : Pushable p') : Pushable fun i a => .blend x (p i a) y (p' i a) :=
  .mix (.rational _) h h'

protected theorem zero : Pushable fun i (_ : A i) => (.zero : Poly (U i)) := .blend 1 1 .one (.neg .one)

protected theorem scale (hc : Drawable fun i a => coin (c i a)) (h : Pushable p) : Pushable fun i a => .scale (c i a) (p i a) :=
  .mix hc h .zero

/-- One substitution: pop an unknown, and push a random monomial of its rule. -/
theorem expand {rule : ∀ i, A i → U i → Poly (U i)} {m : ∀ i, A i → Monomial (U i)}
    (h : Pushable fun i (r : A i × U i) => rule i r.1 r.2) (hm : Elementary m) :
    Drawable fun i a => (m i a).expand (rule i a) :=
  (Drawable.ite (dec := fun _ _ => instDecidableEqBool _ _) (hm.snd.isEmpty.same (.const true)) hm.pure
    (h.push.comp ((Elementary.id.pair hm.snd.head).pair (hm.fst.pair hm.snd.tail)))).congr fun i a => by
      obtain ⟨sign, _ | _⟩ := m i a <;> rfl

end Pushable
end SumOfPermutations
