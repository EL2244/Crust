import Common.Hardness
/-! # LWE with many secrets

The distinguisher names a secret and gets its samples under one public value. A hybrid reduces this to one secret, and
loses the number of names. -/
noncomputable section
namespace Vrf.Named
open Classical Common
variable {Q A S T N : Type} {R : Q → Type} [Fintype T] [Nonempty T]

abbrev Caller (R : Q → Type) (N T : Type) := Prog (Q ⊕ N) (Two R fun _ => T)
/-- Tell the images `f a s` of independent secrets from uniform values. A name keeps its answer. -/
def lwe (E : Env Q R) (pub : PMF A) (f : A → S → T) (χ : PMF S) (D : A → Caller R N T Prop) : ℝ :=
  E.Pr (do let a ← sample pub; aside (fun _ => f a <$> χ) (D a)) - E.Pr (do let a ← sample pub; aside (fun _ => unif T) (D a))
/-- The names met so far, oldest first, with their answers. Those before place `i` are uniform, and those after it real. -/
def hybrid (real : PMF T) (i : ℕ) (t : T) : (c : Q ⊕ N) → List (N × T) → Prog Q R (Two R (fun _ => T) c × List (N × T))
  | .inl q, l => (·, l) <$> call q
  | .inr n, l => match l.lookup n with
    | some y => pure (y, l)
    | none => (fun y => (y, l ++ [(n, y)])) <$> if l.length < i then sample (unif T) else if l.length = i then pure t else sample real
/-- The reduction to one secret puts its challenge at a uniform place. -/
def single (n : ℕ) (f : A → S → T) (χ : PMF S) (D : A → Caller R N T Prop) (a : A) (t : T) : Prog Q R Prop := do
  let i ← sample (unif (Fin (n + 1)))
  Prod.fst <$> (D a).serve (hybrid (f a <$> χ) i t) []
/-- With at most `n + 1` calls for names, the advantage is `n + 1` times that of `single`, which adds no oracle call. -/
def Single : Prop := ∀ (Q A S T N : Type) (R : Q → Type) [Fintype T] [Nonempty T] (E : Env Q R) (pub : PMF A) (f : A → S → T)
  (χ : PMF S) (D : A → Caller R N T Prop) (n : ℕ), (∀ a, Law.Calls Sum.isRight (D a) (n + 1)) →
  lwe E pub f χ D = (n + 1) * Common.lwe E (sample pub) f χ (single n f χ D) ∧
  ∀ (o : Q → Bool) h a t, Law.Calls (Sum.elim o fun _ => false) (D a) h → Law.Calls o (single n f χ D a t) h
end Vrf.Named
