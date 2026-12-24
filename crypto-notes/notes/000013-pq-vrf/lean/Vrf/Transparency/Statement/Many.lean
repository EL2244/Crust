import Vrf.Transparency.Statement.Ideal
/-! # The weak PRF under many keys (proofs.md, after Theorem 4)

Each entry of the anchored directory has a key of its own, used at four hashed points. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Core Fintype
variable {Q Key F : Type} {A : Q → Type} {r : ℕ} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key]

/-- `r` pairs `(a, f k a)` with uniform `a`, under a new uniform key `k`. -/
def newPairs (f : Key → F → F) (r : ℕ) : PMF (Fin r → F × F) :=
  (unif Key).bind fun k => (unif (Fin r → F)).map fun a i => (a i, f k (a i))
/-- Each call of the second family gives `r` pairs under a new key, or `r` uniform pairs. The directory has `r = 4`. -/
def manyWeak (E : Env Q A) (f : Key → F → F) (D : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop) : ℝ :=
  E.Pr (D.via fun | .inl c => call c | .inr _ => sample (newPairs f r)) -
  E.Pr (D.via fun | .inl c => call c | .inr _ => sample (unif (Fin r → F × F)))
/-- The weak-PRF distinguisher for call number `i`. It takes `r` pairs for that call. Earlier calls get uniform pairs, and later
ones get pairs under keys of its own. -/
def oneOf (f : Key → F → F) (i : ℕ) (D : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop) :
    Prog (Q ⊕ Unit) (Two A fun _ => F × F) Prop := do
  let w ← each r fun _ => call (Sum.inr ())
  Prod.fst <$> D.serve (fun
    | .inl c, j => (·, j) <$> call (Sum.inl c)
    | .inr _, j => (·, j + 1) <$> sample (if j < i then unif _ else if j = i then .pure w else newPairs f r)) 0
/-- **Many keys from one.** With `n` calls the advantage is the sum of `n` advantages against the weak PRF, each with `r` pairs
and the same other calls. -/
def ManyFromOne : Prop := ∀ (Q Key F : Type) (A : Q → Type) (r : ℕ) [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key]
    (E : Env Q A) (f : Key → F → F) (D : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop),
  (∀ n, Law.Calls Sum.isRight D n → manyWeak E f D = ∑ i ∈ Finset.range n, weakPrf E f (oneOf f i D)) ∧
  ∀ i, Law.Calls Sum.isRight (oneOf f i D) r ∧ ∀ m, Law.Calls Sum.isLeft D m → Law.Calls Sum.isLeft (oneOf f i D) m
end Vrf.Transparency
