import Vrf.Transparency.Statement.Privacy
import Vrf.Transparency.Statement.Labels
import Vrf.Core.Statement.Problems
/-! # The two rotatable permutations as labellings, and what one generation rests on -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core
variable {Q X Z Key S : Type} {A : Q → Type} {V : Z → Type}

/-- A weak PRF: tell pairs `(a, f k a)` with uniform `a` from uniform pairs. Each call of the second family gives one pair. -/
def weakPrf {F : Type} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key] (E : Env Q A) (f : Key → F → F)
    (D : Prog (Q ⊕ Unit) (Two A fun _ => F × F) Prop) : ℝ :=
  E.Pr (do let k ← sample (unif Key); D.via fun | .inl c => call c | .inr _ => (fun a => (a, f k a)) <$> sample (unif F)) -
  E.Pr (D.via fun | .inl c => call c | .inr _ => sample (unif (F × F)))

/-! ## The alternating VRF -/
namespace Alternating
variable {F : Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S]
/-- The public key `(seed, c)`, whose seed starts with the parity, with `h = H(seed)` and `(α, β) = H(pk)`. -/
structure Pub (S F : Type) [Field F] where
  (odd : Bool) (seed : S) (c h : F) (α : Fˣ) (β : F)
/-- The hash of a seed, and the hash of a public key. -/
abbrev KeyHash (S F : Type) [Field F] : (Bool × S) ⊕ (Bool × S) × F → Type := Two (fun _ => F) fun _ => Fˣ × F
def keyLaw : (c : (Bool × S) ⊕ (Bool × S) × F) → PMF (KeyHash S F c) | .inl _ => unif F | .inr _ => unif (Fˣ × F)
def labelling (E : Key → Equiv.Perm F) : Labelling (KeyHash S F) F F Key (Pub S F) where
  keygen j := do
    let k ← sample (unif Key); let s ← sample (unif S)
    let h : F ← call (Sum.inl (j.bodd, s))
    let a : Fˣ × F ← call (Sum.inr ((j.bodd, s), E k h))
    pure (k, ⟨j.bodd, s, E k h, h, a.1, a.2⟩)
  opens p k := E k p.h = p.c
  label k p := label E ⟨p.odd, k, p.α, p.β⟩
  fits j p := p.odd = j.bodd
  honest _ _ _ _ _ := ⟨rfl, rfl⟩
  fake j := do
    let s ← sample (unif S); let h : F ← call (Sum.inl (j.bodd, s)); let c ← sample (unif F)
    let a : Fˣ × F ← call (Sum.inr ((j.bodd, s), c))
    pure ⟨j.bodd, s, c, h, a.1, a.2⟩
  next _ _ := unif F
/-- All hashes are random oracles, and an input is hashed to a uniform `u`. -/
def world (ν : (z : Z) → PMF (V z)) : Env _ (Hashes (KeyHash S F) X F V) :=
  Transparency.world (.random keyLaw) (fun _ => unif F) ν
/-- The reduction. It draws the seed, `α` and `β` at the start and takes one pair for `(H(seed), c)`. For each input it takes
one more pair: one half fixes the hash `u`, and the other is the label. -/
def reduction (j : ℕ) (D : Teller (KeyHash S F) X F F (Pub S F) V Prop) :
    Prog (((((Bool × S) ⊕ (Bool × S) × F) ⊕ X) ⊕ Z) ⊕ Unit) (Two (Hashes (KeyHash S F) X F V) fun _ => F × F) Prop := do
  let s ← sample (unif S); let a ← sample (unif (Fˣ × F)); let z : F × F ← call (Sum.inr ())
  let row (x : X) (T : List (X × F × F)) : Prog _ (Two (Hashes (KeyHash S F) X F V) fun _ : Unit => F × F)
      ((F × F) × List (X × F × F)) := match T.find? (·.1 = x) with
    | some r => pure (r.2, T)
    | none => (fun w : F × F =>
        let r := if j.bodd then ((w.2 - a.2) / a.1, w.1) else ((w.1 - a.2) / a.1, w.2); (r, (x, r) :: T)) <$> call (Sum.inr ())
  Prod.fst <$> D.serve (fun
    | .pass (.inl (.inl (.inl t))), T => if t = (j.bodd, s) then pure (z.1, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl t))))
    | .pass (.inl (.inl (.inr t))), T =>
        if t = ((j.bodd, s), z.2) then pure (a, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))))
    | .pass (.inl (.inr x)), T => (fun r => (r.1.1, r.2)) <$> row x T
    | .pass (.inr y), T => (·, T) <$> call (Sum.inl (Sum.inr y))
    | .pub, T => pure (⟨j.bodd, s, z.2, z.1, a.1, a.2⟩, T)
    | .label x, T => (fun r => (r.1.2, r.2)) <$> row x T) []
/-- One generation is as good as the weak PRF, with no loss and one pair for each input that is hashed or labelled, and one
more. Some key opens an ideal public key with a chance of at most the number of keys over the size of the field. -/
def Fresh : Prop := ∀ (X Z Key S F : Type) (V : Z → Type) [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S]
    [Nonempty S] (E : Key → Equiv.Perm F) (ν : (z : Z) → PMF (V z)),
  (labelling (S := S) E).Stray (Fintype.card Key / Fintype.card F) ∧
  ∀ (j : ℕ) (D : Teller (KeyHash S F) X F F (Pub S F) V Prop),
    (labelling E).fresh (world ν) j D = weakPrf (world ν) (fun k => E k) (reduction j D) ∧
    (∀ m, Law.Calls (fun | .pass (.inl (.inr _)) | .label _ => true | _ => false) D m →
      Law.Calls Sum.isRight (reduction j D) (m + 1)) ∧
    ∀ m, Law.Calls (· matches .pass _) D m → Law.Calls Sum.isLeft (reduction j D) m
end Alternating

/-! ## The AES permutation -/
namespace Block
variable {B : Type} [AddCommGroup B] [Fintype B] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S]
/-- The public key: the seed with the labels of two reserved blocks, and `β = H(seed)`. -/
structure Pub (S B : Type) where
  (seed : S) (c₀ c₁ β : B)
/-- Inputs are padded one to one, and never to a reserved block. -/
structure Padding (X B : Type) where
  (pad : X → B) (r₀ r₁ : B) (inj : pad.Injective) (ne : r₀ ≠ r₁) (free : ∀ x, pad x ≠ r₀ ∧ pad x ≠ r₁)
def labelling (E : Key → Equiv.Perm B) (p : Padding X B) : Labelling (G := S) (fun _ => B) B B Key (Pub S B) where
  keygen _ := do
    let k ← sample (unif Key); let s ← sample (unif S); let β ← call s
    pure (k, ⟨s, E k (p.r₀ + β), E k (p.r₁ + β), β⟩)
  opens a k := E k (p.r₀ + a.β) = a.c₀ ∧ E k (p.r₁ + a.β) = a.c₁
  label k a := blockLabel E ⟨k, a.β⟩
  fits _ _ := True
  honest _ _ _ _ := ⟨⟨rfl, rfl⟩, trivial⟩
  fake _ := do
    let s ← sample (unif S); let β ← call s
    let c₀ ← sample (unif B); let c₁ ← sample (given (unif B) (· ≠ c₀))
    pure ⟨s, c₀, c₁, β⟩
  next a used := given (unif B) fun y => y ≠ a.c₀ ∧ y ≠ a.c₁ ∧ y ∉ used
/-- Any environment answers the hash of seeds. The table of inputs is the padding. -/
def world (H : Env S fun _ => B) (p : Padding X B) (ν : (z : Z) → PMF (V z)) : Env _ (Hashes (fun _ : S => B) X B V) :=
  Transparency.world H (fun x => .pure (p.pad x)) ν
/-- The reduction asks the cipher for the two reserved blocks, and for each label. -/
def reduction (p : Padding X B) (D : Teller (fun _ : S => B) X B B (Pub S B) V Prop) :
    Prog (((S ⊕ X) ⊕ Z) ⊕ B) (Two (Hashes (fun _ : S => B) X B V) fun _ => B) Prop :=
  let pub (a : Option (Pub S B)) : Prog (((S ⊕ X) ⊕ Z) ⊕ B) (Two (Hashes (fun _ : S => B) X B V) fun _ => B) (Pub S B) :=
    a.elim (do
      let s ← sample (unif S); let β : B ← call (Sum.inl (Sum.inl (Sum.inl s)))
      let c₀ : B ← call (Sum.inr (p.r₀ + β)); let c₁ : B ← call (Sum.inr (p.r₁ + β))
      pure ⟨s, c₀, c₁, β⟩) pure
  Prod.fst <$> D.serve (fun
    | .pass c, a => (·, a) <$> call (Sum.inl c)
    | .pub, a => (fun r => (r, some r)) <$> pub a
    | .label x, a => do let r ← pub a; let y : B ← call (Sum.inr (p.pad x + r.β)); pure (y, some r)) none
/-- One generation is as good as the pseudorandom permutation, with no loss and no birthday term. -/
def Fresh : Prop := ∀ (X Z Key S B : Type) (V : Z → Type) [AddCommGroup B] [Fintype B] [Fintype Key] [Nonempty Key] [Fintype S]
    [Nonempty S] (E : Key → Equiv.Perm B) (p : Padding X B) (H : Env S fun _ => B) (ν : (z : Z) → PMF (V z)),
  (labelling (S := S) E p).Stray (Fintype.card Key / (Fintype.card B * (Fintype.card B - 1))) ∧
  ∀ (j : ℕ) (D : Teller (fun _ : S => B) X B B (Pub S B) V Prop),
    (labelling E p).fresh (world H p ν) j D = prp (world H p ν) (fun k x => pure (E k x)) (reduction p D) ∧
    (∀ m, Law.Calls (· matches .label _) D m → Law.Calls Sum.isRight (reduction p D) (m + 2)) ∧
    ∀ m, Law.Calls (· matches .pass _) D m → Law.Calls Sum.isLeft (reduction p D) (m + 1)
end Block
end Vrf.Transparency
