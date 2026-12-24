import Vrf.Transparency.Statement.Hidden
/-! # One generation of the anchored directory rests on the weak PRF -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F C Sd Z P : Type} [Field F] [Fintype F] [Fintype S] [Nonempty S] {V : Z → Type}

/-- The hash that a point `w` of the cipher fixes: for a name the `u` with `αu + β = w`, and otherwise `w` itself. -/
def hashAt (a : Fˣ × F) (w : F) : Arg X S F Sd → F ⊕ F | .name _ => .inl ((w - a.2) / a.1) | _ => .inr w
/-- The reduction. It draws the seed, `α` and `β` at the start and takes one pair for `(H(seed), c)`. For each argument it
takes one more pair: the first half fixes the hash, and the second is the value under the key. -/
def reduction (D : Teller (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F (Pub S F) V Prop) :
    Prog (All X S F C P Sd Z ⊕ Unit) (Two (All.Ans X S F C P Sd V) fun _ => F × F) Prop := do
  let s ← sample (unif S); let a ← sample (unif (Fˣ × F)); let z : F × F ← call (Sum.inr ())
  let row (x : Arg X S F Sd) (T : List (Arg X S F Sd × (F ⊕ F) × F)) :
      Prog _ (Two (All.Ans X S F C P Sd V) fun _ : Unit => F × F) (((F ⊕ F) × F) × List (Arg X S F Sd × (F ⊕ F) × F)) :=
    match T.find? (·.1 = x) with
    | some r => pure (r.2, T)
    | none => (fun w : F × F => ((hashAt a w.1 x, w.2), (x, hashAt a w.1 x, w.2) :: T)) <$> call (Sum.inr ())
  Prod.fst <$> D.serve (fun
    | .pass (.inl (.inl (.inl (.inl t)))), T =>
        if t = (false, s) then pure (z.1, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl t)))))
    | .pass (.inl (.inl (.inl (.inr t)))), T =>
        if t = ((false, s), z.2) then pure (a, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))))
    | .pass (.inl (.inl (.inr t))), T => (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))))
    | .pass (.inl (.inr x)), T => (fun r => (r.1.1, r.2)) <$> row x T
    | .pass (.inr y), T => (·, T) <$> call (Sum.inl (Sum.inr y))
    | .pub, T => pure (⟨false, s, z.2, z.1, a.1, a.2⟩, T)
    | .label x, T => (fun r => (r.1.2, r.2)) <$> row x T) []
/-- One generation is as good as the weak PRF, with no loss and one pair for each argument that is hashed or keyed, and one
more. Some key opens an ideal public key with a chance of at most the number of keys over the size of the field. -/
def Fresh : Prop := ∀ (X Key S F C Sd Z P : Type) (V : Z → Type) [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S]
    [Nonempty S] [Fintype Sd] [Nonempty Sd] (E : Key → Equiv.Perm F) (ν : (z : Z) → PMF (V z)),
  (labelling (S := S) (C := C) (P := P) (Sd := Sd) E).Stray (Fintype.card Key / Fintype.card F) ∧
  ∀ (j : ℕ) (D : Teller (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F (Pub S F) V Prop),
    (labelling E).fresh (world ν) j D = weakPrf (world ν) (fun k => E k) (reduction D) ∧
    (∀ m, Law.Calls (fun | .pass (.inl (.inr _)) | .label _ => true | _ => false) D m →
      Law.Calls Sum.isRight (reduction D) (m + 1)) ∧
    ∀ m, Law.Calls (· matches .pass _) D m → Law.Calls Sum.isLeft (reduction D) m
end Vrf.Transparency.Anchored
