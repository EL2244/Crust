import VrfRefine.Raw.Statement.Cells
/-! # A hash that seeds further hashes

The bridge keeps a record of calls, so the claim is for classical attackers (compare Coron and others, 2005). -/
noncomputable section
namespace VrfRefine.Raw
open Classical Common Vrf.Core
variable {S U P D B : Type}

/-- A seeded point u hashes its head string to a seed d, and reads the m lanes of d. A plain point reads its own string. -/
structure Chain (S U P D B : Type) (m : ℕ) where
  (head : U → S) (seed : B → D) (lane : D × Fin m → S) (plain : P → S)
namespace Chain
variable {m : ℕ} (c : Chain S U P D B m) (β : PMF B)
/-- Every string has one role, and no seed has a chance above γ. -/
def Sound (γ : ℝ) : Prop := Function.Injective (Sum.elim c.head (Sum.elim c.lane c.plain)) ∧ Spread (β.map c.seed) γ
/-- The points have independent answers, m for a seeded point. -/
abbrev Ans (_ : Chain S U P D B m) : U ⊕ P → Type := Two (fun _ => Fin m → B) fun _ => B
def laws : (x : U ⊕ P) → PMF (c.Ans x) | .inl _ => each m fun _ => β | .inr _ => β
/-- **The bridge** answers heads in private and notes the first point of each seed. A lane of a noted seed is read from its point. -/
def bridge : Bridge (fun _ : S => B) c.Ans where
  σ := D → Option U; Z := S; V _ := B; ζ _ := β; start _ := none
  read | .inl u => do let v ← call (c.head u); each m fun i => call (c.lane (c.seed v, i))
       | .inr y => call (c.plain y)
  back s K := let ask := call (R := Two c.Ans fun _ : S => B)
    if h : ∃ y, c.plain y = s then (·, K) <$> ask (.inl (.inr h.choose))
    else if h : ∃ u, c.head u = s then
      (fun v => (v, Function.update K (c.seed v) ((K (c.seed v)).or (some h.choose)))) <$> ask (.inr s)
    else if h : ∃ y u, c.lane y = s ∧ K y.1 = some u then (fun v => (v h.choose.2, K)) <$> ask (.inl (.inl h.choose_spec.choose))
    else (·, K) <$> ask (.inr s)
end Chain
/-- **Chains.** With n calls of strings and of seeded points outside a finite set T, by attacker, code and judge, the loss is (n + |T|)² γ. A call costs one call. -/
def Chains : Prop := ∀ (S U P D B : Type) m (c : Chain S U P D B m) β γ, c.Sound β γ → let b := c.bridge β
  (∀ (T : Finset U) n, b.Within (.random fun _ => β) (.random (c.laws β))
    (fun | .inl _ => true | .inr (.inl u) => u ∉ T | .inr (.inr _) => false) n ((n + T.card) ^ 2 * γ)) ∧
  b.Costs (fun _ => true) (fun _ => true) 1 ∧ ∀ x, Law.Plain (fun _ => true) (b.read x) (m + 1)
end VrfRefine.Raw
