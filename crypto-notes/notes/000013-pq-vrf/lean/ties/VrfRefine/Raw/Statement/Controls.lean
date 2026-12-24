import VrfRefine.Raw.Statement.Chain
/-! # Small cases: the premises hold together, and each is needed -/
noncomputable section
namespace VrfRefine.Raw
open Classical Common Vrf.Core

/-- One string with two bits, and two points. Point x reads the bit `part x`. -/
def twoBits (part : Bool → Bool) : Cells (fun _ : Unit => Bool → Bool) fun _ : Bool => Bool :=
  ⟨Unit, fun _ => some (), fun _ => [()], fun _ => [false, true], fun x l => pick () default l (part x)⟩
abbrev coins : Env Bool fun _ => Bool := .random fun _ => unif Bool
abbrev pairs (S : Type) : Env S fun _ => Bool → Bool := .random fun _ => unif _
/-- Disjoint parts are sound, and no exact bridge answers the string from one point. -/
def PartsApart : Prop := (twoBits id).Sound (fun _ => unif _) (fun _ => unif Bool) 2 ∧
  ∀ b : Bridge (fun _ : Unit => Bool → Bool) fun _ : Bool => Bool, b.read = ((twoBits id).bridge (fun _ => unif _)).read →
    b.Costs (fun _ => true) (fun _ => true) 1 → ¬ b.Exact (pairs Unit) coins
/-- An answer at the string takes both points, also in superposition. -/
def Slots : Prop := let b := (twoBits id).bridge fun _ => unif _; b.Still 2 3 ∧ ∀ l, ¬ b.Still 1 l
/-- **Overlapping parts break it,** though each point alone has its law, and so do two points with one string. -/
def Overlap : Prop := let K := twoBits fun _ => false
  (∀ x, (drawn (fun _ => unif _) [()]).map (K.cut x) = unif Bool) ∧ (∀ k, ¬ K.Sound (fun _ => unif _) (fun _ => unif Bool) k) ∧
  (∀ b : Bridge (fun _ : Unit => Bool → Bool) fun _ : Bool => Bool, b.read = (K.bridge (fun _ => unif _)).read → ¬ b.Exact (pairs Unit) coins) ∧
  ∀ k, ¬ (single (B := fun _ => Bool → Bool) (R := fun _ : Bool => Bool) (fun _ => True) (fun _ => ()) fun _ v => v false).Sound (fun _ => unif _) (fun _ => unif Bool) k
/-- Spare bits and other strings need private randomness: with no private oracle and no draw, no bridge is exact. -/
def NeedsCoins : Prop := (∀ b : Bridge (fun _ : Unit => Bool → Bool) fun _ : Unit => Bool, IsEmpty b.Z → (∀ s t, NoDraw (b.back s t)) →
    ¬ b.Exact (pairs Unit) (.random fun _ => unif Bool)) ∧
  ∀ b : Bridge (fun _ : Bool => Bool) fun _ : Unit => Bool, IsEmpty b.Z → (∀ s t, NoDraw (b.back s t)) →
    ¬ b.Exact coins (.random fun _ => unif Bool)
/-- With a private oracle the bridge is exact, and the string `true`, which no point reads, costs no call. -/
def Unread : Prop := let b := (single (B := fun _ => Bool) (fun _ : Unit => True) (fun _ => false) fun _ v => v).bridge fun _ => unif Bool
  b.Exact coins (.random fun _ => unif Bool) ∧ b.Costs (!·) (fun _ => true) 1
/-- A verifier that accepts when its two points agree is hit with chance 1/2 on tables, and always on overlapping parts. -/
def agree : Verifier Bool fun _ => Bool :=
  ⟨Unit, Unit, Unit, Unit, fun _ _ _ => do let a ← call false; let c ← call true; pure (if a = c then some () else none)⟩
def Breaks : Prop := let A : ∀ {Q : Type} {R : Q → Type}, Unit → Prog Q R (Unit × Unit × Unit) := fun _ => pure ((), (), ())
  agree.hits coins (fun _ _ => .univ) A = 1 / 2 ∧
  (agree.via ((twoBits id).bridge (fun _ => unif _)).read).hits (pairs Unit) (fun _ _ => .univ) A = 1 / 2 ∧
  (agree.via ((twoBits fun _ => false).bridge (fun _ => unif _)).read).hits (pairs Unit) (fun _ _ => .univ) A = 1
/-- Seeds and answers in Fin n, with one lane. -/
def smallChain (n : ℕ) : Chain (Bool ⊕ Fin n) Bool Empty (Fin n) (Fin n) 1 := ⟨.inl, id, fun y => .inr y.1, nofun⟩
/-- The chain is sound at 1/n, where two calls lose at most 4/n, and they do lose (n - 1)/n². -/
def Seeds : Prop := ∀ (n : ℕ) [NeZero n], let c := smallChain n; c.Sound (unif _) (1 / n) ∧ ∀ ε : ℝ,
  (c.bridge (unif _)).Within (.random fun _ => unif _) (.random (c.laws (unif _))) (fun _ => true) 2 ε → (n - 1) / n ^ 2 ≤ ε
/-- One call at a guessed lane gains as much, and the bridge keeps a state, so it serves no queries in superposition. -/
def Lanes : Prop := ∀ (n : ℕ) [NeZero n], let c := smallChain n; let b := c.bridge (unif _)
  (∀ ε : ℝ, b.Within (.random fun _ => unif _) (.random (c.laws (unif _))) Sum.isLeft 1 ε → (n - 1) / n ^ 2 ≤ ε) ∧ ∀ k l, ¬ b.Still k l
/-- A cut that is near its law and not equal to it: a bit from two tries among three values, of which the first is refused. One call
shows the whole distance. -/
def Tries : Prop := let cut : Unit → (Fin 2 → Fin 3) → Bool := fun _ v => if v 0 ≠ 0 then v 0 = 1 else v 1 = 1
  let ν := (unif _).map (cut ()); let K := single (B := fun _ => Fin 2 → Fin 3) (R := fun _ => Bool) (fun _ => True) id cut
  let b := K.bridge fun _ => unif _; let p := (· = true) <$> right (call ())
  K.Sound (fun _ => unif _) (fun _ => ν) 1 ∧ statDist ν (unif Bool) = 1 / 18 ∧
    |(Env.random fun _ => unif _).Pr (b.real p) - (Env.random fun _ => unif Bool).Pr (b.ideal p)| = 1 / 18
/-- Each point is its own string. -/
def direct {Q : Type} (R : Q → Type) : Bridge R R :=
  ⟨Unit, Empty, fun _ => Unit, nofun, (), call, fun x t => (·, t) <$> left (call x)⟩
/-- Code that answers the attacker's oracle calls itself. -/
def deaf : Quantum.Code Unit (Two (fun _ : Unit => Bool) Nothing) Prop Unit (fun _ : Unit => Bool) Prop :=
  ⟨Unit, fun _ => pure ((), ()), fun | .inl _, s => pure (true, s) | .inr e, _ => e.elim, fun a _ => pure a⟩
/-- The direct bridge is exact and still. Even there a game must pass oracle calls on. -/
def Passing : Prop := (∀ (Q : Type) (R : Q → Type), (∀ E, (direct R).Exact E E) ∧ (direct R).Still 1 1) ∧
  let A _ := (· = true) <$> left (call ()); let F := Env.fixed fun _ => false
  ¬ Passes deaf ∧ F.Pr (deaf.run ((direct _).turn A) ()) = 1 ∧ F.Pr ((direct _).ideal ((joint _ deaf).run A ())) = 0
/-- The mean of a test of one value is its chance, and a constant is under p just when it is at most p. -/
def MeanPins : Prop := ∀ (S : Type) (B : S → Type) (β : (s : S) → PMF (B s)),
  (∀ s v, Mean β (fun G => if G s = v then 1 else 0) (β s v).toReal) ∧ ∀ c p, Under β (fun _ => c) p ↔ c ≤ p
/-- Bridges, sound cells and chains exist once answers do. -/
def Inhabitants : Prop := ∀ (S Q : Type) (B : S → Type) (R : Q → Type), (∀ x, Nonempty (R x)) →
  ((∀ s, Nonempty (B s)) → Nonempty (Bridge B R)) ∧ (∀ β ν k, ∃ K : Cells B R, K.Sound β ν k) ∧
  ∀ (U P D A : Type) m, Nonempty S → Nonempty D → Nonempty (Chain S U P D A m)
end VrfRefine.Raw
