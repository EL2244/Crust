import Vrf.Hash.Clock.Statement.Game
import Vrf.Hash.Delay.Statement.System
/-! # An honest program beside a game

The program sees what the game shows at the start, draws secrets of its own, hashes with the game's oracle and answers requests.
An attacker against the game alone can run it, and pays for its hashes. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Quantum Clock
variable {I X Q α β : Type} {R : Q → Type}

structure Side (I X : Type) where
  (Pub σ Ask : Type) (Reply : Ask → Type) (first : I → Calls X (Pub × σ)) (answer : (c : Ask) → σ → Calls X (Reply c × σ))
namespace Side
variable (S : Side I X)
/-- The attacker makes the calls R of the game and requests to S. -/
abbrev Player (R : Q → Type) (α : Type) := I × S.Pub → Prog (Q ⊕ S.Ask) (Two R S.Reply) α
/-- **The joint game.** G and S keep their own states and call one oracle. -/
def beside (G : Code I R α Unit (fun _ : X => Node) β) : Code (I × S.Pub) (Two R S.Reply) α Unit (fun _ : X => Node) β where
  σ := S.σ × G.σ
  first _ := do let y ← G.first (); let z ← S.first y.1; pure ((y.1, z.1), z.2, y.2)
  host | .inl c, u => (fun r => (r.1, u.1, r.2)) <$> G.host c u.2
       | .inr c, u => (fun r => (r.1, r.2, u.2)) <$> S.answer c u.1
  last a u := G.last a u.2
/-- **The reduction.** It runs S itself, and makes a hash by the call `hash x` of the game. -/
def inside (hash : X → Prog Q R Node) : Code (I × S.Pub) (Two R S.Reply) α I R α where
  σ := S.σ
  first i := (fun z => ((i, z.1), z.2)) <$> (S.first i).via hash
  host | .inl c, u => (·, u) <$> call c | .inr c, u => (S.answer c u).via hash
  last a _ := pure a
/-- S makes at most a hashes at the start and b for each request, in all states that it reaches. -/
def Costs (a b : ℕ) : Prop := ∃ reach : S.σ → Prop,
  (∀ i, Law.Calls (fun _ => true) (S.first i) a ∧ Leaves (reach ·.2) (S.first i)) ∧
  ∀ c u, reach u → Law.Calls (fun _ => true) (S.answer c u) b ∧ Leaves (reach ·.2) (S.answer c u)
variable {S} (o : Q → Bool)
/-- At most h classical hashes, which o marks, and r requests to S. -/
def Counts (h r : ℕ) (A : S.Player R α) : Prop :=
  ∀ i, Law.Calls (Sum.elim o fun _ => false) (A i) h ∧ Law.Calls Sum.isRight (A i) r
/-- At most q quantum hashes in d layers, h classical ones, and r requests to S. -/
def Plays (q d h r : ℕ) (A : S.Player R α) : Prop :=
  Delay.Plays (Sum.elim o fun _ => false) q d h A ∧ ∀ i, Law.Calls Sum.isRight (A i) r
end Side

/-- **The lemma.** If G passes hashes to its oracle, the joint game is G against the reduction. The reduction adds a + b r
classical hashes, and no quantum ones. The points of S and G need not be disjoint. -/
def Absorbs : Prop := ∀ (I X Q α : Type) (R : Q → Type) (S : Side I X) (hash : X → Prog Q R Node) (A : S.Player R α),
  (∀ (β : Type) (G : Code I R α Unit (fun _ : X => Node) β), (∀ x s, (hash x).serve G.host s = (·, s) <$> call x) →
    (S.beside G).run A () = G.run ((S.inside hash).run A) ()) ∧
  ∀ (o : Q → Bool) (a b q d h r : ℕ), S.Costs a b → (∀ x, Law.Calls o (hash x) 1) →
    (Side.Counts o h r A → ∀ i, Law.Calls o ((S.inside hash).run A i) (h + a + b * r)) ∧
    ∀ [Nonempty α] [∀ c, Nonempty (Two R S.Reply c)], Side.Plays o q d h r A →
      Delay.Plays o q d (h + a + b * r) ((S.inside hash).run A)
end Vrf.Hash.Signed
