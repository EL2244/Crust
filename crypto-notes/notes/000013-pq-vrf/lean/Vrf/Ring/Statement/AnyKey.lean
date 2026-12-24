import Vrf.Ring.Statement.Scheme
/-! # Theorem 1, parts 1 and 2: keys made by the attacker

An *owner* makes all keys and rings. It calls the oracles, among them the outer hash `H′`, shows public keys when it
likes, may ask the game for public coins (a beacon), and ends with any number of proofs. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk

/-- What a goal may read: each call of the outer hash with its input and answer, each key shown, each public coin. -/
inductive Event (X V Y B : Type) | tried (x : X) (y : Y) | shown (pk : V) | coin (b : B)
/-- An accepted output, with the keys of its ring. -/
structure Output (X V Y : Type) where (keys : List V) (x : X) (y : Y)
/-- A goal judges the events, newest first, and the accepted outputs. -/
abbrev Goal (X V Y B : Type) := List (Event X V Y B) → List (Output X V Y) → Prop

/-! ## The trial game -/
section Trial
variable {T X V Y B α : Type}
/-- A player tries a random function of (key, input), shows a name `pk` with the key that it stands for, and gets coins. -/
inductive Move (T X V : Type) | try (t : T) (x : X) | show (t : T) (pk : V) | coin
abbrev Move.Reply (Y B : Type) : Move T X V → Type | .try .. => Y | .show .. => Unit | .coin => B
abbrev Player (T X V Y B : Type) := Prog (Move T X V) (Move.Reply Y B)
structure Board (T X V Y B : Type) where (O : T × X → Option Y) (names : List (T × V)) (events : List (Event X V Y B))
variable [Fintype Y] [Nonempty Y]
def trialHost (β : PMF B) : (c : Move T X V) → Board T X V Y B → Prog Empty (fun _ => Unit) (c.Reply Y B × Board T X V Y B)
  | .try t x, s => (fun r => (r.1, { s with O := r.2, events := .tried x r.1 :: s.events })) <$> lookup (t, x) s.O
  | .show t pk, s => pure ((), { s with names := (t, pk) :: s.names, events := .shown pk :: s.events })
  | .coin, s => (fun b => (b, { s with events := .coin b :: s.events })) <$> sample β
/-- Names and keys match one to one, and each output is the function's value at the key of a listed name. -/
def Board.Fair (s : Board T X V Y B) (l : List (Output X V Y)) : Prop :=
  (∀ a ∈ s.names, ∀ b ∈ s.names, a.1 = b.1 ↔ a.2 = b.2) ∧
    ∀ o ∈ l, ∃ a ∈ s.names, a.2 ∈ o.keys ∧ s.O (a.1, o.x) = some o.y
/-- The chance that a player reaches the goal fairly. -/
def trial (β : PMF B) (Φ : Goal X V Y B) (P : Player T X V Y B (List (Output X V Y))) : ℝ := Env.closed.Pr do
  let r ← P.serve (trialHost β) ⟨fun _ => none, [], []⟩
  pure (r.2.Fair r.1 ∧ Φ r.2.events r.1)

/-- One key's outputs on `j` fixed inputs all lie in their target sets. -/
def hitsAll {j : ℕ} (x : Fin j → X) (A : Fin j → Finset Y) : Goal X V Y B := fun _ l =>
  ∃ pk, ∀ i, ∃ o ∈ l, (∀ a ∈ o.keys, a = pk) ∧ o.x = x i ∧ o.y ∈ A i
/-- The number of coins among the events. -/
def coins (ev : List (Event X V Y B)) : ℕ := ev.countP (· matches .coin _)
/-- The coin that follows the first `m` coins names an input that was not tried before it, at most `c` keys were shown, all
before that coin, and an accepted output on that input lies in the target set that the earlier events fix. -/
def steers (m c : ℕ) (input : B → X) (A : List (Event X V Y B) → B → Finset Y) : Goal X V Y B := fun ev l =>
  ∃ late b early, ev = late ++ .coin b :: early ∧ coins early = m ∧
    (∀ y, .tried (input b) y ∉ early) ∧ (∀ pk, .shown pk ∈ late → .shown pk ∈ early) ∧
    {pk | .shown pk ∈ early}.ncard ≤ c ∧ ∃ o ∈ l, o.x = input b ∧ o.y ∈ A early b
end Trial

/-- Some tried key hits `j ≥ 1` distinct fixed inputs' target sets of density `p` with chance at most q·p^j. -/
def TrialHits : Prop := ∀ (T X V Y B : Type) [Fintype Y] [Nonempty Y] (β : PMF B) (j : ℕ) (x : Fin j → X)
    (A : Fin j → Finset Y) (p : ℝ) (P : Player T X V Y B (List (Output X V Y))) (q : ℕ), 0 < j → Injective x →
  (∀ i, ((A i).card : ℝ) ≤ p * Fintype.card Y) → P.Calls (· matches .try ..) q → trial β (hitsAll x A) P ≤ q * p ^ j
/-- On an input that was not tried, the values under distinct keys are uniform and independent of the past. -/
def TrialFresh : Prop := ∀ (T X V Y B : Type) [Fintype Y] [Nonempty Y] (β : PMF B) (c : ℕ) (t : Fin c → T) (x : X)
    (s : Board T X V Y B), Injective t → (∀ i, s.O (t i, x) = none) →
  Env.closed.law (Prod.fst <$> (each c fun i => call (R := Move.Reply (V := V) Y B) (.try (t i) x)).serve (trialHost β) s)
    = unif (Fin c → Y)
/-- So `c` keys that are fixed before an input reach a set of density `p` with chance at most c·p, whatever the number of tries. -/
def TrialSteers : Prop := ∀ (T X V Y B : Type) [Fintype Y] [Nonempty Y] (β : PMF B) (m c : ℕ) (input : B → X)
    (A : List (Event X V Y B) → B → Finset Y) (p : ℝ) (P : Player T X V Y B (List (Output X V Y))),
  (∀ e b, ((A e b).card : ℝ) ≤ p * Fintype.card Y) → trial β (steers m c input A) P ≤ c * p

/-! ## The owner's game -/
namespace Scheme
variable {W : Ideal.World} {K X M V Y B α : Type} (S : Scheme W K X M V)
inductive Act (Zw Zp X V : Type) | world (z : Zw) | hash (z : Zp) | out (x : X) (v : V) | show (pk : V) | coin
abbrev Act.Reply (Y B : Type) : Act W.Z S.Z X V → Type
  | .world z => W.R z | .hash z => S.RZ z | .out .. => Y | .show _ => Unit | .coin => B
abbrev Owns (Y B : Type) := Prog (Act W.Z S.Z X V) (Act.Reply S Y B)
/-- A proof for a ring, an input, a message and a value. -/
structure Sub where (ring : S.T.Ring) (x : X) (m : M) (v : V) (π : S.Pf)
abbrev Owner (Y B : Type) := S.Owns Y B (List S.Sub)
def act (c : Act W.Z S.Z X V) : S.Owns Y B (Act.Reply S Y B c) := call c
def lift (p : S.Base α) : S.Owns Y B α := p.via fun | .inl z => S.act (.world z) | .inr z => S.act (.hash z)
/-- The ring's keys are shown, if they were not before, and the value is hashed. -/
def announce (u : S.Sub) : S.Owns Y B (S.Sub × Y) := do
  let _ ← forEach (S.T.keys u.ring) fun pk => S.act (Y := Y) (B := B) (.show pk)
  (u, ·) <$> S.act (.out u.x u.v)
/-- The verifier computes the root from the ring. -/
def accept (u : S.Sub × Y) : S.Owns Y B (Option (S.Sub × Y)) := do
  let root ← S.lift (up (S.T.root u.1.ring).prog)
  let ok ← S.lift (S.verify ⟨root, u.1.x, u.1.m, u.1.v⟩ u.1.π)
  pure (if ok then some u else none)
/-- The owner and then the verifier: the accepted proofs with their outputs. -/
def accepted (A : S.Owner Y B) : S.Owns Y B (List (S.Sub × Y)) := do
  let l ← forEach (← A) S.announce
  (·.filterMap id) <$> forEach l S.accept
def outputs (l : List (S.Sub × Y)) : List (Output X V Y) := l.map fun u => ⟨S.T.keys u.1.ring, u.1.x, u.2⟩

variable [Fintype Y] [Nonempty Y]
/-- The table of `H′`, the events, and what a labeller has seen and said. Labels are no part of any answer. -/
abbrev Desk (Y B : Type) := (X × V → Option Y) × List (Event X V Y B) × Seen W K (Option X) V
def ownerHost (β : PMF B) (L : Labeller S.F) (ω : W.Ω) :
    (c : Act W.Z S.Z X V) → Desk (W := W) (K := K) (X := X) (V := V) Y B → S.Base (Act.Reply S Y B c × Desk (W := W) (K := K) (X := X) (V := V) Y B)
  | .world z, s => (·, s.1, s.2.1, z :: s.2.2.1, s.2.2.2) <$> call (R := Two W.R S.RZ) (.inl z)
  | .hash z, s => (·, s) <$> call (R := Two W.R S.RZ) (.inr z)
  | .out x v, s => (fun r => (r.1, r.2, .tried x r.1 :: s.2.1, L.present ω (some x, v) s.2.2)) <$> lookup (x, v) s.1
  | .show pk, s => pure ((), s.1, .shown pk :: s.2.1, L.present ω (none, pk) s.2.2)
  | .coin, s => (fun b => (b, s.1, .coin b :: s.2.1, s.2.2)) <$> sample β
/-- The chance that the run ends as `win` asks. -/
def owned (β : PMF B) (L : Labeller S.F) (A : S.Owner Y B)
    (win : W.Ω → List (S.Sub × Y) → Desk (W := W) (K := K) (X := X) (V := V) Y B → Prop) : ℝ := S.Pr fun ω =>
  (fun r => win ω r.1 r.2) <$> (S.accepted A).serve (S.ownerHost β L ω) (fun _ => none, [], [], fun _ => none)
/-- The labeller that names no key, for games that read no label. -/
def blank : Labeller S.F := ⟨fun _ _ _ _ => none, fun _ _ _ _ _ h => by cases h⟩
/-- **Uniqueness:** an accepted value is not the value of any listed key's label κ(pk), fixed when `pk` was first shown. -/
def wrong (β : PMF B) (L : Labeller S.F) (A : S.Owner Y B) : ℝ := S.owned β L A fun ω l s =>
  ∃ u ∈ l, ∀ pk ∈ S.T.keys u.1.ring, ¬ ∃ k, s.2.2.2 (none, pk) = some (some k) ∧ (S.F k (some u.1.x)).val ω = u.1.v
/-- **More outputs than keys:** on some input, some of the accepted proofs have more values than their rings list keys.
Outputs are a function of input and value. -/
def surplus (β : PMF B) (A : S.Owner Y B) : ℝ := S.owned β S.blank A fun _ l _ =>
  ∃ x, ∃ l' ⊆ l, (∀ u ∈ l', u.1.x = x) ∧ (l'.flatMap fun u => S.T.keys u.1.ring).toFinset.card < (l'.map (·.1.v)).toFinset.card
/-- **Bias:** the chance of any goal on events and accepted outputs. -/
def reaches (β : PMF B) (Φ : Goal X V Y B) (A : S.Owner Y B) : ℝ := S.owned β S.blank A fun _ l s => Φ s.2.1 (S.outputs l)

/-! ## The reductions -/
/-- Further calls that present a pair. -/
abbrev Pres (X V : Type) : Option X × V → Type := fun _ => Unit
/-- The owner's calls in the simulated world: calls of `H′` and shown keys are presented. -/
def ownerSim (β : PMF B) : (c : Act W.Z S.Z X V) → (X × V → Option Y) → S.Sim _ (Pres X V) (Act.Reply S Y B c × (X × V → Option Y))
  | .world z, T => (·, T) <$> S.pub (call z)
  | .hash z, T => (·, T) <$> call (R := Try.Reply (Two W.R (Pres X V)) S.RZ S.Wit S.G) (.hash z)
  | .out x v, T => do S.further (RE := Pres X V) (some x, v); lookup (x, v) T
  | .show pk, T => (·, T) <$> S.further (RE := Pres X V) (none, pk)
  | .coin, T => (·, T) <$> sample β
/-- Runs the owner, and checks each proof with the extractor. -/
def extracted (β : PMF B) (A : S.Owner Y B) : S.Sim _ (Pres X V) (List (S.Sub × S.Found)) := do
  let r ← (Prog.bind A (forEach · S.announce)).serve (S.ownerSim β) fun _ => none
  forEach r.1 fun u => do
    let root ← S.pub (S.T.root u.1.ring).prog
    (u.1, ·) <$> S.check ⟨root, u.1.x, u.1.m, u.1.v⟩ u.1.π
def extR (β : PMF B) (A : S.Owner Y B) := S.close (fun _ => pure ()) (S.extracted β A)
/-- Lists each extracted key for its public key and for its value. -/
def comR (β : PMF B) (A : S.Owner Y B) : ComAdv W K (Option X) V :=
  show Prog _ _ _ from (List.flatMap fun u => u.2.2.elim [] fun f => [((none, f.2.2), f.1), ((some u.1.x, u.1.v), f.1)]) <$>
    S.inside true (S.extracted β A)
/-- The first extracted path from an unlisted key. -/
def strayR (β : PMF B) (A : S.Owner Y B) : Prog W.Z W.R (Option (S.T.Ring × S.T.Path × V)) :=
  (·.findSome? fun u => u.2.2.bind fun f => if f.2.2 ∉ S.T.keys u.1.ring then some (u.1.ring, f.2.1, f.2.2) else none) <$>
    closeWorld (fun _ => pure ()) (S.inside true (S.extracted β A))
/-- The first two extracted keys that differ and have one public key. -/
def collR (β : PMF B) (A : S.Owner Y B) : Prog W.Z W.R (Option (Option X × K × K)) :=
  (fun l => let f := l.filterMap (·.2.2)
    (f.product f).findSome? fun g => if g.1.1 ≠ g.2.1 ∧ g.1.2.2 = g.2.2.2 then some (none, g.1.1, g.2.1) else none) <$>
    closeWorld (fun _ => pure ()) (S.inside true (S.extracted β A))
/-- The key of the trial game for a presented pair: its label, or the value itself if it has none. -/
def trialKey (s : Seen W K (Option X) V) (p : Option X × V) : K ⊕ V := ((s.2 p).bind id).elim (.inr p.2) .inl
/-- The player answers the public oracles from its own draw `ω`, and each call of `H′` by one try. -/
def playerHost (L : Labeller S.F) (ω : W.Ω) : (c : Act W.Z S.Z X V) → Seen W K (Option X) V →
    Prog (Move (K ⊕ V) X V ⊕ S.Z) (Two (Move.Reply Y B) S.RZ) (Act.Reply S Y B c × Seen W K (Option X) V)
  | .world z, s => pure (W.g ω z, z :: s.1, s.2)
  | .hash z, s => (·, s) <$> call (R := Two (Move.Reply (T := K ⊕ V) (X := X) (V := V) Y B) S.RZ) (.inr z)
  | .out x v, s => let s' := L.present ω (some x, v) s
    (·, s') <$> call (R := Two (Move.Reply Y B) S.RZ) (.inl (.try (trialKey s' (some x, v)) x))
  | .show pk, s => let s' := L.present ω (none, pk) s
    (·, s') <$> call (R := Two (Move.Reply (X := X) Y B) S.RZ) (.inl (.show (trialKey s' (none, pk)) pk))
  | .coin, s => (·, s) <$> call (R := Two (Move.Reply (T := K ⊕ V) (X := X) (V := V) Y B) S.RZ) (.inl .coin)
def player (L : Labeller S.F) (A : S.Owner Y B) : Player (K ⊕ V) X V Y B (List (Output X V Y)) := do
  let ω ← sample W.μ
  aside S.ν ((fun r => S.outputs r.1) <$> (S.accepted A).serve (S.playerHost L ω) ([], fun _ => none))
end Scheme

/-- **Theorem 1, part 1,** against the true output: the error is ε_ext, with the chance of a stray path, plus ε_com. -/
def Unique : Prop := ∀ (W : Ideal.World) (K X M V Y B : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (β : PMF B)
    (L : Labeller S.F) (A : S.Owner Y B),
  S.wrong β L A ≤ S.Γ.simExt S.env (S.extR β A) + stray S.T (S.strayR β A) + com L (S.comR β A)
/-- **Part 1, by count:** c keys give at most c values on an input, across all rings and messages, from collision resistance. -/
def Few : Prop := ∀ (W : Ideal.World) (K X M V Y B : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (β : PMF B)
    (A : S.Owner Y B),
  S.surplus β A ≤ S.Γ.simExt S.env (S.extR β A) + stray S.T (S.strayR β A) + coll S.F (S.collR β A)
/-- **Part 2:** an owner does no better than the named player of the trial game, who makes one try for each call of `H′`
by the owner or the verifier. -/
def Unbiased : Prop := ∀ (W : Ideal.World) (K X M V Y B : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (β : PMF B)
    (L : Labeller S.F) (Φ : Goal X V Y B) (A : S.Owner Y B),
  S.reaches β Φ A ≤ trial β Φ (S.player L A) + S.Γ.simExt S.env (S.extR β A) + stray S.T (S.strayR β A) + com L (S.comR β A) ∧
  ∀ q n, A.Calls (· matches .out ..) q → Leaves (·.length ≤ n) A → (S.player L A).Calls (· matches .try ..) (q + n)

end Vrf.Ring
