import Vrf.Core.Statement.Scheme
/-! # Threshold VRFs

Proofs are public, so the games under any key, in which all members collude, are those of `Verifier`. -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum
variable {Q : Type} {R : Q → Type}

/-- `n` members. `World` is the state of ideal tools, such as a log, links, a coin or a clock, and `board` its public part. `setup` is what
is dealt. `step` is a member's answer to a message that the attacker carries, and `use` a call of the tools by the corrupt members. `key` is
the group key that a member holds. Anyone checks votes and combines them into a proof. -/
structure Threshold (Q : Type) (R : Q → Type) (n : ℕ) extends Verifier Q R where
  (Pub St World Vote Msg Leak : Type) (setup : Prog Q R ((Fin n → St) × World)) (board : World → Pub)
  (step : Fin n → St → World → Msg → Prog Q R (Msg × St × World)) (use : Set (Fin n) → World → Msg → Prog Q R (Msg × World))
  (key : St → Option PK) (vote : St → World → In → Prog Q R ((Option Vote × Leak) × St × World))
  (valid : Pub → PK → Fin n → In → Vote → Prog Q R Bool) (combine : Pub → PK → In → (Fin n → Option Vote) → Prog Q R (Option Proof))
inductive MemberAct (Msg In : Type) (n : ℕ) | send (i : Fin n) (m : Msg) | use (m : Msg) | vote (i : Fin n) (x : In) | corrupt (i : Fin n)
abbrev MemberAct.Ans {Msg In : Type} {n : ℕ} (Vote Leak St : Type) : MemberAct Msg In n → Type
  | .send .. | .use _ => Msg | .vote .. => Option Vote × Leak | .corrupt _ => Option St
namespace Threshold
variable {n : ℕ} (T : Threshold Q R n)
abbrev Act := MemberAct T.Msg T.In n
abbrev Ans : T.Act → Type := MemberAct.Ans T.Vote T.Leak T.St
/-- The members' states, the tools, the acts so far (newest first) and the corrupt members. -/
structure State where (st : Fin n → T.St) (world : T.World) (acts : List T.Act) (bad : Set (Fin n))
/-- `truth` is the output that a key and input should have, from tables or from the state. An input is open once `quorum` holds of
the corrupt members and of those who voted on it or on an input that shows it, under whichever key. `may` says whom
the attacker may corrupt after the acts so far. -/
structure Rules where
  (truth : T.State → T.PK → T.In → Prog Q R (Option T.Out)) (quorum : (corrupt voted : Set (Fin n)) → Prop)
  (shows : T.In → T.In → Prop) (may : List T.Act → Fin n → Prop)
variable {T}
/-- Some uncorrupted member holds the key. -/
def State.Held (s : T.State) (k : T.PK) : Prop := ∃ i ∉ s.bad, T.key (s.st i) = some k
/-- The attacker gets the first board, and sees later ones through messages alone. A key has outputs while it is held. Corruption shows
the present state, and a refused one leaves no trace in the state. -/
@[reducible] def system (ρ : T.Rules) : System Q R where
  Pub := T.Pub
  σ := T.State
  Entry := T.PK × T.In
  Out := T.Out
  Act := T.Act
  Ans := T.Ans
  start := (fun y => (T.board y.2, ⟨y.1, y.2, [], ∅⟩)) <$> T.setup
  output _ e s := if s.Held e.1 then ρ.truth s e.1 e.2 else pure none
  act | _, .send i m, s => (fun r => (r.1, ⟨Function.update s.st i r.2.1, r.2.2, .send i m :: s.acts, s.bad⟩)) <$>
          T.step i (s.st i) s.world m
      | _, .use m, s => (fun r => (r.1, { s with world := r.2, acts := .use m :: s.acts })) <$> T.use s.bad s.world m
      | _, .vote i x, s => (fun r => (r.1, ⟨Function.update s.st i r.2.1, r.2.2, .vote i x :: s.acts, s.bad⟩)) <$>
          T.vote (s.st i) s.world x
      | _, .corrupt i, s => pure (if ρ.may s.acts i then
          (some (s.st i), { s with acts := .corrupt i :: s.acts, bad := insert i s.bad }) else (none, s))
  done | .send .., _ | .use _, _ => true | .vote .., r => r.1.isSome | .corrupt _, r => r.isSome
  opens l e := ρ.quorum {i | (.corrupt i, true) ∈ l} {i | ∃ x, (.vote i x, true) ∈ l ∧ (x = e.2 ∨ ρ.shows x e.2)}
/-- At least `t` members are corrupt or voted; at least `k` uncorrupted members voted. -/
def atLeast (t : ℕ) (c v : Set (Fin n)) : Prop := t ≤ (c ∪ v).ncard
def honestAtLeast (k : ℕ) (c v : Set (Fin n)) : Prop := k ≤ (v \ c).ncard
/-- Static corruption of a set fixed before the game, ahead of any other act; at most `f` adaptive
corruptions, a repeated one counted again. -/
def static (C : Finset (Fin n)) (l : List T.Act) (i : Fin n) : Prop := i ∈ C ∧ ∀ a ∈ l, ∃ j, a = .corrupt j
def adaptive (f : ℕ) (l : List T.Act) (_ : Fin n) : Prop := (l.filter fun a => ∃ i, a = .corrupt i).length < f
variable (ρ : T.Rules)
/-- **No key:** after a history that should end the setup, an uncorrupted member holds none. -/
def unkeyed (due : (system ρ).Log → Fin n → Prop) : (system ρ).Goal (Fin n) := fun i s =>
  pure (due s.2.2 i ∧ i ∉ s.2.1.bad ∧ T.key (s.2.1.st i) = none)
/-- **Disagreement:** uncorrupted members hold two keys. -/
def differs : (system ρ).Goal Unit := fun _ s => pure (∃ k k', s.2.1.Held k ∧ s.2.1.Held k' ∧ k ≠ k')
/-- **A lost vote:** an uncorrupted member that holds a key gives no vote that is valid at the board after it, where one is due. -/
def mutes (due : (system ρ).Log → Fin n × T.In → Prop) : (system ρ).Goal (Fin n × T.In) := fun g s =>
  (T.key (s.2.1.st g.1)).elim (pure False) fun k => do
    let v ← T.vote (s.2.1.st g.1) s.2.1.world g.2; let ok ← v.1.1.elim (pure false) (T.valid (T.board v.2.2) k g.1 g.2)
    pure (due s.2.2 g ∧ g.1 ∉ s.2.1.bad ∧ ¬ ok)
/-- **A stall:** under a held key, valid votes of `enough` members, corrupt or not, do not give the true output. -/
def stalls (enough : Set (Fin n) → Prop) : (system ρ).Goal (T.PK × T.In × (Fin n → Option T.Vote)) := fun g s => do
  let ok ← each n fun i => (g.2.2 i).elim (pure true) (T.valid (T.board s.2.1.world) g.1 i g.2.1)
  let v ← T.combine (T.board s.2.1.world) g.1 g.2.1 g.2.2 >>= fun p => p.elim (pure none) (T.verify g.1 g.2.1)
  let y ← ρ.truth s.2.1 g.1 g.2.1
  pure (s.2.1.Held g.1 ∧ (∀ i, ok i) ∧ enough {i | g.2.2 i ≠ none} ∧ (v = none ∨ v ≠ y))
/-- **Uniqueness beside honest members:** under a held key, a proof is accepted with another output than the true one. -/
def lies : (system ρ).Goal T.Claim := fun g s => do
  let v ← T.verify g.1 g.2.1 g.2.2; let y ← ρ.truth s.2.1 g.1 g.2.1; pure (s.2.1.Held g.1 ∧ v ≠ none ∧ v ≠ y)
/-- The same as a fork. -/
def parts : (system ρ).Goal (T.Claim × T.Proof) := fun g s => do
  let v ← T.verify g.1.1 g.1.2.1 g.1.2.2; let w ← T.verify g.1.1 g.1.2.1 g.2
  pure (s.2.1.Held g.1.1 ∧ v ≠ none ∧ w ≠ none ∧ v ≠ w)
end Threshold
end Vrf.Core
