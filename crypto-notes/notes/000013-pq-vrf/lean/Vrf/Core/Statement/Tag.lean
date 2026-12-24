import Vrf.Core.Statement.Scheme
/-! # Designated verifiers

A verifier opens a *link* to a key by a request, the owner replies, and the verifier checks the reply and keeps a secret.
The owner sees every verdict, whether the link is still live, and what the verifier's run leaks (`Told`). A refused reply closes the
link. What a verifier does after a refused proof is part of its code, and the state `none` is a closed link. -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum
variable {Q : Type} {R : Q → Type}

/-- `Wait` is the verifier's state before the reply and `VK` after it. `Link` is what the owner keeps of a link. -/
structure Tag (Q : Type) (R : Q → Type) where
  (PK SK In Out Proof Aux Leak Told Req Rep Wait VK Link : Type) (keygen : Prog Q R (PK × SK))
  (eval : PK → SK → In → Prog Q R (Option Out)) (request : PK → Prog Q R (Req × Wait))
  (reply : SK → Req → Prog Q R ((Option (Rep × Link) × Leak) × SK)) (check : Wait → Rep → Prog Q R (Option VK × Told))
  (prove : SK → Link → In → Aux → Prog Q R ((Option Proof × Leak) × SK × Link))
  (verify : VK → In → Proof → Prog Q R ((Option Out × Told) × Option VK))
inductive LinkAct (Req In Aux : Type) (n : ℕ) | reply (i : Fin n) (r : Req) | prove (i : Fin n) (link : ℕ) (x : In) (a : Aux)
abbrev LinkAct.Ans {Req In Aux : Type} {n : ℕ} (Rep Proof Leak : Type) : LinkAct Req In Aux n → Type
  | .reply .. => Option Rep × Leak | .prove .. => Option (Option Proof × Leak)
inductive LinkMove (PK Rep In Proof : Type) | «open» (k : PK) | reply (link : ℕ) (r : Rep) | claim (link : ℕ) (x : In) (p : Proof)
abbrev LinkMove.Reply {PK Rep In Proof : Type} (Req Out Told : Type) : LinkMove PK Rep In Proof → Type
  | .open _ => Req | .reply .. => Option (Bool × Told) | .claim .. => Option ((Option Out × Told) × Bool)
inductive LinkSide (Wait VK : Type) | waiting (w : Wait) | live (v : VK) | closed
namespace Tag
variable (T : Tag Q R) (E : Env Q R)
/-- The normal form: the outputs of `T` are values. -/
@[reducible] def hashed (Y : Type) : Tag (Q ⊕ (T.PK × T.In) × T.Out) (Two R fun _ => Y) := { T with
  Out := Y, Wait := T.PK × T.Wait, VK := T.PK × T.VK, keygen := left T.keygen,
  eval := fun pk k x => outer Y (pure (pk, x)) (T.eval pk k x), request := fun k => (fun r => (r.1, k, r.2)) <$> left (T.request k),
  reply := fun k r => left (T.reply k r), check := fun w r => (fun v => (v.1.map (w.1, ·), v.2)) <$> left (T.check w.2 r),
  prove := fun k l x a => left (T.prove k l x a), verify := fun v x p => do
    let z ← left (T.verify v.2 x p); pure ((← outer Y (pure (v.1, x)) (pure z.1.1), z.1.2), z.2.map (v.1, ·)) }

/-! ## Honest owners, against verifiers. An owner numbers its links from 0, in the order of the replies that give one. -/
abbrev Act (n : ℕ) := LinkAct T.Req T.In T.Aux n
abbrev Ans {n : ℕ} : T.Act n → Type := LinkAct.Ans T.Rep T.Proof T.Leak
/-- The state holds each owner's first key, present key and links. Owners are not corrupted. A proof on any link opens its input. If `asked`
holds, so does a request that gives no proof, also on a link that does not exist. -/
@[reducible] def system (n : ℕ) (asked := false) : System Q R where
  Pub := Fin n → T.PK
  σ := Fin n → T.SK × T.SK × List T.Link
  Entry := Fin n × T.In
  Out := T.Out
  Act := T.Act n
  Ans := T.Ans
  start := (fun k => (fun i => (k i).1, fun i => ((k i).2, (k i).2, []))) <$> each n fun _ => T.keygen
  output pk e k := T.eval (pk e.1) (k e.1).1 e.2
  act | _, .reply i r, k => (fun y => ((y.1.1.map (·.1), y.1.2),
          Function.update k i ((k i).1, y.2, (k i).2.2 ++ (y.1.1.map (·.2)).toList))) <$> T.reply (k i).2.1 r
      | _, .prove i j x a, k => (k i).2.2[j]?.elim (pure (none, k)) fun l =>
          (fun y => (some y.1, Function.update k i ((k i).1, y.2.1, (k i).2.2.set j y.2.2))) <$> T.prove (k i).2.1 l x a
  done | .reply .., r => r.1.isSome | .prove .., r => (r.bind (·.1)).isSome || asked
  opens l e := ∃ j a, (.prove e.1 j e.2 a, true) ∈ l

/-! ## Honest verifiers, against owners -/
abbrev Move := LinkMove T.PK T.Rep T.In T.Proof
abbrev Move.Reply : T.Move → Type := LinkMove.Reply T.Req T.Out T.Told
abbrev Side := LinkSide T.Wait T.VK
/-- The links with their keys, and the accepted outputs. -/
abbrev Desk := List (T.PK × T.Side) × List (T.PK × T.In × T.Out)
/-- A link takes one reply. A move that does not fit a link's state is refused and changes nothing. -/
def desk : (c : Q ⊕ T.Move) → T.Desk → Prog Q R (Two R (Move.Reply T) c × T.Desk)
  | .inl x, s => (·, s) <$> call x
  | .inr (.open k), s => (fun r => (r.1, s.1 ++ [(k, .waiting r.2)], s.2)) <$> T.request k
  | .inr (.reply j r), s => match s.1[j]? with
    | some (k, .waiting w) => (fun v => (some (v.1.isSome, v.2), s.1.set j (k, v.1.elim .closed .live), s.2)) <$> T.check w r
    | _ => pure (none, s)
  | .inr (.claim j x p), s => match s.1[j]? with
    | some (k, .live v) =>
      (fun y => (some (y.1, y.2.isSome), s.1.set j (k, y.2.elim .closed .live), (y.1.1.map (k, x, ·)).toList ++ s.2)) <$>
        T.verify v x p
    | _ => pure (none, s)
abbrev Owner := Unit → Prog (Q ⊕ T.Move) (Two R (Move.Reply T)) Unit
def judged (win : T.Desk → Prog Q R Prop) : Code Unit (Two R (Move.Reply T)) Unit Unit R Prop :=
  ⟨T.Desk, fun _ => pure ((), [], []), T.desk, fun _ => win⟩
/-- **A fork:** two outputs accepted for one key and input, on one link or two. -/
def forks (A : T.Owner) : ℝ :=
  E.Pr ((T.judged fun s => pure (∃ k x y y', (k, x, y) ∈ s.2 ∧ (k, x, y') ∈ s.2 ∧ y ≠ y')).run A ())
/-- **Uniqueness** against a true output. -/
def wrong (truth : Truth Q R T.PK T.In T.Out) (A : T.Owner) : ℝ :=
  E.Pr ((T.judged fun s => anyOf s.2 fun c => (· ≠ some c.2.2) <$> truth.at' c.1 c.2.1).run A ())
/-- **Bias:** an accepted output lies in a set fixed before the oracles. -/
def hits (W : T.PK → T.In → Set T.Out) (A : T.Owner) : ℝ :=
  E.Pr ((T.judged fun s => pure (∃ c ∈ s.2, c.2.2 ∈ W c.1 c.2.1)).run A ())
/-- **A gap** on the first link of a new key, at inputs `xs` fixed before the oracles, in turn: some step fails, the link is closed
before an input, or a verdict is not the output. -/
def gapAt (xs : List (T.In × T.Aux)) : ℝ := E.Pr do
  let k ← T.keygen; let r ← T.request k.1; let y ← T.reply k.2 r.1
  y.1.1.elim (pure True) fun l => do
    (← T.check r.2 l.1).1.elim (pure True) fun v =>
      xs.foldr (fun x (w : T.SK × T.Link → Option T.VK → Prog Q R Prop) s v => v.elim (pure True) fun v => do
        let o ← T.eval k.1 k.2 x.1; let p ← T.prove s.1 s.2 x.1 x.2
        p.1.1.elim (pure True) fun π => do
          let z ← T.verify v x.1 π
          if o = none ∨ z.1.1 ≠ o then pure True else w p.2 z.2) (fun _ _ => pure False) (y.2, l.2) (some v)
end Tag
end Vrf.Core
