import Vrf.Core.Statement.Pins
/-! # Programs that pin the games: rings, committees and hard problems -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Matrix
variable {K X Y : Type}

/-! ## Rings -/
/-- A ring with the verdicts `v`. -/
@[reducible] def ringTable {P : Type} (v : List K → X → P → Option Y) (k : K) (p : P) : Ring Empty Nothing :=
  { PK := K, SK := Unit, In := X, Msg := Unit, Out := Y, Proof := P, Aux := Unit, Leak := Unit, keygen := pure (k, ()),
    eval := fun _ _ => pure none, prove := fun _ _ _ _ _ => pure (some p, ()), verify := fun l x _ p => pure (v l x p) }
def AnyRing : Prop := ∀ (K X Y P : Type) (v : List K → X → P → Option Y) k p (l : List (ringTable v k p).Claim), let S := ringTable v k p
  (∀ t, Sure (S.wrong .closed (truth t) fun _ => pure l)
    (∃ c ∈ l, ∃ y, v c.1 c.2.1 c.2.2.2 = some y ∧ ∀ k ∈ c.1, t k c.2.1 ≠ some y)) ∧
  Sure (S.exceeds .closed fun _ => pure l) ((∃ x, ∀ c ∈ l, c.2.1 = x) ∧
    {k | ∃ c ∈ l, k ∈ c.1}.ncard < {y | ∃ c ∈ l, v c.1 c.2.1 c.2.2.2 = some y}.ncard) ∧
  ∀ T, ∀ c ∈ l, Sure (S.hits .closed T fun _ => pure c) (∃ y ∈ T c.2.1, v c.1 c.2.1 c.2.2.2 = some y)
/-- All members have the key 1. Output and proof are the input, with a gap at 7, each proof but 0 is accepted,
and the prover may be told to refuse. -/
@[reducible] def circle : Ring Empty Nothing :=
  { PK := ℕ, SK := Unit, In := ℕ, Msg := ℕ, Out := ℕ, Proof := ℕ, Aux := Bool, Leak := Unit, keygen := pure (1, ()),
    eval := fun _ x => pure (if x = 7 then none else some x), prove := fun _ _ x _ a => pure (if a then none else some x, ()),
    verify := fun _ _ _ p => pure (if p = 0 then none else some p) }
def Members : Prop :=
  let w {α : Type} c (win : (circle.system 2 c).Goal α) (l : List (circle.Act 2)) g :=
    (circle.system 2 c).chance .closed win (asks _ (l.map .act) g)
  (let p c l i := w c (System.predicts _ 1) l [((i, 3), 3)];
    p true [.prove 0 [1] 3 5 false] 0 = 0 ∧ p true [.prove 0 [1] 3 5 false] 1 = 1 ∧ p true [.prove 0 [2] 3 5 false] 0 = 1 ∧
    p true [.prove 0 [1] 3 5 true] 0 = 1 ∧ p true [.corrupt 0] 0 = 0 ∧ p false [.corrupt 0] 0 = 1) ∧
  (let gaps := w true circle.gaps [];
    gaps (0, [2, 1], 3, 5, false) = 0 ∧ gaps (0, [2, 1], 3, 5, true) = 1 ∧ gaps (0, [2], 3, 5, true) = 0 ∧ gaps (0, [1], 0, 5, false) = 1 ∧
    gaps (0, [1], 7, 5, true) = 1) ∧
  (let forges := w true circle.forges;
    forges [] ([1], 3, 5, 3) = 1 ∧ forges [] ([1], 3, 5, 0) = 0 ∧ forges [] ([1, 2], 3, 5, 3) = 0 ∧ forges [.corrupt 1] ([1], 3, 5, 3) = 0 ∧
    forges [.prove 1 [1] 3 5 false] ([1], 3, 5, 4) = 0 ∧ forges [.prove 1 [1] 3 6 false] ([1], 3, 5, 3) = 1 ∧
    forges [.prove 1 [1] 4 5 false] ([1], 3, 5, 3) = 1 ∧ forges [.prove 1 [1, 1] 3 5 false] ([1], 3, 5, 3) = 1) ∧
  let frames := w true circle.frames;
  frames [] (0, 3, [2], 3, 5, 3) = 1 ∧ frames [] (0, 3, [2], 3, 5, 4) = 0 ∧ frames [.corrupt 0] (0, 3, [1], 3, 5, 3) = 0 ∧
    frames [.corrupt 1] (0, 3, [1], 3, 5, 3) = 1 ∧ frames [.prove 0 [1] 3 5 false] (0, 3, [1], 3, 5, 3) = 0 ∧
    frames [.prove 0 [1] 3 6 false] (0, 3, [1], 3, 5, 3) = 1 ∧ frames [.prove 0 [1] 4 5 false] (0, 3, [1], 4, 5, 3) = 1 ∧
    frames [] (0, 7, [1], 7, 5, 0) = 0
/-- The key is a public bit, the output is constant, and the proof shows the prover's key if `names` holds. -/
@[reducible] def badge (names : Bool) : Ring Empty Nothing :=
  { PK := Bool, SK := Bool, In := Unit, Msg := Unit, Out := Unit, Proof := Bool, Aux := Unit, Leak := Unit,
    keygen := (fun k => (k, k)) <$> sample bit, eval := fun _ _ => pure (some ()),
    prove := fun k _ _ _ _ => pure (some (names && k), ()), verify := fun _ _ _ _ => pure (some ()) }
/-- Has member `i` prove in the ring of both members, and says yes if the keys differ and the proof is the key of member 0. -/
def who (b : Bool) (i : Fin 2) : ((badge b).system 2 false).Player Prop := fun k =>
  (fun r => k 0 ≠ k 1 ∧ r = some (some (k 0), ())) <$> req ((badge b).system 2 false) (.act (.prove i [k 0, k 1] () () ()))
@[reducible] def faceless : (badge false).Blind 2 :=
  ⟨Unit, Empty, Nothing, fun _ => .pure (), (·, ()) <$> each 2 fun _ => sample bit, fun x => x.elim, fun _ _ _ _ _ _ => pure ((false, ()), ())⟩
/-- No simulator hides who proves if proofs name the prover, and one does for each attacker if they do not. -/
def Anonymous : Prop := (∀ M : (badge true).Blind 2, 1 / 2 ≤ M.delta .closed (.pure ()) (who true 0) + M.delta .closed (.pure ()) (who true 1)) ∧
  ∀ A, faceless.delta .closed (.pure ()) A = 0
/-- A simulator whose proof is the output with its count of proofs. -/
@[reducible] def echoes : (ringTable (Y := Bool) (fun (_ : List Unit) (_ : Bool) (p : Bool × ℕ) => some p.1) () (true, 0)).Blind 2 :=
  ⟨ℕ, Empty, Nothing, fun _ => .pure (), pure (fun _ => (), 0), fun x => x.elim, fun _ _ _ _ y t => pure (((y, t), ()), t + 1)⟩
/-- In the ideal game a member is a random function, which proofs read, and δ counts in both directions. -/
def Functions : Prop := let w A := Env.closed.Pr ((echoes.game bit).run A ()); let S := Ring.system _ 2 false
  (∀ i j x y, w (fun _ => do pure ((← req S (.output (i, x))) = (← req S (.output (j, y))))) = if (i, x) = (j, y) then 1 else 1 / 2) ∧
  w (fun _ => do
    let p ← req S (.act (.prove 0 [()] true () ())); let p' ← req S (.act (.prove 0 [()] true () ())); let y ← req S (.output (0, true))
    let q ← req S (.act (.prove 0 [] true () ())); let k ← req S (.act (.corrupt 0))
    pure (p = some (y.map (·, 0), ()) ∧ p' = some (y.map (·, 1), ()) ∧ q = none ∧ k = none)) = 1 ∧
  echoes.delta .closed bit (fun _ => (· ≠ none) <$> req S (.output (0, true))) = 1

/-! ## Attackers that call oracles and draw -/
/-- Under any key, each program wins as often as its output wins at the tables above. -/
def AnyProgram : Prop := ∀ (Q K X P Y Z : Type) (R : Q → Type) (E : Env Q R) (v : K → X → P → Option Y) (u : List K → X → P → Option Y) k p,
  let S : Verifier Q R := ⟨K, X, Y, P, fun k x p => pure (v k x p)⟩; let S₀ := byTable v; let T₀ := ringTable u k p
  let T : Ring Q R := { T₀ with
    keygen := pure (k, ()), eval := fun _ _ => pure none, prove := fun _ _ _ _ _ => pure (some p, ()), verify := fun l x _ p => pure (u l x p) }
  let same {α : Type} (g : (Unit → Prog Q R α) → ℝ) (g₀ : (Unit → Closed α) → ℝ) := ∀ A, g A = E.Pr ((fun a => g₀ (fun _ => pure a) = 1) <$> A ())
  (∀ t, same (S.wrong E ⟨fun k x => pure (t k x), fun _ _ => trivial⟩) (S₀.wrong .closed (truth t)) ∧
    same (T.wrong E ⟨fun k x => pure (t k x), fun _ _ => trivial⟩) (T₀.wrong .closed (truth t))) ∧
  same (S.forks E) (S₀.forks .closed) ∧ same (S.collides E) (S₀.collides .closed) ∧ (∀ W, same (S.hits E W) (S₀.hits .closed W)) ∧
  (∀ w, same (S.displays E w) (S₀.displays .closed w)) ∧ same (T.exceeds E) (T₀.exceeds .closed) ∧
  (∀ W, same (T.hits E W) (T₀.hits .closed W)) ∧ ∀ list : Y → Finset Z, same (S.splits E list) (S₀.splits .closed list) ∧
    ∀ m, same (S.escapes E list ⟨fun k x => pure (m k x), fun _ _ => trivial⟩) (S₀.escapes .closed list (menu v m))
/-- In the games with honest parties, oracle calls and draws pass as they are and leave no trace. -/
def Passes : Prop := ∀ (Q α : Type) (R : Q → Type) (p : Prog Q R α) (b : Prog Q R Prop),
  (∀ (S : System Q R), (∀ win, (S.game win).run (fun _ => left p) () = do let y ← S.start; win (← p) (y.1, y.2, [])) ∧
    S.bare.run (fun _ => left b) () = (do let _ ← S.start; b) ∧ ∀ μ r, (S.test μ r).run (fun _ => left b) () = do let _ ← S.start; b) ∧
  (∀ (T : Tag Q R) win, (T.judged win).run (fun _ => (fun _ => ()) <$> left p) () = do let _ ← p; win ([], [])) ∧
  ∀ (S : Verifier Q R) m N χ last f (w : α → (Fin m → S.In) → α → Fin m → Option S.Proof),
    (S.late (N := N) χ last).run (fun _ => do let a ← left p; let x ← right (call f); w a x <$> left p) () = do
      let a ← p; let x ← sample χ; let a' ← p
      if Function.Injective fun i => (f.1 i, x i) then last (f, x) (w a x a') else pure False

/-! ## Committees -/
/-- Three members with no key. A message sets a member's key, and a use of the tools sets the board. A vote is the input, refused at 0,
and it is valid unless it equals the board. Two votes combine to the input, and each proof but 0 is accepted as its own output.
The message 12 and a vote on 6 set the board, a vote on 11 drops the key, votes on 4 combine to 9, and none combine at the board 13. -/
@[reducible] def panel : Threshold Empty Nothing 3 :=
  { PK := ℕ, In := ℕ, Out := ℕ, Proof := ℕ, Pub := ℕ, St := Option ℕ, World := ℕ, Vote := ℕ, Msg := ℕ, Leak := Unit,
    verify := fun _ _ p => pure (if p = 0 then none else some p), setup := pure (fun _ => none, 0), board := id,
    step := fun _ _ w m => pure (w, some m, if m = 12 then 12 else w), use := fun c _ m => pure (c.ncard, m), key := id,
    vote := fun s w x => pure ((if x = 0 then none else some x, ()), if x = 11 then none else s, if x = 6 then 6 else w),
    valid := fun b _ _ _ v => pure (v != b),
    combine := fun b _ x v => pure (if 2 ≤ {i | v i ≠ none}.ncard ∧ b ≠ 13 then some (if x = 4 then 9 else x) else none) }
/-- The true output is the input, with a gap at 7, and at 14 it falls with each act after the first. A vote on 2 shows the input 1. -/
abbrev rules (quorum : Set (Fin 3) → Set (Fin 3) → Prop) (may : List panel.Act → Fin 3 → Prop) : panel.Rules :=
  ⟨fun s _ x => pure (if x = 7 then none else some (if x = 14 then x + 1 - s.acts.length else x)), quorum, fun x y => x = 2 ∧ y = 1, may⟩
open Threshold in
/-- Quorums, held keys and the budgets of corruption. -/
def Quorums : Prop :=
  let w q m (l : List panel.Act) x := let S := system (rules q m); S.chance .closed (S.predicts 1) (asks S (l.map .act) [((5, x), x)])
  let s : panel.Act := .send 0 5
  (let w := w (atLeast 2) (adaptive 1);
    w [s] 3 = 1 ∧ w [] 3 = 0 ∧ w [.send 0 6] 3 = 0 ∧ w [s, .corrupt 0] 3 = 0 ∧ w [s, .vote 0 3] 3 = 1 ∧ w [s, .vote 0 3, .vote 0 3] 3 = 1 ∧
    w [s, .vote 0 3, .vote 1 3] 3 = 0 ∧ w [s, .vote 0 3, .vote 1 4] 3 = 1 ∧ w [s, .vote 0 2, .vote 1 1] 1 = 0 ∧
    w [s, .vote 0 0, .vote 1 0] 0 = 1 ∧ w [s, .vote 0 3, .corrupt 1] 3 = 0 ∧ w [s, .vote 1 3, .corrupt 1] 3 = 1 ∧
    w [s, .corrupt 1, .corrupt 2] 3 = 1 ∧ w [s, .vote 0 11] 3 = 0 ∧ w [s] 14 = 1 ∧ w [s, s] 14 = 0) ∧ w (atLeast 2) (adaptive 2) [s, .corrupt 1, .corrupt 2] 3 = 0 ∧
  (let w := w (atLeast 1) (static {1, 2});
    w [.corrupt 1, s] 3 = 0 ∧ w [s, .corrupt 1] 3 = 1 ∧ w [.corrupt 0, s] 3 = 1 ∧ w [.use 1, .corrupt 1, s] 3 = 1 ∧
    w [.vote 0 4, .corrupt 1, s] 3 = 1) ∧
  w (atLeast 2) (static {1, 2}) [.corrupt 1, .corrupt 2, s] 3 = 0 ∧
  let w := w (honestAtLeast 1) (adaptive 1);
  w [s, .corrupt 1] 3 = 1 ∧ w [s, .corrupt 1, .vote 1 3] 3 = 1 ∧ w [s, .corrupt 1, .vote 2 3] 3 = 0 ∧ w [s, .vote 1 3, .corrupt 1] 3 = 0
open Threshold in
def Committee : Prop :=
  let ρ := rules (atLeast 2) (adaptive 1); let s : panel.Act := .send 0 5
  let w {α : Type} (win : (system ρ).Goal α) (l : List panel.Act) g := (system ρ).chance .closed win (asks _ (l.map .act) g)
  (let u := w (unkeyed ρ fun l _ => l ≠ []);
    u [s] 1 = 1 ∧ u [s] 0 = 0 ∧ u [] 1 = 0 ∧ u [.corrupt 1] 1 = 0) ∧
  (let d l := w (differs ρ) l ();
    d [s, .send 1 6] = 1 ∧ d [s, .send 1 5] = 0 ∧ d [s] = 0 ∧ d [s, .send 1 6, .corrupt 1] = 0) ∧
  (let m := w (mutes ρ fun _ g => g.2 ≠ 8);
    m [s] (0, 3) = 0 ∧ m [s] (0, 0) = 1 ∧ m [s, .use 3] (0, 3) = 1 ∧ m [s, .use 8] (0, 8) = 0 ∧ m [s] (1, 0) = 0 ∧ m [s, .corrupt 0] (0, 0) = 0 ∧
    m [s] (0, 6) = 1) ∧
  (let t n := w (stalls ρ (n ≤ ·.ncard));
    t 2 [s] (5, 3, ![some 3, some 3, none]) = 0 ∧ t 1 [s] (5, 3, ![some 3, none, none]) = 1 ∧ t 2 [s] (5, 3, ![some 3, none, none]) = 0 ∧
    t 1 [s] (5, 3, ![some 0, none, none]) = 0 ∧ t 1 [s] (6, 3, ![some 3, none, none]) = 0 ∧ t 2 [s] (5, 0, ![some 3, some 3, none]) = 1 ∧
    t 2 [s] (5, 4, ![some 3, some 3, none]) = 1 ∧ t 1 [s] (5, 7, ![some 3, none, none]) = 1 ∧ t 2 [s, .use 13] (5, 3, ![some 3, some 3, none]) = 1 ∧
    t 1 [s, .use 3] (5, 3, ![some 3, none, none]) = 0) ∧
  (let l := w (lies ρ);
    l [s] (5, 3, 4) = 1 ∧ l [s] (5, 3, 3) = 0 ∧ l [s] (5, 3, 0) = 0 ∧ l [s] (6, 3, 4) = 0 ∧ l [s, .corrupt 0] (5, 3, 4) = 0) ∧
  (let p := w (parts ρ);
    p [s] ((5, 3, 3), 4) = 1 ∧ p [s] ((5, 3, 4), 4) = 0 ∧ p [s] ((5, 3, 4), 0) = 0 ∧ p [s] ((5, 3, 0), 4) = 0 ∧ p [s] ((6, 3, 3), 4) = 0) ∧
  let S := system ρ; S.real .closed (fun b => do
    let k ← req S (.act (.corrupt 1)); let a ← req S (.act (.use 7)); let c ← req S (.act s); let k' ← req S (.act (.corrupt 0))
    let _ ← req S (.act (.vote 2 6)); let d ← req S (.act (.send 2 12)); let e ← req S (.act s)
    pure (b = 0 ∧ k = some none ∧ a = 1 ∧ c = 7 ∧ k' = none ∧ d = 6 ∧ e = 12)) = 1

/-! ## Hard problems -/
/-- With no secret and no noise a sample is 0, and noise or a secret shows in it. The zero vector solves no SIS. A solver of
one-wayness may give any preimage. A permutation that is the identity is told from a uniform one. -/
def Problems : Prop :=
  let F := ZMod 2; let zero : Matrix (Fin 1) (Fin 1) F × (Fin 1 → F) → Closed Prop := fun a => pure (a.2 = 0)
  mlwe .closed (.pure 0) (.pure 0) zero = 1 / 2 ∧ mlwe .closed (.pure 0) (.pure 1) zero = -(1 / 2) ∧
  mlwe .closed (.pure 1) (.pure 0) (fun a : Matrix (Fin 1) (Fin 1) F × _ => pure (a.2 = a.1 *ᵥ 1)) = 1 / 2 ∧
  (∀ x : Fin 1 → F, Sure (msis .closed (fun _ (_ : Fin 1 → F) => True) fun _ => pure x) (x ≠ 0)) ∧
  msis .closed (fun _ (y : Fin 1 → F) => y = 0) (fun _ => pure (1 : Fin 1 → F)) = 1 / 2 ∧
  msis .closed (fun x (_ : Fin 1 → F) => x = 1) (fun _ => pure (1 : Fin 1 → F)) = 1 ∧
  prp (K := Unit) .closed (fun _ (x : Bool) => pure x) ((· = true) <$> right (call true)) = 1 / 2 ∧
  oneWay .closed (pure ()) (fun _ _ => pure ()) bit (fun _ _ => pure true) = 1 ∧
  oneWay .closed (pure ()) (fun _ s => pure s) bit (fun _ _ => pure true) = 1 / 2 ∧
  oneWay .closed (pure ()) (fun _ s => pure s) bit (fun _ t => pure t) = 1
end Vrf.Core.Pins
