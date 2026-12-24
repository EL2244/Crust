import Vrf.Symmetric.Statement.Secrecy
import Vrf.Vole.Statement.QuantumHide
import Vrf.Qrom.Statement.Normal
import Vrf.Core.Statement.Reductions
/-! # Secrecy of a frame against quantum queries

A simulator with tests (Vole/Statement/QuantumHide.lean) turns the game on values and proofs into the telling game. The outer
hash then adds √(W ε). The code of the key reads the hashes G alone, and there is one user. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Function Vole Qrom
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type}

/-- The scheme of values whose secret key s holds the key and fixes the prover. F.core Γ is the case SK = F.Key. -/
@[reducible] def Frame.owned (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (SK : Type)
    (gen : World RG V (F.PK × SK)) (key : SK → F.Key) (prove : SK → F.St → W → Prog Z V (Option P)) : Scheme (G ⊕ Z) (Two RG V) :=
  { F.core Γ with
    SK := SK, keygen := gen, eval := fun pk s x => some <$> F.keyed.value pk (key s) x
    prove := fun pk s x _ => do
      let y ← F.keyed.value pk (key s) x; let t ← F.stmt pk x y
      pure (((← own (prove s t (← left (F.witness t (key s))))).map (y, ·), ()), s) }

/-- A frame with a proof, its simulator with tests, and a scheme that runs them. The prover's own key is uniform in C. -/
structure Told (RG : G → Type) (V : Z → Type) where
  (S : Shape) (R : Rel S.K S.Wit S.Pad) (O : Ops R Z V) (M : Faker O) (T : O.Tells M) (once : Prop) (say : R.Say)
  (C : Type) [fin : Fintype C] [ne : Nonempty C] (prover : C → R.St × R.Say → Bits S.Wit → Prog Z V (Option (Proof O)))
  (F : Frame RG V (Bits S.Wit) (Bits S.Label)) (st : F.St → R.St) (back : R.St → F.St) (good : F.Key → Prop)
  (rel : F.St → Bits S.Wit → Prop) (Γ : Nizk.System rel V (Proof O) (Bits S.Label))
  (SK : Type) (gen : World RG V (F.PK × SK)) (key : SK → F.Key) (prove : SK → F.St → Bits S.Wit → Prog Z V (Option (Proof O)))
  (join : F.Key → C → SK) (y₀ : F.Val)
attribute [instance] Told.fin Told.ne
namespace Told
variable (D : Told RG V)
abbrev scheme := D.F.owned D.Γ D.SK D.gen D.key D.prove
abbrev user := D.scheme.lasting 1 false true
abbrev values := D.scheme.system D.user
/-- The string meets the constraints, and its cut can be hidden. -/
def Fit (s : D.R.St) (w : Bits D.S.Wit) : Prop := D.R.Holds (s, D.say) w ∧ (Nonempty D.S.E → D.S.cut w ≠ 0)
structure Ok : Prop where
  back : ∀ s, D.back (D.st s) = s
  gen : D.gen.Same do let y ← D.F.keygen; let c ← sample (unif D.C); pure (y.1, D.join y.2 c)
  key : ∀ k c, D.key (D.join k c) = k
  prove : ∀ k c s w, (D.prove (D.join k c) s w).Same (D.prover c (D.st s, D.say) w)
  apart : Law.Calls Sum.isRight D.F.keygen 0 ∧ ∀ pk, Law.Calls Sum.isRight (D.F.read pk) 0
  honest : D.F.Honest D.Γ D.good
  fit : ∀ s w, D.rel s w → D.Fit (D.st s) w
  secret : ∀ w, D.Γ.secret w = D.S.cut w
/-- The simulator with tests is within ε of the prover, beside any tables on G. -/
def Hides (ν : (z : Z) → PMF (V z)) (ε : (j q d h n : ℕ) → ℝ) : Prop :=
  ∀ (E : Env G RG) (wit : Wits D.R RG) (p : Asker RG V D.R.St Unit (Proof D.O) Prop) j q d h n,
    Math.Steady E → wit.Valid → Plays j q d h n p →
    |(rom E ν).Pr (do let c ← sample (unif D.C); p.via (proving wit (D.prover c))) -
      (rom E ν).Pr ((D.T.simulate D.once p).via wit.answer)| ≤ ε j q d h n

section Hosts
variable {Q : Type} {A : Q → Type} (up : (c : G ⊕ Z) → Prog Q A (Two RG V c)) (test : Bits D.S.Label → Prog Q A (Option D.F.Key))
/-- A test that gives the key gives the witness. -/
def answer : (c : Probe G Z D.R.St (Bits D.S.Label)) → Prog Q A (c.Reply D.R RG V)
  | .other g => up (.inl g)
  | .hash z => up (.inr z)
  | .said _ => pure (some D.say)
  | .test s δ => do (← test δ).elim (pure none) fun k =>
      (fun w => if D.Fit s w ∧ D.S.cut w = δ then some w else none) <$> (left (D.F.witness (D.back s) k)).via up
abbrev Kept := List (D.R.St × Option (D.O.Kept D.M))
/-- An oracle call, and a proof for x with the value y. -/
def oracle : (c : G ⊕ Z) → D.Kept → Prog Q A (Two RG V c)
  | .inl g, _ => up (.inl g)
  | .inr z, l => (D.T.query l z).via (D.answer up test)
def proof (pk : D.F.PK) (d : D.F.D) (x : D.F.In) (y : D.F.Val) (l : D.Kept) : Prog Q A ((Option (D.F.Val × Proof D.O) × Unit) × D.Kept) := do
  let t ← (left (D.F.claim pk d x y)).via up
  (fun r => ((r.1.map (y, ·), ()), r.2)) <$> (D.T.host D.once (.prove (D.st t) ()) l).via (D.answer up test)
end Hosts
/-- **The teller** asks for values, simulates the proofs, and tests guesses at the offset. -/
def teller : Code D.values.Pub (Two (Two RG V) D.values.Reply) Prop D.F.PK (Two (Two RG V) D.F.keyed.tested.Reply) Prop :=
  let up (c : G ⊕ Z) := left (R' := D.F.keyed.tested.Reply) (call c)
  let ask (c : D.F.keyed.tested.Ask) := right (R := Two RG V) (call c)
  { σ := D.F.PK × D.F.D × D.Kept
    first pk := do pure (fun _ => pk, pk, ← left (D.F.read pk), [])
    host
      | .inl c, s => (·, s) <$> D.oracle up (ask <| .peek ·) c s.2.2
      | .inr (.output e), s => (·, s) <$> ask (.output e.2)
      | .inr (.act (.prove _ x _)), s => do
        let y ← ask (.output x)
        (fun r => (r.1, s.1, s.2.1, r.2)) <$> D.proof up (ask <| .peek ·) s.1 s.2.1 x (y.getD D.y₀) s.2.2
      | .inr (.act (.corrupt _)), s => pure (none, s)
      | .inr (.peek p), _ => p.elim
    last a _ := pure a }
/-- **The simulator** shows a public key of law ω, reads the values that proofs open, and has every test fail. -/
def sim (ω : PMF D.F.PK) : D.values.Sim :=
  let up (c : G ⊕ Z) : D.values.Reads Nothing _ := left (left (call c))
  { τ := D.F.PK × D.F.D × D.Kept, Z := Empty, V := Nothing, ν := fun _ => pure ()
    start := do let pk ← sample ω; pure (fun _ => pk, pk, ← left (left (D.F.read pk)), [])
    oracle c s := (·, s) <$> D.oracle up (fun _ => pure none) c s.2.2
    defined _ _ := pure true
    agrees | .prove .., s => pure (true, s) | .corrupt _, s => pure (false, s)
    act
      | .prove i x _, _, s => do
        let y ← right (call (R := fun _ => Option D.F.Val) (i, x))
        (fun r => (r.1, s.1, s.2.1, r.2)) <$> D.proof up (fun _ => pure none) s.1 s.2.1 x (y.getD D.y₀) s.2.2
      | .corrupt _, _, s => pure (none, s)
    keeps
      | .prove .., _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => Bool.or_true _
      | .corrupt _, _ => rfl }
/-- The chance of a key that is not good. -/
def bad (E : Env (G ⊕ Z) (Two RG V)) : ℝ := E.Pr ((¬ D.good ·.2) <$> D.F.keygen)
/-- The VRF, its user, its simulator, and the player on values that holds H′. -/
abbrev outputs (Y : Type) := (D.scheme.hashed Y).system D.user
def simulator (Y : Type) (ω : PMF D.F.PK) (η : PMF D.F.Val) : (D.outputs Y).Sim :=
  Normal.toScheme (Normal.simulator id Normal.named (D.sim ω) fun _ => η)
def reduce (μ : PMF Y) (A : (D.outputs Y).Player Prop) : D.F.keyed.tested.Player Prop :=
  D.teller.run ((Normal.toValues id Normal.named μ).run A)
end Told
section Marks
variable {M N En A Pk : Type}
/-- Calls of the proof's hashes, and of the hashes in G that o marks, by a player on values or on outputs. -/
def onZ : (G ⊕ Z) ⊕ M → Bool | .inl (.inr _) => true | _ => false
def onG (o : G → Bool) : (G ⊕ Z) ⊕ M → Bool | .inl (.inl g) => o g | _ => false
def belowOuter (o : (G ⊕ Z) ⊕ M → Bool) (f : M → Bool := fun _ => false) : ((G ⊕ Z) ⊕ N) ⊕ M → Bool
  | .inl (.inl c) => o (.inl c) | .inl (.inr _) => false | .inr m => f m
/-- Tests; requests for values; and those with the calls that o marks. -/
def tests : (G ⊕ Z) ⊕ Asks En A Pk → Bool | .inr (.peek _) => true | _ => false
def asks : (G ⊕ Z) ⊕ Asks En A Pk → Bool | .inr (.output _) => true | _ => false
def hashes (o : G → Bool) (c : (G ⊕ Z) ⊕ Asks En A Pk) : Bool := onG o c || asks c
end Marks

/-- A claim on each such frame, with finite answers, tables E on G and random hashes on Z. -/
def EachTold (C : ∀ {G Z : Type} {RG : G → Type} {V : Z → Type}, Told RG V → Env G RG → ((z : Z) → PMF (V z)) → Prop) : Prop :=
  ∀ (G Z : Type) (RG : G → Type) (V : Z → Type) [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] [∀ z, Finite (V z)] [∀ z, Nonempty (V z)]
    (D : Told RG V) E ν, D.Ok → Tabled E all → C D E ν
/-- **Values with proofs.** The player has q slots in d layers, j calls of Z in a routine, h classical ones, and n requests. -/
def Values : Prop := EachTold fun D E ν => ∀ ω η, (D.sim ω).Still (fun _ => η) 1 ∧ ∀ ε (A : D.values.Player Prop) j q d h n,
  D.Hides ν ε → (∀ k, Counted Sum.isLeft onZ j q d h (A k)) → Sends Sum.isLeft A n →
  (D.sim ω).delta (rom E ν) (fun _ => η) A ≤ ε j q d h n + D.bad (rom E ν) + D.F.keyed.telling (rom E ν) ω η (D.teller.run A)
/-- **Outputs.** No value has a chance above ρ, and H′ is called j' times in a routine and h' times classically. -/
def Outputs : Prop := EachTold fun D E ν => ∀ (Y : Type) (μ : PMF Y) ω η (ρ : ℝ), 0 ≤ ρ → Spread η ρ →
  (D.simulator Y ω η).Still (fun _ => μ) 3 ∧ ∀ ε (A : (D.outputs Y).Player Prop) j j' q d h h' n, D.Hides ν ε →
  (∀ k, Counted Sum.isLeft (belowOuter onZ) j q d h (A k)) → (∀ k, Counted Sum.isLeft Normal.onHash j' q d h' (A k)) → Sends Sum.isLeft A n →
  (D.simulator Y ω η).delta (Normal.world (rom E ν) _ μ) (fun _ => μ) A ≤
    ε j q d h n + D.bad (rom E ν) + D.F.keyed.telling (rom E ν) ω η (D.reduce μ A) + √(work (j' * q) d h' * ρ)
/-- **The teller lifts.** It makes one test for a call of Z and one request for a request. Its calls of G grow by r for the
key and w for each statement, if witnesses make no marked call. -/
def TellerLifts : Prop := EachTold fun D _ _ => ∀ (A : D.values.Player Prop) j q d h n, Sends Sum.isLeft A n →
  let B := D.teller.run A; let a := D.F.keyed.tested.mark
  (∀ pk, Law.Calls asks (B pk) n) ∧ ((∀ k, Counted Sum.isLeft onZ j q d h (A k)) → ∀ pk, Counted a tests j q d h (B pk)) ∧
  ∀ o r w, (∀ k, Counted Sum.isLeft (onG o) j q d h (A k)) → (∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) →
    (∀ pk c x y, Law.Calls o (D.F.claim pk c x y) w) → (∀ s k, Law.Calls o (D.F.witness s k) 0) →
    ∀ pk, Counted a (hashes o) j q d (r + (1 + w) * n + h) (B pk)
/-- The player that holds H′ keeps all counts. -/
def HolderLifts : Prop := EachTold fun D _ _ => ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) n, Sends Sum.isLeft A n →
  let B : D.values.Player Prop := (Normal.toValues id Normal.named μ).run A
  Sends Sum.isLeft B n ∧ ∀ o j q d h, (∀ m, o (.inr m) = false) → (∀ k, Counted Sum.isLeft (belowOuter o) j q d h (A k)) →
    ∀ k, Counted Sum.isLeft o j q d h (B k)
/-- **Pseudorandomness** is at most δ at two players, which keep the tester's counts. -/
def Tested : Prop := EachTold fun D _ _ => ∀ (Y : Type) (μ : PMF Y) (M : (D.outputs Y).Sim) E (A : (D.outputs Y).Tester),
  let B (b : Bool) := ((D.outputs Y).answers (fun _ => μ) b).run A
  |(D.outputs Y).pseudorandom E (fun _ => μ) A| ≤ M.delta E (fun _ => μ) (B true) + M.delta E (fun _ => μ) (B false) ∧
  ∀ b n, Sends Sum.isLeft A n → Sends Sum.isLeft (B b) n ∧ ∀ (o : _ → Bool) j q d h,
    (∀ k, Counted Sum.isLeft (Sum.elim o fun _ => false) j q d h (A k)) → ∀ k, Counted Sum.isLeft (Sum.elim o fun _ => false) j q d h (B b k)
end Vrf.Symmetric
