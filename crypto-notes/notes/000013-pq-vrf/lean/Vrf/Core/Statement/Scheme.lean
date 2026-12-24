import Common.Hops.Proof.Eval
import Vrf.Core.Statement.System
/-! # VRFs with public proofs

The games under *any key* read the verifier alone and have no honest party: the attacker makes all keys. The secret key holds the
owner's state, which a proof may change, while outputs are those of the first state. An input may be a slot with a message. `Aux`
is what a caller hands to the prover, such as random bytes, and `Leak` what a run of the prover shows beside its result. A setup
or reference string is an oracle point. -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum
variable {Q Q' J K X α Y : Type} {R : Q → Type} {R' : Q' → Type}

/-- A true output for each string offered as a key: a function of the oracles' tables, which need not be efficient. It has
this meaning where the environment holds tables (`Tabled`). -/
structure Truth (Q : Type) (R : Q → Type) (K X Y : Type) where
  (at' : K → X → Prog Q R (Option Y)) (plain : ∀ k x, NoDraw (at' k x))
/-- The same function beside further oracles, which it does not read. -/
def Truth.left (T : Truth Q R K X Y) : Truth (Q ⊕ Q') (Two R R') K X Y :=
  ⟨fun k x => Core.left (T.at' k x), fun k x => Hop.noDraw_via (T.plain k x) fun _ _ => trivial⟩
/-- The hash of the true value with key and input. -/
def Truth.hashed {V : Type} (T : Truth Q R K X V) (Y : Type) : Truth (Q ⊕ (K × X) × V) (Two R fun _ => Y) K X Y :=
  ⟨fun k x => outer Y (pure (k, x)) (T.at' k x), fun k x => Hop.noDraw_bind (T.left.plain k x) fun
    | none => trivial | some _ => fun _ => trivial⟩

/-! ## Any key -/
structure Verifier (Q : Type) (R : Q → Type) where
  (PK In Out Proof : Type) (verify : PK → In → Proof → Prog Q R (Option Out))
namespace Verifier
variable (S : Verifier Q R) (E : Env Q R)
abbrev Claim := S.PK × S.In × S.Proof
abbrev Truth := Core.Truth Q R S.PK S.In S.Out
/-- **Uniqueness:** some claim is accepted with an output other than the true one. -/
def wrong (T : S.Truth) (A : Unit → Prog Q R (List S.Claim)) : ℝ := E.Pr do
  anyOf (← A ()) fun c => do let v ← S.verify c.1 c.2.1 c.2.2; let t ← T.at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)
/-- **A fork:** two proofs for one key and input, accepted with different outputs. -/
def forks (A : Unit → Prog Q R (S.Claim × S.Proof)) : ℝ := E.Pr do
  let (c, p) ← A (); let v ← S.verify c.1 c.2.1 c.2.2; let w ← S.verify c.1 c.2.1 p
  pure (v ≠ none ∧ w ≠ none ∧ v ≠ w)
/-- **A collision:** two pairs of key and input, accepted with one output. -/
def collides (A : Unit → Prog Q R (S.Claim × S.Claim)) : ℝ := E.Pr do
  let (c, d) ← A (); let v ← S.verify c.1 c.2.1 c.2.2; let w ← S.verify d.1 d.2.1 d.2.2
  pure ((c.1, c.2.1) ≠ (d.1, d.2.1) ∧ v ≠ none ∧ v = w)
/-- **Bias by choice of key and input:** an accepted output lies in a set fixed before the oracles. -/
def hits (T : S.PK → S.In → Set S.Out) (A : Unit → Prog Q R S.Claim) : ℝ := E.Pr do
  let c ← A (); let v ← S.verify c.1 c.2.1 c.2.2; pure (∃ y ∈ v, y ∈ T c.1 c.2.1)
/-- The same for lists: the accepted claims show a wanted list of outputs. -/
def displays (want : List (S.PK × S.In × S.Out) → Prop) (A : Unit → Prog Q R (List S.Claim)) : ℝ := E.Pr do
  want <$> (← A ()).foldr (fun c w => do
    let v ← S.verify c.1 c.2.1 c.2.2; pure ((v.map (c.1, c.2.1, ·)).toList ++ (← w))) (pure [])

/-! ### Bias on late inputs
The owner fixes `m` keys and a note in `N` by one message, gets the inputs, and proves or withholds each output. -/
variable (m : ℕ) (N : Type)
abbrev Fixes : Q ⊕ (Fin m → S.PK) × N → Type := Two R fun _ => Fin m → S.In
abbrev Owner := Unit → Prog (Q ⊕ (Fin m → S.PK) × N) (S.Fixes m N) (Fin m → Option S.Proof)
abbrev Fixed := ((Fin m → S.PK) × N) × (Fin m → S.In)
variable {m N}
/-- The first message counts. `last` is called if there was one, and the pairs of key and input differ. -/
def late (χ : PMF (Fin m → S.In)) (last : S.Fixed m N → (Fin m → Option S.Proof) → Prog Q R Prop) :
    Code Unit (S.Fixes m N) (Fin m → Option S.Proof) Unit R Prop :=
  ⟨Option (S.Fixed m N), fun _ => pure ((), none), fun
    | .inl x, s => (·, s) <$> call x
    | .inr k, s => s.elim ((fun x => (x, some (k, x))) <$> sample χ) fun f => pure (f.2, s),
   fun p s => s.elim (pure False) fun f => if Function.Injective fun i => (f.1.1 i, f.2 i) then last f p else pure False⟩
variable (χ : PMF (Fin m → S.In)) (want : S.Fixed m N → (Fin m → Option S.Out) → Prop) (A : S.Owner m N)
/-- The chance that the accepted outputs are wanted. -/
def steers : ℝ := E.Pr ((S.late χ fun f p =>
  want f <$> each m fun i => (p i).elim (pure none) (S.verify (f.1.1 i) (f.2 i))).run A ())
/-- The chance that some part of a list of independent draws is wanted. **Unbiasability** bounds `steers - allowed`. -/
def allowed (μ : PMF S.Out) : ℝ := E.Pr ((S.late χ fun f _ =>
  (fun y => ∃ s : Set (Fin m), want f fun i => if i ∈ s then some (y i) else none) <$> sample (each m fun _ => μ)).run A ())
/-- The verifier with each oracle call answered by `h`. -/
@[reducible] def via (h : (x : Q) → Prog Q' R' (R x)) : Verifier Q' R' := { S with verify := fun k x p => (S.verify k x p).via h }
/-- The verifier of values, with the outer hash on the name of key and input and the value. -/
@[reducible] def hashedBy (Y : Type) (name : S.PK → S.In → Prog Q R J) : Verifier (Q ⊕ J × S.Out) (Two R fun _ => Y) :=
  { S with Out := Y, verify := fun k x p => outer Y (name k x) (S.verify k x p) }
abbrev hashed (Y : Type) := S.hashedBy Y fun k x => pure (k, x)
end Verifier

/-! ## Honest keys -/
structure Scheme (Q : Type) (R : Q → Type) extends Verifier Q R where
  (SK Aux Leak : Type) (keygen : Prog Q R (PK × SK)) (eval : PK → SK → In → Prog Q R (Option Out))
  (prove : PK → SK → In → Aux → Prog Q R ((Option Proof × Leak) × SK))
inductive UserAct (In Aux : Type) (n : ℕ) | prove (i : Fin n) (x : In) (a : Aux) | corrupt (i : Fin n)
abbrev UserAct.Ans {In Aux : Type} {n : ℕ} (Proof Leak SK : Type) : UserAct In Aux n → Type
  | .prove .. => Option Proof × Leak | .corrupt _ => Option SK
structure Crowd (In : Type) where
  (n : ℕ) (shows : In → In → Prop) (corrupt : Bool) (asked : Bool := false)
  theft : Set In → Set In := fun _ => .univ
namespace Scheme
variable (S : Scheme Q R) (E : Env Q R)
def Stateless : Prop := ∀ pk k x a, Leaves (·.2 = k) (S.prove pk k x a)
@[reducible] def via (h : (x : Q) → Prog Q' R' (R x)) : Scheme Q' R' := { S with
  toVerifier := S.toVerifier.via h, keygen := S.keygen.via h, eval := fun pk k x => (S.eval pk k x).via h,
  prove := fun pk k x a => (S.prove pk k x a).via h }
@[reducible] def hashedBy (Y : Type) (name : S.PK → S.In → Prog Q R J) : Scheme (Q ⊕ J × S.Out) (Two R fun _ => Y) := { S with
  toVerifier := S.toVerifier.hashedBy Y name, keygen := left S.keygen,
  eval := fun pk k x => outer Y (name pk x) (S.eval pk k x), prove := fun pk k x a => left (S.prove pk k x a) }
/-- **The normal form.** The outputs of `S` are *values*, and the output is `H′(pk, x, v)`. -/
abbrev hashed (Y : Type) := S.hashedBy Y fun k x => pure (k, x)

abbrev Act (n : ℕ) := UserAct S.In S.Aux n
abbrev Ans {n : ℕ} : S.Act n → Type := UserAct.Ans S.Proof S.Leak S.SK
/-- `n` honest users. A proof for `x` opens `x` and each `x'` with `shows x x'`. If `asked` holds, so does a request that gives no proof.
Corruption, if allowed, shows the present state alone, so coins that must survive it are kept there, and opens the inputs in `theft` of the
inputs proved (with `asked`, requested) before. -/
abbrev Users := Crowd S.In
/-- One user or many of a lasting VRF, whose proofs open their own input alone. -/
abbrev lasting (n : ℕ) (corrupt := false) (asked := false) : S.Users := { n, shows := fun _ _ => False, corrupt, asked }
/-- The state holds each user's first key and present key. -/
@[reducible] def system (U : S.Users) : System Q R where
  Pub := Fin U.n → S.PK
  σ := Fin U.n → S.SK × S.SK
  Entry := Fin U.n × S.In
  Out := S.Out
  Act := S.Act U.n
  Ans := S.Ans
  start := (fun k => (fun i => (k i).1, fun i => ((k i).2, (k i).2))) <$> each U.n fun _ => S.keygen
  output pk e k := S.eval (pk e.1) (k e.1).1 e.2
  act | pk, .prove i x a, k => (fun r => (r.1, Function.update k i ((k i).1, r.2))) <$> S.prove (pk i) (k i).2 x a
      | _, .corrupt i, k => pure (if U.corrupt then some (k i).2 else none, k)
  done | .prove .., r => r.1.isSome || U.asked | .corrupt _, r => r.isSome
  opens l e := (∃ l', (.corrupt e.1, true) :: l' <:+ l ∧ e.2 ∈ U.theft {x | ∃ a, (.prove e.1 x a, true) ∈ l'}) ∨
    ∃ x a, (.prove e.1 x a, true) ∈ l ∧ (x = e.2 ∨ U.shows x e.2)
/-- An honest run from the first key and the present one fails to prove the output. If `strict` is
off, only a proof that is given counts. -/
def fails (strict : Bool) (pk : S.PK) (k : S.SK × S.SK) (x : S.In) (a : S.Aux) : Prog Q R Prop := do
  let y ← S.eval pk k.1 x; let r ← S.prove pk k.2 x a
  r.1.1.elim (pure strict) fun p => (fun v => v = none ∨ v ≠ y) <$> S.verify pk x p
/-- **A gap at a fixed input,** under a new key: no proof, or a verdict other than the output. -/
def gapAt (x : S.In) (a : S.Aux) : ℝ := E.Pr do let k ← S.keygen; S.fails true k.1 (k.2, k.2) x a
variable {S} (U : S.Users)
/-- **A gap that an attacker finds,** at an input that the history allows (`due`), under a key corrupted or not. -/
def gaps (due : (S.system U).Log → Fin U.n × S.In → Prop) : (S.system U).Goal (Fin U.n × S.In × S.Aux) := fun g s =>
  (due s.2.2 (g.1, g.2.1) ∧ ·) <$> S.fails true (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2
/-- **A false proof:** the prover returns a proof that is refused, or accepted with another output. -/
def errs : (S.system U).Goal (Fin U.n × S.In × S.Aux) := fun g s => S.fails false (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2
/-- **Uniqueness under an honest key,** which the attacker may have corrupted. -/
def lies : (S.system U).Goal (Fin U.n × S.In × S.Proof) := fun g s => do
  let v ← S.verify (s.1 g.1) g.2.1 g.2.2; let y ← S.eval (s.1 g.1) (s.2.1 g.1).1 g.2.1; pure (v ≠ none ∧ v ≠ y)
/-- **Malleability:** an accepted proof that the owner did not give for this input, under an uncorrupted key, where no proof
of another input showed this one (with `asked`, no request). -/
def mauls : (S.system U).Goal (Fin U.n × S.In × S.Proof) := fun g s => do
  let v ← S.verify (s.1 g.1) g.2.1 g.2.2
  pure (v ≠ none ∧ (∀ a z, ⟨.act (.prove g.1 g.2.1 a), (some g.2.2, z)⟩ ∉ s.2.2) ∧ (.corrupt g.1, true) ∉ System.acts s.2.2 ∧
    ∀ x a, (.prove g.1 x a, true) ∈ System.acts s.2.2 → x ≠ g.2.1 → ¬ U.shows x g.2.1)
end Scheme
end Vrf.Core
