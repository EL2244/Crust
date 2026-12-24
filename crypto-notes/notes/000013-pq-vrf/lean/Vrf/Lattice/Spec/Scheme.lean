import Vrf.Lattice.Spec.Walk
import Vrf.Core.Statement.Scheme
/-! # SPEC.md sections 3, 4, 6 and 7: the algorithms, as programs that call the hash

One call returns the first `P.stream` bytes of the hash's output on a whole string. -/
noncomputable section
namespace Vrf.Lattice
open Classical Common
variable (P : Params)

/-- A program that calls the hash. -/
abbrev Hashing := Prog Bytes fun _ => P.Stream
def xof (tag : Fin 256) (data : Bytes) : Hashing P P.Stream := call (xofIn P tag data)
def hash (pk : Bytes) (x : Input) (tag : Fin 256) (data : Bytes) : Hashing P P.Stream := call (hashIn P pk x tag data)
def shared : Hashing P (Shared P) := Shared.draw P <$> each 6 fun i => xof P 0 [Fin.ofNat 256 (i.val + 1)]
abbrev Seed := Fin 32 → Fin 256
/-- The seed with all that KeyGen derives from it. -/
structure SecretKey where
  (seed : Seed) (S : Secrets P) (repeats : List Bool) (K : Head P) (K7 : Binding P) (pk : Bytes)
def expandSeed (seed : Seed) : Hashing P (SecretKey P) := do
  let s ← xof P 1 (List.ofFn seed); let S := Secrets.draw P s
  let K := Head.make (← shared P) S
  let K7 := Binding.make (.draw _ _ _ P.q (← xof P 2 K.bytes)) S
  pure ⟨seed, S, Secrets.repeats P s, K, K7, K.bytes ++ encodeT P.q K7.t⟩
def keygen : Hashing P (Bytes × SecretKey P) := do
  let k ← expandSeed P (← sample (unif Seed)); pure (k.pk, k)
def out (pk : Bytes) (x : Input) (w : Fin P.m → ℤ) : Hashing P Output := output <$> hash P pk x 2 (digits P w)
def evaluate (k : SecretKey P) (x : Input) : Hashing P Output := do
  out P k.pk x (dot P (inputVec P (← hash P k.pk x 0 [])) k.S.k)

def verify (pk : Bytes) (x : Input) (proof : Bytes) : Hashing P (Option Output) :=
  let body := proof.take P.body; let claim := proof.drop P.body
  if KeyOk P pk ∧ ClaimOk P claim then do
    let K := Head.read P (← shared P) pk
    let ((c, _, z), M) := decode P.tables K body
    if M = 0 then do
      let K7 := Binding.read P (← xof P 2 (pk.take (P.offset 6))) pk
      let b := inputVec P (← hash P pk x 0 [])
      let s ← hash P pk x 1 (firstMessage K7 b claim c (fan K (low c) z))
      if ∀ j, c j % 2 = challenge s j then some <$> out P pk x (centres P claim) else pure none
    else pure none
  else pure none

/-- Pack_P(⌊w/U⌋), in n bytes. -/
def prefixClaim (w : Fin P.m → ℤ) (n : ℕ) : Bytes := pack (P.places n) (List.ofFn fun i => (w i / P.unit n).toNat)
/-- The shortest clear claim. -/
def claimOf (w : Fin P.m → ℤ) : Option Bytes := ((List.range' 1 P.longest).map (prefixClaim P w)).find? (Clear P ·)
/-- How an attempt ends. A state that has passed the guard is shown, with its body if it has one. -/
inductive Verdict | walk | bound | guard | passed (y : State P) (body : Option Bytes)
variable {P}
def Verdict.body : Verdict P → Option Bytes | .passed _ b => b | _ => none
/-- Steps 4 to 6, on the end of the walk. They read no secret but the claim. -/
def judge (K : Head P) (K7 : Binding P) (b : Vec P.n6) (claim : Bytes) : Option (State P) → Verdict P
  | none => .walk
  | some y => if ¬ Bounded y then .bound else if ¬ Guard y K K7 b claim then .guard
      else .passed y (encode P.tables K y.1 y.2.1 y.2.2.1 y.2.2.2)
def attempt (rule : Rule) (k : SecretKey P) (x : Input) (rnd : Seed) (b : Vec P.n6) (claim : Bytes) (a : ℕ) :
    Hashing P (Verdict P) := do
  let s ← hash P k.pk x 3 (List.ofFn k.seed ++ List.ofFn rnd ++ toLE 2 a)
  let y := drawState P s
  let ch ← hash P k.pk x 1 (y.message k.K k.K7 b claim)
  pure (judge k.K k.K7 b claim (walk rule k.S (challenge ch) (fun j => coin P s (P.draws + j)) y))
/-- Makes the listed attempts until one has a body. It returns the body and all verdicts. -/
def untilBody {Q : Type} {A : Q → Type} (f : ℕ → Prog Q A (Verdict P)) : List ℕ → Prog Q A (Option Bytes × List (Verdict P))
  | [] => pure (none, [])
  | a :: l => do
    let v ← f a
    if v.body.isSome then pure (v.body, [v]) else (fun r => (r.1, v :: r.2)) <$> untilBody f l
/-- What a constant-time prover may show (section 7): the repeated draws of the key, the claim, and the verdicts. -/
abbrev Leak (P : Params) := List Bool × Option Bytes × List (Verdict P)
def prove (rule : Rule) (k : SecretKey P) (x : Input) (rnd : Seed) : Hashing P (Option Bytes × Leak P) := do
  let b := inputVec P (← hash P k.pk x 0 [])
  match claimOf P (dot P b k.S.k) with
  | none => pure (none, k.repeats, none, [])
  | some claim => do
    let r ← untilBody (attempt rule k x rnd b claim) (List.range 4096)
    pure (r.1.map (· ++ claim), k.repeats, some claim, r.2)

/-- The lattice VRF, with the rule by which the prover decides the steps of its walk. -/
@[reducible] def scheme (P : Params) (rule : Rule) : Core.Scheme Bytes fun _ => P.Stream where
  PK := Bytes
  SK := SecretKey P
  In := Input
  Out := Output
  Proof := Bytes
  Aux := Seed
  Leak := Leak P
  keygen := keygen P
  eval _ k x := some <$> evaluate P k x
  prove _ k x rnd := (·, k) <$> prove rule k x rnd
  verify := verify P
/-- The hash as a random oracle. -/
def rom (P : Params) : Env Bytes fun _ => P.Stream := .random fun _ => unif P.Stream
end Vrf.Lattice
