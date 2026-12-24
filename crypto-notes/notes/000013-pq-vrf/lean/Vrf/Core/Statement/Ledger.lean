import Vrf.Core.Statement
/-! # A ring scheme that meets all ring games at once

The environment is an ideal prover, with state. It draws two random functions at the start, `g` from secret keys to public keys and `f` from
secret keys and inputs to outputs, and keeps a ledger. Whoever holds a key of a ring may write that key's output in the ledger, with ring,
input and message, and a line does not say who wrote it. Rings have any length. Bounds with no count of calls hold for all programs, and
requests are never counted. `Statement/Real.lean` has a ring VRF with no ledger. -/
noncomputable section
namespace Vrf.Core.Ledger
open Classical Common
variable (K C X M Y : Type)

abbrev Line := List C × X × M × Y
inductive Call | key (k : K) | out (k : K) (x : X) | prove (k : K) (l : List C) (x : X) (m : M) | check (w : Line C X M Y)
abbrev Answer : Call K C X M Y → Type | .key _ => C | .out .. => Y | .prove .. => Y | .check _ => Bool
variable {K C X M Y} in
abbrev ask (z : Call K C X M Y) : Prog _ (Answer K C X M Y) (Answer K C X M Y z) := call z
variable {K C X M Y} in
/-- The answer to a call, and the ledger after it. No call draws. -/
def step (g : K → C) (f : K × X → Y) : (z : Call K C X M Y) → Set (Line C X M Y) → Answer K C X M Y z × Set (Line C X M Y)
  | .key k, L => (g k, L)
  | .out k x, L => (f (k, x), L)
  | .prove k l x m, L => (f (k, x), if g k ∈ l then insert (l, x, m, f (k, x)) L else L)
  | .check w, L => (decide (w ∈ L), L)
variable [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y]
def env : Env (Call K C X M Y) (Answer K C X M Y) :=
  ⟨((K → C) × (K × X → Y)) × Set (Line C X M Y), (unif _).map (·, ∅), fun z s => .pure (Prod.map id (s.1, ·) (step s.1.1 s.1.2 z s.2))⟩
/-- A proof is the output, and it is accepted if the ledger holds its line. -/
@[reducible] def vrf : Ring (Call K C X M Y) (Answer K C X M Y) :=
  { PK := C, SK := K, In := X, Msg := M, Out := Y, Proof := Y, Aux := Unit, Leak := Unit,
    keygen := do let k ← sample (unif K); pure (← ask (.key k), k),
    eval := fun k x => some <$> ask (.out k x), prove := fun k l x m _ => (fun y => (some y, ())) <$> ask (.prove k l x m),
    verify := fun l x m y => (fun b : Bool => if b then some y else none) <$> ask (.check (l, x, m, y)) }
/-- The true output of a public key is the output of its first secret key. -/
def first (c : C) (x : X) : List K → Prog (Call K C X M Y) (Answer K C X M Y) (Option Y)
  | [] => pure none
  | k :: l => do if (← ask (.key k)) = c then some <$> ask (.out k x) else first c x l
omit [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y] in
theorem first_plain (c : C) (x : X) : ∀ l, NoDraw (first K C X M Y c x l)
  | [] => trivial
  | _ :: l => fun u => by
    show NoDraw (if u = c then _ else _); split
    exacts [fun _ => trivial, first_plain c x l]
def truth : Truth (Call K C X M Y) (Answer K C X M Y) C X Y :=
  ⟨fun c x => first K C X M Y c x Finset.univ.toList, fun c x => first_plain K C X M Y c x _⟩
/-- The simulator draws public keys with no secret keys, and keeps the lines of the members in a ledger of its own. -/
@[reducible] def blind (n : ℕ) : (vrf K C X M Y).Blind n where
  τ := Set (Line C X M Y)
  Z := Empty
  V := Nothing
  ν _ := .pure ()
  start := (·, ∅) <$> sample (unif _)
  oracle
    | .check w, t => (fun b : Bool => (b || decide (w ∈ t), t)) <$> left (ask (.check w))
    | z, t => (·, t) <$> left (ask z)
  prove l x m _ y t := pure ((y, ()), insert (l, x, m, y) t)

/-- Bounds: two secret keys have one public key; `q` calls meet the secret key of one of `n` members, or two members draw one key; a
member's public key has a further secret key; a member's output is also the output of another key or input. -/
def clash : ℝ := Fintype.card K ^ 2 / Fintype.card C
def guess (n q : ℕ) : ℝ := (q * n + n ^ 2) / Fintype.card K
def second (n : ℕ) : ℝ := n * Fintype.card K / Fintype.card C
def echo (n : ℕ) : ℝ := ((n * Fintype.card X) ^ 2 + n * Fintype.card X * (Fintype.card K * Fintype.card X)) / Fintype.card Y
/-- **Any ring:** uniqueness against all programs, and bias against all programs and against classical ones with `q` calls. -/
def AnyRing : Prop := let S := vrf K C X M Y; let E := env K C X M Y
  (∀ A, S.wrong E (truth K C X M Y) A ≤ clash K C) ∧ (∀ A, S.exceeds E A ≤ clash K C) ∧
  ∀ T ε A, 0 ≤ ε → (∀ x, mass (unif Y) (T x) ≤ ε) → S.hits E T A ≤ Fintype.card K * Fintype.card X * ε ∧
    ∀ q : ℕ, Law.Calls (fun _ => true) (A ()) q → S.hits E T A ≤ q * ε
/-- **Honest members,** corrupted or not: no gaps, and forgery and framing are rare for classical attackers with `q` calls. -/
def Members : Prop := ∀ n c, let S := vrf K C X M Y; let E := env K C X M Y
  (∀ A, (S.system n c).chance E S.gaps A = 0) ∧ ∀ q : ℕ,
  (∀ A, (∀ pk, Law.Calls Sum.isLeft (A pk) q) → (S.system n c).chance E S.forges A ≤ guess K n q + second K C n) ∧
  ∀ A, (∀ pk, Law.Calls Sum.isLeft (A pk) q) → (S.system n c).chance E S.frames A ≤ guess K n q + echo K X Y n
/-- **Secrecy with anonymity,** for classical attackers with `q` calls. -/
def Hidden : Prop := ∀ n q A, (∀ pk, Law.Calls Sum.isLeft (A pk) q) →
  (blind K C X M Y n).delta (env K C X M Y) (unif Y) A ≤ guess K n q
/-- The bounds at 2^20 members and inputs, keys of 128 and 512 bits, outputs of 256 bits, 2^64 calls, and sets of chance 2^-256 for
all programs and 2^-128 for those with a count. -/
def Sizes : Prop := let K := Fin (2 ^ 128); let C := Fin (2 ^ 512); let X := Fin (2 ^ 20); let Y := Fin (2 ^ 256)
  clash K C = 1 / 2 ^ 256 ∧ guess K (2 ^ 20) (2 ^ 64) ≤ 1 / 2 ^ 43 ∧ second K C (2 ^ 20) = 1 / 2 ^ 364 ∧
  echo K X Y (2 ^ 20) ≤ 1 / 2 ^ 67 ∧ (Fintype.card K * Fintype.card X * (1 / 2 ^ 256) : ℝ) = 1 / 2 ^ 108 ∧
  ((2 ^ 64 : ℕ) * (1 / 2 ^ 128) : ℝ) = 1 / 2 ^ 64
/-- Control: with one secret key, one call forges. -/
def Needs : Prop := ∀ (C X M Y : Type) [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y] (x : X) (m : M),
  let S := vrf Unit C X M Y
  (S.system 1 false).chance (env Unit C X M Y) S.forges
    (fun pk => (fun y => ([pk 0], x, m, y)) <$> left (ask (.prove () [pk 0] x m))) = 1
def Claim : Prop := (∀ (K C X M Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y],
  AnyRing K C X M Y ∧ Members K C X M Y ∧ Hidden K C X M Y) ∧ Sizes ∧ Needs
end Vrf.Core.Ledger
