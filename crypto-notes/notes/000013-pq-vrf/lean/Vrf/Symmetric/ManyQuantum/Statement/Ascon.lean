import Vrf.Symmetric.ManyQuantum.Statement.Claims
import Vrf.Symmetric.ManyIdeal.Statement
/-! # The Ascon VRF with hashed trees against quantum queries, for many owners

The claims of Statement/AsconQuantum.lean and Statement/NamedQuantum.lean for m owners. Each key adds one keyed call and one hash. -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Many
open Classical Common Vole Qrom
open Vrf.Core hiding Played
open Nizk (rom)
section
variable {In Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (m : ℕ)
/-- A zero offset, two equal public keys of owners, or two equal ideal ones. -/
def keyErr : ℝ := m / 2 ^ 128 + twinErr m + m.choose 2 / 2 ^ 448
/-- One attacker, which makes q calls of oracles and of the permutation in d layers, h classical ones and n requests in all. -/
def Meets {Q : Type} {R : Q → Type} {S : System Q R} (A : Calling S) (q d h n : ℕ) : Prop :=
  Played (Sum.elim Sum.isLeft all) (Sum.elim Sum.isLeft all) 1 q d h A ∧ Sends (Sum.elim Sum.isLeft all) A n
/-- The same player in the games of the mode. -/
def ordered (B : Calling ((hashFrame In V).keyed.testedAny m)) : ((keyedOn (V := V) direct In (·.elim)).testedAny m).Player Prop :=
  fun pk => (B pk).via fun | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr c) => right (call c)
/-- δ of the simulator M is at most the error ε of hiding, the errors of keys, the advantage of B₀ in the telling game, and
√(W/2^320). That game is the game of B at Ascon's permutation, and B meets the bounds for an ideal one with u hashes. -/
def Lands {Y : Type} (μ : PMF Y) {S : System _ (Normal.Hash (Two (Ans direct In) V) ((PK × In) × Block) Y)} (M : S.Sim) (law : S.Entry → PMF S.Out)
    (A : S.Player Prop) (B₀ : ((hashFrame In V).keyed.testedAny m).Player Prop) (B : Calling ((hashFrame In V).keyed.testedAny m))
    (ε : (W n W' : ℝ) → ℝ) (q d h u n : ℕ) : Prop :=
  let E := rom (.random (AsconVrf.law direct In)) ν; let C := keyedOn (V := V) direct In (·.elim); let W := work q d h
  let real := (hashFrame In V).keyed.tellingAny m E (unif _) (unif _) B₀
  let ideal := C.tellingAny m (idealWorld direct In (.random ν)) (unif _) (unif _) (ordered m B)
  M.Still law 3 ∧ M.delta (Normal.world E _ μ) law A ≤ ε W n (work q d (h + n + 1)) + keyErr m + real + √(W / 2 ^ 320) ∧
  real = C.tellingAny m (beside E (.fixed (both Ascon.P))) (unif _) (unif _) (ordered m B) ∧ BudgetAny (ordered m B) q d h q d u n ∧
  ideal ≤ min (Ideal.splitAny q d h n m loadAny 0) (Ideal.roundsAny q d h n m loadAny 0) + rareAny n m (work q d (u + m + 1 : ℕ)) + m / 2 ^ 234 ∧
  ∀ W : ℝ, n + m ≤ 2 ^ 64 → work q (max d (n + 1)) h ≤ W → work q d (u + m + 1 : ℕ) ≤ W → W ≤ 2 ^ 128 →
    ideal ≤ √(8.19 * W / 2 ^ 128) + (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61
/-- The reduction, with the calls of the permutation passed on. -/
def passed {D : Told (Ans direct In) V} (X : D.Mimic) {Y : Type} (μ : PMF Y) (A : Calling (D.outputsAny m Y)) : Calling (D.F.keyed.testedAny m) :=
  (passing _ (X.teller m)).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)
end
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting (St In) z.Sent z.Salt)
  (C : (form In G c z co sa).X.Chain (rel In G.K)) (dg : C.D → z.D) (n₀ : C.counters = z.counters)
/-- The claim for a player that computes Ascon's permutation, where each owner has a key for its coins, or none has. -/
def Holds (ε : (W n W' : ℝ) → ℝ) : Prop := ∀ m (Y : Type) (μ : PMF Y) q d h n,
  let D := withKey In G c z co sa C dg n₀; let D' := noKey In G c z co sa C dg n₀
  (∀ A : Calling (D.outputsAny m Y), Meets A q d h n → Lands Pt.law m μ (D.tells.simulator m Y (unif _) (unif _)) (fun _ => μ) A.real
    (D.tells.reduce m μ A.real) (passed m D.tells μ A) ε q d h (h + 2 * n + m) n) ∧
  (co.Unkeyed → ∀ A : Calling (D'.outputsAny m Y), Meets A q d h n → Lands Pt.law m μ (D'.tells.simulator m Y (unif _) (unif _)) (fun _ => μ)
    A.real (D'.tells.reduce m μ A.real) (passed m D'.tells μ A) ε q d h (h + 2 * n + m) n)
/-- **Secrecy for many owners,** for each error of hiding. -/
def Reduction : Prop := EachForm fun In G c z co sa C dg n₀ => ∀ one ε, (form In G c z co sa).QHides C dg n₀ one ε →
  Holds In G c z co sa C dg n₀ (ε (leanFaker G z C dg n₀ sa co).stuck)
/-- **The rules for quantum queries,** where each hash takes the statement and the transcript runs. -/
def Runs : Prop := EachRuled fun In G c z co sa => let L := form In G c z co sa
  sa matches .direct _ → ∀ e, let C := running (S := L.S) L.R L.X e; let t := (leanFaker G z C e rfl sa co).stuck
    Holds In G c z co sa C e rfl fun W n W' => √(W * (max (1 / 2 ^ 128) (1 / (2 ^ c) ^ G.τ) + t)) + 2 * (n * t + meet sa co n W') + √(W * co.load)
/-- The same with any salt and digests, where labels cover the commitments. -/
def Digests : Prop := EachRuled fun In G c z co sa => let L := form In G c z co sa
  z.covers → 128 ≤ c → ∀ B, let C := digests (S := L.S) L.R L.X; let t := (leanFaker G z C id rfl sa co).stuck
    Holds In G c z co sa C id rfl fun W n W' =>
      salted (2 ^ 128) (L.spread B) (L.fibre B) co.load t W n (meet sa co n W') + chained 3 (Fintype.card z.D) W n
/-- The claim for hashes of (pk, x, y). -/
def NamedHolds (ε : (W n W' : ℝ) → ℝ) : Prop := let N := named In G c z co; let X := (whole In G c z co).tells
  ∀ m (μ : PMF Cipher.Dg) (A : Calling (N.outputsAny m Cipher.Dg)) q d h n, Meets A q d h n →
    Lands Pt.law m μ (N.simulatorAny X m _ (unif _) (unif _)) (fun _ => μ) A.real (N.reduceAny X m μ A.real)
      ((passing _ (X.teller m)).run ((passing _ (N.renamerAny m)).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)))
      ε q d h (h + 2 * n + 2 * m) n
/-- **The Ascon VRF with hashed trees and hashes of (pk, x, y),** for each error of hiding, and for fresh coins. -/
def Named : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent), co.Unkeyed → let L := lean In G c z co 0
  (∀ one ε, L.QHides (digests (S := L.S) _ _) id rfl one ε → NamedHolds In G c z co (ε L.faker.stuck)) ∧
  (co = .fresh → G.Exact → Finite (Pt (S := L.S) L.R L.X) → z.covers → 128 ≤ c → ∀ B, NamedHolds In G c z co fun W n W' =>
    salted (2 ^ 128) (L.spread B) (L.fibre B) 0 L.faker.stuck W n (meet L.sa co n W') + chained 3 (Fintype.card z.D) W n)
end Vrf.Symmetric.AsconVrf.Many
