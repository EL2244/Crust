import Vrf.Symmetric.Statement.QuantumSecrecy
import Vrf.Symmetric.Statement.AsconBridge
/-! # Hashed trees against quantum queries, and the Ascon VRF under the rules for them (designs/d-symmetric/proofs.md, section 8)

The hashes cover the whole statement. Coins come from a key of their own, which is part of the secret key, or are fresh. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Qrom
open Nizk (rom)

section Forms
variable {G : Type} {RG : G → Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
  {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co} (M : Faker (hashed T e C sa co)) (more : (hashed T e C sa co).Tells M)
  (F : Frame RG (Pt.Ans (R := R) (X := X)) (Bits S.Wit) (Bits S.Label)) (U : Vole.Outer R F.St (Bits S.Wit) (Bits S.Label))
  (say : R.Say) (back : R.St → F.St) (good : F.Key → Prop) (y₀ : F.Val)
/-- The secret key also holds the key of the coins. -/
@[reducible] def Told.keyed : Told RG (Pt.Ans (R := R) (X := X)) :=
  { S, R, O := hashed T e C sa co, M, T := hashedTells M more, once := co.once, say, C := X.Key, prover := rekeyed, F, st := U.st, back,
    good, rel := U.rel, Γ := (hashed T e C sa co).system M U co.once 0, SK := F.Key × X.Key,
    gen := do let y ← F.keygen; let κ ← sample (unif X.Key); pure (y.1, y.2, κ)
    key := Prod.fst, prove := fun s t => rekeyed s.2 (U.st t, say), join := Prod.mk, y₀ }
/-- The prover has no key of its own. The scheme is the frame's. -/
@[reducible] def Told.unkeyed : Told RG (Pt.Ans (R := R) (X := X)) :=
  { Told.keyed M more F U say back good y₀ with
    SK := F.Key, gen := F.keygen, key := id, prove := fun _ => ((hashed T e C sa co).system M U co.once 0).prove, join := fun k _ => k }
/-- What the frame and the relation must meet. -/
structure Suits : Prop where
  (back : ∀ s, back (U.st s) = s) (wit : ∀ s w, U.wit s w = pure (w, say)) (secret : ∀ w, U.secret w = S.cut w)
  apart : Law.Calls Sum.isRight F.keygen 0 ∧ ∀ pk, Law.Calls Sum.isRight (F.read pk) 0
  honest : F.Honest ((hashed T e C sa co).system M U co.once 0) good
  fit : ∀ s w, U.rel s w → R.Holds (U.st s, say) w ∧ (Nonempty S.E → S.cut w ≠ 0)
end Forms
/-- The error of QHides at the counts of a player. -/
def hideAt (one : Bool) (ε : (W n W' : ℝ) → ℝ) (j q d h n : ℕ) : ℝ :=
  if one → j ≤ 1 then ε (work (j * q) d h) n (work q d (h + n + 1)) else 1
/-- **The hashed forms are cases.** -/
def Hashed : Prop := ∀ (G : Type) (RG : G → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) T e C sa co
  (M : Faker (hashed (R := R) (X := X) T e C sa co)) more (F : Frame RG _ _ _) U say back good y₀, Suits M F U say back good →
  let D := Told.keyed M more F U say back good y₀; let D' := Told.unkeyed M more F U say back good y₀
  D.Ok ∧ (co.Unkeyed → D'.Ok) ∧ D'.scheme = F.core D'.Γ ∧
    ∀ one ε, QHides M more one ε → D.Hides Pt.law (hideAt one ε) ∧ D'.Hides Pt.law (hideAt one ε)

namespace AsconVrf
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting (St In) z.Sent z.Salt)
abbrev form : LeanForm := { lean In G c z co 0 with sa }
variable (C : (form In G c z co sa).X.Chain (rel In G.K)) (dg : C.D → z.D) (n₀ : C.counters = z.counters)
abbrev Hashes := Pt.Ans (R := rel In G.K) (X := (form In G c z co sa).X)
/-- The Ascon VRF with any salt and chain, with a key for its coins or with none. A key is good if its offset is not zero. -/
abbrev withKey : Told (Ans direct In) (Hashes In G c z co sa) :=
  let L := form In G c z co sa; let M := leanFaker G z C dg n₀ sa co; let say : L.R.Say := ((), fun _ _ => ())
  .keyed M (L.tells C M) (hashFrame In _) (Vole.Outer.fixed (S := L.S) L.R say).hiding say id (offset · ≠ 0) (0 : Block)
abbrev noKey : Told (Ans direct In) (Hashes In G c z co sa) :=
  let L := form In G c z co sa; let M := leanFaker G z C dg n₀ sa co; let say : L.R.Say := ((), fun _ _ => ())
  .unkeyed M (L.tells C M) (hashFrame In _) (Vole.Outer.fixed (S := L.S) L.R say).hiding say id (offset · ≠ 0) (0 : Block)
section
variable {In} {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- A makes q oracle calls in d layers, h classical ones and n requests. -/
def Meets {D : Told (Ans direct In) V} {Y : Type} (A : (D.outputs Y).Player Prop) (q d h n : ℕ) : Prop :=
  (∀ k, Counted Sum.isLeft Sum.isLeft 1 q d h (A k)) ∧ Sends Sum.isLeft A n
/-- δ is at most the error of hiding, 2^-128 for a zero offset, the advantage in the telling game, and √(W/2^320). -/
def Reduces (D : Told (Ans direct In) V) (ω : PMF D.F.PK) (η : PMF D.F.Val) (ε : (W n W' : ℝ) → ℝ) : Prop :=
  ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q d h n, Meets A q d h n →
    let E := rom (.random (law direct In)) ν; let W := work q d h
    (D.simulator Y ω η).Still (fun _ => μ) 3 ∧ (D.simulator Y ω η).delta (Normal.world E _ μ) (fun _ => μ) A ≤
      ε W n (work q d (h + n + 1)) + 1 / 2 ^ 128 + D.F.keyed.telling E ω η (D.reduce μ A) + √(W / 2 ^ 320)
/-- A player that also calls a permutation, in superposition. -/
abbrev Calling {Q : Type} {R : Q → Type} (S : System Q R) := S.Pub → Prog _ (Two (Two R S.Reply) fun _ : Bool × Block => Block) Prop
section
variable {Q : Type} {R : Q → Type} {S : System Q R} (A : Calling S)
/-- It computes Ascon's permutation. -/
def Calling.real : S.Player Prop := fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)
/-- It makes q calls of oracles and of the permutation in d layers, h classical ones and n requests. -/
def Calling.Meets (q d h n : ℕ) : Prop :=
  (∀ k, Counted (Sum.elim Sum.isLeft all) (Sum.elim Sum.isLeft all) 1 q d h (A k)) ∧ Sends (Sum.elim Sum.isLeft all) A n
end
/-- The reduction, with the calls of the permutation passed on. -/
def passed (D : Told (Ans direct In) V) {Y : Type} (μ : PMF Y) (A : Calling (D.outputs Y)) : Calling D.F.keyed.tested :=
  (passing _ D.teller).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)
/-- The same player in the games of the mode. -/
def ordered (B : Calling (hashFrame In V).keyed.tested) : (keyedOn (V := V) direct In (·.elim)).tested.Player Prop := fun pk => (B pk).via fun
  | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr m) => right (call m)
/-- The telling game of B₀ is that of B at Ascon's permutation. B has these counts in the game of the mode, with its calls of P,
so the bounds for an ideal permutation hold. -/
def Lands (B₀ : (hashFrame In V).keyed.tested.Player Prop) (B : Calling (hashFrame In V).keyed.tested) (q d h n : ℕ) : Prop :=
  let E := rom (.random (law direct In)) ν; let C := keyedOn (V := V) direct In (·.elim)
  let ideal := C.telling (idealWorld direct In (.random ν)) (unif _) (unif _) (ordered B)
  (hashFrame In V).keyed.telling E (unif _) (unif _) B₀ = C.telling (beside E (.fixed (both Ascon.P))) (unif _) (unif _) (ordered B) ∧
  Budget (ordered B) q d h q d (h + 2 * n + 1) n ∧
  ideal ≤ min (Ideal.split q d h n load 0) (Ideal.rounds q d h n load 0) + rare n (work q d (h + 2 * n + 3 : ℕ)) + 1 / 2 ^ 234 ∧
  ∀ W : ℝ, n ≤ 2 ^ 64 → work q (max d (n + 1)) h ≤ W → work q d (h + 2 * n + 3 : ℕ) ≤ W → W ≤ 2 ^ 128 →
    ideal ≤ √(8.07 * W / 2 ^ 128) + (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62
end
/-- A claim on each form. -/
def EachForm (P : ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting (St In) z.Sent z.Salt)
    (C : (form In G c z co sa).X.Chain (rel In G.K)) (dg : C.D → z.D), C.counters = z.counters → Prop) : Prop :=
  ∀ In G c z co sa C dg n₀, P In G c z co sa C dg n₀
/-- **Secrecy, first theorem:** from δ to the telling game on Ascon's permutation. -/
def Reduction : Prop := EachForm fun In G c z co sa C dg n₀ => ∀ one ε, (form In G c z co sa).QHides C dg n₀ one ε →
  let ε := ε (leanFaker G z C dg n₀ sa co).stuck
  Reduces Pt.law (withKey In G c z co sa C dg n₀) (unif _) (unif _) ε ∧
    (co.Unkeyed → Reduces Pt.law (noKey In G c z co sa C dg n₀) (unif _) (unif _) ε)
/-- **Secrecy, second theorem:** a player that calls the permutation meets the first theorem when it computes Ascon's, and the
reduction passes its calls on to the game for an ideal permutation. -/
def IdealGame : Prop := EachForm fun In G c z co sa C dg n₀ => ∀ (Y : Type) (μ : PMF Y) q d h n,
  let D := withKey In G c z co sa C dg n₀; let D' := noKey In G c z co sa C dg n₀
  (∀ A : Calling (D.outputs Y), A.Meets q d h n → Meets A.real q d h n ∧ Lands Pt.law (D.reduce μ A.real) (passed D μ A) q d h n) ∧
  (co.Unkeyed → ∀ A : Calling (D'.outputs Y), A.Meets q d h n → Meets A.real q d h n ∧ Lands Pt.law (D'.reduce μ A.real) (passed D' μ A) q d h n)
/-- A claim on each form that meets the premises of the theorems on hiding. -/
def EachRuled (P : ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes), Coins z.Key z.Sent → Salting (St In) z.Sent z.Salt → Prop) : Prop :=
  ∀ In G c z co sa, let L := form In G c z co sa; G.Exact → Finite (Pt (S := L.S) L.R L.X) → co.Underived → P In G c z co sa
/-- **The rules for quantum queries,** where each hash takes the statement and the transcript runs. -/
def Runs : Prop := EachRuled fun In G c z co sa => let L := form In G c z co sa
  sa matches .direct _ → ∀ e, let C := running (S := L.S) L.R L.X e; let t := (leanFaker G z C e rfl sa co).stuck
    Reduces Pt.law (withKey In G c z co sa C e rfl) (unif _) (unif _) fun W n W' =>
      √(W * (max (1 / 2 ^ 128) (1 / (2 ^ c) ^ G.τ) + t)) + 2 * (n * t + meet sa co n W') + √(W * co.load)
/-- The same with any salt and digests, where labels cover the commitments. -/
def Digests : Prop := EachRuled fun In G c z co sa => let L := form In G c z co sa
  z.covers → 128 ≤ c → ∀ B, let C := digests (S := L.S) L.R L.X; let t := (leanFaker G z C id rfl sa co).stuck
    Reduces Pt.law (withKey In G c z co sa C id rfl) (unif _) (unif _) fun W n W' =>
      salted (2 ^ 128) (L.spread B) (L.fibre B) co.load t W n (meet sa co n W') + chained 3 (Fintype.card z.D) W n
end AsconVrf
end Vrf.Symmetric
