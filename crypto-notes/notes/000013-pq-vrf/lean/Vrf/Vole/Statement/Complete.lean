import Vrf.Vole.Statement.Cipher
/-! # Completeness

A proof that the prover returns is accepted on all tables. The prover gives up only if no counter is valid, and no attacker
who chooses the statement and the witness makes that likely. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget
section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z Salt F : Type} {V : Z → Type}
/-- The trees draw nothing. The heads of the leaves of a group that carries the witness sum to δ. An opening exists for the
challenges in `short`, and gives back all leaves but the hidden ones. -/
structure Trees.Correct (T : Trees S V Salt) (short : S.Chal → Prop) : Prop where
  (grow : ∀ σ a δ, NoDraw (T.grow σ a δ)) (reveal : ∀ σ a δ c, NoDraw (T.reveal σ a δ c)) (regrow : ∀ σ c o, NoDraw (T.regrow σ c o))
  sum : ∀ g σ a δ i, S.lead i → ∑ j, S.head (val g (T.grow σ a δ) i j) = δ
  some : ∀ g σ a δ c, (val g (T.reveal σ a δ c)).isSome ↔ short c
  opens : ∀ g σ a δ c, ∀ o ∈ val g (T.reveal σ a δ c), ∃ s ∈ val g (T.regrow σ c o),
    ∀ i j, j ≠ part c i → s i j = val g (T.grow σ a δ) i j
structure Chain.Plain (C : Chain R V Salt F) : Prop where
  (first : ∀ s σ f m, NoDraw (C.first s σ f m)) (one : ∀ h, NoDraw (C.one h)) (second : ∀ h α β m, NoDraw (C.second h α β m))
  (ask : ∀ k h, NoDraw (C.ask k h)) (next : ∀ k h m, NoDraw (C.next k h m)) (chi : ∀ h, NoDraw (C.chi h))
  (third : ∀ h a a0, NoDraw (C.third h a a0)) (last : ∀ h i, NoDraw (C.last h i))
/-- Nothing is drawn but the sent part of the salt and the coins. -/
structure Ops.Plain (O : Ops R Z V) : Prop where
  (chain : O.C.Plain) (salt : ∀ s r, NoDraw (O.salt s r)) (leaf : ∀ σ i j s, NoDraw (O.leaf σ i j s))
  (hash : ∀ σ c e l, NoDraw (O.hash σ c e l))
/-- On all tables g, each proof that the prover can return for a witness is accepted. -/
def Ops.Accepts (O : Ops R Z V) : Prop :=
  ∀ g x w, R.Holds x w → ∀ π, some π ∈ (fixed g (O.prove x w)).support → fixed g (O.verify x.1 π) = .pure true
end Any

/-- **Proofs are accepted,** whatever the hashes are. -/
def Accepted : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) short,
  S.Exact → R.Graded (S.dm + 1) → O.T.Correct short → O.Plain → O.Accepts

section Forms
variable (G : Gadget) (Head Tail Pad Seed Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] (dm ln : ℕ)
/-- Correlated trees are correct, and open at every challenge. -/
def LeanCorrect : Prop := ∀ (Z Salt : Type) (V : Z → Type) (T : Salt → Fin G.τ → (n : ℕ) → Idx n → Bits Head → Prog Z V (Bits Head)),
  (∀ σ i n p s, NoDraw (T σ i n p s)) →
    (leanTrees G (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) T).Correct fun _ => True
/-- The challenges at which at most `cap` seeds open the tree. -/
def Fits {P : Type} (t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ) (c : G.Chal) : Prop :=
  t.1.count (fun x => x.2 = part c x.1) + t.2.count (fun x => x.2 = part c x.1) ≤ cap
/-- One tree for all groups is correct. -/
def WholeCorrect : Prop := ∀ (Z Salt P : Type) (V : Z → Type) (t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) cap
  (X : Salt → P → Seed → Prog Z V (Seed × Seed)), (∀ σ p s, NoDraw (X σ p s)) →
    (wholeTree G (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) t cap X).Correct (Fits G t cap)

/-- The chance that one counter is valid: it passes the proof of work, and its challenge is nonzero and has an opening. -/
def valid (z : Sizes) (short : G.Chal → Prop) : ℝ :=
  (min z.num z.den : ℕ) / z.den * (Nat.card {c : G.Chal // c ≠ 0 ∧ short c} / Nat.card G.Chal)
/-- The bound on giving up: all counters fail at one of q + 1 digests, or at one of all digests. -/
def stall (z : Sizes) (p : ℝ) (q : ℕ) : ℝ := (min (q + 1) (Fintype.card z.D) : ℕ) * (1 - p) ^ z.counters
/-- The chains of Statement/Modes.lean. -/
def Space.Chain.Known {S : Shape} {X : Space (S := S)} {R : Rel S.K S.Wit S.Pad} (C : X.Chain R) : Prop :=
  C = digests R X ∨ ∃ e, C = running R X e
/-- **The slim proof is complete,** with any salt, coins and chain of Statement/Modes.lean. -/
def LeanComplete : Prop := ∀ (z : Sizes) (R : Rel G.K (Head ⊕ Tail) Pad) (C : (leanSpace G Head Tail Pad Com dm ln z).Chain R)
  sa co (St W K : Type) (U : Outer (S := G.lean Head Tail Pad Com dm ln) R St W K) F once t,
    G.Exact → R.Graded (dm + 1) → C.Known → U.Honest → U.Carries →
    ((leanOps G z C sa co).system F U once t).Complete Pt.law (stall z (valid G z fun _ => True))
/-- **The proof on one tree is complete.** -/
def WholeComplete : Prop := ∀ (z : Sizes) (P : Type) (tree : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) cap
  (R : Rel G.K (Empty ⊕ Tail) Pad) (C : (wholeSpace G Tail Pad Seed Com dm ln z P).Chain R)
  sa co (St W K : Type) (U : Outer (S := G.whole Tail Pad Seed Com dm ln) R St W K) F once t,
    G.Exact → R.Graded (dm + 1) → C.Known → U.Honest → U.Carries →
    ((wholeOps G z tree cap C sa co).system F U once t).Complete Pt.law (stall z (valid G z (Fits G tree cap)))
/-- The named forms accept their proofs on all tables. -/
def LeanAccepts : Prop := ∀ (z : Sizes) (R : Rel G.K (Head ⊕ Tail) Pad) (C : (leanSpace G Head Tail Pad Com dm ln z).Chain R) sa co,
  G.Exact → R.Graded (dm + 1) → C.Known → (leanOps G z C sa co).Accepts
def WholeAccepts : Prop := ∀ (z : Sizes) (P : Type) (tree : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) cap
  (R : Rel G.K (Empty ⊕ Tail) Pad) (C : (wholeSpace G Tail Pad Seed Com dm ln z P).Chain R) sa co,
    G.Exact → R.Graded (dm + 1) → C.Known → (wholeOps G z tree cap C sa co).Accepts
end Forms
def CipherAccepts : Prop := ∀ P : Cipher.Params, P.G.Exact → P.R.Graded (P.dm + 1) → (Cipher.ops P).Accepts

/-- **The proof with AES trees is complete,** against any number of queries. The blocks under one digest are distinct, which
costs 2^32 of the blocks that pass. -/
def CipherComplete : Prop := ∀ (P : Cipher.Params) (St W K : Type) (U : Outer P.R St W K) F once t,
  P.G.Exact → P.R.Graded (P.dm + 1) → U.Honest → U.Carries → P.thr ≤ 2 ^ 64 →
  ∀ (Q : Type) (RQ : Q → Type) (E : Env Q RQ) (B : Nizk.World RQ (Cipher.V P) (St × W)),
    ((Cipher.ops P).system F U once t).incomplete (Core.beside E (Cipher.ideal P)) B ≤
      2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32
/-- At b ≥ 109 challenge bits, degree d ≤ 9 and the threshold 2^(b − 64)/d of lean.py and the crate, all 2^32 counters of one
digest fail with chance below 2^-1300, in both forms. -/
def StallFigures : Prop := ∀ b d : ℕ, 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 →
  (1 - ((2 ^ (b - 64) / d : ℕ) : ℝ) / 2 ^ 64 * ((2 ^ b - 1) / 2 ^ b)) ^ 2 ^ 32 ≤ 1 / 2 ^ 1300 ∧
  (1 - ((2 ^ (b - 64) / d * 2 ^ 64 - 2 ^ 32 : ℕ) : ℝ) / 2 ^ 128 * (1 - 1 / 2 ^ b)) ^ 2 ^ 32 ≤ 1 / 2 ^ 1300
/-- So with digests of 256 bits the bound for the slim proof is below 2^-1044, for any number of queries. -/
def LeanFigure : Prop := ∀ (G : Gadget) (z : Sizes) (b d q : ℕ), 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 → Nat.card G.Chal = 2 ^ b →
  z.counters = 2 ^ 32 → z.num = 2 ^ (b - 64) / d → z.den = 2 ^ 64 → Fintype.card z.D = 2 ^ 256 →
  stall z (valid G z fun _ => True) q ≤ 1 / 2 ^ 1044
/-- The same figure holds with AES trees. -/
def CipherFigure : Prop := ∀ (P : Cipher.Params) (b d : ℕ), 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 → Nat.card P.G.Chal = 2 ^ b →
  P.thr = 2 ^ (b - 64) / d →
  (2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32 : ℝ) ≤ 1 / 2 ^ 1044
/-- The simulators of the hashed forms give up with the chance that all counters of one digest fail. -/
def HashedStuck : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) T e C sa co d n short o path,
  (hashedFaker (R := R) (X := X) (T := T) (e := e) (C := C) (sa := sa) (co := co) d n short o path).stuck =
    (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) ^ X.counters
end Vrf.Vole
