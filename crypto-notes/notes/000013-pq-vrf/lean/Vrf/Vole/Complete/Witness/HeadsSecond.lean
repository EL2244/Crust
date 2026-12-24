import Vrf.Vole.Complete.Main
import Vrf.Vole.Complete.Trials
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole

section
open Classical Common Gadget
/-- The claims on completeness and their figures. -/
theorem heads_complete :
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) short,
  S.Exact → R.Graded (S.dm + 1) → O.T.Correct short → O.Plain → O.Accepts) ∧
  (∀ P : Cipher.Params, P.G.Exact → P.R.Graded (P.dm + 1) → (Cipher.ops P).Accepts) ∧
  (∀ (P : Cipher.Params) (St W K : Type) (U : Outer P.R St W K) F once t,
  P.G.Exact → P.R.Graded (P.dm + 1) → U.Honest → U.Carries → P.thr ≤ 2 ^ 64 →
  ∀ (Q : Type) (RQ : Q → Type) (E : Env Q RQ) (B : Nizk.World RQ (Cipher.V P) (St × W)),
    ((Cipher.ops P).system F U once t).incomplete (Core.beside E (Cipher.ideal P)) B ≤
      2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32) ∧
  (∀ b d : ℕ, 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 →
  (1 - ((2 ^ (b - 64) / d : ℕ) : ℝ) / 2 ^ 64 * ((2 ^ b - 1) / 2 ^ b)) ^ 2 ^ 32 ≤ 1 / 2 ^ 1300 ∧
  (1 - ((2 ^ (b - 64) / d * 2 ^ 64 - 2 ^ 32 : ℕ) : ℝ) / 2 ^ 128 * (1 - 1 / 2 ^ b)) ^ 2 ^ 32 ≤ 1 / 2 ^ 1300) ∧
  (∀ (G : Gadget) (z : Sizes) (b d q : ℕ), 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 → Nat.card G.Chal = 2 ^ b →
  z.counters = 2 ^ 32 → z.num = 2 ^ (b - 64) / d → z.den = 2 ^ 64 → Fintype.card z.D = 2 ^ 256 →
  stall z (valid G z fun _ => True) q ≤ 1 / 2 ^ 1044) ∧
  (∀ (P : Cipher.Params) (b d : ℕ), 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 → Nat.card P.G.Chal = 2 ^ b →
  P.thr = 2 ^ (b - 64) / d →
  (2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32 : ℝ) ≤ 1 / 2 ^ 1044) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) T e C sa co d n short o path,
  (hashedFaker (R := R) (X := X) (T := T) (e := e) (C := C) (sa := sa) (co := co) d n short o path).stuck =
    (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) ^ X.counters) ∧
  (∀ b d s, Trials b d s →
  (∀ (G : Gadget) (z : Sizes) q, Nat.card G.Chal = 2 ^ b → z.counters = 2 ^ 32 → z.num = 2 ^ (b - 64) / d → z.den = 2 ^ 64 →
    stall z (valid G z fun _ => True) q ≤ (min (q + 1) (Fintype.card z.D) : ℕ) / 2 ^ s) ∧
  ∀ P : Cipher.Params, Nat.card P.G.Chal = 2 ^ b → P.thr = 2 ^ (b - 64) / d →
    (2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32 : ℝ) ≤ 2 ^ 256 / 2 ^ s) ∧
  ((∀ y ∈ [(112, 9), (110, 2), (110, 15)], Trials y.1 y.2 1300) ∧
  ∀ b d, 104 ≤ b → b ≤ 128 → 0 < d → d ≤ 64 → d * 2 ^ (128 - b) ≤ 2 ^ 25 → Trials b d 184) ∧
  (∀ (b d s : ℕ), Trials b d s ↔
  (104 ≤ b ∧ b ≤ 128 ∧ 0 < d ∧ d ≤ 64 ∧ 25 * s * (d * 2 ^ (128 - b)) ≤ 36 * 2 ^ 32)) ∧
  (∀ {S : Shape} {X : Space (S := S)} {R : Rel S.K S.Wit S.Pad} (C : X.Chain R), C.Known ↔
  (C = digests R X ∨ ∃ e, C = running R X e)) ∧
  (∀ (z : Sizes) (p : ℝ) (q : ℕ), stall z p q =
  ((min (q + 1) (Fintype.card z.D) : ℕ) * (1 - p) ^ z.counters : ℝ)) :=
  ⟨accepted,
    cipherAccepts,
    cipherComplete,
    stallFigures,
    leanFigure,
    cipherFigure,
    hashedStuck,
    trialFigures,
    trialSets,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
end

section
open Classical Common Gadget
variable (G : Gadget) (Head Tail Pad Seed Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] (dm ln : ℕ)
/-- What the claims on both forms say. -/
theorem heads_forms :
  (LeanCorrect G Head Tail Pad Com dm ln ↔
  (∀ (Z Salt : Type) (V : Z → Type) (T : Salt → Fin G.τ → (n : ℕ) → Idx n → Bits Head → Prog Z V (Bits Head)),
  (∀ σ i n p s, NoDraw (T σ i n p s)) →
    (leanTrees G (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) T).Correct fun _ => True)) ∧
  (WholeCorrect G Tail Pad Seed Com dm ln ↔
  (∀ (Z Salt P : Type) (V : Z → Type) (t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) cap
  (X : Salt → P → Seed → Prog Z V (Seed × Seed)), (∀ σ p s, NoDraw (X σ p s)) →
    (wholeTree G (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) t cap X).Correct (Fits G t cap))) ∧
  (LeanComplete G Head Tail Pad Com dm ln ↔
  (∀ (z : Sizes) (R : Rel G.K (Head ⊕ Tail) Pad) (C : (leanSpace G Head Tail Pad Com dm ln z).Chain R)
  sa co (St W K : Type) (U : Outer (S := G.lean Head Tail Pad Com dm ln) R St W K) F once t,
    G.Exact → R.Graded (dm + 1) → C.Known → U.Honest → U.Carries →
    ((leanOps G z C sa co).system F U once t).Complete Pt.law (stall z (valid G z fun _ => True)))) ∧
  (WholeComplete G Tail Pad Seed Com dm ln ↔
  (∀ (z : Sizes) (P : Type) (tree : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) cap
  (R : Rel G.K (Empty ⊕ Tail) Pad) (C : (wholeSpace G Tail Pad Seed Com dm ln z P).Chain R)
  sa co (St W K : Type) (U : Outer (S := G.whole Tail Pad Seed Com dm ln) R St W K) F once t,
    G.Exact → R.Graded (dm + 1) → C.Known → U.Honest → U.Carries →
    ((wholeOps G z tree cap C sa co).system F U once t).Complete Pt.law (stall z (valid G z (Fits G tree cap))))) ∧
  (LeanAccepts G Head Tail Pad Com dm ln ↔
  (∀ (z : Sizes) (R : Rel G.K (Head ⊕ Tail) Pad) (C : (leanSpace G Head Tail Pad Com dm ln z).Chain R) sa co,
  G.Exact → R.Graded (dm + 1) → C.Known → (leanOps G z C sa co).Accepts)) ∧
  (WholeAccepts G Tail Pad Seed Com dm ln ↔
  (∀ (z : Sizes) (P : Type) (tree : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) cap
  (R : Rel G.K (Empty ⊕ Tail) Pad) (C : (wholeSpace G Tail Pad Seed Com dm ln z P).Chain R) sa co,
    G.Exact → R.Graded (dm + 1) → C.Known → (wholeOps G z tree cap C sa co).Accepts)) ∧
  (∀ {P : Type} (t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ) (c : G.Chal), Fits G t cap c ↔
  (t.1.count (fun x => x.2 = part c x.1) + t.2.count (fun x => x.2 = part c x.1) ≤ cap)) ∧
  (∀ (z : Sizes) (short : G.Chal → Prop), valid G z short =
  ((min z.num z.den : ℕ) / z.den * (Nat.card {c : G.Chal // c ≠ 0 ∧ short c} / Nat.card G.Chal) : ℝ)) :=
  ⟨.rfl,
    .rfl,
    .rfl,
    .rfl,
    .rfl,
    .rfl,
    by intros; rfl,
    by intros; rfl⟩
end

section
open Classical Common Gadget
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type}
/-- What acceptance on all tables means. -/
theorem terms_accepts :
  (∀ (O : Ops R Z V), O.Accepts ↔
  (∀ g x w, R.Holds x w → ∀ π, some π ∈ (fixed g (O.prove x w)).support → fixed g (O.verify x.1 π) = .pure true)) :=
  by intros; rfl
end
end Vrf.Vole
