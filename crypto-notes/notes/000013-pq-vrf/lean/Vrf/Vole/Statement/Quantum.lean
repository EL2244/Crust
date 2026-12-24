import Vrf.Vole.Statement.Rounds
import Vrf.Vole.Statement.Numbers
import Vrf.Vole.Count.Statement
import Vrf.Select.Statement.Select
/-! # Soundness against quantum queries

Adaptive soundness, of designs/d-symmetric/proofs.md, section 8. The attacker p is a counted program (Vrf.Qrom.Counted), so it has
unbounded time, q quantum queries in d rounds and h classical ones. It chooses the statement, and may call a side world E for free. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Fintype
open Quantum (Tabled)
variable {Z Q G Y α β : Type} {V : Z → Type} {RQ : Q → Type} {RG : G → Type}

/-- The chance that p's output is accepted and untrue. -/
def cheats (E : Env Q RQ) (p : Prog Q RQ α) (verify : α → Prog Q RQ Bool) (untrue : α → Prop) : ℝ :=
  E.Pr do let x ← p; let ok ← verify x; pure (ok = true ∧ untrue x)

/-! ## Any public-coin proof -/
/-- g' has the answers of g at the points that p calls on g. -/
def Seen (g g' : Table V) (p : Prog Z V β) : Prop := ∀ z ∈ (val g (logged p)).2, g' z = g z
/-- A verifier, the outputs that are untrue, and the transcript that the verifier recovers. -/
structure PublicCoin (V : Z → Type) (α Y : Type) where
  (verify : α → Prog Z V Bool) (untrue : α → Prop) (view : Table V → α → Y)
/-- The verifier draws nothing and makes n counted calls, and an accepting run fixes the transcript. -/
structure PublicCoin.Ok (P : PublicCoin V α Y) (o : Z → Bool) (n : ℕ) : Prop where
  plain : ∀ x, NoDraw (P.verify x)
  calls : ∀ x, Law.Calls o (P.verify x) n
  sees : ∀ g g' x, val g (P.verify x) = true → Seen g g' (P.verify x) → P.view g' x = P.view g x
/-- On each table, the transcript of an accepted untrue output meets E. -/
def PublicCoin.Forces (P : PublicCoin V α Y) (ν : (z : Z) → PMF (V z)) (E : Table V → Y → Prop) : Prop :=
  ∀ g x, Fits ν g → val g (P.verify x) = true → P.untrue x → E g (P.view g x)
def PublicCoin.cheats (P : PublicCoin V α Y) (ν : (z : Z) → PMF (V z)) (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α) : ℝ :=
  Vole.cheats (Core.beside (.random ν) E) p (fun x => Core.left (P.verify x)) P.untrue
/-- A planting at the finitely many points that m marks covers the game win, with loads ε and heaps ε'. -/
def Planted (ν : (z : Z) → PMF (V z)) (m : Z → Bool) (win : Table V → Y → Prop) (ε ε' : ℝ) : Prop :=
  {z | m z}.Finite ∧ ∀ (Ω : Type) (τ : PMF Ω) (tab : Ω → Table V) put o, Fresh τ tab put ν o → (∀ z, m z → o z) →
    ∃ P : Planting Ω Y, Serves P τ tab (fun w y => win (tab w) y) m ε ε'

/-- **Adaptive soundness, running transcript.** A chain with no digest: the input of a challenge and the rest of the table fix its
lucky set. The transcript names at most r last calls. -/
def Running : Prop := ∀ (Z G K α Y : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (E : Env G RG) a
  (P : PublicCoin V α Y) (C : Select.Chain V K (J := 0) fun _ => Unit) [∀ k, Fintype (C.Cell k)] o m win (names : Y → Finset K) p
  (q d h n r r₀ : ℕ) (ε ε₀ : ℝ), 0 ≤ ε → 0 ≤ ε₀ → Tabled E a → C.Ok ν o ε → Planted ν m win ε₀ (r₀ * ε₀) →
  (∀ z, m z → ¬ o (C.cell z)) → (∀ y, (names y).card ≤ r) → let o' z := m z || o (C.cell z)
  Player a o' q d h p → P.Ok o' n → P.Forces ν (fun g y => win g y ∨ ∃ k ∈ names y, C.lucky g Fin.elim0 k) →
  P.cheats ν E p ≤ Core.work q d (h + n + r + r₀) * max ε ε₀
/-- **Adaptive soundness, digests.** The game win and the choice of the lucky challenge read the transcript and the points that m
marks. One use of Vrf.Select.chains serves all challenges, at the largest of their shares. -/
def Chained : Prop := ∀ (Z G K α Y : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (E : Env G RG) a
  (P : PublicCoin V α Y) (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (C : Select.Chain V K D)
  [∀ k, Fintype (C.Cell k)] o m win (script : Table V → Y → (Fin J → Z) × K) p (q d h n r₀ : ℕ) (ε ε₀ M : ℝ),
  0 ≤ ε → 0 ≤ ε₀ → 0 < M → (∀ i, M ≤ card (D i)) → Tabled E a → C.Ok ν o ε → Planted ν m win ε₀ (r₀ * ε₀) →
  (∀ z, m z → ¬ o (C.cell z)) → (∀ g g' y, (∀ z, m z → g' z = g z) → script g' y = script g y ∧ (win g' y ↔ win g y)) →
  let o' z := m z || o (C.cell z)
  Player a o' q d h p → P.Ok o' n → P.Forces ν (fun g y => win g y ∨ C.Hit g (script g y).1 (script g y).2) →
  P.cheats ν E p ≤ Core.work q d (h + n + r₀) * ε₀ +
    (if C.Apart then chainBound else sharedBound) (Core.work q d (h + n + 1)) ε M J

/-! ## VOLE in the head -/
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} (O : Ops R Z V) (E₀ : Env Z V) {ε : ℝ} (D : R.Doom ε)
/-- The chance that the verifier accepts a statement that is false beside the messages of the proof. -/
def Ops.cheats (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) (R.St × Proof O)) : ℝ :=
  Vole.cheats (Core.beside E₀ E) p (fun x => Core.left (O.verify x.1 x.2)) fun x => D.False x.1 x.2.later.m0 x.2.later.m1
/-- The bound b holds beside each side world. All calls to the oracles of the proof count. -/
def Ops.QSound (b : (q d h : ℕ) → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) a p q d h,
  Tabled E a → Player a Qrom.all q d h p → O.cheats E₀ D E p ≤ b q d h
end
/-- The bound passes to the game of Vrf.Nizk. -/
def ToSystem : Prop := ∀ (Z St W K : Type) (V : Z → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (O : Ops R Z V) F
  (U : Outer R St W K) once t (ε : ℝ) (D : R.Doom ε) b (G : Type) (RG : G → Type) (E : Env G RG) a B q d h, U.Dooms D →
  Tabled E a → Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  (∀ E₀, O.QSound E₀ D b → (O.system F U once t).sound (Core.beside E E₀) B ≤ b q d h) ∧
  ∀ ν, O.QSound (.random ν) D b → (O.system F U once t).sound (Nizk.rom E ν) B ≤ b q d h

/-- The work, with the verifier's calls counted twice. -/
def work (S : Shape) (R : Rel S.K S.Wit S.Pad) (q d h : ℕ) : ℝ := Core.work q d (h + 2 * nv S R)
abbrev LeanForm.running (F : LeanForm) (e : Script (S := F.S) F.R F.z.Salt ↪ F.z.D) := leanOps F.G F.z (Vole.running (S := F.S) F.R _ e) F.sa F.co
abbrev Whole.running (F : Whole) (e : Script (S := F.S) F.R F.z.Salt ↪ F.z.D) :=
  wholeOps F.G F.z F.tree F.cap (Vole.running (S := F.S) F.R _ e) F.sa F.co
/-- The share of ambiguous leaves, from Count.Leaves5b. -/
def leafErr (S : Shape) : ℝ := card S.Seed / (2 * card S.Com)
/-- Both chains of challenges, where a first message fixes n points except for the share ε₀. A running transcript needs
statements and messages of bounded length, and points in X.D that hold whole transcripts. -/
def Both {S : Shape} {R : Rel S.K S.Wit S.Pad} (z : Sizes) {X : Space (S := S)} (sa : Salting R.St X.Sent X.Salt)
    (O : X.Chain R → Ops R (Pt R X) Pt.Ans) {ε : ℝ} (D : R.Doom ε) (n ε₀ : ℝ) : Prop :=
  (∀ e, (O (running R X e)).QSound (.random Pt.law) D fun q d h => work S R q d h * max (roundErr S z n ε) ε₀) ∧
  ∀ M : ℝ, 0 < M → (X.binds ∨ sa.Room M) → M ≤ card X.D → (O (digests R X)).QSound (.random Pt.law) D fun q d h =>
    work S R q d h * ε₀ + chainBound (work S R q d h) (roundErr S z n ε) M (R.more + 4)
/-- **One tree**, with the lucky sets of Statement/Rounds.lean. -/
def WholeQuantum : Prop := ∀ (F : Whole) (ε : ℝ) (D : F.R.Doom ε), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) →
  Both (S := F.S) F.z F.sa (wholeOps F.G F.z F.tree F.cap · F.sa F.co) D (card F.G.Chal) (leafErr F.S)
/-- **The slim proof with long commitments.** -/
def LongQuantum : Prop := ∀ (F : LeanForm) (ε : ℝ) (D : F.R.Doom ε), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) →
  Both (S := F.S) F.z F.sa (leanOps F.G F.z · F.sa F.co) D (card F.G.Chal) (leafErr F.S)
/-- **The slim proof**, with commitments of 136 bits or more. -/
def LeanQuantum : Prop := ∀ (F : LeanForm) (ε : ℝ) (D : F.R.Doom ε) (x : Fin F.G.τ → ℕ), Function.Injective F.G.lift →
  F.R.Graded (F.dm + 1) → card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
  (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  Both (S := F.S) F.z F.sa (leanOps F.G F.z · F.sa F.co) D (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) (1 / 2 ^ 134)
/-- **ε = 2^-128** at each set among which lean.price chooses. -/
def LeanQuantumAt : Prop := ∀ (F : LeanForm) (b : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), F.toForm.Page b → F.toForm.Ground b →
  card F.Head = 128 → F.R.Graded (F.dm + 1) → ∀ y ∈ sets, F.Shaped y →
  (∀ e, (F.running e).QSound (.random Pt.law) D fun q d h => work F.S F.R q d h / 2 ^ 128) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → F.ops.QSound (.random Pt.law) D fun q d h =>
    work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) (F.R.more + 4))
/-- On one tree with 128-bit seeds, 256-bit commitments, b ≤ 128 and d·2^128 ≤ 2^(b + g), ε = 2^-128 as well. -/
def WholeQuantumAt : Prop := ∀ (F : Whole) (b : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), F.toForm.Page b → F.toForm.Ground b →
  b ≤ 128 → card F.Seed = 2 ^ 128 → card F.Com = 2 ^ 256 → F.R.Graded (F.dm + 1) →
  ∀ e, (F.running e).QSound (.random Pt.law) D fun q d h => work F.S F.R q d h / 2 ^ 128
/-- With g further bits, as in ref.py, ε is that of Theorem 1 of d-symmetric, or ε_leaf if that is larger. -/
def WholeQuantumBits : Prop := ∀ (F : Whole) (b g : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den →
  F.R.Graded (F.dm + 1) → let ε := max ((2 : ℝ) ^ (3 * b - 512 : ℤ) / 6) (max ((2 : ℝ) ^ (-128 : ℤ)) (F.toForm.d / 2 ^ (b + g)))
  (∀ e, (F.running e).QSound (.random Pt.law) D fun q d h => work F.S F.R q d h * max ε (leafErr F.S)) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → F.ops.QSound (.random Pt.law) D fun q d h =>
    work F.S F.R q d h * leafErr F.S + chainBound (work F.S F.R q d h) ε (2 ^ 256) (F.R.more + 4))
/-- For a list of polynomials that includes w² + w, the bound is on statements with no witness. -/
def LeanSystemAt : Prop := ∀ (F : LeanForm) (b : ℕ), F.toForm.Page b → F.toForm.Ground b → card F.Head = 128 → F.R.Graded (F.dm + 1) →
  F.R.Flat → F.R.Boolean → (F.z.binds ∨ F.sa.Room (2 ^ 256)) → ∀ y ∈ sets, F.Shaped y →
  ∀ m (G : Type) (RG : G → Type) (E : Env G RG) a B q d h, Tabled E a → Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  (F.system (Outer.fixed (S := F.S) F.R m)).sound (Nizk.rom E Pt.law) B ≤
    work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) 4
end Vrf.Vole
