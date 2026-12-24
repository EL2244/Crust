import Vrf.Vole.Statement.EndingsAt
import Vrf.Vole.Statement.Quantum
/-! # Soundness against quantum queries, for each ending

Adaptive soundness for the chains of Statement/Endings.lean, and for the same endings on a running
transcript. The bounds are those of Statement/Quantum.lean. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Fintype
open Quantum (Tabled)
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}

namespace Ending
variable (μ : Ending X)
variable (R) in
/-- The ending on a running transcript. With no third hash the transcript stops at the last message of the rounds. -/
def running (e : Script R X.Salt ↪ X.D) : X.Chain R :=
  { Vole.running R X e with
    chi h := (μ.chain R).chi (e h)
    third h a a0 := match μ with | two | least .. => pure h | _ => (Vole.running R X e).third h a a0
    last h i := (μ.chain R).last (e h) i }
variable {Z : Type} {V : Z → Type} (O : Ops R Z V) (E₀ : Env Z V) {ε : ℝ} (D : R.Doom ε)
/-- The verifier of the ending accepts a statement that is false beside the messages of the proof with chance at most b. -/
def QSound (b : (q d h : ℕ) → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) a p q d h,
  Tabled E a → Player a Qrom.all q d h p → Vole.cheats (Core.beside E₀ E) p (fun x : R.St × Proof O => Core.left (μ.verify O x.1 x.2))
    (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) ≤ b q d h
/-- Both chains of challenges. -/
def Both (z : Sizes) (sa : Salting R.St X.Sent X.Salt) (O : X.Chain R → Ops R (Pt R X) Pt.Ans) (n ε₀ : ℝ) : Prop :=
  (∀ e, μ.QSound (O (μ.running R e)) (.random Pt.law) D fun q d h => work S R q d h * max (roundErr S z n ε) ε₀) ∧
  ∀ M : ℝ, 0 < M → (X.binds ∨ sa.Room M) → M ≤ card X.D → μ.QSound (O (μ.chain R)) (.random Pt.law) D fun q d h =>
    work S R q d h * ε₀ + chainBound (work S R q d h) (roundErr S z n ε) M (R.more + 4)
end Ending
abbrev LeanForm.runsAt (F : LeanForm) (μ : Ending F.X) (e : Script (S := F.S) F.R F.z.Salt ↪ F.z.D) :=
  leanOps F.G F.z (μ.running (S := F.S) F.R e) F.sa F.co
abbrev Whole.runsAt (F : Whole) (μ : Ending F.X) (e : Script (S := F.S) F.R F.z.Salt ↪ F.z.D) :=
  wholeOps F.G F.z F.tree F.cap (μ.running (S := F.S) F.R e) F.sa F.co

/-- The plain ending gives the chains and the game of Statement/Quantum.lean, and all endings but `one` have its verifier. -/
def EndPlainQuantum : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)),
  (∀ e, (Ending.plain).running R e = running R X e) ∧ (Ending.plain).chain R = digests R X ∧
  ∀ (μ : Ending X) Z V (O : Ops R Z V) E₀ ε (D : R.Doom ε) b, ¬ μ matches .one .. → (μ.QSound O E₀ D b ↔ O.QSound E₀ D b)
/-- The bound passes to the game of Vrf.Nizk. -/
def EndToSystem : Prop := ∀ (Z St W K : Type) (V : Z → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (μ : Ending X)
  (O : Ops R Z V) F (U : Outer R St W K) once t (ε : ℝ) (D : R.Doom ε) b (G : Type) (RG : G → Type) (E : Env G RG) a B q d h, U.Dooms D →
  Tabled E a → Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  (∀ E₀, μ.QSound O E₀ D b → (μ.system O F U once t).sound (Core.beside E E₀) B ≤ b q d h) ∧
  ∀ ν, μ.QSound O (.random ν) D b → (μ.system O F U once t).sound (Nizk.rom E ν) B ≤ b q d h
/-- **Completeness** on a running transcript. -/
def EndRunComplete : Prop :=
  (∀ (F : LeanForm) (μ : Ending F.X) e (St W K : Type) (U : Outer (S := F.S) F.R St W K) A once t, μ.Ok (S := F.S) F.R → F.G.Exact →
    F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
    (μ.system (F.runsAt μ e) A U once t).Complete Pt.law (stall F.z (portion (μ.Valid fun _ => True)))) ∧
  ∀ (F : Whole) (μ : Ending F.X) e (St W K : Type) (U : Outer (S := F.S) F.R St W K) A once t, μ.Ok (S := F.S) F.R → F.G.Exact →
    F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
    (μ.system (F.runsAt μ e) A U once t).Complete Pt.law (stall F.z (portion (μ.Valid (Fits F.G F.tree F.cap))))
/-- **One tree.** -/
def WholeEndQuantum : Prop := ∀ (F : Whole) (μ : Ending F.X) (ε : ℝ) (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift →
  F.R.Graded (F.dm + 1) → μ.Both (S := F.S) D F.z F.sa (wholeOps F.G F.z F.tree F.cap · F.sa F.co) (card F.G.Chal) (leafErr F.S)
/-- **The slim proof with long commitments.** -/
def LongEndQuantum : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (ε : ℝ) (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift →
  F.R.Graded (F.dm + 1) → μ.Both (S := F.S) D F.z F.sa (leanOps F.G F.z · F.sa F.co) (card F.G.Chal) (leafErr F.S)
/-- **The slim proof**, with commitments of 136 bits or more. -/
def LeanEndQuantum : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (ε : ℝ) (D : F.R.Doom ε) (x : Fin F.G.τ → ℕ), μ.Ok (S := F.S) F.R →
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
  (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  μ.Both (S := F.S) D F.z F.sa (leanOps F.G F.z · F.sa F.co) (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) (1 / 2 ^ 134)
/-- **ε = 2^-128** at each set among which lean.price chooses. -/
def LeanEndQuantumAt : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (b : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), μ.Ok (S := F.S) F.R →
  F.toForm.Page b → F.toForm.Ground b → card F.Head = 128 → F.R.Graded (F.dm + 1) → ∀ y ∈ sets, F.Shaped y →
  (∀ e, μ.QSound (S := F.S) (F.runsAt μ e) (.random Pt.law) D fun q d h => work F.S F.R q d h / 2 ^ 128) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → μ.QSound (S := F.S) (F.opsAt μ) (.random Pt.law) D fun q d h =>
    work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) (F.R.more + 4))
/-- The test on one hash of 64 + b bits, that its top 64 bits are below 2^(b - 64) / d, has that density, and such
a hash cuts into its top bits and a challenge. -/
def GrindsOnce : Prop := ∀ (F : LeanForm) (b : ℕ), 64 ≤ b → card F.G.Chal = 2 ^ b → F.z.den = 2 ^ (64 + b) →
  F.z.num = 2 ^ (b - 64) / F.toForm.d * 2 ^ b → F.toForm.Ground b ∧ Nonempty (Fin F.z.num ≃ Fin (2 ^ (b - 64) / F.toForm.d) × F.G.Chal)
/-- On one tree with g further bits. At refSets, with one hash of 128 + g bits, 128-bit seeds and 256-bit commitments, the
error on a running transcript is at most 2.25 W/2^128. -/
def WholeEndQuantumBits : Prop := ∀ (F : Whole) (μ : Ending F.X) (b g : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), μ.Ok (S := F.S) F.R →
  F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den → F.R.Graded (F.dm + 1) →
  let ε := max ((2 : ℝ) ^ (3 * b - 512 : ℤ) / 6) (max ((2 : ℝ) ^ (-128 : ℤ)) (F.toForm.d / 2 ^ (b + g)))
  (∀ e, μ.QSound (S := F.S) (F.runsAt μ e) (.random Pt.law) D fun q d h => work F.S F.R q d h * max ε (leafErr F.S)) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → μ.QSound (S := F.S) (F.opsAt μ) (.random Pt.law) D fun q d h =>
    work F.S F.R q d h * leafErr F.S + chainBound (work F.S F.R q d h) ε (2 ^ 256) (F.R.more + 4)) ∧
  ((b, g, F.toForm.d) ∈ refSets → card F.Seed = 2 ^ 128 → card F.Com = 2 ^ 256 → max ε (leafErr F.S) ≤ 2.25 / 2 ^ 128)
end Vrf.Vole
