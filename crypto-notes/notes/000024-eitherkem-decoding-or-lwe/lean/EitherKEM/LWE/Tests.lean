import EitherKEM.LWE.TestRun
import OneInstance.Scheme.TestCost
/-!
# The cost of a test (Step 6 of Theorem 11.5)

A test of the hybrid argument has its secret vectors and the choices of the experiment built in. A circuit computes the
syndromes, writes the matrix into its blocks and adds the messages to the challenges. Then the attacker is run once.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM Circuits
open Complexity (HasCirc IsProj)
open Cryptography.Noise (isProj_entry)
open OneInstance (BlackBox ℓB)
variable {L : Level} [L.Listed] {J : ℕ}

/-- What an experiment receives. -/
abbrev Syndromes (L : Level) (J : ℕ) : Type := L.lwe.TestMatrix × (Fin J → L.lwe.Challenge)

/-! ## From any experiment to its tests -/

section
variable {O Q Y Z : Type} [Wired Q] [Wired Y] [Wired Z] {classical : Prop} {E : L.lwe.Experiment J O} {F : O → Prop}
  {T r r' s s' : ℕ}

/-- Run one circuit, and go on with its input and its output. -/
theorem blackBox_share {f : (Q → Law Bool) → Y → Law Z} {g : (Q → Law Bool) → Y × Z → Law Bool} (hf : BlackBox f r s)
    (hg : BlackBox g r' s') : BlackBox (fun A y => (f A y).bind fun z => g A (y, z)) (r + r') (s + s') :=
  hf.bind (G := fun A y z => g A (y, z)) hg

theorem solver_blackBox {G : (Q → Law Bool) → Y → Law Bool} {A : Q → Law Bool} {test : Y → Law Bool}
    (box : BlackBox G r s) (h : Solver classical A T) (same : ∀ y, test y = G A y) :
    Solver classical test (r * T + s) := funext same ▸ solvers_costsAdd classical box h

theorem blackBox_challenges :
    BlackBox (fun _ : Syndromes L J → Law Bool => L.lwe.challenges J) 0 (L.d * J) := by
  have one : ℓB * L.lwe.syndromeGates ≤ L.d := by cost_at L
  refine (BlackBox.pi fun _ : Fin J => .pi fun _ : Fin ℓB => L.lwe.blackBox_syndrome).mono (by simp) ?_
  rw [Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  exact Nat.mul_le_mul_right J one

variable (h : Solver classical (fun p : Syndromes L J => (E p.1 p.2).map fun o => decide (F o)) T)
include h

theorem solver_keyTest (i) : Solver classical (L.lwe.keyTest E F i) (2 ^ 42 + L.d * J + T) := by
  have own : L.lwe.ℓA * L.lwe.syndromeGates ≤ 2 ^ 42 := by cost_at L
  have given := IsProj.id (α := (L.lwe.TestMatrix × L.lwe.TestVector) × (Fin L.lwe.ℓA → L.lwe.TestVector))
  have key := (L.lwe.isProj_keyMatrix.comp (given.fst.fst.prodMk given.snd)).hasCirc (s := 0)
  have rest := (blackBox_share (blackBox_challenges (L := L) (J := J)) .self).comp key
  have whole := blackBox_share (L.lwe.blackBox_insertAt i) rest
  refine (solver_blackBox whole h fun x => ?_).mono (by omega)
  simp only [OneInstance.Parameters.keyTest, OneInstance.Parameters.withKey, Law.bind_map]

theorem solver_challengeTest (c j) : Solver classical (L.lwe.challengeTest E F c j) (2 ^ 42 + L.d * J + T) := by
  have own : ℓB * L.lwe.syndromeGates ≤ 2 ^ 42 := by cost_at L
  have given := IsProj.id (α := ((L.lwe.TestMatrix × L.lwe.TestVector) × L.lwe.Challenge) × (Fin J → L.lwe.Challenge))
  have run := (BlackBox.self (R := Bool)).comp (s' := 0)
    (given.fst.fst.fst.prodMk (given.snd.update c given.fst.snd)).hasCirc
  have rest := blackBox_share ((blackBox_challenges (L := L) (J := J)).comp (s' := 0) IsProj.id.fst.fst.hasCirc) run
  have whole := blackBox_share (L.lwe.blackBox_insertAt j) rest
  refine (solver_blackBox whole h fun x => ?_).mono (by omega)
  simp only [OneInstance.Parameters.challengeTest, OneInstance.Parameters.withChallenge, Law.bind_map]

end

/-! ## Our experiment -/

omit [L.Listed] in
theorem runCost_le (u : Usage) : 2 ^ 42 + L.d * J + (2 ^ 46 + runCost L u) ≤ L.Trun u J - 2 ^ 50 := by
  rw [runCost, Level.Trun, Nat.mul_add, Nat.mul_assoc 3 L.d J]
  omega

variable (X : L.Implementation) (B : L.LWEAttacker J) (few : J ≤ 2 ^ 20)
include few

theorem hasCirc_material (ω : Choices L J) : HasCirc (fun p : Syndromes L J =>
    ((blocksFor ω.blocks (squareOf p.1), (ω.shown p.1 p.2).pk, (ω.shown p.1 p.2).core) : Material L J)) (2 ^ 45) := by
  have given := IsProj.id (α := Syndromes L J)
  have blocks : IsProj fun p : Syndromes L J => blocksFor ω.blocks (squareOf p.1) := .pi fun j => by
    simp only [blocksFor, overwrite]
    split_ifs
    exacts [(isProj_pack (.pi (isProj_entry given.fst (inl j)))).extend _ (.const _), .const _]
  have pk := (IsProj.const ω.seed).sumElim
    (isProj_pack (.pi fun p : Fin L.ℓA × Fin L.n => isProj_entry given.fst (inr p.1) p.2))
  have core (c : Fin J) : HasCirc (fun p : Syndromes L J => (ω.shown p.1 p.2).core c) (2 ^ 25) := by
    have body := HasCirc.pi_const (f := fun p : Syndromes L J => uncurry (p.2 c + encode (ω.point c ∘ inr))) fun p =>
      hasCirc_residue_add ((isProj_at (isProj_at (isProj_at given.snd c) p.1) p.2).hasCirc (s := 0))
        ((IsProj.const _).hasCirc (s := 0))
    have whole := ((IsProj.const (ω.point c ∘ inl)).sumElim
      ((IsProj.const (ω.tag c)).sumElim (isProj_pack IsProj.id))).comp_circ body
    exact whole.mono (by cost_at L)
  exact ((blocks.hasCirc (s := 0)).prodMk ((pk.hasCirc (s := 0)).prodMk (.pi_const core))).mono
    (by rw [Fintype.card_fin]; omega)

variable (seed ζ : Seed) (measured : Bool) (S : Fin J → Prop)

theorem experiment_computed : Solver (B.gates = 0)
    (fun p : Syndromes L J => (experiment X B seed ζ measured p.1 p.2).map fun stopped =>
      @decide (∃ c, S c ∧ c ∈ stopped) (propDecidable _)) (2 ^ 46 + runCost L (usage B)) := by
  simp only [experiment, Law.bind_map]
  refine .draw (choices seed ζ) fun ω => ?_
  have short := len_material (L := L) few
  have run := (Solver.test (isTest_runOn X B few ω measured S)).mono (d := 2 ^ 42 + runCost L (usage B)) (by omega)
  refine (solver_blackBox (BlackBox.self.comp (hasCirc_material few ω)) run fun p => ?_).mono (by omega)
  exact congrArg (ω.run X B measured p.1 p.2).map (funext fun _ => decide_eq_decide.2 .rfl)

/-- **Step 6, for the key.** -/
theorem keyTest_computed (i) : Solver (B.gates = 0)
    (L.lwe.keyTest (experiment X B seed ζ measured) (fun stopped => ∃ c, S c ∧ c ∈ stopped) i)
    (L.Trun (usage B) J - 2 ^ 50) :=
  (solver_keyTest (experiment_computed X B few seed ζ measured S) i).mono (runCost_le ..)

/-- **Step 6, for a challenge.** -/
theorem challengeTest_computed (c j) : Solver (B.gates = 0)
    (L.lwe.challengeTest (experiment X B seed ζ measured) (fun stopped => ∃ c, S c ∧ c ∈ stopped) c j)
    (L.Trun (usage B) J - 2 ^ 50) :=
  (solver_challengeTest (experiment_computed X B few seed ζ measured S) c j).mono (runCost_le ..)

end EitherKEM.LWE
