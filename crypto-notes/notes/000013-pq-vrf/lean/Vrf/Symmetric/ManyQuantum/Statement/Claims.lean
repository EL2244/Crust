import Vrf.Symmetric.ManyQuantum.Statement.Told
import Vrf.Qrom.Statement.Played
/-! # The claims for many owners -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Common Vole Qrom
open Vrf.Core hiding Played
open Nizk (rom)

/-- A claim on each frame, each simulator of proofs and each number of owners. -/
def Each (C : ∀ {G Z : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V}, D.Mimic → ℕ → Env G RG → ((z : Z) → PMF (V z)) → Prop) : Prop :=
  EachTold fun D E ν => ∀ (X : D.Mimic) m, X.Ok → C X m E ν
/-- **Values with proofs.** The player has q slots in d layers, j calls of Z in a routine, h classical ones, and n requests in all. -/
def Values : Prop := Each fun {_ _ _ _ D} X m E ν => ∀ ω η, (X.sim m ω).Still (fun _ => η) 1 ∧
  ∀ ε (A : (D.crowd m).Player Prop) j q d h n, X.Hides ν ε → (∀ k, Counted Sum.isLeft onZ j q d h (A k)) → Sends Sum.isLeft A n →
  (X.sim m ω).delta (rom E ν) (fun _ => η) A ≤
    ε j q d h n + D.F.keyed.flawed m D.good (rom E ν) + D.F.keyed.tellingAny m (rom E ν) ω η ((X.teller m).run A)
/-- **Outputs.** No value has a chance above ρ, and no ideal public key a chance above ρ'. -/
def Outputs : Prop := Each fun {_ _ _ _ D} X m E ν => ∀ (Y : Type) (μ : PMF Y) ω η (ρ ρ' : ℝ), 0 ≤ ρ → Spread η ρ → Spread ω ρ' →
  (X.simulator m Y ω η).Still (fun _ => μ) 3 ∧ ∀ ε (A : (D.outputsAny m Y).Player Prop) j j' q d h h' n, X.Hides ν ε →
  (∀ k, Counted Sum.isLeft (belowOuter onZ) j q d h (A k)) → (∀ k, Counted Sum.isLeft Normal.onHash j' q d h' (A k)) → Sends Sum.isLeft A n →
  (X.simulator m Y ω η).delta (Normal.world (rom E ν) _ μ) (fun _ => μ) A ≤ ε j q d h n + D.F.keyed.flawed m D.good (rom E ν) +
    D.F.keyed.tellingAny m (rom E ν) ω η (X.reduce m μ A) + √(work (j' * q) d h' * ρ) + m.choose 2 * ρ'
/-- **The teller lifts,** as one circuit for all public keys. Its calls of G grow by r for each key and w for each statement. -/
def TellerLifts : Prop := Each fun {_ _ _ _ D} X m _ _ => ∀ (A : (D.crowd m).Player Prop) j q d h n, Sends Sum.isLeft A n →
  let B := (X.teller m).run A; let a := (D.F.keyed.testedAny m).mark
  (∀ pk, Law.Calls asks (B pk) n) ∧ (Played Sum.isLeft onZ j q d h A → Played a tests j q d h B) ∧
  ∀ o r w, Played Sum.isLeft (onG o) j q d h A → (∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) →
    (∀ pk c x y, Law.Calls o (D.F.claim pk c x y) w) → (∀ s k, Law.Calls o (D.F.witness s k) 0) →
    Played a (hashes o) j q d (m * r + (1 + w) * n + h) B
/-- The player that holds H′ keeps all counts. -/
def HolderLifts : Prop := EachTold fun D _ _ => ∀ m (Y : Type) (μ : PMF Y) (A : (D.outputsAny m Y).Player Prop) n, Sends Sum.isLeft A n →
  let B : (D.crowd m).Player Prop := (Normal.toValues id Normal.named μ).run A
  Sends Sum.isLeft B n ∧ ∀ o j q d h, (∀ c, o (.inr c) = false) → Played Sum.isLeft (belowOuter o) j q d h A → Played Sum.isLeft o j q d h B
/-- **Pseudorandomness** is at most δ at two players, which keep the tester's counts. -/
def Tested : Prop := EachTold fun D _ _ => ∀ m (Y : Type) (μ : PMF Y) (M : (D.outputsAny m Y).Sim) E (A : (D.outputsAny m Y).Tester),
  let B (b : Bool) := ((D.outputsAny m Y).answers (fun _ => μ) b).run A
  |(D.outputsAny m Y).pseudorandom E (fun _ => μ) A| ≤ M.delta E (fun _ => μ) (B true) + M.delta E (fun _ => μ) (B false) ∧
  ∀ b n, Sends Sum.isLeft A n → Sends Sum.isLeft (B b) n ∧ ∀ (o : _ → Bool) j q d h,
    Played Sum.isLeft (Sum.elim o fun _ => false) j q d h A → Played Sum.isLeft (Sum.elim o fun _ => false) j q d h (B b)
/-- **Names cost nothing.** -/
def NamedValues : Prop := Each fun {_ _ _ _ D} X m E ν => ∀ [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) c ω η,
  N.Ok ν c → (N.simAny X m ω).Still (fun _ => η) (c + 1) ∧
  ∀ A : (N.crowd m).Player Prop, let B := (N.renamerAny m).run A
    (N.simAny X m ω).delta (rom E ν) (fun _ => η) A = (X.sim m ω).delta (rom E ν) (fun _ => η) B ∧
    ∀ n, Sends Sum.isLeft A n → Sends Sum.isLeft B n ∧
    ∀ j q d h, (Played Sum.isLeft onZ j q d h A → Played Sum.isLeft onZ j q d h B) ∧
      ∀ o r, Played Sum.isLeft Sum.isLeft j q d h A → (∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) →
        (∀ b s, Law.Calls o (D.F.flips (fun _ => pure b) s) 1) → Played Sum.isLeft (onG o) j q d (m * r + h) B
/-- **Outputs, with named hashes.** -/
def NamedOutputs : Prop := Each fun {_ _ _ _ D} X m E ν => ∀ [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) c
  (Y : Type) (μ : PMF Y) ω η (ρ ρ' : ℝ), N.Ok ν c → 0 ≤ ρ → Spread η ρ → Spread ω ρ' →
  (N.simulatorAny X m Y ω η).Still (fun _ => μ) (max (c + 1) 3) ∧ ∀ ε (A : (N.outputsAny m Y).Player Prop) j j' q d h h' n, X.Hides ν ε →
  (∀ k, Counted Sum.isLeft (belowOuter onZ) j q d h (A k)) → (∀ k, Counted Sum.isLeft Normal.onHash j' q d h' (A k)) → Sends Sum.isLeft A n →
  (N.simulatorAny X m Y ω η).delta (Normal.world (rom E ν) _ μ) (fun _ => μ) A ≤ ε j q d h n + D.F.keyed.flawed m D.good (rom E ν) +
    D.F.keyed.tellingAny m (rom E ν) ω η (N.reduceAny X m μ A) + √(work (j' * q) d h' * ρ) + m.choose 2 * ρ'
/-- **The hashed forms are cases,** with a key for the coins of each owner or with none. -/
def Hashed : Prop := ∀ (G : Type) (RG : G → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) T e C sa co
  (M : Faker (hashed (R := R) (X := X) T e C sa co)) more (F : Frame RG _ _ _) U say back good y₀,
  let D := Told.keyed M more F U say back good y₀; let D' := Told.unkeyed M more F U say back good y₀
  D.tells.Ok ∧ D'.tells.Ok ∧ ∀ one ε, QHides M more one ε → D.tells.Hides Pt.law (hideAt one ε) ∧ D'.tells.Hides Pt.law (hideAt one ε)
end Vrf.Symmetric.Many
