import Vrf.Symmetric.ManyCrate.Statement.Ideal
import Vrf.Symmetric.Written.Statement.Quantum
/-! # The quantum bound for many owners, on bytes

The bounds for m owners under one set hold for the crate on bytes, with the named typed attacker inside each root. -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vrf.Core Vole Qrom Quantum AsconVrf Vrf.Ascon
open Cipher (Dg Pt ideal)
open Owners (keyErr)
/-- A claim on m owners at each set, for inputs with distinct strings, q calls in d layers, h classical ones and n messages. -/
def EachCrowd (C : ∀ (s : Size) (In : Type) [Fintype In] [Fintype (Pt (P s In))] [Fintype (St In)], (In → Bytes) →
    (_m _q _d _h _n : ℕ) → Prop) : Prop :=
  ∀ (s : Size) (In : Type) [Fintype In] [Fintype (Pt (P s In))] [Fintype (St In)] (bytes : In → Bytes) (m q d h n : ℕ),
    bytes.Injective → C s In bytes m q d h n
/-- **The crate on bytes against quantum queries, for m owners,** with the root of CrateQuantum and CrateTester. -/
def ManyQuantum : Prop := EachCrowd fun s In _ _ _ bytes m q d h n => ∀ ν, 0 < ν → let u := setting s
  let root (B : Owners.Foe In u m) := Owners.root ν B q d h n
  (simulator s bytes m (Owners.honestly In u m)).Still (fun _ => (unif Dg).map str) 3 ∧
  (∀ A : Foe s bytes m, Fits Sum.isLeft Sum.isRight q d h n A → let B := within (playerLayer s bytes m) A
    Fits Sum.isLeft Sum.isRight q d h n B ∧ deltaOf s bytes m (Owners.honestly In u m) A ≤ root B + keyErr m) ∧
  ∀ A : Tester s bytes m, Fits Sum.isLeft Sum.isRight q d h n A → let B := Owners.answering (within (testerLayer s bytes m) A)
    (∀ b, Fits Sum.isLeft Sum.isRight q d h n (B b)) ∧ |advantage s bytes m A| ≤ root (B true) + root (B false) + 2 * keyErr m
/-- What Ascon's permutation adds to the chance of the predictor with g guesses at an ideal one. -/
def added {In : Type} [Fintype In] {u : Setting} [Fintype (Pt (params In u))] [Fintype (St In)] {m : ℕ} (B : Owners.Caller In u m)
    (g : ℕ) : ℝ := let S := Owners.probedOn In u m
  S.chance (beside (aesWorld In u) (.fixed (both Ascon.P))) (S.predicts g) (Owners.predictorOn B 2) -
    S.chance (idealWorld expand In (ideal _)) (S.predicts g) (Owners.predictorOn B 2)
/-- **The figures of CrateJoined and TesterJoined for m owners, on bytes,** for attackers that call Ascon's permutation. -/
def ManyJoined : Prop := EachCrowd fun s In _ _ _ bytes m q d h n => n + m < 2 ^ 64 → let u := setting s
  let W := Owners.idealWork In u m q d h n
  ∀ r ∈ [(64, 34), (32, 54)], n ≤ 2 ^ r.1 → W ≤ 2 ^ 122 → let z : ℝ := 1 / 2 ^ r.2 + m * Fintype.card In / 2 ^ 320
  let root (γ : ℝ) := √((4 * d + 1) * (499 * W / 2 ^ 128 + z + γ))
  (∀ A : FoeOn s bytes m, Fits oracles messages q d h n A →
    let B : Owners.Caller In u m := within (passingLayer Perm (playerLayer s bytes m)) A
    let γ := added B (q + 1); let δ := deltaOf s bytes m (Owners.honestly In u m) (solved (both Ascon.P) A)
    Fits oracles messages q d h n B ∧ δ ≤ root γ + keyErr m ∧
    ((4 * d + 1) * W ≤ 2 ^ 117 → (4 * d + 1) * z ≤ 1 / 2 ^ 8 → δ ≤ 1 / 2 + √((4 * d + 1) * γ) + keyErr m)) ∧
  ∀ A : TesterOn s bytes m, Fits oracles messages q d h n A →
    let B := Owners.TesterOn.answering (In := In) (u := u) (within (passingLayer Perm (testerLayer s bytes m)) A)
    (∀ b, Fits oracles messages q d h n (B b)) ∧ |advantage s bytes m (solved (both Ascon.P) A)| ≤
      root (added (B true) (q + 1)) + root (added (B false) (q + 1)) + 2 * keyErr m
end Vrf.Symmetric.Coded
