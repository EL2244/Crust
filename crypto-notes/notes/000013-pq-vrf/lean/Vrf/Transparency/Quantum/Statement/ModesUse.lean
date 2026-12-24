import Vrf.Transparency.Quantum.Statement.Modes
import Vrf.Transparency.Quantum.Statement.Lifts
/-! # The ideal values at the terms of Theorems 2 to 4 -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype
open Quantum (Tabled)

/-- An honest public key has a second key, in the mean over the primitive. -/
def LonelyIdeal : Prop :=
  (∀ (X K S F C Sd Pf Z : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S]
    (inn out : K →+ F) (κ j : ℕ), Ideal.Sized κ inn out → κ ≤ 136 →
    (∀ W : Env _ (Hashes _ X F V), Tabled W all →
      (Ideal.ideally fun P => lonely (Alternating.labelling (S := S) (Ideal.keyed inn out P)) W j) ≤ 4 / 2 ^ (320 - κ)) ∧
    ∀ W : Env _ (Anchored.All.Ans X S F C Pf Sd V), Tabled W all →
      (Ideal.ideally fun P => lonely (Anchored.labelling (Ideal.keyed inn out P)) W j) ≤ 4 / 2 ^ (320 - κ)) ∧
  ∀ (X K S B Z : Type) (V : Z → Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    (p : Block.Padding X B) (j : ℕ) (W : Env _ (Hashes _ X B V)), card K ≤ card B → Tabled W all →
    (Block.ideally fun C : K → Equiv.Perm B => lonely (Block.labelling (S := S) C p) W j) ≤ 10 / card B
/-- Naming a public key of either Ascon form with two keys. -/
def DoublesPub : Prop := ∀ (K S F C Sd Pf Q : Type) (A : Q → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S]
    (inn out : K →+ F) (E : Env Q A) (j q d h m κ : ℕ) (D : Prog _ _ (List (Alternating.Pub S F))), Ideal.Sized κ inn out → κ ≤ 136 →
  Tabled E all → Counted all Sum.isLeft j q d h D → Leaves (·.length ≤ m) D → let ε := work (j * q) d (h + 3 * m : ℕ) / 2 ^ (320 - κ)
  (Ideal.ideally fun P => doubles (Alternating.labelling (Ideal.keyed inn out P)).opens E (Ideal.fixing P D)) ≤ ε ∧
  (Ideal.ideally fun P => doubles (Anchored.labelling (C := C) (P := Pf) (Sd := Sd) (Ideal.keyed inn out P)).opens E (Ideal.fixing P D)) ≤ ε
end Vrf.Transparency.Post
