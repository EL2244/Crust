import SymmetricActions.Protocol.Wires

/-! # Chains of gadgets -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n m : ℕ} {I : Type}

/-- Some sharing of 1 vanishes at all leaves whose claims are neither empty nor in `Λ`. -/
def Line.SatisfiedBy (L : Line n I) (Λ : Claim n → Prop) : Prop :=
  ∃ c, L.IsSharing 1 c ∧ ∀ e, c e ≠ 0 → L.claim e = ∅ ∨ Λ (L.claim e)

/-- The gadgets `0, …, m`, and the leaf that Bob reads at the end. -/
structure Program (n : ℕ) (I : Type) (m : ℕ) where
  gadget : Fin (m + 1) → Gadget n I
  result : Leaf n I

namespace Program
variable (P : Program n I m)

/-- The line from which the parties start. -/
def premise : Line n I := (P.gadget 0).source

/-- The claim under which Bob reads the secret at the end. -/
def conclusion : Claim n := (P.gadget (Fin.last m)).target.claim P.result

/-- Each gadget starts where the one before ends. In the last line, the secret is the share that Bob reads. -/
structure Valid : Prop where
  gadget : ∀ i, (P.gadget i).Valid
  linked : ∀ j : Fin m, (P.gadget j.succ).source = (P.gadget j.castSucc).target
  satisfiable : ∃ c, P.premise.IsSharing 1 c
  result : ∀ s c, (P.gadget (Fin.last m)).target.IsSharing s c → c P.result = s

/-- Gadget 0 is the identity gadget, and true claims satisfy the premise only if the conclusion is true. This is needed only to
break the protocol on easy objects. -/
structure Opens : Prop where
  target : (P.gadget 0).target = P.premise
  wire : ∀ z, (P.gadget 0).wire z = .sum (P.premise.claim (z, none)) none (z, none) [(z, none)]
  sound : ∀ K c, P.premise.IsSharing 1 c → (∀ z, c (z, none) ≠ 0 → (P.premise.claim (z, none)).TrueIn K) → P.conclusion.TrueIn K

variable {P} in
theorem Valid.one (h : P.Valid) (i : Fin (m + 1)) : ∃ c, (P.gadget i).source.IsSharing 1 c := by
  induction i using Fin.induction with
  | zero => exact h.satisfiable
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd, -⟩ := (h.gadget _).exists_image hc
    exact ⟨d, h.linked j ▸ hd⟩

end Program
end SymmetricActions.Cards
