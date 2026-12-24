import PathHiding.Trees.Renaming
import Shared.Cryptography.Indist

/-!
# Encodings with a simulator (Section 6.2)

Path hiding is used in one form only: an encoding can be simulated from any one leaf, its co-path and the value at that leaf.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography PathHiding

/-- **Definition 6.3.** Besides `enc` and `read` there is a simulator, which is given a leaf, a co-path and a value. -/
structure SimEncoding (State Out : Type) (D : ℕ) extends Encoding State Out D where
  sim : Str D → (Fin D → State) → Out → Str coins → Str length

namespace SimEncoding
variable {State Out : Type} {D : ℕ}

def Simulatable (E : SimEncoding State Out D) (P : TreeProgram State Out) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ a z, law (E.enc a) ≈[S, ε] law (E.sim z (P.coPath a z) (P.value a z))

structure HasSize [Bits State] [Bits Out] (E : SimEncoding State Out D) (B : ℕ) : Prop where
  encoding : E.toEncoding.HasSize B
  sim : HasCirc (fun q : Str D × (Fin D → State) × Out × Str E.coins => E.sim q.1 q.2.1 q.2.2.1 q.2.2.2) B

theorem HasSize.mono [Bits State] [Bits Out] {E : SimEncoding State Out D} {B B' : ℕ} (h : E.HasSize B) (le : B ≤ B') :
    E.HasSize B' := ⟨h.encoding.mono le, h.sim.mono le⟩

/-! ## From path hiding

The companion paper (note 000033) enlarges a program so that a state can also consist of a leaf, a co-path and a value. The simulator encodes a
state of this new kind. -/

variable [Zero State] [Zero Out] {E : Encoding (Punctured State Out D) Out D} {P : TreeProgram State Out}

def ofPunctured (E : Encoding (Punctured State Out D) Out D) : SimEncoding State Out D :=
  { E with enc := fun a => E.enc (whole a), sim := fun z L o => E.enc (dummy z L o) }

theorem ofPunctured_correct (h : E.Correct (P.punctured D)) : (ofPunctured E).Correct P :=
  fun a ρ z => (h (whole a) ρ z).trans (P.value_whole a z)

theorem ofPunctured_simulatable {S : ℕ} {ε : ℝ} (h : E.HidesPath (P.punctured D) S ε) : (ofPunctured E).Simulatable P S ε :=
  fun a z => h z _ _ (P.agreeOff_dummy a z)

theorem ofPunctured_hasSize [Bits State] [Bits Out] {B : ℕ} (h : E.HasSize B) : (ofPunctured E).HasSize B where
  encoding := ⟨h.coins, h.length,
    h.enc.comp_proj (f := fun q : State × Str E.coins => (whole q.1, q.2)) (by unfold whole; fun_prop), h.read⟩
  sim := h.enc.comp_proj (f := fun q : Str D × (Fin D → State) × Out × Str E.coins => (dummy q.1 q.2.1 q.2.2.1, q.2.2.2))
    (by unfold dummy; fun_prop)

end SimEncoding
end NashFromLpn
