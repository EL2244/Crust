import Vrf.Transparency.Statement.Wrapper
import Vrf.Vole.Statement.Complete
/-! # The list proof on a running transcript (proofs.md, section 1: the whole transcript is hashed for each challenge) -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Transparency.Lists
namespace Lists
variable {F : Whole} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
variable (F L) in
/-- A way to write whole transcripts one to one as inputs of the hash. -/
abbrev Writes := Script (S := (wrap F L).S) L.rel F.z.Sent ↪ F.z.D
/-- The proof of `Use.system`, except that each challenge is a hash of the statement, the salt and all messages so far. -/
def Use.running (U : L.Use Wit) (e : Writes F L) := ((wrap F L).running e).system
  (wholeFaker F.G (wrap F L).z F.tree F.cap (Vole.running (S := (wrap F L).S) L.rel _ e) e rfl _ _) U.outer False F.t
end Lists
/-- **Theorem 1 against quantum queries,** on a running transcript: `q` of them in `d` rounds and `h` classical ones, beside any
side world. A list with no witness is accepted with chance at most `3W/2^128` for the work `W`, whatever the number of rounds. -/
def Theorem1Running : Prop := ∀ (F : Whole) (T R J W Wit : Type) [Fintype T] [Fintype W] (z : Size)
  (L : Lists F.G.K (Empty ⊕ T) R J W z) (U : L.Use Wit) (e : Writes F L) (G : Type) (RG : G → Type) (E : Common.Env G RG) a B q d h,
  Sized F → Fit F L → U.Reads → Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  (U.running e).sound (Nizk.rom E Pt.law) B ≤ 3 * work (wrap F L).S L.rel q d h / 2 ^ 128
/-- An honest proof on a running transcript fails only if no counter passes. -/
def RunningComplete : Prop := ∀ (F : Whole) (T R J W Wit : Type) [Fintype T] [Fintype W] (z : Size)
  (L : Lists F.G.K (Empty ⊕ T) R J W z) (U : L.Use Wit) (e : Writes F L), Sized F → Fit F L →
  (U.running e).Complete Pt.law (stall F.z (valid F.G F.z (Fits F.G F.tree F.cap)))
end Vrf.Transparency
