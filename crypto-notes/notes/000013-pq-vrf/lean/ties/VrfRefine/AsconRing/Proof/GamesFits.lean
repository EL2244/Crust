import VrfRefine.AsconRing.Statement.Wire
import Vrf.Vole.Proof.Val
/-! # Code with the laws of the model -/
noncomputable section
namespace VrfRefine.AsconRing.Wire
open Classical Common Vrf.Core Function
open Vrf.Vole (val)
variable {Q : Type} {R : Q → Type} {M : Ring Q R} (w : Wire M)
structure Exact : Prop where
  (pk : w.pk.Bijective) (sk : w.sk.Bijective) (inp : w.inp.Injective) (msg : w.msg.Injective)
  (write : ∀ l x m π, NoDraw (w.write l x m π)) (eval : ∀ s x, NoDraw (M.eval s x)) (verify : ∀ l x m π, NoDraw (M.verify l x m π))
/-- At the tables g the code c has the laws of M. -/
structure Fits (c : w.Code) (g : (z : Q) → R z) : Prop where
  keygen : c.keygen.map (Prod.map w.pk w.sk) = fixed g M.keygen
  eval : ∀ s x, c.eval s x = val g (M.eval (w.sk s) (w.inp x))
  prove : ∀ k ∈ c.keygen.support, ∀ l, k.1 ∈ l → ∀ x m a,
    (c.prove k.2 l x m a).map (fun r => (r, r.1.map w.read, r.2)) =
      (fixed g (M.prove (w.sk k.2) (l.map w.pk) (w.inp x) (w.msg m) a)).map fun r =>
        ((r.1.map fun π => val g (w.write (l.map w.pk) (w.inp x) (w.msg m) π), r.2), r)
  sound : ∀ l x m π, c.verify l x m π ≠ none → c.verify l x m π = val g (M.verify (l.map w.pk) (w.inp x) (w.msg m) (w.read π))
  verify : ∀ l x m π, val g (w.write (l.map w.pk) (w.inp x) (w.msg m) (w.read π)) = π →
    c.verify l x m π = val g (M.verify (l.map w.pk) (w.inp x) (w.msg m) (w.read π))
end VrfRefine.AsconRing.Wire
