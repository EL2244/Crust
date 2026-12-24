import CoefficientMap
import Relayout
open Finset Polynomial
namespace AesProofSig
open AesBytes
variable {S : Type} [Field S] [Fintype S] [Algebra S LL]
attribute [local irreducible] NN xi be
/-- Any layout on the byte format's constants can be given its coefficients and omitted symbols. -/
theorem lay_fmt (hS : Fintype.card S = 2 ^ 16) {m j e c0 l : ℕ} (set : (m, j, e, c0) ∈ [(1, 4, 1, 2), (1, 8, 0, 1), (2, 4, 3, 2), (3, 4, 5, 2)])
    {P X Y Rw Q : Type} [Fintype Y] [Fintype Rw] [AddCommGroup Q] {nz} (pb : PubR S LL P (Fin 4) X Y Rw (Fin j) (Fin m) 2 nz 3) (hd : 1 ≤ pb.d)
    (h1 : ∀ b, pb.z b = xi b ∧ pb.ka b = algebraMap K LL (be b)) (h2 : ∀ i, pb.xs i = NN S ((e + 1) * i)) (z : pb.LayR l Q) :
    ∃ z' : pb.LayR l (Fin j → {c : Fin (pb.d + 1) // c0 ≤ c} → S), z'.tbl = z.tbl ∧ (∀ c, z'.mk' c = ∑ t, c t • NN S t) ∧
      (∀ W i c, z'.pj W i c = W i c) ∧ z'.fp = z.fp ∧ z'.Dt = z.Dt := by
  obtain ⟨z', a, b, c, d⟩ := relay pb z (fun t => NN S t) (fun _ => NN_deg _)
    (⟨⟨fun W i c => W i c, rfl⟩, fun _ _ => rfl⟩ : _ →+ (Fin j → {c : Fin (pb.d + 1) // c0 ≤ c} → S)) (by
      rw [show pb.z = _ from funext fun b => (h1 b).1, show pb.ka = _ from funext fun b => (h1 b).2, show pb.xs = _ from funext h2]
      exact star_fmt hS m j e c0 pb.d set hd)
  exact ⟨z', a, b, fun _ _ _ => by rw [c]; rfl, d⟩
end AesProofSig
#print axioms AesProofSig.lay_fmt
