import Standards.Fips202.Lemmas

/-! The sponge of the library on lists, the form in which the notes write it. -/
namespace Agree
open Standards Standards.Fips202
variable {b : Nat} {f : Vector Bool b → Vector Bool b} {F : Bits → Bits}

theorem SPONGE_eq (pad : Pad) [pad.IsRule] (r : Nat) [NeZero r] (N : Bits) (d : Nat) (hr : 0 < r ∧ r < b) :
    SPONGE f pad r N d hr = squeeze f r d hr (absorb f r hr.2 (N ++ pad r N.length)) [] := by
  simp [SPONGE, absorb]

theorem toList_absorb (hF : ∀ S, F S.toList = (f S).toList) (r : Nat) (hr : r < b) (P : Bits) :
    (absorb f r hr P).toList = ((List.range (P.length / r)).map fun i => (P.drop (r * i)).take r).foldl
      (fun S Pi => F (List.zipWith (· ^^ ·) S (Pi ++ .replicate (b - r) false))) (.replicate b false) := by
  have e : List.range (P.length / r) = (List.finRange (P.length / r)).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  rw [absorb, e, List.map_map, List.foldl_map, ← Vector.toList_replicate]
  refine (List.foldl_hom Vector.toList fun S i => ?_).symm
  rw [← hF]; congr 1
  simp [HXor.hXor, XorOp.xor, Vector.toList_zipWith, Vector.toList_cast, Vector.toList_append]

end Agree
