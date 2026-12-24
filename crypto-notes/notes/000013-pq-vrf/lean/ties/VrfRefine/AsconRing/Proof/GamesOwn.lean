import VrfRefine.AsconRing.Statement.Own
import VrfRefine.AsconRing.Proof.Games
import VrfRefine.AsconRing.Witness
import VrfRefine.AsconRingHash.Main
/-! # The crate's own hashes -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Vrf.Ring Vrf.Ring.Code Common Fips204.Keccak
open VrfRefine.AsconRingHash (crate Use use lead Stream hashes_join calls_cut)
theorem own : Own := by
  refine ⟨fun u fill => plays.2.2.2 _ _ u (hashes_join.1 u fill), ?_⟩
  obtain ⟨-, -, ω, e, h⟩ := calls_cut
  let s (G : Bytes → Stream) (c : (blocks ω).Call) : (blocks ω).Ans c := if j : ∃ x, use c.1 c.2 = some x then
    e c.1 c.2 j.choose j.choose_spec fun i => (G j.choose.string (i / 8)).val.testBit (i % 8) else Classical.arbitrary _
  have hs (G b j x k) : s G ⟨b, j⟩ = e b j x k fun i => (G x.string (i / 8)).val.testBit (i % 8) := by
    have u : ∃ x, use b j = some x := ⟨x, k⟩
    have : ∀ y (k' : use b j = some y), e b j y k' (fun i => (G y.string (i / 8)).val.testBit (i % 8)) =
        e b j x k fun i => (G x.string (i / 8)).val.testBit (i % 8) := fun y k' => by cases k.symm.trans k'; rfl
    exact (dif_pos u).trans (this _ _)
  let t (G : Bytes → Stream) : Tabs ω := fun
    | .inl (.inl (.inl a)) => block (lead (G (Use.point a).string) 40) 0 | .inl (.inl (.inr _)) => ()
    | .inl (.inr y) => s G y | .inr a => fun i : Fin 32 => G (Use.output a.1 a.2).string i
  have same (G) : ∃ fill, AsconRingHash.tables G .Shake fill = tables (under (t G)) := (h G (s G) (hs G)).imp fun fill g => by
    rw [tables, funext (under_hash (t G))]
    exact congrArg (Tables.mk _ · _) g
  refine ⟨ω, e, t, fun G => ⟨fun _ => rfl, hs G, fun _ _ => rfl, same G⟩,
    fun t' => if t' = t shake128 then crate else (computes_met .Shake (tables (under t'))).choose, fun t' => ?_, if_pos rfl⟩
  show Computes (if t' = t shake128 then crate else _) .Shake (tables (under t'))
  split
  · rename_i j
    obtain ⟨fill, g⟩ := same shake128
    exact j ▸ g ▸ hashes_join.1 .Shake fill
  · exact (computes_met .Shake _).choose_spec
end VrfRefine.AsconRing
