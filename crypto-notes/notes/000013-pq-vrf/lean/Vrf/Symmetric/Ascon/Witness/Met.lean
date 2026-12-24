import Vrf.Symmetric.Ascon.Witness.Constraints
import Vrf.Symmetric.Proof.BytesLanes
import Vrf.Symmetric.Ideal.Proof.Ascon
import Vrf.Vole.Sound.Witness.Real
/-! # Statements of the Ascon frames, and the premises on sizes -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vole Vrf.Ascon Fintype
/-- In the frame with hashed matrices and in that of the crate, on one input, each key has a statement that its witness meets. -/
theorem frame_statements (k : Keys.Key) (s : Coded.Size) :
    (∃ t : (hashFrame Unit fun _ : Bool => Block).St, Valid t k ∧ (rel Unit s.G.K).Holds (t, ((), fun _ _ => ())) (witness t k)) ∧
    ∃ t : (aesFrame Unit (Coded.P s Unit)).St, Valid t k ∧ (rel Unit s.G.K).Holds (t, ((), fun _ _ => ())) (witness t k) :=
  let ⟨t, _, _, v⟩ := valid_exists k 0 0
  have h := ((constraints Unit s.G.K).2.2.2 t ((), fun _ _ => ()) _).2 (by rw [keyOf_witness]; exact ⟨v, rfl⟩)
  ⟨⟨t, v, h⟩, t, v, h⟩
/-- The shape of the crate's proofs. -/
abbrev shape (s : Coded.Size) : Shape := s.G.lean (Fin 128) (Fin 712) Empty (Bits (Fin (8 * s.c))) 8 4
abbrev shaped (s : Coded.Size) : Rel (shape s).K (shape s).Wit (shape s).Pad := rel Unit s.G.K
/-- At this shape the relation is flat and forces bits, a witness with an offset that is not zero meets it, the proof has a simulator,
and each set of the crate on bytes is wired. -/
theorem flat_met (s : Coded.Size) : Flat (shaped s) ∧ (shaped s).Boolean ∧
    (∃ t w, (Outer.fixed (shaped s) ((), fun _ _ => ())).rel t w ∧ (Outer.fixed (shaped s) ((), fun _ _ => ())).hiding.rel t w) ∧
    (∃ O : Ops (shaped s) _ (Cipher.V (Coded.P s Unit)), Nonempty (Faker O)) ∧ (Coded.setting s).Crate ∧ (Coded.setting s).Wired := by
  refine ⟨(constraints ..).1, (constraints ..).2.2.1, ?_, ⟨Cipher.ops (Coded.P s Unit), ⟨Cipher.faker _⟩⟩, Coded.setting_crate s, Coded.setting_wired s⟩
  obtain ⟨⟨t, -, h⟩, -⟩ := frame_statements (1, 0, 0) s
  refine ⟨t, _, h, h, fun y hy _ e => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  exact one_ne_zero ((congrFun ((offsets.1 _ t (1, 0, 0)).2.symm.trans e) 0 :))
/-- With zero matrices a public key has one opening, and a statement under it has another value. -/
theorem one_opening (k : Keys.Key) : ∃ s : St Unit, T.Opens s.d s.pk k ∧ (∀ k', T.Opens s.d s.pk k' → k' = k) ∧ s.y ≠ fn k s.h := by
  refine ⟨⟨(0, T.one 0 0 k, T.two 0 0 k), (), fn k 0 + 1, 0, 0, ()⟩, ⟨rfl, rfl⟩, fun k' h => ?_, fun e => ?_⟩
  · have e : fwd 0 11 (0 + Keys.place k') = fwd 0 11 (0 + Keys.place k) :=
      halves_inj (Prod.ext (by simpa using h.1) (by simpa using h.2))
    exact place_inj (add_left_cancel ((inverse 0 11 _).1.symm.trans ((congrArg (back 0 11) e).trans (inverse 0 11 _).1)))
  · exact one_ne_zero (congrFun (congrFun (add_eq_left.1 e) 0) 0)
/-- The premises on rounds hold at 9 trees and 112 bits, with the threshold 2^48/9 of 2^64. -/
theorem rounds_met : ∃ (G : Gadget) (z : Sizes), G = Crt.even 9 112 ∧ z.num = 2 ^ 48 / 9 ∧ card G.K = 2 ^ 128 ∧ card G.Chal = 2 ^ 112 ∧
    (z.num / z.den : ℝ) ≤ 2 ^ 112 / 2 ^ 128 / 9 :=
  let ⟨_, _, a, b, _⟩ := sets Unit _ (Coded.setting_crate .recommended) (Coded.setting_wired _)
  ⟨_, Real.sizes (2 ^ 48 / 9) 64, rfl, rfl, a, b, by norm_num⟩
/-! The theorems on flat relations and on frames apply at this shape. -/
example (s : Coded.Size) : True := by
  obtain ⟨a, b, -, ⟨O, ⟨M⟩⟩, -⟩ := flat_met s
  have := flatSound _ _ a ((), fun _ _ => ()) b
  have := (framed Unit _ _ _ _ direct (·.elim) (·.elim) (fun _ => trivial) (fun _ => trivial) s.G _ ((), fun _ _ => ())).2.2 O M True 0
  trivial
end Vrf.Symmetric.AsconVrf
