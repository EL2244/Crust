import Vrf.Symmetric.ManyQuantum.Statement.NamedKeyed
import Vrf.Symmetric.ManyQuantum.Proof.Ascon
import Vrf.Symmetric.Quantum.Proof.NamedKeyed
/-! # Named hashes with keyed coins, for many owners -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Many
open Classical Vole Qrom
open Vrf.Core hiding Played
open Common hiding right
theorem namedKeyedAny (I : Ideal) (hS : LeanSalted) : NamedKeyed := fun In G c z co => by
  intro L N X hc hG hf hz hb B m μ A q d h n w
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  suffices red : ∀ one ε, L.QHides (digests (S := L.S) _ _) id rfl one ε →
      Lands Pt.law m μ (N.simulatorAny X m _ (unif _) (unif _)) (fun _ => μ) A.real (N.reduceAny X m μ A.real)
        ((passing _ (X.teller m)).run ((passing _ (N.renamerAny m)).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)))
        (ε L.faker.stuck) q d h (h + 2 * n + 2 * m) n by
    have := red _ _ (hS L B ⟨hG, (constraints In G.K).2.1, hf, hc⟩ hz (by
      rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos hb)).2
    simp only [h₁] at this; exact this
  intro one ε hq
  let D := wholeKeyed In G c z co
  have ok : D.Ok := (forms In G c z co .hashed (digests (S := L.S) _ _) id rfl).1
  have u := namedKeyed_ok In G c z co
  have k := Symmetric.Many.hashed _ _ _ _ _ _ _ _ _ _ (leanFaker G z (digests (S := L.S) _ _) id rfl .hashed co) (L.tells _ _) (hashFrame In _)
    (Vole.Outer.fixed (S := L.S) (rel In G.K) ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (offset · ≠ 0) (0 : Block)
  obtain ⟨a, b⟩ := Symmetric.Many.namedOutputs _ _ _ _ D _ Pt.law ok tabled_law _ m k.1 N 2 _ μ _ _ _ _ u (by positivity) spread_block spread_pk
  have := b _ A.real 1 1 q d h h n (k.2.2 one _ hq).1 (w.real ..).1 (w.real ..).2.1 (w.real ..).2.2
  simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul, mul_one_div (Core.work ..)] at this
  have ne : ∀ x, Nonempty (Two (Two (Two (Ans direct In) (Hashes In G c z co .hashed)) (N.crowd m).Reply) (fun _ : Bool × Block => Block) x) := by
    rintro (c | _); exacts [N.namedReplies c, ⟨(0 : Block)⟩]
  have s := (held N.Γ _ _ N.prove μ (w.old ..)).1
  have k := told (h := h) (h' := h + m) D.tells_ok (sends_iff.2 fun k => calls_of_drawn full ((drawn_passing ..).symm ▸
      N.sends_any _ (fun k => calls_drawn _ (sends_iff.1 s k)) k))
    (more (((N.any_onZ ok u).pass true).played (w.held _ _ _ _ μ onZ true fun _ => rfl) s) (by omega))
    (more (((N.any_onG u read_points fun _ _ => ⟨le_rfl, fun _ => trivial⟩).pass false).played (w.held _ _ _ _ μ Sum.isLeft false fun _ => rfl) s)
      (by omega))
  refine lands I a this (fun pk => ?_) (budget k.1 k.2.1 (more (k.2.2 read_points (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial) (by omega)))
  simp only [Calling.real, drawn_passing, drawn_layer]; rfl
end Vrf.Symmetric.AsconVrf.Many
