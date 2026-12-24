import VrfRefine.AsconRing.Proof.Model
import VrfRefine.AsconRing.Proof.Parse
import VrfRefine.AsconRing.Proof.Circuit
import Vrf.Ring.Witness.Code
/-! # The verifier -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open Vrf.Vole (val)
variable [X : Ext] {u : params.Suite} {T : Tables}

theorem verify_spec (hX : Computes X u T) {s : proof.Statement} {R} (hs : s.suite = u) (hR : Loaded X s.ring R) {p v π e} (h : Shows p v π e) :
    voleith.verify s p ⦃ r => let x := T.st R (input s.input) (bytes s.message.val) v
      r = true ↔ val T.g (W.ops.verify x π) = true ∧ val T.g (ground x π) = e.toNat ⦄ := by
  unfold voleith.verify
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, hs]
  have ho := h.opening
  step with delta_spec as ⟨d, hd⟩
  rw [← ho.chal] at hd
  have : oracle.statement s p.value p.salt ⦃ _ ⦄ := hX.salt s R _ _ hs hR
  step with this as ⟨h0, e0⟩
  rw [← h.value, ← h.sent] at e0
  step with from_opening_spec hX h0 ho as ⟨t, t1, t2, t3⟩
  step with sums_spec hX t1 as ⟨a, c, a1, a2, a3⟩
  step with hidden_spec c.slice a3.1 ho as ⟨c', c1, c2⟩
  step with correct_spec a1 a2 _ h.first.short as ⟨a', a4⟩
  have a4 : Rowed a' (seen (tapes T t) π.fix π.later.c) := ⟨a4.1, fun q => (a4.2 q).trans (by
    rw [seen, h.first.fix, ho.chal, chal_row])⟩
  refine spec_bind (tags_spec hX a4 h0 _ p.opening.challenge h.first.garbled) fun m hm => ?_
  rw [← ho.chal] at hm
  have hm0 := hm
  step with all_lines_spec a4 m hm as ⟨l, hl⟩
  step with first_bytes_spec h.first as ⟨b, b1, b2, b3⟩
  have : oracle.first_message h0 (alloc.vec.Vec.deref ⟨c'⟩) b ⦃ _ ⦄ := hX.first h0 _ b (by rw [deref_val]; exact c1) b1
  step with this as ⟨h1, e1⟩
  have rc := recover_val (T := T) (σ := digest h0) π (tapes T t) (fun i j => by rw [tapes, t1.salt]) t2 ho.allowed.2 t3
  rw [b2, b3, deref_val, show commitments (⟨c'⟩ : alloc.vec.Vec _).val = fun i j => if j = Gadget.part π.later.c i then π.hidden i
    else (tapes T t i j).1 from funext₂ fun i j => (c2 i j).trans (congrArg _ (a3.eq i j))] at e1
  have : oracle.line_matrix u h1 ⦃ _ ⦄ := hX.matrix h1
  step with this as ⟨M, M1, M2⟩
  have hl' : Lined l.deref.val (tagsOf T (digest h0) (seen (tapes T t) π.fix π.later.c) π.garbled π.later.c) := by rwa [deref_val]
  step with line_check_spec M.deref l.deref (by rwa [deref_val]) (by rw [deref_val]; exact M2) hl' (fun k => homog 2 (W.R.quad
    (T.st R (input s.input) (bytes s.message.val) v) () k) (tagsOf T (digest h0) (seen (tapes T t) π.fix π.later.c) π.garbled π.later.c).1
    (G.lift π.later.c)) as ⟨y, hy⟩
  step with beta_spec as ⟨β, hβ⟩
  have : oracle.second_message h1 p.alpha β ⦃ _ ⦄ := hX.second h1 _ _
  step with this as ⟨h2, e2⟩
  rw [hβ, hy, ← h.α, hd] at e2
  step as ⟨z, hz⟩
  step with scale_spec z l.deref hl'.size as ⟨x, x1, x2⟩
  step with constraints_spec hX hs hR p.value h2 as ⟨C, hC⟩
  step with hC x.deref (by rwa [deref_val]) as ⟨σ, hσ⟩
  step with constant_spec as ⟨a0, ha0⟩
  have : oracle.third_message h2 p.polynomial a0 ⦃ _ ⦄ := hX.third h2 _ _
  step with this as ⟨h3, e3⟩
  have k0 : el a0 = Rel.const (S := W.S) (weighed T (T.st R (input s.input) (bytes s.message.val) v) (digest h2)) π.later.a
      (tagsOf T (digest h0) (seen (tapes T t) π.fix π.later.c) π.garbled π.later.c) (G.lift π.later.c) := by
    have pt : (fun w => el x.deref.val[wire w]!) = fun w => (G.lift π.later.c)⁻¹ * (tagsOf T (digest h0) (seen (tapes T t) π.fix π.later.c)
        π.garbled π.later.c).1 (.inl (.inr w)) := funext fun w => (congrArg (fun v => el v[wire w]!) (deref_val x)).trans
        ((x2 _ (wire_lt w)).trans (congrArg₂ (· * ·) (hz.trans (congrArg _ hd)) (hl'.wit w)))
    have hm' : ∀ k : Fin 8, el m.val[k.val]! = (tagsOf T (digest h0) (seen (tapes T t) π.fix π.later.c) π.garbled π.later.c).2 (.inl k) :=
      fun k => hm0 (.inl k)
    have ne : G.lift π.later.c ≠ 0 := fun e => ho.allowed.1 (Vrf.Ring.Code.exact.inj (e.trans (map_zero _).symm))
    rw [ha0, hσ, pt, hd, Rel.const, homog, if_neg ne, ← h.value, h.a]
    simp only [hm']; rfl
  rw [k0, ← h.a] at e3
  have e2' : digest h2 = T.g (.second (digest h1) π.later.α (Rel.beta (S := W.S) W.R (T.st R (input s.input) (bytes s.message.val) v) ()
    (T.g (.one (digest h1))).1 π.later.α (tagsOf T (digest h0) (seen (tapes T t) π.fix π.later.c) π.garbled π.later.c)
    (G.lift π.later.c)) ()) := e2
  have rep := replay_val (T := T) (T.st R (input s.input) (bytes s.message.val) v) (digest h0) (fun i j => if j = Gadget.part π.later.c i
    then π.hidden i else (tapes T t i j).1, π.fix, π.garbled) (tagsOf T (digest h0) (seen (tapes T t) π.fix π.later.c) π.garbled π.later.c) π.later
  dsimp only at rep
  rw [← e1, ← e2', ← e3] at rep
  refine spec_mono (follows_spec hX _ h3 _ π.later.ctr h.ctr) fun r hr => hr.trans ?_
  have s0 : val T.g (W.ops.salt (T.st R (input s.input) (bytes s.message.val) v) π.sent) = digest h0 := e0.symm
  simp only [Ops.verify, ground, val_bind, s0, rc, Chain.accepts, rep, val_pure, val_map, decide_eq_true_eq, h.spare, ← ho.chal]
  erw [last_val]
  refine and_congr ⟨fun a => ⟨ho.allowed.1, by rw [if_pos a.1, a.2]⟩, fun a => ?_⟩
    (.of_eq (congrArg (work T · π.later.ctr = _) rep.symm))
  by_cases w : work T (digest h3) π.later.ctr < 128
  · exact ⟨w, by simpa [w] using a.2⟩
  · simp [w] at a
theorem verifies : Verifies u T := by
  intro s R b hs hX hR
  unfold verifyBytes
  step with from_bytes_spec as ⟨r, hr⟩
  rcases r with p | x
  · obtain ⟨v, π, e, d, h⟩ := hr
    have len : b.val.length = 4428 := by
      by_contra c
      rw [decode, if_neg fun a => c (by simpa using a.1)] at d; cases d
    unfold proof.Proof.verify
    step with verify_spec hX hs hR h as ⟨r, hr⟩
    simp only [Tables.verify, d, Option.bind_some]
    split
    · have : oracle.output s.input p.value ⦃ _ ⦄ := hX.output _ _
      step with this as ⟨y, hy⟩
      rw [if_pos (hr.1 ‹_›), hy, h.value]
    · exact (spec_ok _).2 ⟨if_neg fun a => ‹¬ _› (hr.2 a), by simp [len]⟩
  · exact (spec_ok _).2 ⟨by simp [Tables.verify, hr.1], by simp [hr.1, hr.2]⟩
end VrfRefine.AsconRing
