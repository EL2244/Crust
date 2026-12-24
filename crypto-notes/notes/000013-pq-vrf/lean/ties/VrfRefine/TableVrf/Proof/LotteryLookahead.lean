import VrfRefine.TableVrf.Proof.LotteryGap
import VrfRefine.TableVrf.Proof.Chains
/-! # The verifier's batches of draws

A lane past the last secret or beacon holds junk. The invariant speaks of the other lanes, and only those are returned. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open lookahead
open Common (Bytes)
/-- The count and the epoch in lane i. -/
def spentAt : Guess → ℕ → ℕ → ℕ | .NextPositions, n, i => n + i | .NextEpochs, n, _ => n
def epochAt : Guess → ℕ → ℕ → ℕ | .NextPositions, e, _ => e | .NextEpochs, e, i => e + i
theorem guess_spec (u : Guess) (f : DrawId) (i : Usize) (h1 : f.spent.val ≤ 2 ^ 20) (h2 : f.epoch.val ≤ 2 ^ 20) (hi : i.val < 16) :
    u.lane f i ⦃ r => r.spent.val = spentAt u f.spent.val i.val ∧ r.epoch.val = epochAt u f.epoch.val i.val ⦄ := by
  have : (UScalar.cast .U32 i).val = i.val := by scalar_tac
  cases u <;> unfold Guess.lane <;> step* <;> simp only [spentAt, epochAt, *, and_self]

variable (g : Bytes → Node) [X : Ext] (k : verifier.PublicKey) (xs : Slice (node.Node U32)) (B : draw.Beacons) (β : Beacons) (c j : ℕ)
/-- The gap draw of the secret n, on chain c from step j on. -/
def gapDraw (n e : ℕ) (b : Node) : Node :=
  onDraws g (.output (full k.root) (ix c) (ix (j + n)) (full xs.val[n]!) ⟨fixed 32 k.account.val, false, ix e, b⟩)
def Placed (u : Guess) (n : ℕ) (d : sha256.Sha256 node.Lanes) : Prop := ∀ e b, X.hash_gap_draw_lanes d e b ⦃ y =>
  ∀ i < 16, spentAt u n i < xs.val.length → full (lane y i) = gapDraw g k xs c j (spentAt u n i) e.val[i]!.val (full (lane b i)) ⦄
def Batch (u : Guess) (f : DrawId) (y : node.Node node.Lanes) : Prop := ∀ i < 16, spentAt u f.spent.val i < xs.val.length →
  Holds B (epochAt u f.epoch.val i) →
  full (lane y i) = gapDraw g k xs c j (spentAt u f.spent.val i) (epochAt u f.epoch.val i) (β (epochAt u f.epoch.val i))
def Ahead (l : Lookahead) : Prop := Placed g k xs c j l.guess l.spent.val l.positions ∧ l.first.spent.val ≤ 2 ^ 20 ∧
  l.first.epoch.val ≤ 2 ^ 20 ∧ (l.next_lane.val < 16 → Batch g k xs B β c j l.guess l.first l.draws)
variable {g k xs B β c j} (hX : Computes g X) (hB : Agrees B β)

include hX in
theorem positions_spec (u : Guess) (n : U32) (p : chains.Position) (hc : p.chain.val = c) (hj : p.step.val = j + n.val)
    (hn : j + n.val ≤ 2 ^ 20) : u.positions k xs n p ⦃ Placed g k xs c j u n.val ⦄ := by
  have := lanes_val
  unfold Guess.positions Guess.positions_loop
  refine spec_bind (index_loop _ (fun m s => ∀ i < m, s.1.val[i]!.val = j + spentAt u n.val i ∧
      (spentAt u n.val i < xs.val.length → lane s.2 i = xs.val[spentAt u n.val i]!))
    (fun r => r.1 = p ∧ ∀ i < 16, r.2.1.val[i]!.val = j + spentAt u n.val i ∧
      (spentAt u n.val i < xs.val.length → lane r.2.2 i = xs.val[spentAt u n.val i]!)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a, y⟩ hi e h
    turn e Guess.positions_loop.body
    have hi : i.val < 16 := by omega
    step with guess_spec as ⟨id, h1, _⟩
    have : n.val ≤ id.spent.val ∧ id.spent.val ≤ n.val + 16 := by rw [h1]; cases u <;> simp only [spentAt] <;> omega
    step as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨w, hw⟩
    have hw : w.val = spentAt u n.val i.val := by rw [hw, U32.cast_Usize_val_eq, h1]
    have st (m : ℕ) (hm : m < i.val + 1) : (back z').val[m]!.val = j + spentAt u n.val m := by
      rw [hb, get_set _ _ _ hi]; split_ifs with q
      · rw [q, ← h1]; omega
      · exact (h m (by omega)).1
    split
    · step as ⟨w', hw'⟩
      have hw' : w'.val = spentAt u n.val i.val := by rw [hw', U32.cast_Usize_val_eq, h1]
      step as ⟨x, hx⟩
      step as ⟨y', hy⟩
      refine ⟨_, rfl, fun m hm => ⟨st m hm, fun q => ?_⟩⟩
      rw [hy]; split_ifs with q'
      · rw [q', hx, ← hw', getElem!_pos]
      · exact (h m (by omega)).2 q
    · refine (spec_ok _).2 ⟨_, rfl, fun m hm => ⟨st m hm, fun q => (h m ?_).2 q⟩⟩
      by_contra q'
      rw [show m = i.val by omega] at q
      scalar_tac
  · rintro it it' ⟨a, y⟩ e h
    leave e Guess.positions_loop.body
    exact ⟨rfl, fun i hi => h i (by omega)⟩
  · rintro ⟨_, a, y⟩ ⟨rfl, h⟩
    dsimp only at *
    step as ⟨ac, ha⟩
    refine spec_mono (hX.wideDraws ..) fun d hd e b => spec_mono (hd e b) fun z hz i hi q => ?_
    rw [hz i hi, draw, gapDraw, (h i hi).2 q, index_eq (h i hi).1, index_eq hc, ha]; rfl
include hB in
theorem batch_spec (l : Lookahead) (f : DrawId) (h1 : f.spent.val ≤ 2 ^ 20) (h2 : f.epoch.val ≤ 2 ^ 20)
    (hl : Placed g k xs c j l.guess f.spent.val l.positions) : l.draw_batch B f ⦃ Batch g k xs B β c j l.guess f ⦄ := by
  have := lanes_val
  unfold Lookahead.draw_batch Lookahead.draw_batch_loop
  refine spec_bind (index_loop _ (fun m s => ∀ i < m, s.1.val[i]!.val = epochAt l.guess f.epoch.val i ∧
      (Holds B (epochAt l.guess f.epoch.val i) → full (lane s.2 i) = β (epochAt l.guess f.epoch.val i)))
    (fun r => r.1 = l ∧ ∀ i < 16, r.2.1.val[i]!.val = epochAt l.guess f.epoch.val i ∧
      (Holds B (epochAt l.guess f.epoch.val i) → full (lane r.2.2 i) = β (epochAt l.guess f.epoch.val i))) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a, y⟩ hi e h
    turn e Lookahead.draw_batch_loop.body
    have hi : i.val < 16 := by omega
    step with guess_spec as ⟨id, _, h3⟩
    step as ⟨_, back, _, hb⟩
    have st (m : ℕ) (hm : m < i.val + 1) : (back id.epoch).val[m]!.val = epochAt l.guess f.epoch.val m := by
      rw [hb, get_set _ _ _ hi]; split_ifs with q
      · rw [q, h3]
      · exact (h m (by omega)).1
    refine spec_bind (get_spec hB id.epoch) fun r hr => ?_
    cases r with
    | Ok x =>
      step as ⟨y', hy⟩
      refine ⟨_, rfl, fun m hm => ⟨st m hm, fun q => ?_⟩⟩
      rw [hy]; split_ifs with q'
      · rw [q', ← h3]; exact hr.2
      · exact (h m (by omega)).2 q
    | Err _ =>
      refine (spec_ok _).2 ⟨_, rfl, fun m hm => ⟨st m hm, fun q => (h m ?_).2 q⟩⟩
      by_contra q'
      rw [show m = i.val by omega, ← h3] at q
      exact hr.2 q
  · rintro it it' ⟨a, y⟩ e h
    leave e Lookahead.draw_batch_loop.body
    exact ⟨rfl, fun i hi => h i (by omega)⟩
  · rintro ⟨_, a, y⟩ ⟨rfl, h⟩
    refine spec_mono (hl a y) fun z hz i hi q q' => ?_
    rw [hz i hi q, (h i hi).1, (h i hi).2 q']
include hX in
theorem new_spec (s : schedule.Schedule) (hp : s.position ⦃ p => p.chain.val = c ∧ p.step.val = j ⦄) (hj : j ≤ 2 ^ 20) :
    Lookahead.new k xs s ⦃ Ahead g k xs B β c j ⦄ := by
  have := lanes_val
  unfold Lookahead.new
  step with long_spec as ⟨b⟩
  refine spec_bind (Pₘ := fun _ => True) (by split <;> simp) fun u _ => spec_bind hp fun p ⟨h1, h2⟩ => ?_
  refine spec_bind (positions_spec (c := c) (j := j) hX u _ p h1 h2 hj) fun d hd => ?_
  exact (spec_ok _).2 ⟨hd, by simp, by simp, fun h => by dsimp only at h; omega⟩
include hX hB in
theorem next_draw_spec {l : Lookahead} (hl : Ahead g k xs B β c j l) (s : schedule.Schedule) {e : ℕ} (he : s.epoch ⦃ r => r.val = e ⦄)
    (hp : s.position ⦃ p => p.chain.val = c ∧ p.step.val = j + s.spent.val ⦄) (h1 : j + s.spent.val ≤ 2 ^ 20) (h2 : e ≤ 2 ^ 20)
    (h3 : s.spent.val < xs.val.length) : l.next_draw k xs B s ⦃ r l' => Ahead g k xs B β c j l' ∧ match r with
      | .Ok f => Holds B e ∧ num f = Lottery.val (gapDraw g k xs c j s.spent.val e (β e))
      | .Err _ => ¬ Holds B e ⦄ := by
  have := lanes_val
  unfold Lookahead.next_draw schedule.Schedule.impl.spent
  simp only [bind_tc_ok]
  refine spec_bind he fun ep hep => spec_bind (get_spec hB ep) fun r hr => ?_
  subst hep
  cases r with
  | Err x => simp only [branch_err, bind_tc_ok, residual_eq]; exact (spec_ok _).2 ⟨hl, hr.2⟩
  | Ok b =>
    simp only [branch_ok, bind_tc_ok]
    have fresh : (do
        let (d, n) ← if l.spent != s.spent then do
            let p ← s.position
            let d ← Guess.positions l.guess k xs s.spent p
            ok (d, s.spent)
          else ok (l.positions, l.spent)
        let y ← Lookahead.draw_batch { l with positions := d, spent := n } B { spent := s.spent, epoch := ep }
        let y' ← node.NodeLanes.lane y 0#usize
        let f ← fraction.Fraction.from_node y'
        ok (core.result.Result.Ok f, { l with positions := d, spent := n, draws := y, first := { spent := s.spent, epoch := ep },
                                              next_lane := 1#usize })) ⦃ (r : core.result.Result _ error.Error) (l' : Lookahead) =>
        Ahead g k xs B β c j l' ∧ match r with
        | .Ok f => Holds B ep.val ∧ num f = Lottery.val (gapDraw g k xs c j s.spent.val ep.val (β ep.val))
        | .Err _ => ¬ Holds B ep.val ⦄ := by
      refine spec_bind (Pₘ := fun x => x.2 = s.spent ∧ Placed g k xs c j l.guess s.spent.val x.1) ?_ ?_
      · split
        · refine spec_bind hp fun p ⟨a, a'⟩ => spec_bind (positions_spec (c := c) (j := j) hX _ _ p a a' h1) fun d hd => ?_
          exact (spec_ok _).2 ⟨rfl, hd⟩
        · have : l.spent = s.spent := by scalar_tac
          exact (spec_ok _).2 ⟨this, this ▸ hl.1⟩
      · rintro ⟨d, _⟩ ⟨rfl, hd⟩
        refine spec_bind (batch_spec (g := g) (k := k) (xs := xs) (c := c) (j := j) hB _ _ (by dsimp only; omega) h2 hd) fun y hy => ?_
        step as ⟨y', hy'⟩
        step as ⟨f, hf⟩
        refine ⟨⟨hd, by dsimp only; omega, h2, fun _ => hy⟩, hr.1, ?_⟩
        have := hy 0 (by decide)
        rw [hf, hy']; congr 1
        cases hg : l.guess <;> simp only [hg, spentAt, epochAt, add_zero] at this <;> exact this h3 hr.1
    split
    swap; · exact fresh
    have hi : l.next_lane.val < 16 := by scalar_tac
    step with guess_spec _ _ _ hl.2.1 hl.2.2.1 hi as ⟨id, a, a'⟩
    split
    swap; · exact fresh
    split
    swap; · exact fresh
    rename_i q q'
    step as ⟨y, hy⟩
    step as ⟨n, hn⟩
    step as ⟨f, hf⟩
    refine ⟨⟨hl.1, hl.2.1, hl.2.2.1, fun _ => hl.2.2.2 hi⟩, hr.1, ?_⟩
    have := hl.2.2.2 hi _ hi
    rw [← a, ← a', q, q'] at this
    rw [hf, hy, this h3 hr.1]
end VrfRefine.TableVrf.Lottery
