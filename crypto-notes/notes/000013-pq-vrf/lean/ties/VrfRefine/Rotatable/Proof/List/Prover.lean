import VrfRefine.Rotatable.Proof.List.Honest
import VrfRefine.Rotatable.Proof.List.Sender
import VrfRefine.Rotatable.Proof.List.Rounds
import VrfRefine.Rotatable.Proof.List.Inner
import VrfRefine.Rotatable.Proof.Vole
/-! # The prover of the list proof -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {z : Size} {X R J : Type} {L : Lists K X R J Wire z} {s : L.St} {kv : J → K}
  {m : ℕ → Fin 2 → K} {s₀ : vole.channel.Sender}
variable (g L s m s₀) in
/-- The model's state before step j, for the sender that began as s₀. -/
def said (j : ℕ) : Lists.State K Wire z := st g L s (fun a => fv s₀.pads.val (padNo a)) (dig s₀.transcript) m j
local notation "σ" => said g L s m s₀
local notation "u₀" => Lists.pads (fun a => fv (alloc.vec.Vec.val (vole.channel.Sender.pads s₀)) (padNo a))
variable (g L s kv m s₀) in
def Honest : Prop := ∀ j, m j = L.sent s kv (fun a => fv s₀.pads.val (padNo a)) ((talk g z (dig s₀.transcript) m j).2.map Prod.fst)
theorem Honest.step (hm : Honest g L s kv m s₀) {j a} (e : z.steps[j]? = some a) : m j = L.message s kv (σ j).1 a + u₀ a ∧
    σ (j + 1) = L.step s (σ j) (L.message s kv (σ j).1 a) (ch g z (dig s₀.transcript) m j) a := by
  obtain ⟨c, l, e', n⟩ := talk_snd g (z := z) (h := dig s₀.transcript) (m := m) j
  have : m j = L.message s kv (σ j).1 a + u₀ a := by
    rw [hm j, Lists.sent, List.length_map, e', List.length_cons, n, Nat.add_sub_cancel, e, ← e']; rfl
  refine ⟨this, (st_succ g L s _ _ m e).trans ?_⟩
  rw [this, add_assoc, show u₀ a + u₀ a = 0 from funext fun _ => CharTwo.add_self_eq_zero _, add_zero]; rfl
theorem Honest.leads (hm : Honest g L s kv m s₀) {j a I I'} (e : z.steps[j]? = some a) (h : L.Leads s kv [a] I I')
    (p : I.S (σ j) ∧ I.Ok (σ j)) : I'.S (σ (j + 1)) ∧ I'.Ok (σ (j + 1)) := (hm.step e).2 ▸ (h _ p.1).1 p.2 _
variable [Y : Ext] (hX : Computes Y g) (hm : Honest g L s kv m s₀) {j : ℕ} {d : Fin z.top}
variable (g L s kv m s₀ j d) in
def AtRow (k : ℕ) (c : list.prover.Claim) (t : vole.channel.Sender) : Prop := IsPoint c.point.val (σ (j + k)).1.r ∧
  fe c.value = (σ (j + k)).2.c ∧ Told g z m s₀ t (j + k) ∧ ((L.atRow s kv d k).S (σ (j + k)) ∧ (L.atRow s kv d k).Ok (σ (j + k))) ∧
  (σ (j + k)).1.w = (σ j).1.w
include hX hm
theorem row_rounds {G A B} (e : ∀ k : Fin z.ν, z.steps[j + k]? = some (.row d k)) (hF : ∀ y, L.summand s kv d (σ j).1.w y =
    ∑ g ∈ range G, ml z.ν (Bytes.read y) (A g) * ml z.ν (Bytes.read y) (B g)) : Rounds G A B z.ν (AtRow g L s kv m s₀ j d) where
  length h := h.1.1
  round k c t x n hn := by
    rintro ⟨h1, h2, h3, h4, h5⟩ x0 x1 x2
    let k' : Fin z.ν := ⟨k.val, by omega⟩
    obtain ⟨e1, e2⟩ := hm.step (e k')
    obtain ⟨-, c1, c2⟩ := round_coeff (eqs (Bytes.read (σ (j + k.val)).1.r)) hF (σ (j + k.val)).1.r k' hn
    have c0 := part_eq (eqs (Bytes.read (σ (j + k.val)).1.r)) hF (σ (j + k.val)).1.r k' hn
    have msg := (show L.message s kv (σ (j + k.val)).1 (.row d k') = _ by simp only [Lists.message, h5, eqW_read]).trans
      (congrArg₂ (fun a b => ![a, b]) c1 c2)
    rw [← eqW_read, ← h5, ← h4.2.1, ← h2] at c0
    rw [← h1.read] at c0 msg
    refine spec_mono (round_spec hX h3 (e k') rfl c k (by rw [h1.1]; omega) x _ c0 (fun _ => rfl) x0 x1 x2 (msg ▸ e1)) fun ⟨τ, c', t'⟩ ⟨p1, p2, p3, p4⟩ =>
      ⟨p2, ?_, ?_, p4, hm.leads (e k') (L.row s kv d k') h4, ?_⟩ <;> rw [← Nat.add_assoc, e2]
    · rw [p2]; exact p1 ▸ h1.set k' τ
    · rw [p3, msg, ← p1, h2, h1.2 k']; rfl
    · exact h5
variable {c : list.circuit.Circuit} {rows keys e : ℕ} {x : Built} {row : ℕ → Option R} {key : ℕ → Option J} {ρ : ℕ → R} {κ : ℕ → J}
  {t : list.trace.Trace} {V : ℕ → ℕ → K} {rw : list.rows.Rows} {tab : ℕ → ℕ → F2} {k : ℕ}
  (h : Holds c rows keys z.top x) (G : Good row key ρ κ rows keys z.top x) (hC : L.circuit s = circuitOf row key z.top x.1 x.2)
  (hV : ∀ n < x.1.length, ∀ p < 2 ^ z.ν, V n (rowOf p) = (L.circuit s).val kv (L.table s (vtx z.ν p)) (wr n))
  (hR : Runs keys x.1 tab k V) (hs : Sliced rw e rows tab) (hν : z.ν = 15 + e)
variable (g L s kv m s₀) in
def Deep (x : Built) (n : ℕ) (y : vole.channel.Sender × alloc.vec.Vec U128 × U128 × alloc.vec.Vec U128 × list.prover.Folded) : Prop :=
  ∃ j, Left z j (below z n) ∧ Told g z m s₀ y.1 j ∧ IsPoint y.2.1.val (σ j).1.r ∧ fe y.2.2.1 = (σ j).2.c ∧
    y.2.2.2.1.val.length = x.1.length ∧ wt y.2.2.2.1.val = (σ j).1.w ∧ Stored x (σ j).1.w ∧
    (L.atTop s kv n).S (σ j) ∧ (L.atTop s kv n).Ok (σ j)
include h G hC hV hR hs hν
theorem depths_spec (ht : Filled t x e V) (ke : alloc.vec.Vec U128) (lk : ke.val.length = keys) (hk : ∀ i < keys, fv ke.val i = bt k i)
    (y) (hy : Deep g L s kv m s₀ x z.top y) : list.prover.prove_loop1 ⟨1#usize, c.layers.len⟩ c.nodes c.layers c.row_bits c.key_bits
      c.outputs t rw y.1 ke y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 ⦃ r => Told g z m s₀ r z.steps.length ⦄ := by
  have := h.layers; have := hs.small; have := h.formed.small
  refine index_loop _ (fun i y => 1 ≤ i ∧ Deep g L s kv m s₀ x (z.top - (i - 1)) y) _ _ _ _ (by simp; omega) ⟨le_rfl, hy⟩ ?_ ?_
  swap
  · rintro it it' ⟨r, p, v, w, F⟩ e ⟨_, j, hj, hr, _⟩
    loop_body list.prover.prove_loop1.body e
    refine ⟨_, rfl, ?_⟩
    rw [show z.top - (c.layers.len.val - 1) = 0 by simp; omega] at hj
    exact hj.nil ▸ hr
  rintro i it it' ⟨r, p, v, w, F⟩ hi e' ⟨i1, j, hl, hr, hp, hv, lw, hw, sw, top⟩
  have hi : i.val ≤ z.top := by simp at hi; omega
  dsimp only at hr hp hv lw hw
  let d : Fin z.top := ⟨z.top - i.val, by omega⟩
  rw [show z.top - (i.val - 1) = d.val + 1 by simp [d]; omega] at hl top
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := Left.layer d hl
  loop_body list.prover.prove_loop1.body e'
  simp only [alloc.vec.Vec.deref_mut]
  step as ⟨dp, hd⟩
  have hd : dp.val = d.val + 1 := by simp [d] at hd ⊢; omega
  refine spec_bind (take_layer_spec h G dp (by omega) w.slice lw) fun ⟨gw, w1⟩ ⟨lg, hg, l1, h1⟩ => ?_
  simp only [slice_val, hw, hd, ← hC] at lg hg l1 h1
  have sw1 : Stored x (wt w1.val) := by rw [h1, hC]; exact G.rest sw _
  refine spec_bind (key_part_spec graded_field h _ (by simpa using l1) _ (by simp [lk]) (by simp)) fun kp ⟨hkp, _⟩ => ?_
  refine spec_bind (blocks_spec hs) fun nb hnb => spec_bind (linear_part_spec h ht nb hnb _ (by simpa using l1) (fun i hi a b => ?_) kp)
    fun lin ⟨ll, hlin⟩ => spec_bind (summand_new_spec h ht dp (by omega) gw lin) fun S ⟨e1, e2, e3, ws, w1', w2, w3, w4⟩ => ?_
  · have := (sw1 (wr i) (by rw [wt_wr (by omega)]; rwa [deref_val] at a)).2
    rw [G.val hi] at this; exact this.resolve_left b
  rw [hd, ← lg, ← e1] at e3 w4
  have := gatesAt_length x.1 3 (d + 1)
  have mem (o) (ho : o < ws.length) : ws[o]! < x.1.length := (w2 _ (by simp [ho])).1
  have hD : Depth L s S x ws d (σ j).1.w w1.val := ⟨e1 ▸ lg, e1 ▸ hg,
    fun g hg => ⟨(w4 g hg).1.2, (w4 g hg).2.2, mem _ (w4 g hg).1.1, mem _ (w4 g hg).2.1⟩, l1, h1⟩
  have hS : Summed S t x e ws fun p => ∑ m ∈ range x.1.length, fv w1.val m * V m (rowOf p) :=
    ⟨w1', w2, w3, e3, by rw [e1]; omega, fun g hg => ⟨(w4 g hg).1.1, (w4 g hg).2.1⟩, e2 ▸ ll, hs.small, fun b hb i hi => by
      have := h.formed.long
      rw [e2, hlin b hb i hi, hkp, rowOf_place _ hi, ← key_sum h.formed hR, deref_val, deref_val, nth_fe, wt_wr (by omega)]
      exact congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun i hi => by
        rw [hk i (mem_range.1 hi), wt_wr (by have := mem_range.1 hi; omega)]; rfl))⟩
  have hRo := row_rounds hX hm s1 (hD.summand kv G hC hV)
  refine spec_bind (on_grid_spec hS ht _ (by simp [hp.1, hν])) fun gr ⟨lgr, hgr⟩ => ?_
  refine spec_bind (grid_rounds_spec hRo (m := 9 + e) (by omega) gr ⟨p, v⟩ r ⟨hp, hv, hr, (L.top_row s kv d _ top.1).1 top.2, rfl⟩ lgr
    (by simpa only [deref_val] using hgr)) fun ⟨c1, r1⟩ a1 => ?_
  refine spec_bind (fold_chunks_spec hS ht _ (by rw [deref_val, hRo.length a1]; omega) F) fun F1 hF1 => ?_
  refine spec_bind (field_rounds_spec hS.wired hRo (m := 9 + e) (by omega) (by omega) c1 r1 a1 (by simpa only [deref_val] using hF1))
    fun ⟨F2, c2, r2⟩ ⟨⟨b1, b2, b3, b4, b5⟩, hF2⟩ => spec_bind (factors_spec hS.wired hF2) fun ⟨lf, rt⟩ ⟨f1, f2, f3⟩ => ?_
  have le := hD.le G hC
  have side (i) (hi : i < 2 ^ z.lg d) : L.left s kv d (σ (j + z.ν)).1.w (σ (j + z.ν)).1.r (vtx _ i) = fv lf.val i ∧
      L.right s kv d (σ (j + z.ν)).1.w (σ (j + z.ν)).1.r (vtx _ i) = fv rt.val i := by
    rw [b5, (hD.sides kv G hC hV _ hi).1, (hD.sides kv G hC hV _ hi).2, ← b1.read]
    split_ifs with c
    · simp only [f3 i c, pf, Nat.mul_zero, Nat.add_zero, and_self]
    · rw [fv_ge (by omega), fv_ge (by omega)]; exact ⟨rfl, rfl⟩
  refine spec_bind (dot_spec _ _ (by rw [deref_val, deref_val]; omega)) fun pr hpr => ?_
  obtain ⟨m2, n2⟩ := hm.step s2
  have hpr : fe pr = ∑ i, L.left s kv d (σ (j + z.ν)).1.w (σ (j + z.ν)).1.r i * L.right s kv d (σ (j + z.ν)).1.w (σ (j + z.ν)).1.r i := by
    rw [hpr, deref_val, deref_val, sum_cube, f1, sum_congr rfl fun i hi => congrArg₂ _ (side i (mem_range.1 hi)).1 (side i (mem_range.1 hi)).2]
    exact sum_subset (range_subset_range.2 le) fun i _ b => by
      show fv _ _ * _ = 0
      rw [fv_ge (by simpa [f1] using b), zero_mul]
  refine spec_bind (send_one_spec hX b3 s2 rfl pr (y := 0) (by rw [hpr]; exact m2)) fun ⟨_, r3⟩ ⟨_, t3⟩ => ?_
  let τ := σ (j + z.ν + 1)
  have τr : τ.1.r = (σ (j + z.ν)).1.r ∧ τ.1.w = (σ (j + z.ν)).1.w ∧ τ.2.c = (σ (j + z.ν)).2.c + fe pr := by
    simp only [τ, n2, hpr]; exact ⟨rfl, rfl, rfl⟩
  have tabs {σ' : Lists.State K Wire z} (a : σ'.1.r = τ.1.r) (b : σ'.1.w = τ.1.w) (y) :
      Sumcheck.mle (L.left s kv d σ'.1.w σ'.1.r) y = ml (z.lg d) (Bytes.read y) (fv lf.val) ∧
      Sumcheck.mle (L.right s kv d σ'.1.w σ'.1.r) y = ml (z.lg d) (Bytes.read y) (fv rt.val) := by
    rw [a, b, τr.1, τr.2.1, mle_eq, mle_eq]
    exact ⟨ml_congr (fun _ _ => rfl) fun i hi => (side i hi).1, ml_congr (fun _ _ => rfl) fun i hi => (side i hi).2⟩
  refine spec_bind (inner_rounds_spec lf rt r3 (f2.trans f1.symm) (f1 ▸ hS.many) (n := z.lg d) (by rw [f1, hD.count]; exact lg_eq L s G hC d)
    (fun k p t => Told g z m s₀ t (j + z.ν + 1 + k) ∧ (∀ i < k, fv p i = (σ (j + z.ν + 1 + k)).1.s i) ∧
      ((L.atGate s kv d k).S (σ (j + z.ν + 1 + k)) ∧ (L.atGate s kv d k).Ok (σ (j + z.ν + 1 + k))) ∧ (σ (j + z.ν + 1 + k)).1.r = τ.1.r ∧
      (σ (j + z.ν + 1 + k)).1.w = τ.1.w ∧ (σ (j + z.ν + 1 + k)).2.c = τ.2.c)
    ⟨t3, by simp, hm.leads s2 (L.inner s kv d) b4, rfl, rfl, rfl⟩ ?_) fun ⟨⟨gp, a, b⟩, r4⟩ ⟨lp, ⟨t4, q1, q2, q3, q4, q5⟩, ha, hb⟩ => ?_
  · rintro k n p t x y hn lp ⟨t1, q1, q2, q3, q4, q5⟩ hx hy
    let k' : Fin (z.lg d) := ⟨k, by omega⟩
    obtain ⟨e1, e2⟩ := hm.step (s3 k')
    obtain ⟨c0, -, c2⟩ := round_coeff ones (G := 1) (A := fun _ => fv lf.val) (B := fun _ => fv rt.val)
      (fun y => by rw [sum_range_one, ← (tabs q3 q4 y).1, ← (tabs q3 q4 y).2]) (Lists.spot d (σ (j + z.ν + 1 + k)).1) k' hn
    have same (f) : pf k (Bytes.read (Lists.spot d (σ (j + z.ν + 1 + k)).1)) f = pf k (fv p) f :=
      pf_congr (fun i hi => by rw [q1 i hi, Bytes.read, dif_pos (by omega)]; rfl) f
    rw [rd_ones] at c0 c2 hx hy
    simp only [k', same, ← hx, ← hy] at c0 c2
    refine spec_mono (send_two_spec hX t1 (s3 k') rfl x y (by rw [← c0, ← c2]; exact e1)) fun ⟨τ', t'⟩ ⟨p1, p2⟩ =>
      ⟨p2, fun i hi => ?_, hm.leads (s3 k') (L.gate s kv d k') q2, ?_⟩ <;> rw [← Nat.add_assoc, e2]
    · simp only [fv_push, lp, Lists.step, Lists.openStep, update_apply, k']
      split_ifs
      exacts [p1, q1 i (by omega)]
    · exact ⟨q3, q4, q5⟩
  dsimp only at lp t4 q1 ha hb
  have gpt : IsPoint gp.val (Lists.spot d (σ (j + z.ν + 1 + z.lg d)).1) := ⟨lp, fun k => q1 k k.2⟩
  obtain ⟨m4, n4⟩ := hm.step s4
  obtain ⟨m5, n5⟩ := hm.step s5
  have msg : L.message s kv (σ (j + z.ν + 1 + z.lg d)).1 (.ends d) = ![fe a, fe b] := by
    simp only [Lists.message, tabs q3 q4, ← gpt.read, ha, hb, pf, Nat.mul_zero, Nat.add_zero]
  refine spec_bind (send_two_spec hX t4 s4 rfl a b (msg ▸ m4)) fun ⟨lam, r5⟩ ⟨hlam, t5⟩ =>
    spec_bind (sender_challenge_spec hX t5 s5 rfl) fun ⟨mu, r6⟩ ⟨hmu, t6⟩ => ?_
  step as ⟨g1, z1⟩; step as ⟨g2, z2⟩; step as ⟨g3, z3⟩; step as ⟨g4, z4⟩; step as ⟨g5, z5⟩
  refine spec_bind (add_operands_spec h G dp (by omega) w1 _ _ lam mu l1 (w := (σ j).1.w) (by simpa [hd] using hD.count)
    (by simpa only [hd, deref_val, ← hC] using hD.weight) (m := z.lg d) (by rw [hd]; exact lg_eq L s G hC d) (by simpa using lp)
    (Lists.spot d (σ (j + z.ν + 1 + z.lg d)).1) fun k => by simpa using (gpt.2 k).symm) fun w2 ⟨l2, h2⟩ => ?_
  have fin := hm.leads s5 (L.mu s kv d) (hm.leads s4 (L.ends s kv d) q2)
  have ew : wt w2.val = (σ (j + z.ν + 1 + z.lg d + 1 + 1)).1.w := by
    rw [n5, n4, h2, h1, hd, ← hC]
    simp only [Lists.step, Lists.openStep, q4, τr.2.1, b5, hlam, hmu]; rfl
  refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
  rw [show z.top - (i.val + 1 - 1) = d.val by simp [d]]
  refine ⟨_, s6, t6, ?_, ?_, l2, ew, ?_, fin⟩
  · rw [n5, n4]; exact (q3.trans τr.1).symm ▸ b1
  · rw [n5, n4, msg, z5, z4, z3, z2, z1, b2, hlam, hmu]
    simp only [Lists.step, Lists.hiddenStep, q5, τr.2.2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rw [← ew, h2]
    exact sw1.add (.sum _ fun i _ => .smul _ (.add (.smul _ (G.factors ..).1) (.smul _ (G.factors ..).2)))
end VrfRefine.Rotatable
