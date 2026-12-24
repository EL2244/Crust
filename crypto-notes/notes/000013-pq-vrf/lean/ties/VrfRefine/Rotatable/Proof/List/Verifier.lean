import VrfRefine.Rotatable.Proof.List.Talk
import VrfRefine.Rotatable.Proof.List.Weights
import VrfRefine.Rotatable.Proof.List.Rows
/-! # The verifier of the list proof -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {z : Size} {X R J : Type} (L : Lists K X R J Wire z) (s : L.St)
variable {A : Type} {I : vole.ring.Ring A} {v : A → K} {deg : A → ℕ}
variable [Y : Ext] (hX : Computes Y g) (hI : Graded I v deg) {r₀ r : vole.channel.Receiver A} {j : ℕ}
  (h₀ : Stocked z deg r₀) (hr : Before g z r₀ r j)
variable (g v) in
/-- The model's state before step j, for the receiver that began as r₀. -/
def seen (r₀ : vole.channel.Receiver A) (j : ℕ) : Lists.State K Wire z :=
  st g L s (fun a => nth v r₀.pads.val (padNo a)) (dig r₀.transcript) (msgAt z (r₀.sent.val.map fe)) j
local notation "σ" => seen g L s v r₀
local notation "c₀" => ch g z (dig (vole.channel.Receiver.transcript r₀)) (msgAt z (List.map fe (alloc.vec.Vec.val (vole.channel.Receiver.sent r₀))))
/-- The list l holds the point p. -/
def IsPoint {n : ℕ} (l : List U128) (p : Fin n → K) : Prop := l.length = n ∧ ∀ k : Fin n, fv l k = p k
omit Y in
theorem IsPoint.set {n : ℕ} {l : List U128} {p : Fin n → K} (h : IsPoint l p) (k : Fin n) (t : U128) :
    IsPoint (l.set k t) (update p k (fe t)) :=
  ⟨by simp [h.1], fun i => by simp [fv_set (show k.val < l.length from h.1 ▸ k.2), update_apply, h.2, Fin.ext_iff]⟩
omit Y in
theorem Graded.plus1 (hI : Graded I v deg) (a b) (ha : deg a ≤ 1) (hb : deg b ≤ 1) : I.plus a b ⦃ r => v r = v a + v b ∧ deg r ≤ 1 ⦄ :=
  spec_mono (hI.plus a b (by omega) (by omega)) fun _ h => ⟨h.1, by omega⟩
omit Y in
theorem Graded.scale1 (hI : Graded I v deg) (a c) (ha : deg a ≤ 1) : I.scale a c ⦃ r => v r = v a * fe c ∧ deg r ≤ 1 ⦄ :=
  spec_mono (hI.scale a c (by omega)) fun _ h => ⟨h.1, by omega⟩
include hX h₀ hr
theorem challenges_spec (n : Usize) (e : ∀ k < n.val, ∃ a, z.steps[j + k]? = some a ∧ a.size = 0) : list.verifier.challenges I r n
    ⦃ l r' => l.val.length = n.val ∧ (∀ k < n.val, fv l.val k = c₀ (j + k)) ∧ Before g z r₀ r' (j + n.val) ⦄ := by
  refine index_loop _ (fun k (x : vole.channel.Receiver A × alloc.vec.Vec U128) => x.2.val.length = k ∧
    (∀ i < k, fv x.2.val i = c₀ (j + i)) ∧ Before g z r₀ x.1 (j + k)) _ _ _ _ (by simp) ⟨rfl, by simp, hr⟩ ?_ ?_
  · rintro k it it' ⟨r, l⟩ hk e' ⟨h1, h2, h3⟩
    obtain ⟨a, ea, na⟩ := e k hk
    loop_body list.verifier.challenges_loop.body e'
    step with challenge_spec hX h3 ea h₀ na as ⟨t, r', ht, hr'⟩; step as ⟨l', hl⟩
    refine ⟨_, rfl, by simp [hl, show l.val.length = _ from h1], fun i hi => ?_, hr'⟩
    simp only [hl, fv_push, update_apply, show l.val.length = _ from h1]
    split_ifs with c
    · rw [c, ht]
    · exact h2 i (by omega)
  · rintro it it' ⟨r, l⟩ e' h
    loop_body list.verifier.challenges_loop.body e'
    exact ⟨_, rfl, h⟩
include hI
theorem row_rounds_spec {d} (e : ∀ k : Fin z.ν, z.steps[j + k]? = some (.row d k)) (p : Slice arch.poly.Gf128) (c : A)
    (hp : IsPoint p.val (σ j).1.r) (hc : v c = (σ j).2.c) (dc : deg c ≤ 1) : list.verifier.row_rounds I r p c ⦃ c' r' p' =>
      IsPoint p'.val (σ (j + z.ν)).1.r ∧ v c' = (σ (j + z.ν)).2.c ∧ deg c' ≤ 1 ∧ (σ (j + z.ν)).1.w = (σ j).1.w ∧
      (σ (j + z.ν)).2.req = (σ j).2.req ∧ Before g z r₀ r' (j + z.ν) ⦄ := by
  refine index_loop _ (fun k (x : vole.channel.Receiver A × Slice U128 × A) => IsPoint x.2.1.val (σ (j + k)).1.r ∧
    v x.2.2 = (σ (j + k)).2.c ∧ deg x.2.2 ≤ 1 ∧ (σ (j + k)).1.w = (σ j).1.w ∧ (σ (j + k)).2.req = (σ j).2.req ∧
    Before g z r₀ x.1 (j + k)) _ _ _ _ (by simp) ⟨hp, hc, dc, rfl, rfl, hr⟩ ?_ ?_
  · rintro k it it' ⟨r, p', c⟩ hk e' ⟨h1, h2, h3, h4, h5, h6⟩
    have hk : k.val < z.ν := by simpa [hp.1] using hk
    have := h1.1
    dsimp only at h1 h2 h3 h6 this
    loop_body list.verifier.row_rounds_loop.body e'
    refine spec_bind (receive_two_spec hX hI h₀ h6 (e ⟨_, hk⟩) rfl) fun ⟨⟨a, b, t⟩, r'⟩ ⟨ha, da, hb, db, ht, hr'⟩ => ?_
    dsimp only at ha da hb db ht hr' ⊢
    step with Graded.plus1 hI as ⟨t1, e1, d1⟩; step as ⟨q, hq⟩; step with Graded.scale1 hI as ⟨t2, e2, d2⟩
    step with Graded.plus1 hI as ⟨c0, e0, d0⟩; step with Graded.scale1 hI as ⟨t3, e3, d3⟩; step with Graded.plus1 hI as ⟨t4, e4, d4⟩
    step with Graded.scale1 hI as ⟨t5, e5, d5⟩; step with Graded.plus1 hI as ⟨c', e6, d6⟩; step as ⟨p'', hp'⟩
    refine ⟨_, rfl, ?_⟩
    rw [← Nat.add_assoc, seen, st_succ g L s _ _ _ (e ⟨_, hk⟩), ← seen]
    refine ⟨?_, ?_, by omega, h4, h5, hr'⟩
    · rw [hp']; exact ht ▸ h1.set ⟨_, hk⟩ t
    · simp only [Lists.step, Lists.hiddenStep, Sumcheck.eqStep, smul_eq_mul, ← ha, ← hb, ← ht, ← h2, ← h1.2 ⟨_, hk⟩, fv, ← hq,
        e6, e5, e4, e3, e0, e2, e1]
      ring
  · rintro it it' ⟨r, p', c⟩ e' h
    loop_body list.verifier.row_rounds_loop.body e'
    exact ⟨_, rfl, by simpa [hp.1] using h⟩
theorem gate_rounds_spec {d} (e : ∀ k : Fin (z.lg d), z.steps[j + k]? = some (.gate d k)) (n : Usize) (hn : n.val = z.lg d) (c : A)
    (hc : v c = (σ j).2.p) (dc : deg c ≤ 1) : list.verifier.gate_rounds I r n c ⦃ x r' =>
      IsPoint x.1.val (Lists.spot d (σ (j + z.lg d)).1) ∧ v x.2 = (σ (j + z.lg d)).2.p ∧ deg x.2 ≤ 1 ∧
      ((σ (j + z.lg d)).1.r = (σ j).1.r ∧ (σ (j + z.lg d)).1.w = (σ j).1.w ∧ (σ (j + z.lg d)).2.c = (σ j).2.c ∧
      (σ (j + z.lg d)).2.req = (σ j).2.req) ∧ Before g z r₀ r' (j + z.lg d) ⦄ := by
  unfold list.verifier.gate_rounds
  let P := fun k (x : vole.channel.Receiver A × A × alloc.vec.Vec U128) => (x.2.2.val.length = k ∧
    ∀ i < k, fv x.2.2.val i = (σ (j + k)).1.s i) ∧ v x.2.1 = (σ (j + k)).2.p ∧ deg x.2.1 ≤ 1 ∧
    ((σ (j + k)).1.r = (σ j).1.r ∧ (σ (j + k)).1.w = (σ j).1.w ∧ (σ (j + k)).2.c = (σ j).2.c ∧ (σ (j + k)).2.req = (σ j).2.req) ∧
    Before g z r₀ x.1 (j + k)
  refine spec_bind (index_loop _ P (P n.val) _ _ _ (by simp) ⟨by simp, hc, dc, by simp, hr⟩ ?_ fun it it' x e' h => ?_)
    ?_
  rotate_right
  · rintro ⟨r, c, l⟩ ⟨h1, h2⟩
    rw [hn] at h1 h2
    exact (spec_ok _).2 ⟨⟨h1.1, fun k => h1.2 k k.2⟩, h2⟩
  · rintro k it it' ⟨r, c, l⟩ hk e' ⟨⟨h0, h1⟩, h2, h3, h4, h6⟩
    have hk' : k.val < z.lg d := by omega
    dsimp only at h0 h1 h2 h3 h6
    loop_body list.verifier.gate_rounds_loop.body e'
    refine spec_bind (receive_two_spec hX hI h₀ h6 (e ⟨_, hk'⟩) rfl) fun ⟨⟨a, b, t⟩, r'⟩ ⟨ha, da, hb, db, ht, hr'⟩ => ?_
    dsimp only at ha da hb db ht hr' ⊢
    step with Graded.plus1 hI as ⟨t1, e1, d1⟩; step with Graded.scale1 hI as ⟨t2, e2, d2⟩; step with Graded.plus1 hI as ⟨t3, e3, d3⟩
    step with Graded.scale1 hI as ⟨t4, e4, d4⟩; step with Graded.plus1 hI as ⟨t5, e5, d5⟩; step as ⟨l', hl⟩
    refine ⟨_, rfl, ?_⟩
    simp only [P]
    rw [← Nat.add_assoc, seen, st_succ g L s _ _ _ (e ⟨_, hk'⟩), ← seen]
    refine ⟨⟨by simp [hl, h0], fun i hi => ?_⟩, ?_, by omega, h4, hr'⟩
    · simp only [hl, fv_push, h0, Lists.step, Lists.openStep, update_apply, ht]
      split_ifs
      · rfl
      · exact h1 i (by omega)
    · simp only [Lists.step, Lists.hiddenStep, Sumcheck.plainStep, smul_eq_mul, ← ha, ← hb, ← ht, ← h2, e5, e4, e3, e2, e1]
      ring
  · obtain ⟨r, c, l⟩ := x
    loop_body list.verifier.gate_rounds_loop.body e'
    exact ⟨_, rfl, h⟩
variable {c : list.circuit.Circuit} {rows keys : ℕ} {x : Built} {row : ℕ → Option R} {key : ℕ → Option J} {ρ : ℕ → R} {κ : ℕ → J}
  (h : Holds c rows keys z.top x) (G : Good row key ρ κ rows keys z.top x) (hC : L.circuit s = circuitOf row key z.top x.1 x.2)
include h G hC
omit hr Y hX hI h₀ h in
theorem lg_eq (d : Fin z.top) : z.lg d = Nat.clog 2 (gatesAt x.1 3 (d + 1)).length := by
  rw [Size.lg, ← L.gates s, hC, G.ands_eq, List.length_map]
variable (g v deg r₀) in
/-- The state of the loop over the layers, with n layers done. -/
def Layered (x : Built) (o : List A) (n : ℕ)
    (y : vole.channel.Receiver A × alloc.vec.Vec A × alloc.vec.Vec U128 × alloc.vec.Vec U128 × A) : Prop :=
  ∃ j, Left z j (below z (z.top - n)) ∧ Before g z r₀ y.1 j ∧ IsPoint y.2.2.1.val (σ j).1.r ∧ y.2.2.2.1.val.length = x.1.length ∧
    wt y.2.2.2.1.val = (σ j).1.w ∧ v y.2.2.2.2 = (σ j).2.c ∧ deg y.2.2.2.2 ≤ 1 ∧
    Appends v deg n o y.2.1.val fun i => (σ j).2.req (z.top - 1 - i)
omit hr Y hX hI h₀ h G hC in
theorem Appends.push {n : ℕ} {o l : List A} {f f' : ℕ → K} (h : Appends v deg n o l f) (a : A) (e : ∀ i < n, f' i = f i)
    (ha : v a = f' n) (da : deg a ≤ 9) : Appends v deg (n + 1) o (l ++ [a]) f' := by
  obtain ⟨m, rfl, h1, h2⟩ := h
  refine ⟨m ++ [a], by simp, ?_, fun b hb => (List.mem_append.1 hb).elim (h2 b) fun c => List.mem_singleton.1 c ▸ da⟩
  rw [List.range_succ, List.map_append, List.map_append, h1, List.map_congr_left fun i hi => e i (List.mem_range.1 hi)]
  simp [ha]
omit hr in
theorem layers_spec (o : List A) (ho : o.length + z.top < Usize.max) (y) (hy : Layered g L s v deg r₀ x o 0 y) :
    list.verifier.constraints_loop I ⟨1#usize, c.layers.len⟩ c.nodes c.layers c.row_bits c.key_bits c.outputs y.1 y.2.1 y.2.2.1 y.2.2.2.1
      y.2.2.2.2 ⦃ y' => Layered g L s v deg r₀ x o z.top y' ⦄ := by
  have := h.layers
  refine index_loop _ (fun k y => 1 ≤ k ∧ Layered g L s v deg r₀ x o (k - 1) y) _ _ _ _ (by simp; omega) ⟨le_rfl, hy⟩ ?_ ?_
  · rintro k it it' ⟨r, out, p, w, cl⟩ hk e ⟨k1, j, hl, hr, hp, lw, hw, hc, dc, hout⟩
    have hk : k.val ≤ z.top := by simp at hk; omega
    dsimp only at hr hp lw hw hc dc hout
    let d : Fin z.top := ⟨z.top - k.val, by omega⟩
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := Left.layer d (by rw [show d.val + 1 = z.top - (k.val - 1) by simp [d]; omega]; exact hl)
    loop_body list.verifier.constraints_loop.body e
    simp only [alloc.vec.Vec.deref_mut]
    step as ⟨dp, hd⟩
    have hd : dp.val = d.val + 1 := by simp [d] at hd ⊢; omega
    refine spec_bind (take_layer_spec h G dp (by omega) w.slice lw) fun ⟨gw, w1⟩ ⟨lg, hg, l1, h1⟩ => ?_
    refine spec_bind (row_rounds_spec L s hX hI h₀ hr s1 p.slice cl hp hc dc) fun ⟨c1, r1, p1⟩ ⟨hp1, hc1, d1, a1, b1, hr1⟩ => ?_
    refine spec_bind (receive_one_spec hX hI h₀ hr1 s2 rfl) fun ⟨⟨pr, t⟩, r2⟩ ⟨hpr, dpr, hr2⟩ => ?_
    dsimp only at lg hg l1 h1 hp1 hc1 d1 hr1 hpr dpr hr2 ⊢
    have n2 := st_succ g L s (fun a => nth v r₀.pads.val (padNo a)) (dig r₀.transcript) (msgAt z (r₀.sent.val.map fe)) s2
    have n4 := st_succ g L s (fun a => nth v r₀.pads.val (padNo a)) (dig r₀.transcript) (msgAt z (r₀.sent.val.map fe)) s4
    have n5 := st_succ g L s (fun a => nth v r₀.pads.val (padNo a)) (dig r₀.transcript) (msgAt z (r₀.sent.val.map fe)) s5
    simp only [← seen.eq_1, Lists.step, Lists.openStep, Lists.hiddenStep] at n2 n4 n5
    have := gatesAt_length x.1 3 dp.val
    have := h.formed.small
    step with Graded.plus1 hI as ⟨c2, hc2, d2⟩; step as ⟨m, hm⟩
    have hm : m.val = z.lg d := by rw [hm, lg_eq L s G hC, ← hd, ← lg]; simp
    refine spec_bind (gate_rounds_spec L s hX hI h₀ hr2 s3 m hm pr (by rw [n2, hpr]) dpr)
      fun ⟨⟨gp, la⟩, r3⟩ ⟨hgp, hla, dla, ⟨a3, b3, c3, e3⟩, hr3⟩ => ?_
    refine spec_bind (receive_two_spec hX hI h₀ hr3 s4 rfl) fun ⟨⟨a, b, lam⟩, r4⟩ ⟨ha, da, hb, db, hlam, hr4⟩ => ?_
    refine spec_bind (challenge_spec hX hr4 s5 h₀ rfl) fun ⟨mu, r5⟩ ⟨hmu, hr5⟩ => ?_
    dsimp only at hgp hla dla hr3 ha da hb db hlam hr4 hmu hr5 ⊢
    have : out.val.length = o.length + (k.val - 1) := by
      obtain ⟨m, e, h1, -⟩ := hout; simpa [e] using congrArg List.length h1
    step with Graded.times hI as ⟨t0, e0, d0⟩; step with Graded.plus hI as ⟨t1, e1, d1'⟩; step as ⟨out1, ho1⟩
    step with Graded.scale1 hI as ⟨t2, e2, d2'⟩; step with Graded.plus1 hI as ⟨t3, e3', d3⟩; step with Graded.scale1 hI as ⟨t4, e4, d4⟩
    step with Graded.plus1 hI as ⟨c3', e5, d5⟩
    refine spec_bind (add_operands_spec h G dp (by omega) w1 _ _ lam mu l1 (w := wt w.val) (by simpa using lg) (by simpa using hg)
      (m := z.lg d) (by rw [hd]; exact lg_eq L s G hC d) (by simpa using hgp.1) (Lists.spot d (σ (j + z.ν + 1 + z.lg d)).1) fun k => by simpa using (hgp.2 k).symm) fun w2 ⟨l2, h2⟩ => ?_
    rw [n2] at a3 b3 c3 e3
    refine (spec_ok _).2 ⟨_, rfl, by omega, _, by rw [show z.top - (k.val + 1 - 1) = d.val by simp [d]]; exact s6, hr5, ?_⟩
    rw [n5, n4]
    refine ⟨a3 ▸ hp1, l2, ?_, ?_, by omega, ?_⟩
    · simp only [vec_mk_val, h2, h1, hd, hlam, hmu, b3, a1, ← hw, hC, slice_val]; rfl
    · simp only [e5, e4, e3', e2, hc2, hc1, hpr, ha, hb, hlam, hmu, c3]; ring
    · rw [ho1, show k.val + 1 - 1 = k.val - 1 + 1 by omega]
      refine hout.push _ (fun i hi => ?_) ?_ (by omega)
      · simp only [e3, b1]; exact update_of_ne (by simp [d]; omega) _ _
      · simp only [e1, e0, ha, hb, hla, show z.top - 1 - (k.val - 1) = d.val by simp [d]; omega, update_self]
  · rintro it it' ⟨r, out, p, w, cl⟩ e ⟨_, hy⟩
    loop_body list.verifier.constraints_loop.body e
    exact ⟨_, rfl, by simpa [this] using hy⟩
theorem constraints_spec (j0 : j = 0) {e : ℕ} {t : ℕ → ℕ → F2} {rw : list.rows.Rows} (hs : Sliced rw e rows t) (hν : z.ν = 15 + e)
    (ht : ∀ i < 2 ^ z.ν, ∀ k < rows, L.rows s (z.order (vtx z.ν i)) (ρ k) = t (rowOf i) k) (k : Slice A) (lk : keys ≤ k.val.length)
    (dk : ∀ a ∈ k.val, deg a ≤ 1) (kv : J → K) (hk : ∀ i < keys, kv (κ i) = nth v k.val i) (o : alloc.vec.Vec A)
    (ho : o.val.length + z.top < Usize.max) : list.verifier.constraints I c rw k r o ⦃ r' o' => Before g z r₀ r' z.steps.length ∧
      Appends v deg (z.top + 1) o.val o'.val fun n => if n < z.top then (σ z.steps.length).2.req (z.top - 1 - n)
        else L.last s kv (σ z.steps.length).1 (σ z.steps.length).2 ⦄ := by
  subst j0
  have lo : x.2.length = z.outs := by rw [← L.outs s, hC]; exact (List.length_map _).symm
  have lo' : c.outputs.val.length = z.outs := by rw [← lo, ← h.outputs, nats_length]
  have := h.formed.long; have := h.formed.small; have := h.rowBits
  unfold list.verifier.constraints
  simp only [list.rows.Rows.impl.log_len, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  have hl : rw.log_len.val = z.ν := hs.log.trans hν.symm
  refine spec_bind (challenges_spec hX h₀ hr _ fun k hk => ⟨_, by simpa using left_start.1 ⟨k, hl ▸ hk⟩, rfl⟩)
    fun ⟨p, r1⟩ ⟨lp, hp, hr1⟩ => ?_
  rw [zero_add, hl] at hr1
  refine spec_bind (challenges_spec hX h₀ hr1 _ fun k hk => ⟨_, left_start.2.1 ⟨k, by simpa [lo'] using hk⟩, rfl⟩)
    fun ⟨q, r2⟩ ⟨lq, hq, hr2⟩ => ?_
  simp only [vec_len_val, lo', hl, zero_add] at lp hp lq hq hr2 ⊢
  refine spec_bind (on_outputs_spec h _ (by simp [lq, lo])) fun w ⟨lw, hw⟩ => ?_
  step as ⟨z0, hz⟩; step with Graded.constant hI as ⟨cl, hcl, dcl⟩
  have n0 := st_weight g L s (fun a => nth v r₀.pads.val (padNo a)) (dig r₀.transcript) (msgAt z (r₀.sent.val.map fe)) x.2
    (by rw [hC]; rfl) z.outs le_rfl
  refine spec_bind (layers_spec L s hX hI h₀ h G hC o.val ho (r2, o, p, w, cl) ⟨_, left_start.2.2, hr2, ?_⟩)
    fun ⟨r3, o1, p1, w1, c1⟩ ⟨j, hj, hr3, hp1, l1, h1, hc1, d1, ho1⟩ => ?_
  · rw [seen, n0]
    exact ⟨⟨lp, fun k => hp k k.2⟩, lw, by rw [hw, lo]; exact sum_congr rfl fun i hi => by rw [deref_val, hq i (mem_range.1 hi)],
      hcl.trans hz, by simp [dcl], [], by simp, by simp [Vals]⟩
  obtain rfl : j = z.steps.length := by rw [Nat.sub_self] at hj; exact hj.nil
  dsimp only at hr3 hp1 l1 h1 hc1 d1 ho1 ⊢
  refine spec_bind (take_layer_spec h G 0#usize (by simp) w1.slice l1) fun ⟨_, w2⟩ ⟨_, _, l2, h2⟩ => ?_
  change w2.val.length = _ at l2; change wt w2.val = _ at h2
  step as ⟨w3, h3, l3⟩
  · simp; omega
  refine spec_bind (rows_evaluate_spec hs w3 _ (by scalar_tac) (by simp [hp1.1, hν])) fun a ha => ?_
  refine spec_bind (key_part_spec hI h _ (by simpa using l2) k lk dk) fun b ⟨hb, db⟩ => ?_
  have : o1.val.length = o.val.length + z.top := by obtain ⟨m, e, h1, -⟩ := ho1; simpa [e] using congrArg List.length h1
  step with Graded.constant hI as ⟨t0, e0, d0⟩; have d0 := d0.le.trans zero_le_one
  step with Graded.plus1 hI as ⟨t1, e1, d1'⟩; step with Graded.plus1 hI as ⟨t2, e2, d2⟩
  step as ⟨o2, ho2⟩
  refine ⟨hr3, ho2 ▸ ho1.push _ (fun i hi => if_pos hi) ?_ (by omega)⟩
  rw [if_neg (lt_irrefl _), Lists.last, hC, G.input_dot, ← h1, e2, e1, e0, ha, hb, hc1, add_assoc, deref_val, deref_val]
  replace h2 : wt w2.val = (circuitOf row key z.top x.1 x.2).rest 0 (wt w1.val) := h2
  rw [← h2]
  refine congrArg₂ _ rfl (congrArg₂ _ (sum_congr rfl fun i hi => ?_) (congrArg₂ _ rfl (sum_congr rfl fun i hi => ?_)))
  · have hi := mem_range.1 hi
    rw [h3, fv_slice _ (by omega), zero_add, ← wt_wr (by omega), mle_eq, ← hν]
    exact congrArg₂ _ rfl (ml_congr (fun k hk => by simp [Bytes.read, hk, ← hp1.2]) fun n hn => by rw [Lists.table, ht n hn i hi])
  · rw [hk i (mem_range.1 hi)]; rfl
end VrfRefine.Rotatable
