import VrfRefine.Rotatable.Proof.TracePlan
import VrfRefine.Rotatable.Proof.List.Rows
/-! # The trace holds the kept wires on every row -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At
variable {c : list.circuit.Circuit} {rows keys top e : ℕ} {x : Built} {t : list.trace.Trace} {V : ℕ → ℕ → K}

/-- V n r is the value of wire n on row r of the table tab, under the key whose bits are those of k. -/
def Runs (keys : ℕ) (ns : List Node) (tab : ℕ → ℕ → F2) (k : ℕ) (V : ℕ → ℕ → K) : Prop := ∀ n < ns.length, ∀ r, V n r =
  if ns[n]!.kind = 0 then algebraMap F2 K (tab r ns[n]!.left) else if ns[n]!.kind = 1 then (if ns[n]!.left < keys then bt k ns[n]!.left else 1)
  else if ns[n]!.kind = 2 then V ns[n]!.left r + V ns[n]!.right r else V ns[n]!.left r * V ns[n]!.right r
/-- The column of wire n. -/
def col (t : list.trace.Trace) (n : ℕ) : Usize := t.columns.val[n]!
/-- Four blocks hold f on the 2048 rows of stride s. -/
def Carries (a : Array arch.block.Block 4#usize) (s : ℕ) (f : ℕ → K) : Prop :=
  ∀ j < 4, ∀ r < 512, bk a.val[j]! r = f (512 * (4 * s + j) + r)
/-- The first s strides of the values l are those of V on the kept wires. -/
def FilledTo (t : list.trace.Trace) (x : Built) (V : ℕ → ℕ → K) (s : ℕ) (l : List (Array arch.block.Block 4#usize)) : Prop :=
  l.length = s * t.width.val ∧ ∀ i < s, ∀ n, Kept x n → Carries l[i * t.width.val + (col t n).val]! i (V n)
/-- The values of t are those of V on the kept wires, for 2^(15 + e) rows. -/
def Filled (t : list.trace.Trace) (x : Built) (e : ℕ) (V : ℕ → ℕ → K) : Prop := t.columns.val.length = x.1.length ∧
  (∀ n, Kept x n → (col t n).val < t.width.val) ∧ FilledTo t x V (2 ^ (4 + e)) t.values.val

theorem Carries.four {a b c d s f} (ha : ∀ r < 512, bk a r = f (512 * (4 * s) + r)) (hb : ∀ r < 512, bk b r = f (512 * (4 * s + 1) + r))
    (hc : ∀ r < 512, bk c r = f (512 * (4 * s + 2) + r)) (hd : ∀ r < 512, bk d r = f (512 * (4 * s + 3) + r)) :
    Carries (Array.make 4#usize [a, b, c, d]) s f := fun j hj => by
  interval_cases j
  exacts [ha, hb, hc, hd]
theorem strides (e : ℕ) : 2 ^ (6 + e) = 4 * 2 ^ (4 + e) := by rw [show 6 + e = 2 + (4 + e) by omega, pow_add]; rfl
/-- Mask i is full where key bit i is set, and the last mask is full. -/
def Masks (keys k : ℕ) (m : List U64) : Prop :=
  m.length = keys + 1 ∧ ∀ i ≤ keys, ∀ j < 64, bt m[i]!.val j = if i < keys then bt k i else 1
theorem trace_run_spec (h : Holds c rows keys top x) {r tab k} (hr : Sliced r e rows tab) (hV : Runs keys x.1 tab k V) {p n}
    (hn : n < x.1.length) (a : list.trace.Instruction) (ha : a = p[n]!) (o : Orders x p n) (g : Slice (Array arch.block.Block 4#usize))
    {s} (hs : s < 2 ^ (4 + e)) (hg : ∀ w, Feeds x w n → (reg p w).val < g.val.length ∧ Carries g.val[(reg p w).val]! s (V w))
    (b : Usize) (hb : b.val = 4 * s) (m : Slice U64) (hm : Masks keys k m.val) : list.trace.run a g r b m ⦃ y => Carries y s (V n) ⦄ := by
  obtain ⟨o1, -, o2⟩ := o
  rw [← ha] at o1 o2
  have e1 := cast32 a.left; have e2 := cast32 a.right; have hV := hV n hn
  have := strides e; have := hr.pow; have := usize_big
  simp only [list.trace.run, lift, bind_tc_ok, global_simps]
  have gate (k : 2 ≤ x.1[n]!.kind) : (a.left.val < g.val.length ∧ Carries g.val[a.left.val]! s (V x.1[n]!.left)) ∧
      a.right.val < g.val.length ∧ Carries g.val[a.right.val]! s (V x.1[n]!.right) := by
    rw [if_pos k] at o2; rw [o2.1, o2.2]; exact ⟨hg _ ⟨hn, k, .inl rfl⟩, hg _ ⟨hn, k, .inr rfl⟩⟩
  split_ifs with k1 k2 k3
  · have k : x.1[n]!.kind = 2 := by scalar_tac
    obtain ⟨⟨l1, l2⟩, r1, r2⟩ := gate k.ge
    replace hV (r) : V n r = V x.1[n]!.left r + V x.1[n]!.right r := by rw [hV, k]; rfl
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    rw [e1] at hu; rw [e2] at hv; rw [← hu] at l2; rw [← hv] at r2; clear hu hv ha
    step*
    refine .four ?_ ?_ ?_ ?_ <;> intro i hi <;> simp only [*]
    exacts [congrArg₂ (· + ·) (l2 0 (by omega) i hi) (r2 0 (by omega) i hi), congrArg₂ (· + ·) (l2 1 (by omega) i hi) (r2 1 (by omega) i hi),
      congrArg₂ (· + ·) (l2 2 (by omega) i hi) (r2 2 (by omega) i hi), congrArg₂ (· + ·) (l2 3 (by omega) i hi) (r2 3 (by omega) i hi)]
  · have k : x.1[n]!.kind = 3 := by scalar_tac
    obtain ⟨⟨l1, l2⟩, r1, r2⟩ := gate (by omega)
    replace hV (r) : V n r = V x.1[n]!.left r * V x.1[n]!.right r := by rw [hV, k]; rfl
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    rw [e1] at hu; rw [e2] at hv; rw [← hu] at l2; rw [← hv] at r2; clear hu hv ha
    step*
    refine .four ?_ ?_ ?_ ?_ <;> intro i hi <;> simp only [*]
    exacts [congrArg₂ (· * ·) (l2 0 (by omega) i hi) (r2 0 (by omega) i hi), congrArg₂ (· * ·) (l2 1 (by omega) i hi) (r2 1 (by omega) i hi),
      congrArg₂ (· * ·) (l2 2 (by omega) i hi) (r2 2 (by omega) i hi), congrArg₂ (· * ·) (l2 3 (by omega) i hi) (r2 3 (by omega) i hi)]
  · have k : x.1[n]!.kind = 0 := by scalar_tac
    have : x.1[n]!.left < rows := by rcases h.formed.cases hn with ⟨_, z⟩ | ⟨_, _, _, z⟩ | _ <;> first | omega | simp_all
    rw [if_neg (by omega)] at o2
    step with block_spec hr as ⟨s0, l0, h0⟩; step as ⟨b0, g0⟩
    step as ⟨i1, f1⟩; step with block_spec hr as ⟨s1, l1, h1⟩; step as ⟨b1, g1⟩
    step as ⟨i2, f2⟩; step with block_spec hr as ⟨s2, l2, h2⟩; step as ⟨b2, g2⟩
    step as ⟨i3, f3⟩; step with block_spec hr as ⟨s3, l3, h3⟩; step as ⟨b3, g3⟩
    rw [e1, o2] at g0 g1 g2 g3
    refine .four ?_ ?_ ?_ ?_ <;> intro i hi <;> rw [hV, if_pos k, ← hb]
    exacts [g0 ▸ h0 _ this i hi, g1 ▸ f1 ▸ h1 _ this i hi, g2 ▸ f2 ▸ h2 _ this i hi, g3 ▸ f3 ▸ h3 _ this i hi]
  · obtain ⟨k, l⟩ : x.1[n]!.kind = 1 ∧ x.1[n]!.left ≤ keys := by
      rcases h.formed.cases hn with ⟨_, z⟩ | ⟨_, _, _, z⟩ | _
      · rw [z] at o1; scalar_tac
      · rw [z]; exact ⟨rfl, ‹_›⟩
      · scalar_tac
    rw [if_neg (by omega)] at o2
    obtain ⟨m1, m2⟩ := hm
    step as ⟨w, hw⟩; step as ⟨y, hy, _⟩
    intro j hj i hi
    rw [Array.repeat_val, replicate_at (by simpa using hj), hy i hi, hw, e1, o2, m2 _ l _ (by omega), hV, if_neg (show ¬ x.1[n]!.kind = 0 by omega), if_pos k]
theorem key_masks_spec (key : Slice U64) (n : Usize) (hn : n.val ≤ 2 ^ 18) (hk : n.val ≤ 64 * key.val.length) (v) (hv : v.val = []) :
    list.trace.Trace.evaluate_loop0 ⟨0#usize, n⟩ key v
      ⦃ m => m.val.length = n.val ∧ ∀ i < n.val, ∀ j < 64, bt m.val[i]!.val j = bt (num key.val) i ⦄ := by
  have := usize_big
  refine index_loop _ (fun k m => m.val.length = k ∧ ∀ i < k, ∀ j < 64, bt m.val[i]!.val j = bt (num key.val) i) _ _ _ _ (by simp)
    (by simp [hv]) ?_ ?_
  · rintro i it it' m hi e ⟨h1, h2⟩
    loop_body list.trace.Trace.evaluate_loop0.body e
    step as ⟨b, hb⟩; step with mask_spec b hb as ⟨w, hw⟩; step as ⟨m', hm⟩
    refine ⟨_, rfl, by simp [hm, h1], fun a ha j hj => ?_⟩
    rw [hm, push_at _ _ _ (by omega), h1]
    split_ifs with z
    · rw [z, ← bt_eq (num _), hw]
      rcases hb.cases with ⟨y, -⟩ | ⟨y, -⟩ <;> rw [y]
      · simp [bt]
      · simp [bt, ZMod.val_one, Nat.testBit_two_pow_sub_one, hj, - Nat.reducePow, - Nat.reduceSub]
    · exact h2 a (by omega) j hj
  · rintro it it' m e h
    loop_body list.trace.Trace.evaluate_loop0.body e
    exact ⟨_, rfl, h⟩
theorem before_mono (p : List list.trace.Instruction) {a b : ℕ} (h : a ≤ b) : before p a ≤ before p b :=
  (List.take_sublist_take_left h).countP_le
theorem trace_stride_spec (h : Holds c rows keys top x) {free} (q : PlannedTo x x.1.length t.program.val free t.registers.val t.columns.val t.width.val)
    {r tab k} (hr : Sliced r e rows tab) (hV : Runs keys x.1 tab k V) (m : alloc.vec.Vec U64) (hm : Masks keys k m.val) (s : Usize)
    (hs : s.val < 2 ^ (4 + e)) (v g : alloc.vec.Vec (Array arch.block.Block 4#usize)) (hv : FilledTo t x V s.val v.val)
    (hg : g.val.length = t.registers.val) : list.trace.Trace.evaluate_loop1_loop0 ⟨0#usize, t.program.len⟩ t.program v r m g s
      ⦃ v' g' => FilledTo t x V (s.val + 1) v'.val ∧ g'.val.length = t.registers.val ⦄ := by
  have lp := q.program; have := h.formed.small; have := usize_big; have := strides e; have := hr.pow
  have hw := q.width; have := before_le t.program.val x.1.length
  have : s.val * t.width.val ≤ 512 * 2 ^ 18 := Nat.mul_le_mul (by omega) (by omega)
  refine index_loop _ (fun k y => (∃ l, y.1.val = v.val ++ l ∧ l.length = before t.program.val k ∧
      ∀ n < k, t.program.val[n]!.keep → Carries l[before t.program.val n]! s.val (V n)) ∧ y.2.val.length = t.registers.val ∧
      ∀ n < k, ∀ d, k ≤ d → Feeds x n d → Carries y.2.val[(reg t.program.val n).val]! s.val (V n)) _ _ _ _ (by simp)
    ⟨⟨[], by simp [before]⟩, hg, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, g⟩ hi e ⟨⟨l, h1, h2, h3⟩, h4, h5⟩
    dsimp only at h1 h4 h5
    have hi : i.val < x.1.length := by simpa [lp] using hi
    have := before_le t.program.val i.val
    have lu : u.val.length = s.val * t.width.val + l.length := by simp [h1, hv.1]
    loop_body list.trace.Trace.evaluate_loop1_loop0.body e
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    refine spec_bind (trace_run_spec h hr hV hi a ha (q.orders _ hi) _ hs (fun w f => ?_) b hb _ (by simpa [alloc.vec.Vec.deref] using hm)) fun y hy => ?_
    · have := h.earlier hi f.2.1
      have : w < i.val := by rcases f.2.2 with rfl | rfl <;> omega
      have : g.deref.val = g.val := by simp [alloc.vec.Vec.deref]
      rw [this, h4]; exact ⟨q.alloc.used w (by omega), h5 w ‹_› _ le_rfl f⟩
    have et : (UScalar.cast .Usize a.target).val = (reg t.program.val i.val).val := by rw [cast32, ha, reg]
    have := q.alloc.used _ hi
    step as ⟨_, back, _, hback⟩
    have regs : (back y).val.length = t.registers.val ∧ ∀ n < i.val + 1, ∀ d, i.val + 1 ≤ d → Feeds x n d →
        Carries (back y).val[(reg t.program.val n).val]! s.val (V n) := by
      refine ⟨by simp [hback, h4], fun n hn d hd f => ?_⟩
      rw [hback, et, set_at (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with z | rfl
      · rw [if_neg fun y => q.alloc.safe _ hi n z d hd f (UScalar.eq_of_val_eq y.symm)]; exact h5 n z d (by omega) f
      · rwa [if_pos rfl]
    have nx := before_succ (lp ▸ hi)
    rw [← ha] at nx
    split_ifs with kp
    · step as ⟨u', hu⟩
      refine ⟨_, rfl, ⟨l ++ [y], by simp [hu, h1], by simp [nx, kp, h2], fun n hn z => ?_⟩, regs⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with w | rfl
      · have := before_succ (show n < t.program.val.length by omega)
        have := before_mono t.program.val (show n + 1 ≤ i.val from w)
        rw [append_at, if_pos (by rw [if_pos z] at *; omega)]; exact h3 n w z
      · simpa [← h2] using hy
    · refine (spec_ok _).2 ⟨_, rfl, ⟨l, h1, by simp [nx, kp, h2], fun n hn z => h3 n (lt_of_le_of_ne (by omega) ?_) z⟩, regs⟩
      rintro rfl; exact kp (ha ▸ z)
  · rintro it it' ⟨u, g⟩ e ⟨⟨l, h1, h2, h3⟩, h4, -⟩
    dsimp only at h1 h4
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lp] at h2 h3
    loop_body list.trace.Trace.evaluate_loop1_loop0.body e
    refine ⟨_, rfl, ⟨by simp [h1, hv.1, h2, hw, Nat.succ_mul], fun i hi n kn => ?_⟩, h4⟩
    have kp := (q.orders n kn.1).2.1 kn
    have := before_succ (lp ▸ kn.1); have := before_mono t.program.val (show n + 1 ≤ _ from kn.1)
    have cn : (col t n).val = before t.program.val n := q.col n kn.1
    rw [h1, append_at, hv.1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with z | rfl
    · have : (i + 1) * t.width.val ≤ s.val * t.width.val := Nat.mul_le_mul_right _ z
      rw [if_pos (by rw [if_pos kp, Nat.succ_mul] at *; omega)]; exact hv.2 i z n kn
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, cn]; exact h3 n kn.1 kp
theorem trace_evaluate_spec (h : Holds c rows keys top x) (ht : Planned t x) {r tab} (hr : Sliced r e rows tab) (key : Slice U64)
    (n : Usize) (hn : n.val = keys) (hk : keys ≤ 64 * key.val.length) (hV : Runs keys x.1 tab (num key.val) V) :
    list.trace.Trace.evaluate t r key n ⦃ t' => t' = { t with values := t'.values } ∧ Filled t' x e V ⦄ := by
  obtain ⟨free, q⟩ := ht
  have := h.formed.small; have := h.formed.long; have := usize_big; have := strides e; have := hr.pow
  have hw := q.width; have := before_le t.program.val x.1.length
  have : 2 ^ (4 + e) * t.width.val ≤ 512 * 2 ^ 18 := Nat.mul_le_mul (by omega) (by omega)
  simp only [list.trace.Trace.evaluate, global_simps, alloc.vec.Vec.clear, bind_tc_ok]
  step as ⟨i, _⟩
  refine spec_bind (key_masks_spec key n (by omega) (by omega) _ (by simp [alloc.vec.Vec.with_capacity])) fun m ⟨m1, m2⟩ => ?_
  step as ⟨m', hm⟩
  have hm : Masks keys (num key.val) m'.val := ⟨by simp [hm, m1, hn], fun i hi j hj => by
    rw [hm, push_at _ _ _ (by omega), m1, hn]
    split_ifs with a b b
    · omega
    · exact congrArg Sumcheck.bit ((Nat.testBit_two_pow_sub_one 64 j).trans (decide_eq_true hj))
    · exact m2 i (by omega) j hj
    · omega⟩
  step as ⟨b, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array _ (fun _ => rfl) _)) fun g ⟨_, hg⟩ => ?_
  step with blocks_spec hr as ⟨i1, f1⟩; step as ⟨i2, f2⟩
  have f2 : i2.val = 2 ^ (4 + e) := by omega
  step as ⟨i3, f3⟩; step as ⟨v, hv⟩; step with blocks_spec hr as ⟨i4, f4⟩; step as ⟨i5, f5⟩
  have f5 : i5.val = 2 ^ (4 + e) := by omega
  refine spec_bind (index_loop _ (fun k y => FilledTo t x V k y.1.val ∧ y.2.val.length = t.registers.val)
    (fun y => FilledTo t x V (2 ^ (4 + e)) y.val) _ _ _ (by simp) ⟨⟨by simp [hv], by simp⟩, hg⟩ ?_ ?_) fun v hv => ?_
  · rintro s it it' ⟨u, g⟩ hs e ⟨h1, h2⟩
    loop_body list.trace.Trace.evaluate_loop1.body e
    step with trace_stride_spec h q hr hV m' hm s (by omega) u g h1 h2 as ⟨u', g', k1, k2⟩
    exact ⟨_, rfl, k1, k2⟩
  · rintro it it' ⟨u, g⟩ e ⟨h1, -⟩
    loop_body list.trace.Trace.evaluate_loop1.body e
    exact ⟨_, rfl, f5 ▸ h1⟩
  refine (spec_ok _).2 ⟨rfl, q.columns, fun n kn => ?_, hv⟩
  have := before_succ (q.program ▸ kn.1); have := before_mono t.program.val (show n + 1 ≤ _ from kn.1)
  have := (q.orders n kn.1).2.1 kn
  show (col t n).val < t.width.val
  rw [if_pos this] at *; rw [col, q.col n kn.1]; omega
theorem column_spec (h : Filled t x e V) (w : U32) (hw : w.val < x.1.length) :
    list.trace.Trace.column t w ⦃ i => i = col t w.val ⦄ := by
  have := h.1; have e := cast32 w
  simp only [list.trace.Trace.column, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  rw [hi, e, col]
theorem trace_read_spec (h : Filled t x e V) (b : Usize) (hb : b.val < 2 ^ (6 + e)) (cols : Slice Usize) (ws : List ℕ)
    (hw : ∀ n ∈ ws, Kept x n) (hc : cols.val = ws.map (col t)) (out : alloc.vec.Vec arch.block.Block)
    (ho : out.val.length + ws.length ≤ Usize.max) : list.trace.Trace.read t b cols out ⦃ o => ∃ m, o.val = out.val ++ m ∧
      m.length = ws.length ∧ ∀ i < ws.length, ∀ r < 512, bk m[i]! r = V ws[i]! (512 * b.val + r) ⦄ := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have := strides e; have := t.values.property
  have hs : b.val / 4 < 2 ^ (4 + e) := by omega
  have : (b.val / 4 + 1) * t.width.val ≤ 2 ^ (4 + e) * t.width.val := Nat.mul_le_mul_right _ hs
  rw [Nat.succ_mul] at this
  have lc : cols.val.length = ws.length := by simp [hc]
  simp only [list.trace.Trace.read, global_simps]
  step as ⟨s, f1⟩; step as ⟨a, f2⟩; step as ⟨a', f3⟩
  rw [f1] at f2
  step as ⟨v, hv, lv⟩
  have lv : v.val.length = t.width.val := by scalar_tac
  refine index_loop _ (fun k o => ∃ m, o.val = out.val ++ m ∧ m.length = k ∧ ∀ i < k, ∀ r < 512,
    bk m[i]! r = V ws[i]! (512 * b.val + r)) _ _ _ _ (by simp) ⟨[], by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨m, k1, k2, k3⟩
    have hi : i.val < ws.length := by simpa [lc] using hi
    have kn : Kept x ws[i.val]! := hw _ (by rw [getElem!_pos ws _ hi]; exact List.getElem_mem _)
    have := h1 _ kn
    have : o.val.length = out.val.length + i.val := by simp [k1, k2]
    loop_body list.trace.Trace.read_loop.body e
    step as ⟨j, hj⟩
    rw [hc, map_at _ hi] at hj
    subst hj
    step as ⟨d, hd⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩; step as ⟨o', ho'⟩
    refine ⟨_, rfl, m ++ [z], by simp [ho', k1], by simp [k2], fun n hn r hr => ?_⟩
    rw [push_at _ _ _ (by omega), k2]
    split_ifs with c
    · rw [hz, hy, hv, slice_at' _ (by omega), f2, h3 _ hs _ kn _ (by omega) r hr, c, hd, Nat.div_add_mod]
    · exact k3 n (by omega) r hr
  · rintro it it' o e h
    loop_body list.trace.Trace.read_loop.body e
    exact ⟨_, rfl, by simpa [lc] using h⟩
end VrfRefine.Rotatable
