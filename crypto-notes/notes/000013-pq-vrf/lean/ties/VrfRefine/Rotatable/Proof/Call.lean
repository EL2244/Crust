import VrfRefine.Rotatable.Proof.Rounds
import VrfRefine.Rotatable.Proof.Cipher
/-! # The constraints of one call -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
open Vrf.Ascon (State Lane layer column)
variable {R : Type} {I : vole.ring.Ring R} {v : R → K} {deg : R → ℕ}
open Function
open Primitives (bitsOf)

abbrev box (inv : Bool) : (Fin 5 → F2) → Fin 5 → F2 := cond inv Vrf.Ascon.unbox Vrf.Ascon.sbox
abbrev la (a : Array U64 5#usize) : State F2 := F320.lanes (e320 a)
theorem public_sbox_spec (inv : Bool) (a) : ascon.constraints.public_sbox inv a ⦃ r => la r = layer (box inv) (la a) ⦄ := by
  unfold ascon.constraints.public_sbox
  cases inv
  · refine spec_bind (Primitives.sbox_spec _ _ Primitives.words_lawful) fun r hr => (spec_ok _).2 ?_
    rw [la, la, lanes_e320, lanes_e320, hr, Vrf.Ascon.chiBox_bits]; rfl
  · refine spec_bind (Primitives.inverse_sbox_spec _ _ Primitives.words_lawful) fun r hr => (spec_ok _).2 ?_
    rw [la, la, lanes_e320, lanes_e320, hr, Vrf.Ascon.chiUnbox_bits]; rfl
theorem la_flip (a : Array U64 5#usize) (i : Usize) (n : Fin 5) (e : i.val = n) (x : U64) (hx : x = a.val[n.val]'(by simp)) :
    la (a.set i (~~~x)) = la a + Pi.single n 1 := by
  rw [la, la, lanes_e320, lanes_e320]
  funext m
  by_cases c : m = n
  · subst c
    simp only [Primitives.lanes, Array.set_val_eq, e, List.getElem_set_self, Pi.add_apply, Pi.single_eq_same, ← hx]
    exact Primitives.lane_not _
  · simp [Primitives.lanes, e, List.getElem_set_ne (Fin.val_ne_of_ne (Ne.symm c)), Pi.single_eq_of_ne c]
theorem flipped_spec (inv : Bool) (a) (i : Usize) (n : Fin 5) (e : i.val = n) :
    ascon.constraints.flipped_sbox inv a i ⦃ r => la r = layer (box inv) (la a + Pi.single n 1) ⦄ := by
  have := n.2
  unfold ascon.constraints.flipped_sbox
  step as ⟨x, hx⟩
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  rw [← la_flip a i n e x (by simp [hx, e]), hu]
  exact public_sbox_spec inv _
theorem add_la (a b) : field.gf320.Gf320.add a b ⦃ r => la r = la a + la b ⦄ :=
  spec_mono (add320_spec a b) fun r hr => by rw [la, hr, map_add]
theorem nth_slice {l m : List R} {a n : ℕ} (e : m = (l.drop a).take n) {i : ℕ} (h : i < n) : nth v m i = nth v l (a + i) := by
  simp [nth, e, List.getD_eq_getElem?_getD, h]
theorem mem_slice {l m : List R} {a n : ℕ} (e : m = (l.drop a).take n) {d} (h : ∀ x ∈ l, deg x ≤ d) : ∀ x ∈ m, deg x ≤ d :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take (e ▸ hx)))
theorem flat_low {β : Type} (s : Bool → State β) {i : ℕ} (hi : i < 320) : flat s i = fl (s false) i := by
  rw [flat, decide_eq_false (by omega), Nat.mod_eq_of_lt hi]; rfl
theorem flat_high {β : Type} (s : Bool → State β) {i : ℕ} (hi : i < 320) : flat s (320 + i) = fl (s true) i := by
  rw [flat, decide_eq_true (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hi, Nat.cast_add,
    show ((320 : ℕ) : ZMod 64) = 0 from rfl, zero_add]; rfl
variable (hI : Graded I v deg)
include hI
theorem add_word_spec (l : Slice R) (c) (w : Slice R) {f} (h : Graph v deg 320 l.val f fun _ => 1) (hw : ∀ a ∈ w.val, deg a ≤ 1) :
    ascon.constraints.add_word I l c w ⦃ r => Graph v deg 320 r.val
      (fun i => f i + algebraMap F2 K (fl (la c) i) * nth v w.val (i % 64)) fun _ => 1 ⦄ := by
  unfold ascon.constraints.add_word ascon.constraints.add_word_loop field.gf320.Gf320.BITS
  refine index_loop _ (fun k t => Graph v deg 320 t.val
    (fun i => if i < k then f i + algebraMap F2 K (fl (la c) i) * nth v w.val (i % 64) else f i) fun _ => 1) _ _ _ _ (by simp)
    (h.mono fun i hi => by simp) ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < 320 := by simpa using hi
    have same (z : algebraMap F2 K (fl (la c) i.val) * nth v w.val (i.val % 64) = 0) : Graph v deg 320 t.val (fun k =>
        if k < i.val + 1 then f k + algebraMap F2 K (fl (la c) k) * nth v w.val (k % 64) else f k) fun _ => 1 :=
      ht.mono fun k _ => ⟨by
        by_cases c : k = i.val
        · rw [c, if_neg (by omega), if_pos (by omega), z, add_zero]
        · exact if_congr (by omega) rfl rfl, le_rfl⟩
    simp only [ascon.constraints.add_word_loop.body, e, bind_tc_ok]
    refine spec_bind (bit320_spec c i hi) fun b hb => spec_bind (is_set_spec b hb) fun s hs => ?_
    rw [← fl_e320 c hi] at hs
    split
    · have one : fl (la c) i.val = 1 := of_decide_eq_true (hs ▸ ‹_›)
      step as ⟨j, hj⟩
      split
      · have hl : j.val < w.val.length := by scalar_tac
        refine spec_bind (index_tab t i ht hi) fun x ⟨hx, dx⟩ => ?_
        step as ⟨j', hj'⟩
        refine spec_bind (index_tab (v := v) w j' (Graph.self hw) (by omega)) fun y ⟨hy, dy⟩ => ?_
        refine spec_bind (plus_le hI dx dy (by omega)) fun u ⟨hu, du⟩ => ?_
        refine spec_bind (update_len _ _ _ ht.1 hi) fun o ⟨ho, _⟩ => (spec_ok _).2 ⟨_, rfl, ho ▸ (ht.set _ hu du).mono fun k _ =>
          ⟨?_, by rw [update_eq_self_iff.2 rfl]⟩⟩
        by_cases c : k = i.val
        · rw [c, update_self, if_pos (by omega), hx, if_neg (by omega), hy, one, map_one, one_mul, hj']
        · rw [update_of_ne c]; exact if_congr (by omega) rfl rfl
      · exact (spec_ok _).2 ⟨_, rfl, same (by rw [nth_of_le (by scalar_tac), mul_zero])⟩
    · have : fl (la c) i.val = 0 := ((by decide : ∀ x : F2, x = 0 ∨ x = 1) _).resolve_right fun e => ‹¬ _› (hs.trans (decide_eq_true e))
      exact (spec_ok _).2 ⟨_, rfl, same (by rw [this, map_zero, zero_mul])⟩
  · intro it it' t e ht
    simp only [ascon.constraints.add_word_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.mono fun i hi => ⟨if_pos hi, le_rfl⟩⟩
theorem constants_spec (c) : ascon.constraints.keyed_sbox_loop I ⟨0#usize, field.gf320.Gf320.BITS⟩ c
    (alloc.vec.Vec.with_capacity R field.gf320.Gf320.BITS)
    ⦃ r => Graph v deg 320 r.val (fun i => algebraMap F2 K (fl (la c) i)) fun _ => 1 ⦄ := by
  unfold ascon.constraints.keyed_sbox_loop field.gf320.Gf320.BITS
  refine index_loop _ (fun k t => Graph v deg k t.val (fun i => algebraMap F2 K (fl (la c) i)) fun _ => 1) _ _ _ _ (by simp) Graph.nil ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < 320 := by simpa using hi
    have := ht.1
    simp only [ascon.constraints.keyed_sbox_loop.body, e, bind_tc_ok]
    refine spec_bind (bit320_spec c i hi) fun b hb => spec_bind (from_bit_spec b hb) fun x hx => ?_
    refine spec_bind (hI.constant x) fun y ⟨hy, dy⟩ => ?_
    step as ⟨o, ho⟩
    exact ⟨_, rfl, ho ▸ ht.push (by rw [hy, hx, fl_e320 c hi]) (by omega)⟩
  · intro it it' t e ht
    simp only [ascon.constraints.keyed_sbox_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
omit hI in
variable (v) in
/-- The 64 values from place a on. -/
def laneAt (l : List R) (a : ℕ) : Lane K := fun j => nth v l (a + j.val)
theorem keyed_spec (inv : Bool) (c) (n : Array Usize 3#usize) (a : Fin 3 → Fin 5) (hn : ∀ w : Fin 3, n.val[w.val]!.val = a w)
    (l : Slice R) (hl : 192 ≤ l.val.length) (hd : ∀ x ∈ l.val, deg x ≤ 1) : ascon.constraints.keyed_sbox I inv c n l
    ⦃ r => St v deg 1 r.val (keyed (box inv) a (la c) ![laneAt v l.val 0, laneAt v l.val 64, laneAt v l.val 192]
      (laneAt v l.val 128)) ⦄ := by
  obtain ⟨n0, n1, n2, rfl⟩ := three n
  have e0 : n0.val = a 0 := hn 0
  have e1 : n1.val = a 1 := hn 1
  have e2 : n2.val = a 2 := hn 2
  have ix : ∀ x y z : Usize, let s := Array.make 3#usize [x, y, z]
    s.index_usize 0#usize = ok x ∧ s.index_usize 1#usize = ok y ∧ s.index_usize 2#usize = ok z := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have := (a 1).2
  simp only [ascon.constraints.keyed_sbox, ix, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (public_sbox_spec inv c) fun z hz => spec_bind (flipped_spec inv c _ _ e0) fun g0 h0 => ?_
  refine spec_bind (add_la _ _) fun k1 hk1 => spec_bind (flipped_spec inv c _ _ e1) fun g1 h1 => ?_
  refine spec_bind (add_la _ _) fun k2 hk2 => spec_bind (flipped_spec inv c _ _ e2) fun g2 h2 => ?_
  refine spec_bind (add_la _ _) fun k3 hk3 => ?_
  step as ⟨x, hx⟩
  step as ⟨c', hc'⟩
  have hc : la c' = la c + Pi.single (a 1) 1 := hc' ▸ la_flip c _ _ e1 x (by simp [hx, e1])
  refine spec_bind (public_sbox_spec inv c') fun g3 h3 => spec_bind (flipped_spec inv c' _ _ e0) fun g4 h4 => ?_
  refine spec_bind (add_la _ _) fun co hco => spec_bind (constants_spec hI z) fun t0 ht0 => ?_
  step as ⟨w0, hw0, _⟩
  refine spec_bind (add_word_spec hI t0.slice k1 w0 ht0 (mem_slice hw0 hd)) fun t1 ht1 => ?_
  step as ⟨w1, hw1, _⟩
  refine spec_bind (add_word_spec hI t1 k2 w1 ht1 (mem_slice hw1 hd)) fun t2 ht2 => spec_bind (add_la _ _) fun g5 h5 => ?_
  step as ⟨w2, hw2, _⟩
  refine spec_bind (add_word_spec hI t2 g5 w2 ht2 (mem_slice hw2 hd)) fun t3 ht3 => ?_
  step as ⟨w3, hw3, _⟩
  refine spec_bind (add_word_spec hI t3 k3 w3 ht3 fun x hx => hd x (List.mem_of_mem_drop (hw3 ▸ hx))) fun t4 ht4 =>
    (spec_ok _).2 (ht4.mono fun i hi => ⟨?_, le_rfl⟩)
  obtain ⟨i, j, rfl⟩ := split320 hi
  have := j.val_lt
  simp only [fl_at', show (64 * i.val + j.val) % 64 = j.val by omega]
  rw [nth_slice hw0 (by simpa), nth_slice hw1 (by simpa), nth_slice hw2 (by simpa),
    show nth v w3.val j.val = nth v l.val (192 + j.val) by simp [nth, hw3, List.getD_eq_getElem?_getD],
    h5, hco, hk1, hk2, hk3, h4, h3, h2, h1, h0, hz, hc]
  simp only [keyed, laneAt, Pi.add_apply, map_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc,
    Matrix.cons_val]
  simp only [← add_assoc]; ring_nf
theorem push_sums_spec (a b : Slice R) (o : alloc.vec.Vec R) {s t} (ha : St v deg 9 a.val s) (hb : St v deg 9 b.val t)
    (ho : o.val.length ≤ 2 ^ 27) : ascon.constraints.push_sums I a b o ⦃ r => Appends v deg 320 o.val r.val (fl (s + t)) ⦄ := by
  unfold ascon.constraints.push_sums ascon.constraints.push_sums_loop field.gf320.Gf320.BITS
  refine index_loop _ (fun k r => Appends v deg k o.val r.val (fl (s + t))) _ _ _ _ (by simp) Appends.zero ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 320 := by simpa using hi
    have := hr.length
    simp only [ascon.constraints.push_sums_loop.body, e, bind_tc_ok]
    refine spec_bind (index_tab a i ha hi) fun x ⟨hx, dx⟩ => spec_bind (index_tab b i hb hi) fun y ⟨hy, dy⟩ => ?_
    refine spec_bind (plus_le hI dx dy le_rfl) fun u ⟨hu, du⟩ => ?_
    step as ⟨p, hp⟩
    exact ⟨_, rfl, hp ▸ hr.snoc (by rw [hu, hx, hy]; rfl) du⟩
  · intro it it' t e ht
    simp only [ascon.constraints.push_sums_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
theorem check_lifting_spec (l : Slice R) (hl : 192 ≤ l.val.length) (hd : ∀ x ∈ l.val, deg x ≤ 1) (o : alloc.vec.Vec R)
    (ho : o.val.length ≤ 2 ^ 27) : ascon.constraints.check_lifting I l o ⦃ r => Appends v deg 64 o.val r.val fun n =>
      nth v l.val n * nth v l.val (64 + n) + nth v l.val (128 + n) ⦄ := by
  unfold ascon.constraints.check_lifting ascon.constraints.check_lifting_loop
  refine index_loop _ (fun k r => Appends v deg k o.val r.val fun n => nth v l.val n * nth v l.val (64 + n) + nth v l.val (128 + n))
    _ _ _ _ (by simp) Appends.zero ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 64 := by simpa using hi
    have := hr.length
    simp only [ascon.constraints.check_lifting_loop.body, e, bind_tc_ok]
    refine spec_bind (index_tab (v := v) l i (Graph.self hd) (by omega)) fun x ⟨hx, dx⟩ => ?_
    step as ⟨j, hj⟩
    refine spec_bind (index_tab (v := v) l j (Graph.self hd) (by omega)) fun y ⟨hy, dy⟩ => ?_
    refine spec_bind (hI.times x y (by omega)) fun u ⟨hu, du⟩ => ?_
    step as ⟨m, hm⟩
    refine spec_bind (index_tab (v := v) l m (Graph.self hd) (by omega)) fun z ⟨hz, dz⟩ => ?_
    refine spec_bind (plus_le hI (e := 9) (by omega) (by omega) le_rfl) fun w ⟨hw, dw⟩ => ?_
    step as ⟨p, hp⟩
    exact ⟨_, rfl, hp ▸ hr.snoc (by rw [hw, hu, hx, hy, hz, hj, hm]) dw⟩
  · intro it it' t e ht
    simp only [ascon.constraints.check_lifting_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
theorem check_call_spec {long : Bool} (l : Slice R) (hl : 192 ≤ l.val.length) (hd : ∀ x ∈ l.val, deg x ≤ 1) (x y) (m : Slice R) {s}
    (hm : St v deg 1 m.val s) (o : alloc.vec.Vec R) (ho : o.val.length ≤ 2 ^ 26 + 64) :
    ascon.constraints.check_call I (size long) l x y m o ⦃ r => Appends v deg 640 o.val r.val (flat (calls long (la x) (la y)
      ![laneAt v l.val 0, laneAt v l.val 64, laneAt v l.val 192] (laneAt v l.val 128) s)) ⦄ := by
  have lanes : ascon.KeySize.input_lanes (size long) ⦃ n => ∀ w : Fin 3, n.val[w.val]!.val = inLanes long w ⦄ := by
    cases long <;> exact (spec_ok _).2 (by decide)
  have copy : alloc.slice.Slice.to_vec I.coremarkerCopyInst.cloneInst m ⦃ r => St v deg 1 r.val s ⦄ :=
    spec_mono (alloc.slice.Slice.to_vec_spec _ m fun x _ => hI.copy x) fun r e => by subst e; exact hm
  unfold ascon.constraints.check_call vrf_primitives.ascon.ROUNDS
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Primitives.add_constant_spec _ x 0#usize Primitives.words_lawful (by simp)) fun c hc => ?_
  refine spec_bind lanes fun n hn => spec_bind (keyed_spec hI false c n _ hn l hl hd) fun t0 h0 => ?_
  refine spec_bind (spread_spec hI _ 0#usize h0.deref (by simp) (by omega)) fun t1 h1 => ?_
  refine spec_bind (forwards_spec hI t1 _ _ h1 (by simp) (by simp) (by simp)) fun t2 h2 => spec_bind copy fun m1 hm1 => ?_
  refine spec_bind (backwards_spec hI m1 _ _ hm1 (by simp) (by simp) (by simp)) fun t3 h3 => ?_
  refine spec_bind (push_sums_spec hI _ _ o h2.deref h3.deref (by omega)) fun o1 ho1 => ?_
  refine spec_bind (Primitives.inverse_linear_spec _ y Primitives.words_lawful) fun c' hc' => ?_
  step as ⟨w, hw, lw⟩
  refine spec_bind (keyed_spec hI true c' _ ![3, 4, 0] (by decide) w (by simpa using lw.ge) (mem_slice hw hd)) fun t4 h4 => ?_
  step as ⟨r, hr⟩
  refine spec_bind (add_constant_spec hI t4.slice r h4 (by omega) (by omega)) fun t5 h5 => spec_bind copy fun m2 hm2 => ?_
  refine spec_bind (forwards_spec hI m2 _ _ hm2 (by simp) (by simp) (by simp)) fun t6 h6 => ?_
  refine spec_bind (backwards_spec hI ⟨t5⟩ _ _ h5 (by simp) (by simp) (by simp)) fun t7 h7 => ?_
  have := ho1.length
  refine spec_mono (push_sums_spec hI _ _ o1 h6.deref h7.deref (by omega)) fun o2 ho2 => ?_
  have part (a) (h : a + 64 ≤ 192) : laneAt v w.val a = laneAt v l.val a := funext fun j => by
    have := j.val_lt
    rw [laneAt, nth_slice hw (by simp; omega)]; simp [laneAt]
  have last : laneAt v w.val 192 = 0 := funext fun j => nth_of_le (by simp at lw; omega)
  rw [part 0 (by omega), part 64 (by omega), part 128 (by omega), last, la, lanes_e320, hc', ← lanes_e320, show r.val = 11 by omega] at ho2
  rw [la, lanes_e320, hc, ← lanes_e320] at ho1
  refine Appends.trans (n := 320) (m := 320) (ho1.congr fun i hi => ?_) (ho2.congr fun i hi => ?_)
  · rw [flat_low _ hi]; rfl
  · rw [flat_high _ hi]; rfl
end VrfRefine.Rotatable
