import VrfRefine.Rotatable.Proof.Boxes
/-! # Ascon's rounds on ring values -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
open Vrf.Ascon (State Lane layer column)
variable {R : Type} {I : vole.ring.Ring R} {v : R → K} {deg : R → ℕ}
open Function

/-- A state, lane by lane. -/
def fl {A : Type} (s : State A) (n : ℕ) : A := s (.ofNat 5 (n / 64)) n
theorem fl_at {A : Type} (s : State A) (i : Fin 5) {j n : ℕ} (hj : j < 64) (e : n = 64 * i + j) : fl s n = s i j := by
  subst e
  refine congrArg₂ s (Fin.ext ?_) ((ZMod.natCast_eq_natCast_iff' ..).2 (by omega))
  have := i.2
  show (64 * i.val + j) / 64 % 5 = i.val
  omega
theorem fl_at' {A : Type} (s : State A) (i : Fin 5) (j : ZMod 64) : fl s (64 * i + j.val) = s i j := by
  rw [fl_at s i j.val_lt rfl, ZMod.natCast_zmod_val]
theorem fl_e320 (a : Array U64 5#usize) {n : ℕ} (h : n < 320) : fl (F320.lanes (e320 a)) n = bit (num a.val) n := by
  obtain ⟨i, j, rfl⟩ := split320 h
  rw [fl_at', lanes_el]
variable (v deg) in
abbrev St (d : ℕ) (l : List R) (s : State K) : Prop := Graph v deg 320 l (fl s) fun _ => d
theorem rot_get : ∀ i : Fin 5, ∀ n : Fin 6, ∀ k : Fin 2, ((vrf_primitives.ascon.ROTATIONS.val[i.val]!).val[k.val]!).val < 64 ∧
    ((((vrf_primitives.ascon.ROTATIONS.val[i.val]!).val[k.val]!).val <<< n.val : ℕ) : ZMod 64) =
      2 ^ n.val * (if k = 0 then (Vrf.Ascon.turns i).1 else (Vrf.Ascon.turns i).2) := by
  unfold vrf_primitives.ascon.ROTATIONS; decide +kernel
theorem deref_val (x : alloc.vec.Vec R) : (alloc.vec.Vec.deref x).val = x.val := Slice.from_val ..
theorem Graph.deref {n f D} {x : alloc.vec.Vec R} (h : Graph v deg n x.val f D) : Graph v deg n (alloc.vec.Vec.deref x).val f D :=
  (deref_val x).symm ▸ h
theorem update_len (l : Slice R) (i : Usize) (x : R) {n : ℕ} (h : l.val.length = n) (hi : i.val < n) :
    l.update i x ⦃ t => t.val = l.val.set i.val x ∧ t.val.length = n ⦄ :=
  spec_mono (Slice.update_spec l i x (by simpa [h])) fun t e => by simp [e, h]
theorem turn_spec (q : Usize) (hq : q.val < 5) (k : Usize) (hk : k.val < 2) (n : Usize) (hn : n.val < 6) {β : Type}
    {f : Usize → Result β} {P : β → Prop} (hf : ∀ a : Usize, a.val < 2 ^ 11 → (a.val : ZMod 64) = 2 ^ n.val *
      (if k.val = 0 then (Vrf.Ascon.turns ⟨_, hq⟩).1 else (Vrf.Ascon.turns ⟨_, hq⟩).2) → spec (f a) P) :
    spec (do let a ← Array.index_usize vrf_primitives.ascon.ROTATIONS q
             let i1 ← Array.index_usize a k
             let i2 ← lift (UScalar.cast .Usize i1)
             let a1 ← i2 <<< n
             f a1) P := by
  have h0 := rot_get ⟨_, hq⟩ ⟨_, hn⟩ ⟨_, hk⟩
  rw [getElem!_pos vrf_primitives.ascon.ROTATIONS.val _ (by simpa using hq), getElem!_pos _ _ (by simpa using hk)] at h0
  have hp : 2 ^ n.val ≤ 2 ^ 5 := Nat.pow_le_pow_right two_pos (by omega)
  step as ⟨a, ha⟩
  step as ⟨a0, ha0⟩
  step as ⟨a1, ha1⟩
  refine spec_bind (Usize.ShiftLeft_spec a1 n (by cases System.Platform.numBits_eq <;> omega)) fun a2 ⟨ha2, _⟩ => ?_
  have e1 : a1.val = a0.val := by rw [ha1]; simp
  simp only [← ha, ← ha0, Fin.ext_iff] at h0
  have lt : a0.val <<< n.val < 2 ^ 11 := by rw [Nat.shiftLeft_eq]; nlinarith [h0.1]
  rw [e1, Nat.mod_eq_of_lt (by scalar_tac)] at ha2
  exact hf a2 (ha2 ▸ lt) (ha2 ▸ h0.2)
theorem five_places {k i : ℕ} (hk : k < 320) (hi : i < 64) :
    (k % 64 < i + 1 ∧ (k = i ∨ k = 64 + i ∨ k = 128 + i ∨ k = 192 + i ∨ k = 256 + i)) ∨
    (k ≠ i ∧ k ≠ 64 + i ∧ k ≠ 128 + i ∧ k ≠ 192 + i ∧ k ≠ 256 + i) ∧ (k % 64 < i + 1 ↔ k % 64 < i) := by omega
variable {d : ℕ} {s : State K} (hI : Graded I v deg)
include hI
theorem plus_le {a b : R} {e : ℕ} (ha : deg a ≤ e) (hb : deg b ≤ e) (h : e ≤ 9) :
    I.plus a b ⦃ r => v r = v a + v b ∧ deg r ≤ e ⦄ :=
  spec_mono (hI.plus a b (by omega) (by omega)) fun _ h => ⟨h.1, by omega⟩
theorem spread_spec (l : Slice R) (n : Usize) (h : St v deg d l.val s) (hn : n.val < 6) (hd : d ≤ 9) :
    ascon.constraints.spread I l n ⦃ r => St v deg d r.val (Vrf.Ascon.spread (2 ^ n.val) s) ⦄ := by
  unfold ascon.constraints.spread ascon.constraints.spread_loop field.gf320.Gf320.BITS
  refine index_loop _ (fun k t => Graph v deg k t.val (fl (Vrf.Ascon.spread (2 ^ n.val) s)) fun _ => d) _ _ _ _ (by simp) Graph.nil ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < 320 := by simpa using hi
    have hl : i.val / 64 < 5 := by omega
    have := ht.1
    simp only [ascon.constraints.spread_loop.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    step as ⟨c, hc⟩
    refine turn_spec q (by omega) _ (by simp) n hn fun a2 la ea => turn_spec q (by omega) _ (by simp) n hn fun b2 lb eb => ?_
    replace ea : (a2.val : ZMod 64) = 2 ^ n.val * (Vrf.Ascon.turns ⟨_, hl⟩).1 := by simpa [hq] using ea
    replace eb : (b2.val : ZMod 64) = 2 ^ n.val * (Vrf.Ascon.turns ⟨_, hl⟩).2 := by simpa [hq] using eb
    step with index_tab (h := h) as ⟨x, hx, dx⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step with index_tab (h := h) as ⟨y, hy, dy⟩
    step with plus_le hI dx dy hd as ⟨u, hu, du⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step with index_tab (h := h) as ⟨z, hz, dz⟩
    step with plus_le hI du dz hd as ⟨w, hw, dw⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ho ▸ ht.push ?_ dw⟩
    have hj : i.val % 64 < 64 := by omega
    rw [hw, hu, hx, hy, hz, fl_at s ⟨_, hl⟩ hj (by simp; omega), fl_at _ ⟨_, hl⟩ hj (n := i.val) (by simp; omega),
      fl_at s ⟨_, hl⟩ (j := i7.val) (by omega) (by simp; omega), fl_at s ⟨_, hl⟩ (j := i11.val) (by omega) (by simp; omega),
      Vrf.Ascon.spread, ← ea, ← eb, e7, e11, e6, e10, hc]
    simp only [ZMod.natCast_mod, Nat.cast_add]
  · intro it it' t e ht
    simp only [ascon.constraints.spread_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
theorem add_constant_spec (l : Slice R) (r : Usize) (h : St v deg d l.val s) (hr : r.val < 12) (hd : d ≤ 9) :
    ascon.constraints.add_constant I l r ⦃ t => St v deg d t.val (s + Vrf.Ascon.const r.val) ⦄ := by
  unfold ascon.constraints.add_constant ascon.constraints.add_constant_loop
  step as ⟨c, hc⟩
  refine index_loop _ (fun k t => Graph v deg 320 t.val
    (fun i => if i < 128 + k then fl (s + Vrf.Ascon.const r.val) i else fl s i) fun _ => d) _ _ _ _ (by simp)
    (h.mono fun i hi => ⟨?_, le_rfl⟩) ?_ ?_
  · split
    · have : i / 64 % 5 ≠ 2 := by scalar_tac
      simp [fl, Vrf.Ascon.const, Fin.ext_iff, this]
    · rfl
  · intro i it it' t hi e ht
    have hi : i.val < 64 := by simpa using hi
    have := ht.1
    simp only [ascon.constraints.add_constant_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨x, hx⟩
    step as ⟨j, hj⟩
    step with index_tab (h := ht) as ⟨y, hy, dy⟩
    refine spec_bind (hI.constant x) fun z ⟨hz, dz⟩ => ?_
    step with plus_le hI dy (b := z) (by omega) hd as ⟨u, hu, du⟩
    step as ⟨j', hj'⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, Slice.set_val_eq]
    refine (ht.set _ hu du).mono fun k hk => ⟨?_, by rw [update_eq_self_iff.2 rfl]⟩
    by_cases c : k = j'.val
    · subst c
      rw [update_self, if_pos (by omega), hy, if_neg (by omega), hz, hx, fl_at _ 2 hi (by simp; omega), fl_at _ 2 hi (by simp; omega),
        show num a.val = (Vrf.Ascon.rc r.val).toNat by simp [ha, num, nats, Array.make, hc]]
      simp only [Pi.add_apply, Vrf.Ascon.const, true_and, ZMod.val_cast_of_lt hi, bit, apply_ite (algebraMap F2 K), map_one, map_zero,
        BitVec.testBit_toNat]
    · rw [update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' t e ht
    simp only [ascon.constraints.add_constant_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ht.mono fun i hi => ⟨?_, le_rfl⟩⟩
    split
    · rfl
    · have : i / 64 % 5 ≠ 2 := by scalar_tac
      simp [fl, Vrf.Ascon.const, Fin.ext_iff, this]
theorem layer_spec (inv : Bool) (l : Slice R) (h : St v deg d l.val s) (hd : cond inv 3 2 * d ≤ 9) :
    ascon.constraints.sbox_layer I inv l
      ⦃ t => St v deg (cond inv 3 2 * d) t.val (layer (cond inv Vrf.Ascon.unbox Vrf.Ascon.sbox) s) ⦄ := by
  unfold ascon.constraints.sbox_layer ascon.constraints.sbox_layer_loop
  generalize hf : (cond inv Vrf.Ascon.unbox Vrf.Ascon.sbox : (Fin 5 → K) → _) = f
  generalize hD : cond inv 3 2 = D at hd
  refine index_loop _ (fun k t => Graph v deg 320 t.val (fun i => if i % 64 < k then fl (layer f s) i else fl s i)
    fun i => if i % 64 < k then D * d else 1 * d) _ _ _ _ (by simp) (h.mono fun i hi => by simp) ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < 64 := by simpa using hi
    have := ht.1
    have get (a : Fin 5) (j : Usize) (e : j.val = 64 * a + i.val) : Slice.index_usize t j ⦃ x => Lv v deg d 1 x (column s i.val a) ⦄ :=
      spec_mono (index_tab t j ht (by omega)) fun x hx => by
        rw [if_neg (by omega), if_neg (by omega), fl_at _ a hi e] at hx; exact hx
    simp only [ascon.constraints.sbox_layer_loop.body, e, bind_tc_ok]
    step with get 0 as ⟨x0, h0⟩
    step as ⟨i1, e1⟩
    step with get 1 as ⟨x1, h1⟩
    step as ⟨i2, e2⟩
    step with get 2 as ⟨x2, h2⟩
    step as ⟨i3, e3⟩
    step with get 3 as ⟨x3, h3⟩
    step as ⟨i4, e4⟩
    step with get 4 as ⟨x4, h4⟩
    have box : (if inv = true then ascon.constraints.inverse_sbox I (Array.make 5#usize [x0, x1, x2, x3, x4])
        else ascon.constraints.sbox I (Array.make 5#usize [x0, x1, x2, x3, x4]))
        ⦃ r => ∀ a : Fin 5, Lv v deg d D (r.val[a.val]'(by simp)) (f (column s i.val) a) ⦄ := by
      subst hf hD
      cases inv
      · exact sbox_spec hI h0 h1 h2 h3 h4 hd
      · exact unbox_spec hI h0 h1 h2 h3 h4 hd
    refine spec_bind box fun r hr => ?_
    obtain ⟨y0, y1, y2, y3, y4, rfl⟩ := Primitives.five r
    simp only [Primitives.idx, bind_tc_ok]
    refine spec_bind (update_len _ _ _ ht.1 (by omega)) fun t0 ⟨g0, l0⟩ => ?_
    step as ⟨j1, f1⟩
    refine spec_bind (update_len _ _ _ l0 (by omega)) fun t1 ⟨g1, l1⟩ => ?_
    step as ⟨j2, f2⟩
    refine spec_bind (update_len _ _ _ l1 (by omega)) fun t2 ⟨g2, l2⟩ => ?_
    step as ⟨j3, f3⟩
    refine spec_bind (update_len _ _ _ l2 (by omega)) fun t3 ⟨g3, l3⟩ => ?_
    step as ⟨j4, f4⟩
    refine spec_bind (update_len _ _ _ l3 (by omega)) fun t4 ⟨g4, l4⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [g4, g3, g2, g1, g0, f1, f2, f3, f4]
    refine (((((ht.set _ (hr 0).1 (hr 0).2).set _ (hr 1).1 (hr 1).2).set _ (hr 2).1 (hr 2).2).set _ (hr 3).1 (hr 3).2).set _
      (hr 4).1 (hr 4).2).mono fun k hk => ?_
    rcases five_places hk hi with ⟨c, this⟩ | ⟨this, e⟩
    · rw [if_pos c, if_pos c]
      rcases this with rfl | rfl | rfl | rfl | rfl
      · simp [fl_at _ 0 hi (n := i.val) (by simp), layer]
      · simp [fl_at _ 1 hi (n := 64 + i.val) (by simp), layer]
      · simp [fl_at _ 2 hi (n := 128 + i.val) (by simp), layer]
      · simp [fl_at _ 3 hi (n := 192 + i.val) (by simp), layer]
      · simp [fl_at _ 4 hi (n := 256 + i.val) (by simp), layer]
    · simp only [update_apply, this, if_false, e, le_refl, and_self]
  · intro it it' t e ht
    simp only [ascon.constraints.sbox_layer_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.mono fun i hi => by simp [Nat.mod_lt]⟩
theorem forwards_spec (l : alloc.vec.Vec R) (a b : Usize) (h : St v deg d l.val s) (hab : a.val ≤ b.val) (hb : b.val ≤ 12)
    (hd : 2 ^ (b.val - a.val) * d ≤ 9) : ascon.constraints.forwards I l a b
      ⦃ t => St v deg 9 t.val (Vrf.Ascon.fwd a.val (b.val - a.val) s) ⦄ := by
  unfold ascon.constraints.forwards ascon.constraints.forwards_loop
  refine Rust.span_loop Rust.stepsSize _ (fun k t => St v deg (2 ^ (k - a.val) * d) t.val (Vrf.Ascon.fwd a.val (k - a.val) s))
    _ _ _ _ (by simpa [Vrf.Ascon.fwd] using h) ?_ ?_
  · intro i it it' t ha hi e ht
    have hp : 2 * (2 ^ (i.val - a.val) * d) ≤ 9 := by
      rw [← mul_assoc, ← pow_succ']
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))).trans hd
    simp only [ascon.constraints.forwards_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    refine spec_bind (add_constant_spec hI t.slice i ht (by omega) (by omega)) fun x hx => ?_
    refine spec_bind (layer_spec hI false x hx hp) fun y hy => ?_
    refine spec_bind (spread_spec hI _ 0#usize (Graph.deref (x := ⟨y⟩) hy) (by simp) hp) fun z hz => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, Vrf.Ascon.fwd, show a.val + (i.val - a.val) = i.val by omega,
      pow_succ', mul_assoc]
    exact hz
  · intro it it' t e ht
    simp only [ascon.constraints.forwards_loop.body, e, bind_tc_ok]
    rw [max_eq_right hab] at ht
    exact (spec_ok _).2 ⟨_, rfl, ht.mono fun _ _ => ⟨rfl, hd⟩⟩
theorem unlin_spec (l : alloc.vec.Vec R) (h : St v deg d l.val s) (hd : d ≤ 9) :
    ascon.constraints.backwards_loop0_loop0 I ⟨0#usize, 6#usize⟩ l ⦃ t => St v deg d t.val (Vrf.Ascon.unlin s) ⦄ := by
  unfold ascon.constraints.backwards_loop0_loop0
  refine index_loop _ (fun k t => St v deg d t.val (Primitives.squares s k)) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' t hi e ht
    simp only [ascon.constraints.backwards_loop0_loop0.body, e, bind_tc_ok]
    exact spec_bind (spread_spec hI _ i ht.deref hi hd) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' t e ht
    simp only [ascon.constraints.backwards_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Primitives.squares_six s ▸ ht⟩
theorem backwards_spec (l : alloc.vec.Vec R) (a b : Usize) (h : St v deg d l.val s) (hab : a.val ≤ b.val) (hb : b.val ≤ 12)
    (hd : 3 ^ (b.val - a.val) * d ≤ 9) : ascon.constraints.backwards I l a b
      ⦃ t => St v deg 9 t.val (Vrf.Ascon.back a.val (b.val - a.val) s) ⦄ := by
  unfold ascon.constraints.backwards ascon.constraints.backwards_loop0
  step as ⟨n, hn⟩
  rw [← hn] at hd ⊢
  refine index_loop _ (fun k t => ∃ u, St v deg (3 ^ k * d) t.val u ∧ Vrf.Ascon.back a.val (n.val - k) u = Vrf.Ascon.back a.val n.val s)
    _ _ _ _ (by simp) ⟨s, by simpa using h, rfl⟩ ?_ ?_
  · rintro i it it' t hi e ⟨u, ht, hu⟩
    have hp : 3 * (3 ^ i.val * d) ≤ 9 := by
      rw [← mul_assoc, ← pow_succ']
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right three_pos (by omega))).trans hd
    simp only [ascon.constraints.backwards_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    refine spec_bind (unlin_spec hI t ht (by omega)) fun x hx => ?_
    refine spec_bind (layer_spec hI true x.slice hx hp) fun y hy => ?_
    step as ⟨j, hj⟩
    step as ⟨r, hr⟩
    refine spec_bind (add_constant_spec hI _ r hy (by omega) hp) fun z hz => (spec_ok _).2 ⟨_, rfl, Vrf.Ascon.unround r.val u, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]; exact hz
    · rw [← hu, show n.val - i.val = n.val - (i.val + 1) + 1 by omega, Vrf.Ascon.back,
        show a.val + (n.val - (i.val + 1)) = r.val by omega]
  · rintro it it' t e ⟨u, ht, hu⟩
    simp only [ascon.constraints.backwards_loop0.body, e, bind_tc_ok]
    rw [Nat.sub_self] at hu
    exact (spec_ok _).2 ⟨_, rfl, hu ▸ ht.mono fun _ _ => ⟨rfl, hd⟩⟩
end VrfRefine.Rotatable
