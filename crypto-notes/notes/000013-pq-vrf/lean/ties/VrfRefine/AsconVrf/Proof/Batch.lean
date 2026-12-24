import VrfRefine.AsconVrf.Proof.Leaf
/-! # The leaves in batches -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Vole Gadget Shape
open lean lean.vole Finset
namespace Seeds
variable {s : Size} {H : Tables s} {i : Fin s.τ}
theorem add_pads (p o : Array U128 64#usize) (a : Usize) (h : a.val + 8 ≤ 64) (b : Array U128 8#usize) :
    encrypt_and_add_loop0_loop0 ⟨0#usize, 8#usize⟩ p o a b ⦃ r => (∀ k < a.val, r.val[k]! = o.val[k]!) ∧
      ∀ j < 8, blk r.val[a.val + j]! = blk b.val[j]! + blk p.val[a.val + j]! ⦄ := by
  unfold encrypt_and_add_loop0_loop0
  refine index_loop _ (fun m (r : Array U128 64#usize) => (∀ k < a.val, r.val[k]! = o.val[k]!) ∧
    ∀ j < m, blk r.val[a.val + j]! = blk b.val[j]! + blk p.val[a.val + j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' z hk e ⟨c1, c2⟩
    simp only [encrypt_and_add_loop0_loop0.body, e, bind_tc_ok]
    have hk : k.val < 8 := hk
    step as ⟨u, hu⟩; step as ⟨m, hm⟩; step as ⟨v, hv⟩; step as ⟨y, hy⟩; step as ⟨m', hm'⟩; step as ⟨z', hz⟩
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [hz, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
    · rw [if_neg (by omega), c1 j hj]
    · split
      · rw [show j = k.val by omega, hy, blk_xor, hu, hv, ← hm, getElem!_pos b.val, getElem!_pos p.val]
      · exact c2 j (by omega)
  · rintro it it' z e c
    simp only [encrypt_and_add_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, c⟩
theorem inputs (l : Slice U128) (a : Usize) (h : a.val + 64 ≤ l.val.length) (z) : LeafHash.expand_loop0 ⟨0#usize, BATCH⟩ l a z ⦃ r =>
    ∀ k < 64, blk r.val[k]! = blk l.val[a.val + k]! + num (a.val + k) ⦄ := by
  unfold LeafHash.expand_loop0
  refine spec_mono (fill_loop _ (fun k (y : U128) => blk y = blk l.val[a.val + k]! + num (a.val + k)) _ _ _ (by simp)
    (by simp [BATCH_val]) ?_ ?_) fun r hr k hk => hr.1 k (Nat.zero_le _) (BATCH_val ▸ hk)
  · intro k it it' z _ hk e _ _
    simp only [LeafHash.expand_loop0.body, e, bind_tc_ok, Std.lift]
    rw [BATCH_val] at hk
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨u', hu'⟩; step as ⟨w, hw⟩; step as ⟨y, hy⟩; step as ⟨z', hz⟩
    exact ⟨y, by rw [hy, blk_xor, hw, blk_cast, hu', ← hu, hv, getElem!_pos l.val], by rw [hz]⟩
  · intro it it' z e; simp [LeafHash.expand_loop0.body, e]
theorem push_all {l : alloc.vec.Vec IndexedSums} {N f B} (h : AllSums l.val N f B) (c : alloc.vec.Vec (Array U128 64#usize))
    (hc : ColsIs c.val N fun k => f (64 * B + k)) (hB : B < 2 ^ 20) :
    LeafHash.sum_loop1_loop0 ⟨0#usize, c.len⟩ c l ⦃ r => AllSums r.val N f (B + 1) ⦄ := by
  unfold LeafHash.sum_loop1_loop0
  have e0 : c.len.val = N := by simpa using hc.1
  refine index_loop _ (fun k (r : alloc.vec.Vec IndexedSums) => Are r.val N fun n x => SumsIs x (f · n) (if n < k then B + 1 else B))
    _ _ _ _ (by simp) (by simpa [AllSums] using h) ?_ ?_
  · rintro n it it' z hn e cc
    simp only [LeafHash.sum_loop1_loop0.body, e, bind_tc_ok]
    have := hc.1
    have c1 := cc.1
    step as ⟨u, bk, hu, hb⟩; step as ⟨a, ha⟩
    have e1 := cc.get (j := n.val) (by omega)
    rw [if_neg (lt_irrefl _), ← hu] at e1
    step with sums_push e1 a (ha ▸ hc.get _) hB as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hb, c1], fun j hj => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst j; rwa [if_pos (by omega)]
    · rw [if_congr (show j < n.val + 1 ↔ j < n.val by omega) rfl rfl]; exact cc.2 j hj
  · rintro it it' z e c
    simp only [LeafHash.sum_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, c.mono fun j hj x hx => by rwa [if_pos (by omega)] at hx⟩
/-- The commitment that stands in for that of the hidden leaf. -/
def stand (o : Option (Usize × Array U128 2#usize)) (f : ℕ → ℕ → Blk) (j n : ℕ) : Blk := match o with
  | none => f j n
  | some (h, a) => if j = h.val ∧ n = 1 then blk a.val[0]! else if j = h.val ∧ n = 2 then blk a.val[1]! else f j n
theorem ColsIs.set {l : alloc.vec.Vec _} {N g} (h : ColsIs l.val N g) (n : Usize) {hn : n.val < l.val.length} (k : Usize) (hk : k.val < 64)
    (y : U128) {a a' b} (hb : b = l.set n) (ha : a = l.val[n.val]) (ha' : a' = a.set k y) :
    ColsIs (b a').val N fun k' n' => if k' = k.val ∧ n' = n.val then blk y else g k' n' := by
  rw [hb, ha', ha, alloc.vec.Vec.set_val_eq]
  refine ⟨by simp [h.1], fun j hj k' hk' => ?_⟩
  rw [get_set _ _ _ _ hn]
  split
  · subst j
    rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hk)]
    by_cases c : k' = k.val <;> simp only [c, if_true, if_false, and_true]
    exact Are.get h hn k' hk'
  · exact (h.2 j hj k' hk').trans (if_neg (by simp [*])).symm

variable [Ext] [C : Computes s H]
theorem encrypt_and_add_spec (c) {k} (h : C.Keyed128 c k) (y p o : Array U128 64#usize) : encrypt_and_add c y p o ⦃ r =>
    ∀ j < 64, blk r.val[j]! = aes128 H k (blk y.val[j]!) + blk p.val[j]! ⦄ := by
  unfold encrypt_and_add encrypt_and_add_loop0
  step as ⟨n, hn⟩
  have hn : n.val = 8 := by simpa [BATCH_val] using hn
  refine index_loop _ (fun m (r : Array U128 64#usize) => ∀ j < 8 * m, blk r.val[j]! = aes128 H k (blk y.val[j]!) + blk p.val[j]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' z hg e c1
    simp only [encrypt_and_add_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨u, bk, hu, hk⟩; step as ⟨a', ha'⟩; step as ⟨v, v1, v2⟩
    have l0 : v.length = 8 := by omega
    have : u.length = v.length := by simp [l0, hu]
    step as ⟨v', hv'⟩; step as ⟨w, bw, hw, hw'⟩
    step with all128 c w h as ⟨q, q1, q2⟩
    have l1 : w.val.length = 8 := by simp [hw]
    step with add_pads p z a (by omega) as ⟨r, r1, r2⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases l : j < a.val
    · rw [r1 j l, c1 j (by omega)]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
      have hm : m < 8 := by omega
      rw [r2 m hm, hw', Array.from_slice_val _ _ (by simp [q1, l1]), q2 m (by omega), hw, hk,
        Array.from_slice_val _ _ (hv' ▸ l0), hv', v1]
      simp [List.slice, List.getElem!_eq_getElem?_getD, ha', hm]
  · rintro it it' z e c
    simp only [encrypt_and_add_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hn] using c⟩
variable {d : Dg} {x : LeafHash} (h : HashIs H x d i)
include h
theorem expand_spec (l : Slice U128) (a : Usize) (ha : a.val + 64 ≤ l.val.length) (c : Slice (Array U128 64#usize))
    (hc : c.val.length = Cipher.blocks (PP s) i + 1) :
    x.expand l a c ⦃ r => ColsIs r.val (Cipher.blocks (PP s) i + 1) fun k => out H d i (a.val + k) (blk l.val[a.val + k]!) ⦄ := by
  obtain ⟨-, -, h2⟩ := h
  have := h2.1
  have := BATCH_val
  unfold LeafHash.expand
  step as ⟨z, hz⟩; step as ⟨u, bk, hu, hb⟩; step as ⟨u', bk', hu', hb'⟩; step as ⟨e, he⟩
  step as ⟨v, v1, v2⟩
  have l0 : v.length = 64 := by omega
  have : u'.length = v.length := by simp [l0, hu']
  step as ⟨v', hv'⟩
  step with inputs l a ha as ⟨y, hy⟩
  step as ⟨c0, e0⟩; step as ⟨y', bp, hy', hp⟩
  step with all128 c0 y' (e0 ▸ h2.get _) as ⟨q, q1, q2⟩
  have l1 : y'.val.length = 64 := by simp [hy']
  have pads : ∀ k < 64, blk (bp q).val[k]! = aes128 H (ctr H d (Cipher.leafAt i 0)) (blk y.val[k]!) := fun k hk => by
    rw [hp, Array.from_slice_val _ _ (by simp [q1, l1]), q2 k (by omega), hy']
  have l2 : (bk (bk' v')).len.val = Cipher.blocks (PP s) i + 1 := by simp -proj [hb, hc]
  unfold LeafHash.expand_loop1
  refine index_loop _ (fun m (r : Slice (Array U128 64#usize)) => 1 ≤ m ∧ r.val.length = Cipher.blocks (PP s) i + 1 ∧
    ∀ n < m, ∀ k < 64, blk r.val[n]!.val[k]! = out H d i (a.val + k) (blk l.val[a.val + k]!) n) _ _ _ _ (by rw [l2]; simp)
    ⟨le_rfl, by simpa using l2, fun n hn k hk => ?_⟩ ?_ ?_
  rotate_right
  · obtain rfl : n = 0 := by simpa using hn
    rw [hb, Slice.set_val_eq, get_set _ _ _ _ (by simp; omega), if_pos (by simp), hb', Array.from_slice_val _ _ (hv' ▸ l0), hv', v1]
    simp [out, spread, List.slice, List.getElem!_eq_getElem?_getD, he, BATCH_val, hk]
  · rintro n it it' r hn e ⟨c0, c1, c2⟩
    simp only [LeafHash.expand_loop1.body, e, bind_tc_ok]
    step as ⟨k, hk⟩; step as ⟨w, bw, hw, hr⟩
    step with encrypt_and_add_spec k (hk ▸ h2.get _) as ⟨t, ht⟩
    refine ⟨_, rfl, by omega, by simp -proj [hr, c1], fun m hm j hj => ?_⟩
    rw [hr, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst m
      rw [ht j hj, pads j hj, hy j hj, out, spread, if_neg (by omega), if_pos (by omega)]
    · exact c2 m (by omega) j hj
  · rintro it it' r e ⟨-, c1, c2⟩
    simp only [LeafHash.expand_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, c1, l2 ▸ c2⟩
theorem sum_spec (l : Slice U128) (hl : l.val.length ≤ 2 ^ 16) (o) (v : alloc.vec.Vec U8) (hv : v.val.length < 2 ^ 30) :
    x.sum l o v ⦃ r w => let f := stand o fun j => out H d i j (blk l.val[j]!)
      AllSums r.val (Cipher.blocks (PP s) i + 1) f (l.val.length / 64) ∧ bytes w.val = bytes v.val ++
        (List.range (l.val.length / 64)).flatMap fun B => batch s.c fun k => str (com (8 * s.c) (f (64 * B + k))) ⦄ := by
  obtain ⟨-, -, -, -, b0, b1, -, b⟩ := Size.bounds s (Slice U8)
  obtain ⟨-, -, -, b2⟩ := b i
  have b3 : 2 ≤ Cipher.blocks (PP s) i := by rw [blocks_eq]; omega
  have := usize_big
  have := BATCH_val
  have l0 := h.2.2.1
  generalize hf : (stand o fun j => out H d i j (blk l.val[j]!)) = f
  unfold LeafHash.sum LeafHash.sum_loop0 LeafHash.sum_loop1
  step as ⟨z, hz⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ ?_) fun c ⟨_, hc⟩ => ?_
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec primitives.backend.chosen.Block.Insts.CoreCloneClone
      (Array.repeat 64#usize z) fun _ _ => rfl)
    exact e
  have l1 : c.val.length = Cipher.blocks (PP s) i + 1 := by simpa [l0] using hc
  refine spec_bind (push_loop _ (fun n y => SumsIs y (f · n) 0) _ _ ?_ ?_) fun m ⟨m', m1, m2⟩ => ?_
  · intro k it it' z hk e hz
    simp only [LeafHash.sum_loop0.body, e, bind_tc_ok]
    step with sums_new (f · k.val) as ⟨y, hy⟩
    simp at hz hk
    step as ⟨z', hz'⟩
    exact ⟨y, z', hy, hz', rfl⟩
  · intro it it' z e; simp [LeafHash.sum_loop0.body, e]
  step as ⟨n, hn⟩
  have hn : n.val = l.val.length / 64 := by simpa [BATCH_val] using hn
  refine index_loop _ (fun B (y : _ × alloc.vec.Vec U8 × alloc.vec.Vec (Array U128 64#usize) × alloc.vec.Vec IndexedSums) =>
    y.1 = o ∧ y.2.2.1.val.length = Cipher.blocks (PP s) i + 1 ∧ AllSums y.2.2.2.val (Cipher.blocks (PP s) i + 1) f B ∧
    bytes y.2.1.val = bytes v.val ++ (List.range B).flatMap fun B => batch s.c fun k => str (com (8 * s.c) (f (64 * B + k))))
    _ _ _ _ (by simp) ⟨rfl, l1, by rw [show m.val = m' from m1, ← l1]; simpa [AllSums] using m2, by simp⟩ ?_ ?_
  · rintro B it it' ⟨o', w, c, m⟩ hB e ⟨rfl, c1, c2, c3⟩
    simp only [LeafHash.sum_loop1.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift] at c1 c2 c3 ⊢
    have l2 : w.val.length = v.val.length + 64 * s.c * B.val := by
      have := congrArg List.length c3
      rwa [List.length_append, length_flat _ fun _ => length_batch (by omega) _, bytes_length, bytes_length] at this
    have : 64 * s.c * B.val ≤ 64 * 19 * 1024 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨a, ha⟩
    rw [BATCH_val] at ha
    refine spec_bind (expand_spec h l a (by omega) c.slice c1) fun c' hc' => ?_
    refine spec_bind (Pₘ := fun y => y.1 = o' ∧ y.2.2 = it' ∧ ColsIs y.2.1.val (Cipher.blocks (PP s) i + 1) fun k => f (64 * B.val + k)) ?_ ?_
    · rw [ha] at hc'
      subst hf
      rcases o' with _ | ⟨j, t⟩
      · exact (spec_ok _).2 ⟨rfl, rfl, hc'⟩
      · have := hc'.1
        step as ⟨q, hq⟩
        refine spec_bind (Pₘ := fun v => ColsIs v.val _ _) ?_ fun v hv => (spec_ok _).2 ⟨rfl, rfl, hv⟩
        split
        · have e1 : j.val / 64 = B.val := by rw [← ‹q = B›, hq, BATCH_val]
          have : (alloc.vec.Vec.mk c').length = Cipher.blocks (PP s) i + 1 := this
          step as ⟨y1, hy1⟩; step as ⟨a1, bk1, ha1, hb1⟩; step as ⟨k1, hk1⟩
          rw [BATCH_val] at hk1
          step as ⟨a1', ha1'⟩; step as ⟨y2, hy2⟩
          have g1 := ColsIs.set (l := ⟨c'⟩) hc' 1#usize k1 (by omega) y1 hb1 ha1 ha1'
          have := g1.1
          step as ⟨a2, bk2, ha2, hb2⟩; step as ⟨k2, hk2⟩
          rw [BATCH_val] at hk2
          step as ⟨a2', ha2'⟩
          have g2 := g1.set 2#usize k2 (by omega) y2 hb2 ha2 ha2'
          refine ⟨g2.1, fun n hn k hk => (g2.2 n hn k hk).trans ?_⟩
          simp only [stand, hy1, hy2, show 64 * B.val + k = j.val ↔ k = j.val % 64 by omega, hk1, hk2, UScalar.ofNatCore_val_eq]
          rw [getElem!_pos t.val, getElem!_pos t.val]
          split_ifs <;> first | rfl | omega
        · have e1 : j.val / 64 ≠ B.val := fun e => ‹¬ q = B› (by rw [BATCH_val] at hq; scalar_tac)
          refine (spec_ok _).2 ⟨hc'.1, fun n hn k hk => (hc'.2 n hn k hk).trans ?_⟩
          simp only [stand]
          rw [if_neg (by omega), if_neg (by omega)]
    · rintro ⟨_, c'', _⟩ ⟨rfl, rfl, h3⟩
      step with store_commitments_spec x h.1 c''.deref (by simpa using h3) (by omega) w (by omega) as ⟨w', hw'⟩
      step with push_all c2 c'' h3 (by omega) as ⟨m', hm'⟩
      exact ⟨_, rfl, rfl, h3.1, hm', by simp only [hw', c3, List.range_succ]; simp⟩
  · rintro it it' ⟨o', w, c, m⟩ e ⟨rfl, c1, c2, c3⟩
    simp only [LeafHash.sum_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ c2, hn ▸ c3⟩
end Seeds
end VrfRefine.AsconVrf
