import VrfRefine.AsconVrf.Proof.Salt
/-! # The seed trees -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Vole Gadget Shape
open lean lean.salt lean.tree Seeds
variable {s : Size} {H : Tables s}
namespace Seeds
theorem orth_spec (x : U128) : orthomorphism x ⦃ y => blk y = Cipher.orth (blk x) ⦄ := by
  unfold orthomorphism primitives.backend.chosen.Block.swap_halves
  step as ⟨a, ha⟩; step as ⟨m, hm⟩; step as ⟨m', hm'⟩; step as ⟨b, hb⟩; step as ⟨y, hy⟩
  funext k
  have k2 := k.2
  have e : m'.val = 2 ^ 64 - 1 := by rw [hm', hm]; rfl
  have r : a.val.testBit k = x.val.testBit (if k.val < 64 then k + 64 else k - 64) := by
    show a.bv.getLsbD k = x.bv.getLsbD _
    rw [ha, show (core.num.U128.rotate_left x 64#u32).bv = x.bv.rotateLeft 64 from rfl, BitVec.getLsbD_rotateLeft_of_le (by omega)]
    by_cases c : k.val < 64 <;> simp [c, Nat.add_comm]
  rw [hy, blk_xor, Pi.add_apply, blk, blk, hb, UScalar.val_and, e, Nat.and_two_pow_sub_one_eq_mod, bit, r, Cipher.orth]
  split
  · rw [bit_mod_of_lt ‹_›, add_comm]; rfl
  · rw [show bit (x.val % 2 ^ 64) k = 0 from Vrf.Math.bit_of_lt (Nat.mod_lt _ (by omega)) (by omega), add_zero]; rfl
theorem shl_spec (a k : Usize) (h : k.val < 20) (l : a.val ≤ 1000) : a <<< k ⦃ r => r.val = a.val * 2 ^ k.val ⦄ := by
  have := numBits_big
  step as ⟨r, hr⟩
  have := Nat.pow_le_pow_right (n := 2) (by omega) h.le
  exact shl_val hr (by nlinarith)
/-- T at the node with the number j. -/
def left (H : Tables s) (k : Blk) (j : ℕ) (x : Blk) : Blk := aes128 H k (x + num j) + Cipher.orth x
theorem child_eq (d : Dg) (i : Fin s.τ) {n} (hn : n < 128) (j x) : child (tab H) (Cipher.node (PP s) d i) n j x =
    left H (ctr H d (Cipher.nodeAt i (n + 1))) (j % 2 ^ (n + 1)) x + bit j (n + 1) • x := by
  rw [child, Cipher.node, val_map, tab_under, ← leaf_mod, idx_leaf (Nat.mod_lt _ (by positivity)) hn]; rfl
theorem add_index (a b : Slice U128) (h : b.val.length = a.val.length) : split_level_loop0 ⟨0#usize, a.len⟩ a b ⦃ r =>
    Are r.val a.val.length fun j y => blk y = blk a.val[j]! + num j ⦄ := by
  unfold split_level_loop0
  refine index_loop _ (fun k (r : Slice U128) => r.val.length = a.val.length ∧ ∀ j < k, blk r.val[j]! = blk a.val[j]! + num j)
    _ _ _ _ (by simp) (by simp [h]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [split_level_loop0.body, e, bind_tc_ok]
    simp only [Slice.len_val, Slice.length] at hi
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨v', hv'⟩; step as ⟨w, hw⟩; step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun j hj => ?_⟩
    rw [hy, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst j; rw [hw, blk_xor, hv', hv, blk_cast, hu, getElem!_pos a.val _ hi]
    · exact h2 j (by omega)
  · rintro it it' x e h
    simp only [split_level_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem add_orth (a b : Slice U128) (h : b.val.length = a.val.length) : split_level_loop1 ⟨0#usize, a.len⟩ a b ⦃ l r =>
    Are l.val a.val.length (fun j y => blk y = blk b.val[j]! + Cipher.orth (blk a.val[j]!)) ∧
    Are r.val a.val.length fun j y => blk y = blk b.val[j]! + Cipher.orth (blk a.val[j]!) + blk a.val[j]! ⦄ := by
  unfold split_level_loop1
  refine index_loop _ (fun k (x : Slice U128 × Slice U128) =>
    Are x.1.val a.val.length (fun j y => blk y = if j < k then blk b.val[j]! + Cipher.orth (blk a.val[j]!) else blk a.val[j]!) ∧
    Are x.2.val a.val.length fun j y => blk y = if j < k then blk b.val[j]! + Cipher.orth (blk a.val[j]!) + blk a.val[j]! else blk b.val[j]!)
    _ _ _ _ (by simp) ⟨⟨rfl, by simp⟩, h, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h1, h2⟩
    simp only [split_level_loop1.body, e, bind_tc_ok]
    simp only [Slice.len_val, Slice.length] at hi h1 h2
    have l1 := h1.1; have l2 := h2.1
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step with orth_spec as ⟨o, ho⟩; step as ⟨l, hl⟩; step as ⟨v', hv'⟩; step as ⟨r, hr⟩
    step as ⟨y', hy⟩; step as ⟨x', hx⟩
    have e1 := h1.get (j := i.val) (by omega)
    have e2 := h2.get (j := i.val) (by omega)
    simp only [lt_irrefl, if_false, ← hu, ← hv] at e1 e2
    refine ⟨_, rfl, ⟨by simp [hx, l1], fun j hj => ?_⟩, by simp [hy, l2], fun j hj => ?_⟩
    · rw [hx, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      split
      · subst j; simp [hl, ho, e1, e2]
      · rw [h1.2 j hj]; exact if_congr (by omega) rfl rfl
    · rw [hy, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      split
      · subst j; simp [hr, hl, ho, hv', ← hv, e1, e2]
      · rw [h2.2 j hj]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨x, y⟩ e ⟨h1, h2⟩
    simp only [split_level_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.mono fun j hj _ h => by simpa [hj] using h, h2.mono fun j hj _ h => by simpa [hj] using h⟩
theorem zeros (n : Usize) : alloc.vec.from_elem primitives.backend.chosen.Block.Insts.CoreCloneClone 0#u128 n ⦃ v =>
    v.val.length = n.val ⦄ := spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun _ h => h.2
theorem pick (x : Array U128 2#usize) {a δ : Blk} (h0 : blk x.val[0]! = a) (h1 : blk x.val[1]! = a + δ) (u : Usize) {j n : ℕ}
    (hu : u.val = j >>> n &&& 1) : (x.index_usize u ⦃ y => blk y = a + bit j n • δ ⦄) ∧
      x.index_usize (u ^^^ 1#usize) ⦃ y => blk y = a + bit j n • δ + δ ⦄ := by
  rw [getElem!_pos _ _ (by simp)] at h0 h1
  have e : (u ^^^ 1#usize).val = u.val ^^^ 1 := UScalar.val_xor ..
  rw [Nat.and_one_is_mod] at hu
  rw [bit, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (j >>> n) with c | c <;> rw [c] at hu ⊢ <;> rw [hu] at e <;> constructor <;>
    step as ⟨y, hy⟩ <;> simp_all [add_assoc, add_self]
end Seeds
variable [Ext] [C : Computes s H]
variable (σ : Salt) {d : Dg} (hσ : SaltIs H σ d) (t : params.TreeShape) {i : Fin s.τ} (ht : ShapeIs s t i)
include hσ ht
theorem Seeds.split_spec (x : Slice U128) (l : Usize) {n} (hl : l.val = n + 1) (hn : n < 16) (hx : 2 ^ (n + 2) ≤ x.val.length) :
    split_level σ t x l ⦃ y => y.val.length = x.val.length ∧
      ∀ j < 2 ^ (n + 2), blk y.val[j]! = child (tab H) (Cipher.node (PP s) d i) n j (blk x.val[j % 2 ^ (n + 1)]!) ⦄ := by
  unfold split_level
  step with node_cipher_spec σ hσ t ht as ⟨c, hc⟩
  step with shl_spec as ⟨m, hm⟩
  rw [hl] at hm hc
  have p2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  rw [one_mul] at hm
  step as ⟨a, b, back, a1, b1, a2, b2, hb⟩
  simp only [Slice.length] at a1 b1 a2 b2 hb
  have : a.len ≤ b.length := by simp only [Slice.len_val, Slice.length]; omega
  step as ⟨r, back', r1, r2, hr⟩
  step with add_index a r (by simpa using r2) as ⟨r', h1⟩
  obtain ⟨h1, h2⟩ := h1
  step with all128 c r' hc as ⟨q, q1, q2⟩
  step with add_orth a q (by omega) as ⟨u, v, hu, hv⟩
  have e : (back' v).val = v.val ++ b.val.drop m.val := by
    rw [hr, List.setSlice!]; simp [hv.1, a1, show m.val ≤ b.val.length by omega]
  obtain ⟨e1, e2⟩ := hb u (back' v) (by rw [hu.1, a1]) (by simp [e, hv.1]; omega)
  refine ⟨e2, fun j hj => ?_⟩
  have key : ∀ k < 2 ^ (n + 1), blk q.val[k]! + Cipher.orth (blk a.val[k]!) = left H (ctr H d (Cipher.nodeAt i (n + 1))) k (blk x.val[k]!) ∧
      a.val[k]! = x.val[k]! := fun k hk => by
    have : a.val[k]! = x.val[k]! := by rw [a2]; simp [List.getElem!_eq_getElem?_getD, hm, hk]
    rw [q2 k (by omega), h2 k (by omega), this]; exact ⟨rfl, rfl⟩
  rw [e1, e, child_eq d i (by omega)]
  by_cases c : j < 2 ^ (n + 1)
  · rw [get_left _ (by rw [hu.1]; omega), hu.2 j (by omega), Nat.mod_eq_of_lt c, bit_above c, (key j c).1, zero_smul, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 ^ (n + 1) + k := ⟨j - 2 ^ (n + 1), by omega⟩
    have c : k < 2 ^ (n + 1) := by omega
    rw [get_right _ (by rw [hu.1]; omega), get_left _ (by rw [hv.1]; omega), hv.2 k (by omega), bit_top c, Nat.add_mod_left,
      Nat.mod_eq_of_lt c, (key k c).1, (key k c).2, one_smul]
@[step] theorem grow_spec (top : Array U128 2#usize) {a : Fin s.τ → Blk} {δ} (h0 : blk top.val[0]! = a i) (h1 : blk top.val[1]! = a i + δ) :
    tree.grow σ t top ⦃ v => v.val.length = 2 ^ (s.G.n i + 1) ∧
      ∀ j < 2 ^ (s.G.n i + 1), blk v.val[j]! = grown H d a δ i (Size.leaf _ j) ⦄ := by
  obtain ⟨b1, b2, -⟩ := (Size.bounds s (Slice U8)).2.2.2.2.2.2.2 i
  have hd := ht.2.1
  have big := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ s.G.n i + 1 by omega)
  unfold tree.grow
  step with shl_spec as ⟨m, hm⟩
  rw [hd, one_mul] at hm
  step as ⟨z, hz⟩
  subst hz
  step with zeros as ⟨v, v1⟩
  step as ⟨x, hx⟩; step as ⟨_, b, _, hb⟩; step as ⟨y, hy⟩
  subst hb
  step as ⟨_, b', _, hb'⟩
  subst hb'
  unfold grow_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U128) => ∃ n, k = n + 1 ∧ v.val.length = 2 ^ (s.G.n i + 1) ∧ ∀ j < 2 ^ (n + 1),
    blk v.val[j]! = val (tab H) (growTree (Cipher.node (PP s) d i) (a i) δ n) (Size.leaf _ j)) _ _ _ _ (by simp; omega)
    ⟨0, rfl, by simp -proj only [alloc.vec.Vec.set_val_eq, List.length_set]; omega, fun j hj => ?_⟩ ?_ ?_
  · simp -proj only [alloc.vec.Vec.set_val_eq]
    rw [get_set _ _ _ _ (by rw [List.length_set]; exact big.trans_eq (v1.trans hm).symm), get_set _ _ _ _ (by show 0 < _; omega), grow_zero]
    rw [getElem!_pos _ _ (by simp)] at h0 h1
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp [hx, h0, bit]
    · simp [hy, h1, bit]
  · rintro l it it' v hl e ⟨n, hn, c1, c2⟩
    simp only [grow_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift]
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show n + 2 ≤ s.G.n i + 1 by omega)
    refine spec_bind (split_spec σ hσ t ht v.slice l hn (by omega) (c1 ▸ this)) fun w ⟨w1, w2⟩ => (spec_ok _).2 ?_
    refine ⟨_, rfl, n + 1, by omega, w1.trans c1, fun j hj => (w2 j hj).trans ?_⟩
    rw [grow_succ, ← leaf_mod n, ← c2 _ (Nat.mod_lt _ (by positivity))]; rfl
  · rintro it it' v e ⟨n, hn, c1, c2⟩
    simp only [grow_loop.body, e, bind_tc_ok]
    obtain rfl : n = s.G.n i := by omega
    exact (spec_ok _).2 ⟨_, rfl, c1, c2⟩
@[step] theorem regrow_spec (sib : Slice U128) (j₀ : Usize) {c o} (hl : sib.val.length = s.G.n i + 1)
    (hs : ∀ u, blk sib.val[u.val]! = o ⟨i, u⟩) (hj : j₀.val < 2 ^ (s.G.n i + 1)) (hc : Size.leaf _ j₀.val = part c i) :
    tree.regrow σ t sib j₀ ⦃ v => v.val.length = 2 ^ (s.G.n i + 1) ∧
      ∀ j < 2 ^ (s.G.n i + 1), j ≠ j₀.val → blk v.val[j]! = regrown H d c o i (Size.leaf _ j) ⦄ := by
  obtain ⟨b1, b2, -⟩ := (Size.bounds s (Slice U8)).2.2.2.2.2.2.2 i
  have hd := ht.2.1
  have big := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ s.G.n i + 1 by omega)
  unfold tree.regrow
  step with shl_spec as ⟨m, hm⟩
  rw [hd, one_mul] at hm
  step as ⟨z, hz⟩
  subst hz
  step with zeros as ⟨v, v1⟩
  step as ⟨x, hx⟩; step as ⟨u, hu⟩; step as ⟨u', hu'⟩
  have e0 : u'.val = 1 - j₀.val % 2 := by
    rw [hu', UScalar.val_xor, hu, UScalar.val_and]
    rcases Nat.mod_two_eq_zero_or_one j₀.val with c | c <;> simp [c]
  step as ⟨_, b, _, hb⟩
  subst hb
  unfold regrow_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U128) => ∃ n, k = n + 1 ∧ v.val.length = 2 ^ (s.G.n i + 1) ∧ ∀ j < 2 ^ (n + 1),
    j ≠ j₀.val % 2 ^ (n + 1) → blk v.val[j]! = val (tab H) (regrowTree (Cipher.node (PP s) d i) n (Size.leaf _ j₀.val)
      fun u => blk sib.val[u.val]!) (Size.leaf _ j)) _ _ _ _ (by simp; omega)
    ⟨0, rfl, by simp -proj only [alloc.vec.Vec.set_val_eq, List.length_set]; omega, fun j hj hj' => ?_⟩ ?_ ?_
  · simp only [zero_add, pow_one] at hj hj'
    simp -proj only [alloc.vec.Vec.set_val_eq]
    rw [get_set _ _ _ _ (by omega), if_pos (by omega), regrow_zero _ _ _ (fun u => blk sib.val[u]!) (by omega), hx, getElem!_pos sib.val]
  · rintro l it it' v hl e ⟨n, hn, c1, c2⟩
    simp only [regrow_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift]
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show n + 2 ≤ s.G.n i + 1 by omega)
    refine spec_bind (split_spec σ hσ t ht v.slice l hn (by omega) (c1 ▸ this)) fun w ⟨w1, w2⟩ => ?_
    step with shl_spec as ⟨q, hq⟩
    rw [hn, ← pow_succ'] at hq
    have := Nat.two_pow_pos (n + 1 + 1)
    step as ⟨y, hy⟩; step as ⟨b, hb⟩
    step with shl_spec as ⟨q', hq'⟩
    rw [hn, one_mul] at hq'
    have e1 : (y ^^^ q').val = j₀.val % 2 ^ (n + 2) ^^^ 2 ^ (n + 1) := by rw [UScalar.val_xor, hy, hq, hq']
    have e2 : (y ^^^ q').val < w.val.length := by
      rw [e1, w1]
      exact (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by omega) (by omega))).trans_le
        (le_of_le_of_eq ‹2 ^ (n + 2) ≤ _› c1.symm)
    have e3 : (y ^^^ q').val < (alloc.vec.Vec.mk w).length := e2
    step as ⟨_, bk, _, hk⟩
    subst hk
    refine ⟨_, rfl, n + 1, by omega, by simpa using w1.trans c1, fun j hj hj' => ?_⟩
    simp -proj only [alloc.vec.Vec.set_val_eq, vec_mk_val]
    rw [get_set _ _ _ _ e2, regrow_succ _ _ _ _ (fun u => blk sib.val[u]!) (by rwa [Nat.mod_eq_of_lt hj]), e1]
    by_cases c : j % 2 ^ (n + 1) = j₀.val % 2 ^ (n + 1)
    · rw [if_pos ((sibling hj).2 ⟨c, hj'⟩), if_pos c, hb, ← hn, getElem!_pos sib.val]
    · rw [if_neg (fun h => c ((sibling hj).1 h).1), if_neg c, w2 j hj, ← leaf_mod n j, ← c2 _ (Nat.mod_lt _ (by positivity)) c]; rfl
  · rintro it it' v e ⟨n, hn, c1, c2⟩
    simp only [regrow_loop.body, e, bind_tc_ok]
    obtain rfl : n = s.G.n i := by omega
    refine (spec_ok _).2 ⟨_, rfl, c1, fun j h h' => ?_⟩
    rw [c2 j h (by rwa [Nat.mod_eq_of_lt hj]), hc, regrown, funext hs]
@[step] theorem open_spec (top : Array U128 2#usize) (j₀ : Usize) (v : alloc.vec.Vec U128) {a : Fin s.τ → Blk} {δ c}
    (h0 : blk top.val[0]! = a i) (h1 : blk top.val[1]! = a i + δ) (_hj : j₀.val < 2 ^ (s.G.n i + 1))
    (hc : Size.leaf _ j₀.val = part c i) (hv : v.val.length ≤ 1000) :
    tree.open σ t top j₀ v ⦃ x w => blk x = grown H d a δ i (part c i) ∧
      w.val.map blk = v.val.map blk ++ List.ofFn fun u => revealed H d a δ c ⟨i, u⟩ ⦄ := by
  obtain ⟨b1, b2, -⟩ := (Size.bounds s (Slice U8)).2.2.2.2.2.2.2 i
  have hd := ht.2.1
  have := usize_big
  have := numBits_big
  unfold tree.open
  simp only [Std.lift, bind_tc_ok]
  obtain ⟨p1, p2⟩ := pick top h0 h1 (j₀ &&& 1#usize) (j := j₀.val) (n := 0) (UScalar.val_and ..)
  refine spec_bind p1 fun x hx => spec_bind p2 fun y hy => ?_
  step as ⟨w, hw⟩
  unfold open_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec U128 × U128) => ∃ n, k = n + 1 ∧
    blk z.2 = val (tab H) (growTree (Cipher.node (PP s) d i) (a i) δ n) (Size.leaf _ j₀.val) ∧ z.1.val.map blk = v.val.map blk ++
      List.ofFn (val (tab H) (revealTree (Cipher.node (PP s) d i) (a i) δ n (Size.leaf _ j₀.val))).1) _ _ _ _ (by simp; omega)
    ⟨0, rfl, hx, by simp only [hw, reveal_zero]; simp [hy, add_smul, add_assoc]⟩ ?_ ?_
  · rintro l it it' ⟨w, x⟩ hl e ⟨n, hn, c1, c2⟩
    have c3 : w.val.length = v.val.length + (n + 1) := by simpa using congrArg List.length c2
    simp only [open_loop.body, e, bind_tc_ok, Std.lift] at c1 c2 ⊢
    refine spec_bind (node_cipher_spec σ hσ t ht l (by omega)) fun k hk => ?_
    step with shl_spec as ⟨q, hq⟩
    rw [hn, one_mul] at hq
    have := Nat.two_pow_pos (n + 1)
    step as ⟨y, hy⟩; step as ⟨y1, hy1⟩; step as ⟨b, hb⟩
    refine spec_bind (C.one128 _ _ _ hk) fun f hf => ?_
    step with orth_spec as ⟨g, hg⟩
    step as ⟨z, hz⟩; step as ⟨z', hz'⟩; step as ⟨u, hu⟩
    obtain ⟨p1, p2⟩ := pick (Array.make 2#usize [z, z']) (a := blk z) (δ := blk x) (by simp [Array.make]) (by simp [Array.make, hz']) (u &&& 1#usize)
      (j := j₀.val) (n := n + 1) (by rw [UScalar.val_and, hu, hn]; rfl)
    refine spec_bind p1 fun x' hx' => spec_bind p2 fun y' hy' => ?_
    step as ⟨w', hw'⟩
    have : blk x' = child (tab H) (Cipher.node (PP s) d i) n j₀.val (blk x) := by
      rw [child_eq d i (by omega), hx', hz, blk_xor, hf, hg, hb, blk_xor, hy1, blk_cast, hy, hq, hn]; rfl
    refine ⟨_, rfl, n + 1, by omega, by rw [grow_succ, ← c1, this], ?_⟩
    simp only [hw', reveal_succ, ← c1, ← this, List.map_append, c2, hx']; simp [hy']
  · rintro it it' ⟨w, x⟩ e ⟨n, hn, c1, c2⟩
    simp only [open_loop.body, e, bind_tc_ok]
    obtain rfl : n = s.G.n i := by omega
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hc] at c1 c2
    exact ⟨c1, c2⟩
end VrfRefine.AsconVrf
