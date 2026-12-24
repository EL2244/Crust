import VrfRefine.AsconRing.Proof.Grow
/-! # The prover's and the verifier's trees -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.tree
variable [X : Ext] {u : params.Suite} {T : Tables}

/-- The model's expansion of a node. -/
noncomputable abbrev expandAt (σ : BitVec 256) (p : ℕ) (s : BitVec 128) : Common.Prog Point Pt.Ans (BitVec 128 × BitVec 128) := at' (.node σ p s)
/-- The seeds of a tree, by place. -/
def seedAt (t : SeedTree) (q : ℕ) : BitVec 128 := t.nodes.val[q]!.bv
/-- t is a tree of the suite u under the salt h. -/
structure Planted (u : params.Suite) (h : Array U64 4#usize) (t : SeedTree) : Prop where
  (suite : t.suite = u) (salt : t.h0 = h) (size : t.nodes.val.length = 45056)
theorem Grown.kids {h ps ss} {t : SeedTree} (G : Grown T h ps ss t.nodes.val 22528) {p : ℕ} (hp : 2 ≤ p)
    (free : ∀ k < ps.length, Under p (ps[k]!.val / 2) → False) : Kids T.g (expandAt (digest h)) (seedAt t) p := fun q a b =>
  Prod.ext (G.left q (hp.trans a.le) b fun k c d => free k c (by rw [d]; simpa using a)).symm
    (G.right q (hp.trans a.le) b fun k c d => free k c (by rw [d, show (2 * q + 1) / 2 = q by omega]; exact a)).symm
theorem new_tree_spec (hX : Computes X u T) (h) (top : Array U128 2#usize) : SeedTree.new u h top ⦃ t => Planted u h t ∧
    seedAt t 2 = top.val[0]!.bv ∧ seedAt t 3 = top.val[1]!.bv ∧
    Kids T.g (expandAt (digest h)) (seedAt t) 2 ∧ Kids T.g (expandAt (digest h)) (seedAt t) 3 ⦄ := by
  unfold SeedTree.new
  simp only [lift, bind_tc_ok]
  refine spec_mono (grow_spec hX h _ _ (by simp) fun i j a b => ?_) fun t ⟨a, b, G⟩ => ?_
  · obtain rfl : j = 1 := by simp at b; omega
    obtain rfl : i = 0 := by omega
    simp
  · have fr : ∀ p, 2 ≤ p → ∀ k < (Array.make 2#usize [2#usize, 3#usize]).to_slice.val.length,
        Under p ((Array.make 2#usize [2#usize, 3#usize]).to_slice.val[k]!.val / 2) → False := fun p hp k c d => by
      have := d.le
      obtain rfl | rfl : k = 0 ∨ k = 1 := by simp at c; omega
      all_goals simp at this; omega
    have g0 := G.given 0 (by simp) (by simp)
    have g1 := G.given 1 (by simp) (by simp)
    rw [to_slice_val, to_slice_val] at g0 g1
    exact ⟨⟨a, b, G.size⟩, congrArg U128.bv g0, congrArg U128.bv g1,
      G.kids le_rfl (fr _ le_rfl), G.kids (by omega) (fr _ (by omega))⟩
theorem Rising.mono {v c} (h : Rising v c) (i j : ℕ) (a : i < j) (b : j < v.length) : v[i]!.val < v[j]!.val := by
  have := List.pairwise_iff_getElem.1 h.1 i j (by simp [nats]; omega) (by simpa [nats]) a
  simpa [nats, getElem!_pos v i (by omega), getElem!_pos v j b] using this
theorem Rising.mem {v c} (h : Rising v c) {k : ℕ} (a : k < v.length) : v[k]!.val ∈ opened c :=
  h.2.mem_iff.1 (List.mem_map.2 ⟨_, by rw [getElem!_pos v k a]; exact List.getElem_mem a, rfl⟩)
/-- The number of smaller places is the place in the rising list. -/
theorem Rising.rank {v c} (h : Rising v c) {p : ℕ} (a : p ∈ opened c) :
    (opened c).countP (· < p) < v.length ∧ v[(opened c).countP (· < p)]!.val = p := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (h.2.mem_iff.2 a)
  have : (opened c).countP (· < (nats v)[k]) = k := by
    have s := List.pairwise_iff_getElem.1 h.1
    rw [← h.2.countP_eq, show ∀ p, (nats v).countP p = ((nats v).take k ++ (nats v).drop k).countP p by simp only [List.take_append_drop, implies_true],
      List.countP_append, List.countP_eq_length.2, List.countP_eq_zero.2, List.length_take_of_le hk.le, add_zero]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]; rcases i with _ | i
      · simp
      · simpa using (s k _ hk (by rw [List.length_drop] at hi; omega) (by omega)).le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]; simpa using s i k (by simp at hi; omega) hk (by simp at hi; omega)
  have hk' : k < v.length := by simpa [nats] using hk
  rw [this]; exact ⟨hk', by simp [nats, getElem!_pos v k hk']⟩
theorem from_opening_spec (hX : Computes X u T) (h) {o c l H} (ho : Opens o c l H) : SeedTree.from_opening u h o ⦃ t => Planted u h t ∧
    l = (opened c).map (seedAt t) ∧ ∀ q ∈ opened c, Kids T.g (expandAt (digest h)) (seedAt t) q ⦄ := by
  unfold SeedTree.from_opening
  step as ⟨v, hv⟩
  rw [← ho.chal] at hv
  refine spec_mono (grow_spec hX h _ _ (by simp only [deref_val]; exact le_of_eq (hv.length.trans ho.size.symm))
    (by simp only [deref_val]; exact hv.mono)) fun t ⟨a, b, G⟩ => ?_
  simp only [deref_val] at G
  refine ⟨⟨a, b, G.size⟩, ho.seeds.trans (List.map_congr_left fun p hp => ?_), fun q hq => G.kids (mem_opened.1 hq).1 fun k hk d =>
      (mem_opened.1 hq).2.2.1 ((mem_opened.1 (hv.mem hk)).2.2.2.up d)⟩
  obtain ⟨r1, r2⟩ := hv.rank hp
  have := G.given _ r1 (lt_of_eq_of_lt r2 (mem_opened.1 hp).2.1)
  exact congrArg _ (this.symm.trans (congrArg (t.nodes.val[·]!) r2))

/-- The tapes that the oracle gives to the leaves of t. -/
noncomputable def tapes (T : Tables) (t : SeedTree) : W.S.Tapes := fun i j => T.g (.leaf (digest t.h0) i j (seedAt t (spotOf ⟨i, j⟩)))
theorem leaves_spec (hX : Computes X u T) {h t} (ht : Planted u h t) (g f : Usize) (hg : g.val < 11) (hf : f.val + 8 ≤ 2048) :
    SeedTree.leaves t g f ⦃ o => ∀ i < 8, tape o.val[i]! ⟨g.val, hg⟩ = tapes T t ⟨g.val, hg⟩ (idx (f.val + i)) ⦄ := by
  have := @usize_big
  have hs := ht.size
  unfold SeedTree.leaves
  have l0 : ∀ a b, SeedTree.leaves_loop ⟨0#usize, backend.BATCH⟩ t g f a b ⦃ s a b => s = t ∧ ∀ i < 8,
      a.val[i]!.val = 22528 + 11 * (f.val + i) + g.val ∧ b.val[i]! = t.nodes.val[22528 + 11 * (f.val + i) + g.val]! ⦄ := by
    intro a b
    unfold SeedTree.leaves_loop
    refine index_loop _ (fun k x => ∀ i < k, x.1.val[i]!.val = 22528 + 11 * (f.val + i) + g.val ∧
      x.2.val[i]! = t.nodes.val[22528 + 11 * (f.val + i) + g.val]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e I
      have hi : i.val < 8 := by simpa using hi
      simp only [SeedTree.leaves_loop.body, e, bind_tc_ok, lift]
      step as ⟨j, hj⟩
      step as ⟨p, hp⟩
      step as ⟨a', ha⟩
      step as ⟨x, hx⟩
      step as ⟨b', hb⟩
      refine ⟨_, rfl, fun k hk => ?_⟩
      rw [ha, hb, Array.set_val_eq, Array.set_val_eq]
      by_cases c : k = i.val
      · rw [set_self (by simpa) c, set_self (by simpa) c, usize_cast_u64, c, ← hj, ← hp, hx, getElem!_pos t.nodes.val _ (by omega)]; exact ⟨rfl, rfl⟩
      · rw [set_ne (Ne.symm c), set_ne (Ne.symm c)]; exact I k (by omega)
    · rintro it it' ⟨a, b⟩ e I
      simp only [SeedTree.leaves_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using I⟩
  step with l0 as ⟨s, a, b, e, hab⟩
  subst e
  have sp : ∀ i < 8, spotOf ⟨⟨g.val, hg⟩, idx (f.val + i)⟩ = 22528 + 11 * (f.val + i) + g.val := fun i hi => by
    rw [spotOf, num_idx, Nat.mod_eq_of_lt (by omega)]
  rw [ht.suite]
  refine spec_mono (hX.leaves s.h0 a b (fun i => ⟨⟨g.val, hg⟩, idx (f.val + i)⟩) fun i => by rw [sp _ i.2, (hab _ i.2).1]) fun o ho i hi => ?_
  rw [tapes, seedAt, sp i hi, ← (hab i hi).2]; exact ho ⟨i, hi⟩
theorem open_spec {h t} (ht : Planted u h t) (c : U128) (hc : Allowed (chal c.val 0)) (l : Slice (Array U64 4#usize))
    (hl : l.val.length = 22528) : SeedTree.open t c l ⦃ o => o.challenge = c ∧ Opens o (chal c.val 0)
      ((opened (chal c.val 0)).map (seedAt t)) fun i => commitments l.val i (Gadget.part (chal c.val 0) i) ⦄ := by
  have := @usize_big
  have hs := ht.size
  unfold SeedTree.open
  step as ⟨v, hv⟩
  have hn := hv.length; have := hc.2
  have l0 : SeedTree.open_loop0 ⟨0#usize, v.len⟩ t v (alloc.vec.Vec.with_capacity U128 v.len) ⦃ s => s.val.length = v.val.length ∧
      ∀ k < v.val.length, s.val[k]! = t.nodes.val[v.val[k]!.val]! ⦄ := by
    unfold SeedTree.open_loop0
    refine index_loop _ (fun n s => s.val.length = n ∧ ∀ k < n, s.val[k]! = t.nodes.val[v.val[k]!.val]!) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro i it it' s hi e ⟨h1, h2⟩
      have hi : i.val < v.val.length := by simpa using hi
      simp only [SeedTree.open_loop0.body, e, bind_tc_ok]
      step as ⟨p, hp⟩
      have hp : p = v.val[i.val]! := by rw [hp, getElem!_pos]
      have := (mem_opened.1 (hv.mem hi)).2.1
      rw [← hp] at this
      step as ⟨x, hx⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, by simp [hs', h1], fun k hk => ?_⟩
      by_cases c : k = i.val
      · rw [c, ← hp, getElem!_pos t.nodes.val _ (by omega), ← hx]; simp_lists [hs']
      · rw [← h2 k (by omega)]; simp_lists [hs']
    · rintro it it' s e I
      simp only [SeedTree.open_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  step with l0 as ⟨s, s1, s2⟩
  have l1 : ∀ a, SeedTree.open_loop1 ⟨0#usize, params.GROUPS⟩ c l a ⦃ r => ∀ i : Fin 11,
      r.val[i.val]! = l.val[2048 * i.val + num (Gadget.part (chal c.val 0) i)]! ⦄ := fun a => by
    unfold SeedTree.open_loop1
    refine spec_mono (fill_loop _ (fun i x => ∀ h : i < 11, x = l.val[2048 * i + num (Gadget.part (chal c.val 0) ⟨i, h⟩)]!) _ _ _
      (by simp) (by simp) ?_ ?_) fun r hr i => hr.1 i (by simp) (by simp) i.2
    · intro i it it' x _ hi e _ _
      have hi : i.val < 11 := by simpa using hi
      simp only [SeedTree.open_loop1.body, e, bind_tc_ok, params.INDEX_BITS]
      have := platform
      step as ⟨j, hj, _⟩
      have hj : j.val = 2048 * i.val := by rw [hj, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; simp [mul_comm]
      step as ⟨k, hk⟩
      have := num_lt (Gadget.part (chal c.val 0) ⟨i.val, hi⟩)
      step as ⟨m, hm⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      exact ⟨y, fun _ => by rw [hy, ← hk, ← hj, ← hm, getElem!_pos], by rw [hz]⟩
    · intro it it' x e
      simp [SeedTree.open_loop1.body, e]
  step with l1 as ⟨r, hr⟩
  refine ⟨rfl, hc, s1.trans hn, List.map_congr_left fun p hp => ?_, fun i => by rw [hr i]; rfl⟩
  obtain ⟨r1, r2⟩ := hv.rank hp
  rw [s2 _ r1, r2]; rfl
end VrfRefine.AsconRing
