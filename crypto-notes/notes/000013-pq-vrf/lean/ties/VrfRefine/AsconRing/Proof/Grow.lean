import VrfRefine.AsconRing.Proof.Challenge
/-! # The growth of the seed tree -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.tree
variable [X : Ext] {u : params.Suite} {T : Tables}

theorem place_spec (s : Slice U128) (ps : Slice Usize) (ss : Slice U128) (n e : Usize) (hn : n.val ≤ ps.val.length)
    (hs : ps.val.length ≤ ss.val.length) (he : e.val ≤ s.val.length) (mono : ∀ i j, i < j → j < ps.val.length → ps.val[i]!.val < ps.val[j]!.val) :
    place s ps ss n e ⦃ m r => r.val.length = s.val.length ∧ n.val ≤ m.val ∧ m.val ≤ ps.val.length ∧
      (∀ k, n.val ≤ k → k < m.val → ps.val[k]!.val < e.val ∧ r.val[ps.val[k]!.val]! = ss.val[k]!) ∧
      (m.val < ps.val.length → e.val ≤ ps.val[m.val]!.val) ∧
      ∀ q, (∀ k, n.val ≤ k → k < m.val → ps.val[k]!.val ≠ q) → r.val[q]! = s.val[q]! ⦄ := by
  unfold place place_loop
  refine loop.spec_decr_nat (fun x => ps.val.length - x.2.val) (fun x => x.1.val.length = s.val.length ∧ n.val ≤ x.2.val ∧
    x.2.val ≤ ps.val.length ∧ (∀ k, n.val ≤ k → k < x.2.val → ps.val[k]!.val < e.val ∧ x.1.val[ps.val[k]!.val]! = ss.val[k]!) ∧
      ∀ q, (∀ k, n.val ≤ k → k < x.2.val → ps.val[k]!.val ≠ q) → x.1.val[q]! = s.val[q]!) _ _ _ ?_
    ⟨rfl, le_rfl, hn, fun k a b => by dsimp only at b; omega, fun _ _ => rfl⟩
  rintro ⟨t, m⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  simp only [place_loop.body]
  split
  · have hm : m.val < ps.val.length := by scalar_tac
    step as ⟨p, hp⟩
    have hp : p = ps.val[m.val]! := by rw [hp, getElem!_pos]
    split
    · have hpe : p.val < e.val := by scalar_tac
      step as ⟨x, hx⟩
      have hx : x = ss.val[m.val]! := by rw [hx, getElem!_pos]
      step as ⟨p', hp'⟩
      have hp' : p' = p := by rw [hp', hp, getElem!_pos]
      subst hp'
      step as ⟨t', ht⟩
      step as ⟨m', hm'⟩
      refine ⟨by simp [ht, h1], by omega, by omega, fun k a b => ?_, fun q a => ?_, by omega⟩
      · by_cases c : k = m.val
        · subst c; rw [← hp, ← hx]; exact ⟨hpe, by simp_lists [ht]⟩
        · have := mono k m.val (by omega) hm
          rw [← hp] at this
          exact ⟨(h4 k a (by omega)).1, by rw [← (h4 k a (by omega)).2, ht, Slice.set_val_eq, set_ne (by omega)]⟩
      · have := a m.val h2 (by omega)
        rw [← hp] at this
        rw [← h5 q fun k b c => a k b (by omega)]; simp_lists [ht]
    · exact (spec_ok _).2 ⟨h1, h2, h3, h4, fun _ => by rw [← hp]; scalar_tac, h5⟩
  · exact (spec_ok _).2 ⟨h1, h2, h3, h4, fun _ => by scalar_tac, h5⟩

/-- The children that the oracle gives to the seed s at the place p. -/
abbrev kids (T : Tables) (h : Array U64 4#usize) (p : ℕ) (s : U128) : BitVec 128 × BitVec 128 := T.g (.node (digest h) p s.bv)
theorem expand_spec (hX : Computes X u T) (h) (s : Slice U128) (f c : Usize) (hs : s.val.length = 45056) (hf : f.val + 8 ≤ 22528)
    (hc : c.val ≤ 8) : expand u h s f c ⦃ r => r.val.length = 45056 ∧ (∀ q < 2 * f.val, r.val[q]! = s.val[q]!) ∧
      ∀ q, f.val ≤ q → q < f.val + c.val → (r.val[2 * q]!.bv, r.val[2 * q + 1]!.bv) = kids T h q s.val[q]! ⦄ := by
  have := @usize_big
  unfold expand
  have l0 : ∀ a b, expand_loop0 ⟨0#usize, backend.BATCH⟩ s f a b ⦃ a b => ∀ i < 8, a.val[i]!.val = f.val + i ∧ b.val[i]! = s.val[f.val + i]! ⦄ := by
    intro a b
    unfold expand_loop0
    refine index_loop _ (fun k x => ∀ i < k, x.1.val[i]!.val = f.val + i ∧ x.2.val[i]! = s.val[f.val + i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e I
      have hi : i.val < 8 := by simpa using hi
      simp only [expand_loop0.body, e, bind_tc_ok, lift]
      step as ⟨j, hj⟩
      step as ⟨a', ha⟩
      step as ⟨j', hj'⟩
      step as ⟨x, hx⟩
      step as ⟨b', hb⟩
      refine ⟨_, rfl, fun k hk => ?_⟩
      by_cases c : k = i.val
      · subst c; rw [← hj']; exact ⟨by simp_lists [ha]; rw [usize_cast_u64]; omega, by simp_lists [hb, hx]⟩
      · have := I k (by omega); rw [ha, hb, Array.set_val_eq, Array.set_val_eq, set_ne (Ne.symm c), set_ne (Ne.symm c)]; exact this
    · rintro it it' ⟨a, b⟩ e I
      simp only [expand_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  step with l0 as ⟨a, b, hab⟩
  have : oracle.nodes u h a b ⦃ _ ⦄ := hX.nodes h a b fun i hi => by rw [(hab i hi).1]; omega
  step with this as ⟨o, ho⟩
  unfold expand_loop1
  refine index_loop _ (fun k r => r.val.length = 45056 ∧ (∀ q < 2 * f.val, r.val[q]! = s.val[q]!) ∧
    ∀ q, f.val ≤ q → q < f.val + k → (r.val[2 * q]!.bv, r.val[2 * q + 1]!.bv) = kids T h q s.val[q]!) _ _ _ _ (by simp)
    ⟨hs, fun _ _ => rfl, fun q a b => by simp at b; omega⟩ ?_ ?_
  · rintro i it it' t hi e ⟨h1, h2, h3⟩
    simp only [expand_loop1.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨y0, hy0⟩
    step as ⟨j, hj⟩
    step as ⟨j2, hj2⟩
    step as ⟨t1, ht1⟩
    step as ⟨z, hz⟩
    step as ⟨z1, hz1⟩
    step as ⟨k, hk⟩
    step as ⟨k2, hk2⟩
    step as ⟨k3, hk3⟩
    have : t1.val.length = 45056 := by simp [ht1, h1]
    step as ⟨t2, ht2⟩
    refine ⟨_, rfl, by simp [ht2, this], fun q hq => by rw [← h2 q hq]; simp_lists [ht2, ht1], fun q a b => ?_⟩
    by_cases c : q = f.val + i.val
    · have o := ho i.val (by omega)
      rw [(hab _ (by omega)).1, (hab _ (by omega)).2, ← c] at o
      rw [kids, ← o, show t2.val[2 * q]! = y0 by simp_lists [ht2, ht1], show t2.val[2 * q + 1]! = z1 by simp_lists [ht2]]
      simp_lists [hy0, hz1, hy, hz]
    · rw [← h3 q a (by omega)]; simp_lists [ht2, ht1]
  · rintro it it' t e I
    simp only [expand_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

/-- The nodes below 2 f hold the given seeds, and else what their parents give. -/
structure Grown (T : Tables) (h : Array U64 4#usize) (ps : List Usize) (ss v : List U128) (f : ℕ) : Prop where
  size : v.length = 45056
  given : ∀ k < ps.length, ps[k]!.val < 2 * f → v[ps[k]!.val]! = ss[k]!
  left : ∀ q, 2 ≤ q → q < f → (∀ k < ps.length, ps[k]!.val ≠ 2 * q) → v[2 * q]!.bv = (kids T h q v[q]!).1
  right : ∀ q, 2 ≤ q → q < f → (∀ k < ps.length, ps[k]!.val ≠ 2 * q + 1) → v[2 * q + 1]!.bv = (kids T h q v[q]!).2
theorem grow_spec (hX : Computes X u T) (h) (ps : Slice Usize) (ss : Slice U128) (hs : ps.val.length ≤ ss.val.length)
    (mono : ∀ i j, i < j → j < ps.val.length → ps.val[i]!.val < ps.val[j]!.val) :
    SeedTree.grow u h ps ss ⦃ t => t.suite = u ∧ t.h0 = h ∧ Grown T h ps.val ss.val t.nodes.val 22528 ⦄ := by
  have := @usize_big
  unfold SeedTree.grow
  simp only [LEAVES_eq, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  have hl : v.slice.val.length = 45056 := by show v.val.length = _; rw [hv, List.length_replicate, hn]
  step as ⟨four, h4⟩
  step with place_spec as ⟨m, s, s1, _, s2, s3, s4, _⟩
  have below : ∀ {m e k : ℕ}, (m < ps.val.length → e ≤ ps.val[m]!.val) → k < ps.val.length → ps.val[k]!.val < e → k < m :=
    fun {m e k} a b c => by_contra fun d => by
      have := a (by omega)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt d) with rfl | l
      · omega
      · have := mono _ _ l b; omega
  have : SeedTree.grow_loop u h ps ss ⟨s⟩ 2#usize m ⦃ r => Grown T h ps.val ss.val r.val 22528 ⦄ := by
    unfold SeedTree.grow_loop
    refine loop.spec_decr_nat (fun x => 22528 - x.2.1.val) (fun x => (x.2.1.val = 2 ∨ x.2.1.val = 4 ∨ 0 < x.2.1.val ∧ x.2.1.val % 8 = 0) ∧
      x.2.1.val ≤ 22528 ∧ x.2.2.val ≤ ps.val.length ∧ (∀ k < x.2.2.val, ps.val[k]!.val < 2 * x.2.1.val) ∧
      (x.2.2.val < ps.val.length → 2 * x.2.1.val ≤ ps.val[x.2.2.val]!.val) ∧ Grown T h ps.val ss.val x.1.val x.2.1.val) _ _ _ ?_
      ⟨.inl rfl, by simp, s2, fun k a => by simpa [h4] using (s3 k (by simp) a).1, by simpa [h4] using s4, s1.trans hl,
        fun k a b => (s3 k (by simp) (below s4 a (by simpa [h4] using b))).2, fun q a b => by simp at b; omega, fun q a b => by simp at b; omega⟩
    rintro ⟨w, f, m⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    simp only [SeedTree.grow_loop.body, LEAVES_eq, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, backend.BATCH]
    split
    · have hf : f.val < 22528 := by scalar_tac
      have : (if f < 8#usize then ok f else ok 8#usize) ⦃ c => c.val = min f.val 8 ⦄ := by split <;> simp <;> scalar_tac
      step with this as ⟨c, hc⟩
      have hw : w.slice.val.length = 45056 := h6.size
      have : f.val + 8 ≤ 22528 ∧ c.val ≤ 8 := by omega
      step with expand_spec hX as ⟨s1, e1, e2, e3⟩
      step as ⟨f', hf'⟩
      step as ⟨e, he⟩
      have : e.val ≤ s1.val.length := by omega
      step with place_spec as ⟨m', s2, p1, p2, p3, p4, p5, p6⟩
      have up : ∀ k, m.val ≤ k → k < m'.val → 2 * f.val ≤ ps.val[k]!.val := fun k a b => by_contra fun c => by
        have := below h5 (k := k) (by omega) (by omega); omega
      have low : ∀ q < 2 * f.val, s2.val[q]! = w.val[q]! := fun q a => (p6 q fun k b c => by have := up k b c; omega).trans (e2 q a)
      refine ⟨by omega, by omega, p3, fun k a => ?_, by rwa [← he], ⟨p1.trans e1, fun k a b => ?_, fun q a b c => ?_, fun q a b c => ?_⟩, by omega⟩
      · by_cases c : k < m.val
        · have := h4 k c; omega
        · have := (p4 k (by omega) a).1; omega
      · by_cases c : k < m.val
        · exact (low _ (h4 k c)).trans (h6.given k a (h4 k c))
        · exact (p4 k (by omega) (below p5 a (by omega))).2
      · show s2.val[2 * q]!.bv = (kids T h q s2.val[q]!).1
        rw [low q (by omega)]
        by_cases d : q < f.val
        · rw [low _ (by omega)]; exact h6.left q a d c
        · rw [p6 _ fun k _ _ => c k (by omega)]; exact congrArg Prod.fst (e3 q (by omega) (by omega))
      · show s2.val[2 * q + 1]!.bv = (kids T h q s2.val[q]!).2
        rw [low q (by omega)]
        by_cases d : q < f.val
        · rw [low _ (by omega)]; exact h6.right q a d c
        · rw [p6 _ fun k _ _ => c k (by omega)]; exact congrArg Prod.snd (e3 q (by omega) (by omega))
    · exact (spec_ok _).2 ((show f.val = 22528 by scalar_tac) ▸ h6)
  step with this as ⟨r, hr⟩
  exact hr
end VrfRefine.AsconRing
