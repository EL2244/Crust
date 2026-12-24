import VrfRefine.AsconRing.Proof.Tree
import VrfRefine.AsconRing.Proof.Counter
import VrfRefine.AsconRing.Proof.Tables
/-! # From leaves to rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.vole voleith.tree
variable [X : Ext] {u : params.Suite} {T : Tables}

/-- The string and the residues on a tape. -/
noncomputable def strAt (τ : W.S.Tapes) (i : Fin 11) (j : Idx 10) : Str := (Sum.elim 0 (τ i j).2.1, (τ i j).2.2)
omit X in
theorem share_eq (s) (τ : W.S.Tapes) (i : Fin 11) (j : Idx 10) : Shape.share (S := W.S) s τ i j = strAt τ i j := rfl
/-- The commitments of the first n leaves. -/
def Listed (τ : W.S.Tapes) (l : List (Array U64 4#usize)) (n : ℕ) : Prop :=
  l.length = n ∧ ∀ q < n, digest l[q]! = listed (fun i j => (τ i j).1) q
theorem sum_group_spec (hX : Computes X u T) {h t} (ht : Planted u h t) (g : Usize) (hg : g.val < 11) (r p c)
    (h0 : Counted (fun j => strAt (tapes T t) ⟨g.val, hg⟩ (idx j)) r.val r.val p.val (11 * g.val) 0)
    (hc : Listed (tapes T t) c.val (2048 * g.val)) : sum_group t g r p c ⦃ r' p' c' =>
      Counted (fun j => strAt (tapes T t) ⟨g.val, hg⟩ (idx j)) r.val r'.val p'.val (11 * g.val) 2048 ∧
      Listed (tapes T t) c'.val (2048 * g.val + 2048) ⦄ := by
  have := @usize_big
  unfold sum_group
  simp only [params.INDEX_BITS, backend.BATCH]
  have := platform
  step as ⟨i, hi, _⟩
  have hi : i.val = 2048 := by rw [hi, Nat.mod_eq_of_lt (by scalar_tac)]; rfl
  step as ⟨n, hn⟩
  have hn : n.val = 256 := by rw [hn, hi]
  unfold sum_group_loop0
  refine index_loop _ (fun k x => Counted (fun j => strAt (tapes T t) ⟨g.val, hg⟩ (idx j)) r.val x.1.val x.2.1.val (11 * g.val) (8 * k) ∧
    Listed (tapes T t) x.2.2.val (2048 * g.val + 8 * k)) _ _ _ _ (by simp) ⟨h0, hc⟩ ?_ ?_
  · rintro b it it' ⟨r1, p1, c1⟩ hb e ⟨I1, I2⟩
    simp only [sum_group_loop0.body, e, bind_tc_ok, backend.BATCH]
    step as ⟨f, hf⟩
    step with leaves_spec hX ht as ⟨o, ho⟩
    have : sum_group_loop0_loop0 ⟨0#usize, 8#usize⟩ g r1 p1 c1 b o ⦃ r' p' c' =>
        Counted (fun j => strAt (tapes T t) ⟨g.val, hg⟩ (idx j)) r.val r'.val p'.val (11 * g.val) (8 * b.val + 8) ∧
        Listed (tapes T t) c'.val (2048 * g.val + (8 * b.val + 8)) ⦄ := by
      unfold sum_group_loop0_loop0
      refine index_loop _ (fun k x => Counted (fun j => strAt (tapes T t) ⟨g.val, hg⟩ (idx j)) r.val x.1.val x.2.1.val (11 * g.val)
        (8 * b.val + k) ∧ Listed (tapes T t) x.2.2.val (2048 * g.val + (8 * b.val + k))) _ _ _ _ (by simp) ⟨I1, I2⟩ ?_ ?_
      · rintro k it it' ⟨r2, p2, c2⟩ hk e ⟨J1, J2, J3⟩
        have hk : k.val < 8 := by simpa using hk
        dsimp only at J1 J2 J3
        simp only [sum_group_loop0_loop0.body, e, bind_tc_ok, backend.BATCH, params.INDEX_BITS]
        step as ⟨a, ha⟩
        step as ⟨j, hj⟩
        step as ⟨s, hs⟩
        step as ⟨l, hl⟩
        have hj : j.val = 8 * b.val + k.val := by omega
        have hs : s.val = 11 * g.val := by omega
        have ho := ho k.val hk
        rw [getElem!_pos o.val _ (by simpa), ← hl, show f.val + k.val = j.val by omega] at ho
        step with accumulate_spec (r₀ := r.val) (f := fun j => strAt (tapes T t) ⟨g.val, hg⟩ (idx j)) r2 p2 s j l.tape (by omega) (by omega)
          (hs ▸ hj ▸ J1) (by rw [strAt, ← ho]; rfl) as ⟨r3, p3, K⟩
        step as ⟨l', hl'⟩
        step as ⟨c3, hc3⟩
        refine ⟨_, rfl, by rw [hs, hj] at K; exact K, by simp [hc3, J2, add_assoc], fun q hq => ?_⟩
        by_cases d : q = 2048 * g.val + (8 * b.val + k.val)
        · rw [show c3.val[q]! = l.commitment by rw [hl, ← hl']; simp_lists [hc3], d, ← hj, ← Nat.mod_eq_of_lt (show j.val < 2 ^ 11 by omega),
            ← num_idx, listed_at _ ⟨g.val, hg⟩, ← ho]; rfl
        · rw [← J3 q (by omega)]; simp_lists [hc3]
      · rintro it it' ⟨r2, p2, c2⟩ e J
        simp only [sum_group_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, J⟩
    step with this as ⟨r', p', c', K, K'⟩
    exact ⟨_, rfl, K, K'⟩
  · rintro it it' ⟨r2, p2, c2⟩ e J
    simp only [sum_group_loop0.body, e, bind_tc_ok]
    rw [hn] at J
    exact (spec_ok _).2 ⟨_, rfl, J⟩
/-- The rows of s are r. -/
def Rowed (s : TapeSums) (r : W.S.Rows) : Prop := s.rows.val.length = 121 ∧ ∀ p : G.Pos, str s.rows.val[row p]! = r p
/-- The totals of s are those of the tapes τ. -/
def Totalled (s : TapeSums) (τ : W.S.Tapes) : Prop := s.totals.val.length = 11 ∧ ∀ i : Fin 11, str s.totals.val[i.val]! = ∑ j, strAt τ i j
theorem sums_spec (hX : Computes X u T) {h t} (ht : Planted u h t) : TapeSums.new t ⦃ s c =>
    Rowed s (fun p => ∑ j with j p.2 = 1, strAt (tapes T t) p.1 j) ∧ Totalled s (tapes T t) ∧ Listed (tapes T t) c.val 22528 ⦄ := by
  have := @usize_big
  unfold TapeSums.new
  simp only [CHALLENGE_BITS_eq, LEAVES_eq, bind_tc_ok, params.GROUPS, params.INDEX_BITS]
  step as ⟨z, hz⟩
  step as ⟨r, hr⟩
  · rfl
  step as ⟨z1, hz1⟩
  step as ⟨s, hs⟩
  · rfl
  step as ⟨z2, hz2⟩
  step as ⟨n, hn⟩
  step as ⟨p, hp⟩
  · rfl
  step as ⟨m, hm⟩
  have : TapeSums.new_loop ⟨0#usize, 11#usize⟩ t r s p (alloc.vec.Vec.with_capacity _ m) ⦃ r s c =>
      Rowed ⟨r, s⟩ (fun p => ∑ j with j p.2 = 1, strAt (tapes T t) p.1 j) ∧ Totalled ⟨r, s⟩ (tapes T t) ∧ Listed (tapes T t) c.val 22528 ⦄ := by
    unfold TapeSums.new_loop
    refine index_loop _ (fun k x => x.1.val.length = 121 ∧ x.2.1.val.length = 11 ∧ x.2.2.1.val.length = 12 ∧
      (∀ q, 11 * k ≤ q → q < 121 → str x.1.val[q]! = 0) ∧
      (∀ i : Fin 11, i.val < k → (∀ b : Fin 11, str x.1.val[11 * i.val + b]! = ∑ j with j b = 1, strAt (tapes T t) i j) ∧
        str x.2.1.val[i.val]! = ∑ j, strAt (tapes T t) i j) ∧ Listed (tapes T t) x.2.2.2.val (2048 * k)) _ _ _ _ (by simp)
      ⟨by simp [hr], by simp [hs], by simp [hp, hn], fun q _ a => ?_, by simp, by simp [Listed, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · rw [hr, getElem!_pos _ _ (by simpa), List.getElem_replicate, str, hz, strOf_zero]
    · rintro g it it' ⟨r1, s1, p1, c1⟩ hg e ⟨I1, I2, I3, I4, I5, I6⟩
      have hg : g.val < 11 := by simpa using hg
      dsimp only at I1 I2 I3 I4 I5 I6
      simp only [TapeSums.new_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, params.INDEX_BITS]
      step with sum_group_spec hX ht g hg r1.slice p1.slice c1 (Counted.start I1 I3 fun b hb => I4 _ (by omega) (by omega)) I6
        as ⟨r2, p2, c2, K, K'⟩
      have hp2 : (⟨p2⟩ : alloc.vec.Vec _).val.length = 12 := K.room
      step as ⟨y, hy⟩
      step as ⟨_, back, _, hb⟩
      subst hb
      have hy : y = p2.val[11]! := by rw [hy, getElem!_pos _ _ (by rw [K.room]; omega)]; rfl
      refine ⟨_, rfl, K.size, by simp [I2], K.room, fun q a b => (congrArg str (K.others q (by omega))).trans (I4 q (by omega) b),
        fun i hi => ?_, K'⟩
      by_cases c : i.val = g.val
      · obtain rfl : i = ⟨g.val, hg⟩ := Fin.ext c
        exact ⟨K.done.1, by rw [← K.done.2, ← hy]; simp_lists⟩
      · have := I5 i (by omega)
        exact ⟨fun b => (congrArg str (K.others _ (by omega))).trans (this.1 b), by rw [← this.2]; simp_lists⟩
    · rintro it it' ⟨r1, s1, p1, c1⟩ e ⟨I1, I2, _, _, I5, I6⟩
      simp only [TapeSums.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ⟨I1, fun p => (I5 p.1 p.1.2).1 p.2⟩, ⟨I2, fun i => (I5 i i.2).2⟩, I6⟩
  step with this as ⟨r, s, c, K1, K2, K3⟩
  exact ⟨K1, K2, K3⟩
omit X
theorem Listed.eq {τ c} (h : Listed τ c 22528) (i : Fin 11) (j) : commitments c i j = (τ i j).1 :=
  (h.2 _ (by have := i.2; have := num_lt j; omega)).trans (listed_at _ i j)

@[step] theorem witness_part_spec (a : Array U64 22#usize) : witness_part a ⦃ r => words r.val = words a.val % 2 ^ 1195 ⦄ := by
  unfold witness_part
  simp only [WITNESS_BITS_eq, bind_tc_ok, params.WITNESS_WORDS, lift]
  have : witness_part_loop ⟨0#usize, 19#usize⟩ a (Array.repeat 19#usize 0#u64) ⦃ r => ∀ i < 19, r.val[i]! = a.val[i]! ⦄ := by
    unfold witness_part_loop
    refine index_loop _ (fun k x => x.1 = a ∧ ∀ i < k, x.2.val[i]! = a.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨_, w⟩ hi e ⟨rfl, I⟩
      have hi : i.val < 19 := by simpa using hi
      simp only [witness_part_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨w', hw⟩
      refine ⟨_, rfl, rfl, fun k hk => ?_⟩
      rw [hw, Array.set_val_eq]
      by_cases c : k = i.val
      · rw [set_self (by simpa) c, hx, c, getElem!_pos]
      · rw [set_ne (Ne.symm c)]; exact I k (by omega)
    · rintro it it' ⟨_, w⟩ e ⟨rfl, I⟩
      simp only [witness_part_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  step with this as ⟨w, hw⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2, _⟩
  have h2 : i2.val = 2 ^ 43 := by rw [h2, h1]; simp [U64.size, U64.numBits]
  step as ⟨i3, h3⟩
  step as ⟨i5, h5⟩
  have h5 : i5.val = 18 := h5
  step as ⟨i6, h6⟩
  step as ⟨r, hr⟩
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, testBit_words, testBit_words, hr, Array.set_val_eq, h5]
  by_cases c : i / 64 = 18
  · rw [set_self (by simp) c, and_low (k := 43) (by omega), Nat.testBit_mod_two_pow, c, ← hw 18 (by omega), h6, getElem!_pos w.val 18 (by simp)]
    simp only [h5]; congr 1; simp; omega
  · rw [set_ne (Ne.symm c)]
    by_cases d : i < 1195
    · rw [hw _ (by omega)]; simp [d]
    · rw [getElem!_neg w.val _ (by simp; omega)]; simp [d]
@[step] theorem as_tape_spec (a : Array U64 19#usize) : as_tape a ⦃ r => words r.val = words a.val ⦄ := by
  unfold as_tape
  step as ⟨z, hz⟩
  have hz : ∀ i : ℕ, z.val[i]!.val = 0 := fun i => Nat.eq_of_testBit_eq fun b => by
    by_cases c : b < 64
    · have := testBit_words z.val (64 * i + b)
      rw [hz, show (64 * i + b) / 64 = i by omega, show (64 * i + b) % 64 = b by omega] at this; simpa using this.symm
    · rw [Nat.zero_testBit]; exact Nat.testBit_lt_two_pow ((z.val[i]!).hBounds.trans_le (Nat.pow_le_pow_right two_pos (by simpa using c)))
  unfold as_tape_loop
  refine index_loop _ (fun k x => x.1 = a ∧ ∀ i, x.2.val[i]!.val = if i < k then a.val[i]!.val else 0) _ _ _ _ (by simp) ⟨rfl, by simpa using hz⟩ ?_ ?_
  · rintro i it it' ⟨_, w⟩ hi e ⟨rfl, I⟩
    have hi : i.val < 19 := by simpa using hi
    simp only [as_tape_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨w', hw⟩
    refine ⟨_, rfl, rfl, fun k => ?_⟩
    rw [hw, Array.set_val_eq]
    by_cases c : k = i.val
    · rw [set_self (by simp; omega) c, hx, c, if_pos (by omega), getElem!_pos]
    · rw [set_ne (Ne.symm c), I k]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨_, w⟩ e ⟨rfl, I⟩
    simp only [as_tape_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [testBit_words, testBit_words, I]; split
    · rfl
    · rw [getElem!_neg _ _ (by simp only [params.WITNESS_WORDS] at *; scalar_tac)]; rfl
end VrfRefine.AsconRing
