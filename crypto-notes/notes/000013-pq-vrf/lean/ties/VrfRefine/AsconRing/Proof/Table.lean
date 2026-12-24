import VrfRefine.AsconRing.Proof.Wires
import VrfRefine.AsconRing.Proof.Sums
/-! # The ring's table -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el lanes bitsOf)
open Common (Bytes)
open Vrf.Ascon (Lane State)

theorem pack_lanes (s : State (Gf 128)) (r : Fin 3) : pack setup.β s r =
    ∑ i : Fin 5, if i.val / 2 = r.val then ∑ j : ZMod 64, Gf.ofWord (2 ^ (64 * (i.val % 2) + j.val)) * s i j else 0 := by
  refine sum_congr rfl fun i _ => ?_
  have e : ∀ j : ZMod 64, (64 * i.val + j.val) / 128 = i.val / 2 ∧ (64 * i.val + j.val) % 128 = 64 * (i.val % 2) + j.val :=
    fun j => by have := j.val_lt; omega
  simp only [e]
  split
  · rfl
  · exact sum_const_zero
theorem el_pair (z : U128) (a b : U64) (h : z.val = a.val ||| b.val <<< 64) : el z =
    ∑ j : ZMod 64, Gf.ofWord (2 ^ j.val) * inK (bitsOf a j) + ∑ j : ZMod 64, Gf.ofWord (2 ^ (64 + j.val)) * inK (bitsOf b j) := by
  rw [el_eq, ofWord_sum (by scalar_tac), sum_range_add _ 64 64, ← sum_lane, ← sum_lane, h]
  have ha : a.val < 2 ^ 64 := by scalar_tac
  congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;> congr 2 <;> have := j.val_lt <;>
    rw [bit, Nat.testBit_or, Nat.testBit_shiftLeft]
  · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]; rfl
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos (by omega))), decide_eq_true (by omega),
      Nat.add_sub_cancel_left]; rfl
theorem pack_run (k) : ring.pack k ⦃ a => ∀ r : Fin 3, el a.val[r.val]! = pack setup.β (fun i j => inK (state k i j)) r ⦄ := by
  obtain ⟨a, b, c, d, e, rfl⟩ := Primitives.five k
  have cast : ∀ x : U64, (UScalar.cast .U128 x).val = x.val := fun x => by simp
  have shift : ∀ x : U64, x.val <<< 64 % U128.size = x.val <<< 64 := fun x => Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; scalar_tac)
  simp only [ring.pack, Primitives.idx, bind_tc_ok, lift]
  step as ⟨x, hx, _⟩
  step as ⟨y, hy, _⟩
  intro r
  rw [pack_lanes, state_eq, Primitives.lanes_make, Fin.sum_univ_five]
  fin_cases r
  · simpa using el_pair (UScalar.cast .U128 a ||| x) a b (by simp [hx, shift])
  · simpa using el_pair (UScalar.cast .U128 c ||| y) c d (by simp [hy, shift])
  · simpa [bitsOf, Vrf.Ascon.lane] using el_pair (UScalar.cast .U128 e) e 0#u64 (by simp)
theorem table_run (r : ring.Ring) (hr : r.keys.val.length = 1024) (w : Slice U128) (hw : w.val.length = 3) :
    ring.Ring.table r w ⦃ t => t.val.length = 1152 ∧ ∀ q < 1152, el t.val[q]! =
      ∑ n : Fin 3, pack setup.β (fun i j => inK (state r.keys.val[min q 1023]! i j)) n * el w.val[n.val]! ⦄ := by
  unfold ring.Ring.table ring.Ring.table_loop
  refine index_loop _ (fun k t => t.val.length = k ∧ ∀ q < k, el t.val[q]! =
      ∑ n : Fin 3, pack setup.β (fun i j => inK (state r.keys.val[min q 1023]! i j)) n * el w.val[n.val]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' t hi e ⟨hl, ht⟩
    simp only [ring.Ring.table_loop.body, e, bind_tc_ok]
    have hi : i.val < 1152 := by simpa using hi
    have := usize_big
    have : (if i < params.RING_SIZE then ok i else params.RING_SIZE - 1#usize) ⦃ m => m.val = min i.val 1023 ⦄ := by
      unfold params.RING_SIZE
      split
      · exact (spec_ok _).2 (by scalar_tac)
      · step; scalar_tac
    step with this as ⟨m, hm⟩
    step as ⟨k, hk⟩
    step with pack_run as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step as ⟨g, hg⟩
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, by simp [ht', hl], fun q hq => ?_⟩
    rw [ht']
    by_cases c : q = i.val
    · rw [show (t.val ++ [g])[q]! = g by simp [c, ← hl], hg, hs, c, ← hm, ← get_bang _ _ (by omega), ← hk]
      simp only [← ha, Array.val_to_slice, a.property]
      exact (Fin.sum_univ_eq_sum_range _ 3).symm
    · rw [← ht q (by omega), ← get_bang _ _ (by simp; omega), List.getElem_append_left (by omega), get_bang]
  · rintro it it' t e h
    simp only [ring.Ring.table_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem last_run (v : Slice U128) : ring.fold_loop0 ⟨0#usize, v.len⟩ v primitives.field.Gf128.ONE
    ⦃ x => el x = 1 + ∑ i ∈ range v.val.length, el v.val[i]! ⦄ := by
  unfold ring.fold_loop0
  refine index_loop _ (fun k x => el x = 1 + ∑ i ∈ range k, el v.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    simp only [ring.fold_loop0.body, e, bind_tc_ok]
    step as ⟨g, hg⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, h, hg, get_bang, sum_range_succ, add_assoc]⟩
  · intro it it' x e h
    simp only [ring.fold_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem fold_run (v l : Slice U128) (n : Usize) (c : ℕ) (hv : v.val.length = c) (hc : c ≤ 2) (hn : (c + 1) * n.val ≤ l.val.length) :
    ring.fold v l n ⦃ r => r.val.length = l.val.length ∧ ∀ m < n.val, el r.val[m]! =
      ∑ d ∈ range c, el v.val[d]! * el l.val[(c + 1) * m + d]! + (1 + ∑ i ∈ range c, el v.val[i]!) * el l.val[(c + 1) * m + c]! ⦄ := by
  unfold ring.fold ring.fold_loop1
  have := usize_big
  step with last_run as ⟨x, hx⟩
  step as ⟨a, ha⟩
  replace ha : a.val = c + 1 := by simpa [hv] using ha
  refine index_loop _ (fun k r => r.val.length = l.val.length ∧ (∀ j ≥ k, r.val[j]! = l.val[j]!) ∧ ∀ m < k, el r.val[m]! =
      ∑ d ∈ range c, el v.val[d]! * el l.val[(c + 1) * m + d]! + (1 + ∑ i ∈ range c, el v.val[i]!) * el l.val[(c + 1) * m + c]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨hl, h1, h2⟩
    simp only [ring.fold_loop1.body, e, bind_tc_ok]
    have b1 : (c + 1) * i.val + (c + 1) ≤ l.val.length := (Nat.mul_le_mul_left (c + 1) (Nat.succ_le_of_lt hi)).trans hn
    have b2 : i.val ≤ (c + 1) * i.val := Nat.le_mul_of_pos_left _ c.succ_pos
    have b3 := l.property
    rw [← ha] at b1 b2
    step*
    · exact hv.trans (Eq.symm (s_post1.trans (by omega)))
    refine ⟨_, rfl, by simp [s1_post, hl], fun j hj => ?_, fun m hm => ?_⟩ <;>
      rw [s1_post, Slice.set_val_eq, set_bang (by omega)]
    · rw [if_neg (by omega), h1 j (by omega)]
    · split
      · subst m
        rw [g3_post, g2_post, g_post, hx, hv, g1_post, get_bang, h1 _ (by omega), ← ha, show «end».val = a.val * i.val + c by omega]
        congr 1
        refine sum_congr rfl fun d hd => ?_
        rw [mem_range] at hd
        rw [s_post, slice_bang _ (by omega), h1 _ (by omega), i3_post]
      · exact h2 m (by omega)
  · rintro it it' r e ⟨hl, -, h⟩
    simp only [ring.fold_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, h⟩
theorem lengths : ∀ k < 9, params.SELECTOR_LENGTHS.val[k]!.val = radix k ∧ offset k + radix k = offset (k + 1) + 1 ∧
    offset (k + 1) ≤ 11 ∧ 2 ≤ radix k ∧ radix k ≤ 3 ∧ 1152 / span k = radix k * (1152 / span (k + 1)) ∧ 1152 / span k ≤ 1152 := by
  unfold params.SELECTOR_LENGTHS; decide +kernel
theorem look_up_run (s t : Slice U128) (hs : s.val.length = 11) (ht : t.val.length = 1152) : ring.look_up s t ⦃ x =>
    el x = lookUp (c := c10) (fun i => el t.val[(finPiFinEquiv i).val]!) fun a j => el s.val[offset a + j]! ⦄ := by
  unfold ring.look_up
  step with alloc.slice.Slice.to_vec_spec primitives.field.Gf128.Insts.CoreCloneClone t (fun _ _ => rfl) as ⟨v, hv⟩
  have : ring.look_up_loop ⟨0#usize, params.DEGREE⟩ s v t.len 0#usize ⦃ r => r.val.length = 1152 ∧
      el r.val[0]! = level (entry fun n => el s.val[n]!) (fun n => el t.val[n]!) 9 0 ⦄ := by
    unfold ring.look_up_loop
    refine index_loop _ (fun k q => q.1.val.length = 1152 ∧ q.2.1.val = 1152 / span k ∧ q.2.2.val = offset k ∧
      ∀ m < q.2.1.val, el q.1.val[m]! = level (entry fun n => el s.val[n]!) (fun n => el t.val[n]!) k m)
      _ _ _ _ (by simp) ⟨by rw [← ht, hv]; rfl, ht, rfl, fun m _ => by rw [hv]; rfl⟩ ?_ ?_
    · rintro i it it' ⟨v, n, o⟩ hi e ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      simp only [ring.look_up_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      have hi : i.val < 9 := by simpa using hi
      obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lengths _ hi
      step as ⟨r, hr⟩
      replace hr : r.val = radix i := by rw [← l1, hr, get_bang]
      step as ⟨n1, hn⟩
      replace hn : n1.val = 1152 / span (i + 1) := by rw [hn, h2, l6, hr, Nat.mul_div_cancel_left _ (radix_pos _)]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨z, hz, hz'⟩
      have e : radix i - 1 + 1 = radix i := by omega
      step with fold_run z v.slice n1 (radix i - 1) (by scalar_tac) (by omega) (by rw [e, hn, ← l6]; exact l7.trans h1.ge) as ⟨y, hy, hy'⟩
      step as ⟨c, hc⟩
      step as ⟨o1, ho⟩
      refine ⟨_, rfl, hy.trans h1, hn, by dsimp only; omega, fun m hm => (hy' m hm).trans ?_⟩
      have hz : ∀ d ∈ range (radix i - 1), el z.val[d]! = el s.val[offset i + d]! := fun d hd => by
        rw [hz, slice_bang _ (by rw [mem_range] at hd; omega), h3]
      have hm : radix i * m + radix i ≤ n.val := by
        rw [h2, l6, ← hn]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)
      rw [e, level]
      beta_reduce
      rw [show range (radix i) = range (radix i - 1 + 1) by rw [e], sum_range_succ, sum_congr rfl hz, entry, if_neg (lt_irrefl _), ← h4 _ (by omega)]
      congr 1
      refine sum_congr rfl fun d hd => ?_
      rw [hz d hd, entry, if_pos (mem_range.1 hd), ← h4 _ (by rw [mem_range] at hd; omega)]; rfl
    · rintro it it' ⟨v, n, o⟩ e ⟨h1, h2, h3, h4⟩
      simp only [ring.look_up_loop.body, e, bind_tc_ok]
      simp only [params.DEGREE] at h2 h4
      exact (spec_ok _).2 ⟨_, rfl, h1, h4 0 (by rw [h2]; decide)⟩
  step with this as ⟨r, hr, hr'⟩
  step as ⟨x, hx⟩
  rw [hx, get_bang, lookUp_eq (fun n => el s.val[n]!) fun n => el t.val[n]!, ← hr']
theorem one_hot_run (s : Slice U128) (hs : s.val.length = 11) : ring.one_hot s ⦃ a =>
    el a.val[0]! = el s.val[1]! * el s.val[0]! ∧ el a.val[1]! = el s.val[3]! * el s.val[2]! ⦄ := by
  unfold ring.one_hot
  step*
  simp only [get_bang] at *
  exact ⟨by rw [← g_post, ← g1_post, ← g2_post]; rfl, by rw [← g3_post, ← g4_post, ← g5_post]; rfl⟩
end VrfRefine.AsconRing
