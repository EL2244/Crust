import VrfRefine.AsconRing.Proof.Shows
import VrfRefine.AsconRing.Proof.Paths
/-! # The last challenge -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.challenge
@[step] theorem hidden_leaf_spec (c : Challenge) (g : Usize) (h : g.val < 11) :
    Challenge.hidden_leaf c g ⦃ r => r.val = num (Gadget.part (chal c.val 0) ⟨g.val, h⟩) ⦄ := by
  unfold Challenge.hidden_leaf
  simp only [params.INDEX_BITS]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2, _⟩
  have e : i2.val = 2 ^ 11 := by rw [hi2]; simp [U128.size, U128.numBits]
  step as ⟨i3, hi3⟩
  have : i3.val < 2 ^ 11 := by rw [hi3, e]; omega
  rw [part_chal, num_idx, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := @usize_big; scalar_tac), hi3, e, hi1, hi, mul_comm]
@[step] theorem leaf_position_spec (g i : Usize) (h : g.val < 11) (h' : i.val < 2048) :
    voleith.tree.leaf_position g i ⦃ r => r.val = 22528 + 11 * i.val + g.val ⦄ := by
  unfold voleith.tree.leaf_position
  simp only [params.GROUPS, LEAVES_eq, bind_tc_ok]
  step*
theorem mark_path_spec (s : Slice Bool) (n : Usize) (h : n.val < s.val.length) : mark_path s n ⦃ r => r.val.length = s.val.length ∧
    ∀ q, 0 < q → (r.val[q]! = true ↔ s.val[q]! = true ∨ Under q n.val) ⦄ := by
  unfold mark_path mark_path_loop
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.1.val.length = s.val.length ∧ x.2.val ≤ n.val ∧
    ∀ q, 0 < q → (x.1.val[q]! = true ∨ Under q x.2.val ↔ s.val[q]! = true ∨ Under q n.val)) _ _ _ ?_ ⟨rfl, le_rfl, fun _ _ => .rfl⟩
  rintro ⟨t, m⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [mark_path_loop.body]
  split
  · step as ⟨t', ht⟩
    step as ⟨m', hm⟩
    refine ⟨by simp [ht, h1], by omega, fun q hq => (Iff.trans ?_ (h3 q hq)), by scalar_tac⟩
    by_cases c : q = m.val
    · subst c; exact iff_of_true (.inl (by simp_lists [ht])) (.inr (Under.rfl _))
    · rw [show t'.val[q]! = t.val[q]! by simp_lists [ht], hm]
      exact or_congr_right ⟨fun u => Under.trans u (under_half _), fun u => under_of_ne u (Ne.symm c)⟩
  · refine (spec_ok _).2 ⟨h1, fun q hq => (Iff.trans ?_ (h3 q hq))⟩
    exact (or_iff_left fun u => by have := u.le; scalar_tac).symm
theorem marks_spec (c : Challenge) (v : alloc.vec.Vec Bool) (h : v.val = List.replicate 45056 false) :
    Challenge.opened_nodes_loop0 ⟨0#usize, 11#usize⟩ c v ⦃ r => r.val.length = 45056 ∧
      ∀ q, 0 < q → (r.val[q]! = true ↔ Hid (hides (chal c.val 0)) q) ⦄ := by
  unfold Challenge.opened_nodes_loop0
  refine index_loop _ (fun k r => r.val.length = 45056 ∧ ∀ q, 0 < q → (r.val[q]! = true ↔
    ∃ x, x.1.val < k ∧ hides (chal c.val 0) x ∧ Under q (spotOf x))) _ _ _ _ (by simp) ⟨by rw [h, List.length_replicate], fun q _ => ?_⟩ ?_ ?_
  · rw [h, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  · rintro i it it' t hi e ⟨h1, h2⟩
    have hi : i.val < 11 := by simpa using hi
    simp only [Challenge.opened_nodes_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨j, hj⟩
    have := num_lt (Gadget.part (chal c.val 0) ⟨i.val, hi⟩)
    step as ⟨p, hp⟩
    have hl : t.slice.val.length = 45056 := h1
    step with mark_path_spec as ⟨s, s1, s2⟩
    refine ⟨_, rfl, s1.trans h1, fun q hq => (s2 q hq).trans ((or_congr_left (h2 q hq)).trans ?_)⟩
    have e : p.val = spotOf ⟨⟨i.val, hi⟩, Gadget.part (chal c.val 0) ⟨i.val, hi⟩⟩ := by rw [hp, hj]; rfl
    rw [e]
    refine ⟨fun h => h.elim (fun ⟨x, a, b⟩ => ⟨x, by omega, b⟩) fun u => ⟨_, by simp, rfl, u⟩, fun ⟨⟨g, j⟩, a, b, u⟩ => ?_⟩
    by_cases c : g.val = i.val
    · obtain rfl : g = ⟨i.val, hi⟩ := Fin.ext c
      have b : j = Gadget.part (chal _ 0) ⟨i.val, hi⟩ := b
      exact .inr (b ▸ u)
    · exact .inl ⟨_, by dsimp only at a ⊢; omega, b, u⟩
  · rintro it it' t e ⟨h1, h2⟩
    simp only [Challenge.opened_nodes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, h1, fun q hq => (h2 q hq).trans ⟨fun ⟨x, _, b⟩ => ⟨x, b⟩, fun ⟨x, b⟩ => ⟨x, x.1.2, b⟩⟩⟩
theorem scan_spec (H : ℕ → Prop) (v : alloc.vec.Vec Bool) (h : v.val.length = 45056) (hv : ∀ q, 0 < q → (v.val[q]! = true ↔ H q)) :
    Challenge.opened_nodes_loop1 ⟨1#usize, 22528#usize⟩ v (alloc.vec.Vec.new Usize) ⦃ r => (nats r.val).Pairwise (· < ·) ∧
      ∀ q, q ∈ nats r.val ↔ 2 ≤ q ∧ q < 45056 ∧ ¬ H q ∧ H (q / 2) ⦄ := by
  unfold Challenge.opened_nodes_loop1
  refine index_loop _ (fun k r => 0 < k ∧ r.val.length ≤ 2 * k ∧ (nats r.val).Pairwise (· < ·) ∧
    ∀ q, q ∈ nats r.val ↔ 2 ≤ q ∧ q < 2 * k ∧ ¬ H q ∧ H (q / 2)) _ _ _ _ (by simp) ⟨by simp, by simp, by simp [nats], fun q => ?_⟩ ?_ ?_
  · simp [nats]; omega
  · rintro i it it' t hi e ⟨h0, h1, h2, h3⟩
    have hi : i.val < 22528 := by simpa using hi
    have := @usize_big
    have push : ∀ (l : List Usize) (x : Usize) (P : ℕ → Prop), (nats l).Pairwise (· < ·) → (∀ q, q ∈ nats l ↔ q < x.val ∧ P q) → P x.val →
        (nats (l ++ [x])).Pairwise (· < ·) ∧ ∀ q, q ∈ nats (l ++ [x]) ↔ q < x.val + 1 ∧ P q := fun l x P a b c => by
      simp only [nats, List.map_append, List.map_cons, List.map_nil, List.pairwise_append, List.mem_append, List.mem_singleton] at *
      refine ⟨⟨a, by simp, fun y hy z hz => hz ▸ ((b y).1 hy).1⟩, fun q => ?_⟩
      rw [b]; exact ⟨fun h => h.elim (fun h => ⟨by omega, h.2⟩) fun h => ⟨by omega, h ▸ c⟩, fun h =>
        (Nat.lt_succ_iff_lt_or_eq.1 h.1).imp_left (⟨·, h.2⟩)⟩
    have skip : ∀ (l : List Usize) (x : ℕ) (P : ℕ → Prop), (∀ q, q ∈ nats l ↔ q < x ∧ P q) → ¬ P x →
        ∀ q, q ∈ nats l ↔ q < x + 1 ∧ P q := fun l x P b c q => by
      rw [b]; exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨(Nat.lt_succ_iff_lt_or_eq.1 h.1).resolve_right fun e => c (e ▸ h.2), h.2⟩⟩
    set P : ℕ → Prop := fun q => 2 ≤ q ∧ ¬ H q ∧ H (q / 2) with hP
    have h3' : ∀ q, q ∈ nats t.val ↔ q < 2 * i.val ∧ P q := fun q => (h3 q).trans and_left_comm
    have fin : ∀ l : List Usize, (∀ q, q ∈ nats l ↔ q < 2 * i.val + 1 + 1 ∧ P q) →
        ∀ q, q ∈ nats l ↔ 2 ≤ q ∧ q < 2 * (i.val + 1) ∧ ¬ H q ∧ H (q / 2) := fun l a q => (a q).trans and_left_comm
    have d0 : 2 * i.val / 2 = i.val := by omega
    have d1 : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [Challenge.opened_nodes_loop1.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    have hb : b = true ↔ H i.val := by rw [← hv _ h0, hb, getElem!_pos]
    split
    · have Hi := hb.1 ‹_›
      step as ⟨j, hj⟩
      step as ⟨b1, hb1⟩
      have hb1 : b1 = true ↔ H (2 * i.val) := by rw [← hv _ (by omega), hb1, ← hj, getElem!_pos]
      have : (if b1 = true then ok t else do let i1 ← 2#usize * i; alloc.vec.Vec.push t i1) ⦃ r => r.val.length ≤ 2 * i.val + 1 ∧
          (nats r.val).Pairwise (· < ·) ∧ ∀ q, q ∈ nats r.val ↔ q < 2 * i.val + 1 ∧ P q ⦄ := by
        split
        · exact (spec_ok _).2 ⟨by omega, h2, skip _ _ _ h3' fun p => p.2.1 (hb1.1 ‹_›)⟩
        · step as ⟨k, hk⟩
          step as ⟨r, hr⟩
          rw [hr, ← hk]
          exact ⟨by simp; omega, push _ _ _ h2 (hk ▸ h3') (hk ▸ ⟨by omega, fun x => ‹¬ _› (hb1.2 x), d0.symm ▸ Hi⟩)⟩
      step with this as ⟨r, r1, r2, r3⟩
      step as ⟨k, hk⟩
      step as ⟨k', hk'⟩
      step as ⟨b2, hb2⟩
      have hb2 : b2 = true ↔ H (2 * i.val + 1) := by rw [← hv _ (by omega), hb2, ← hk, ← hk', getElem!_pos]
      split
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by omega, r2, fin _ (skip _ _ _ r3 fun p => p.2.1 (hb2.1 ‹_›))⟩
      · step as ⟨m, hm⟩
        step as ⟨m', hm'⟩
        step as ⟨r', hr⟩
        have e' : m'.val = 2 * i.val + 1 := by omega
        have := push _ m' _ r2 (e' ▸ r3) (e' ▸ ⟨by omega, fun x => ‹¬ _› (hb2.2 x), d1.symm ▸ Hi⟩)
        rw [← hr, e'] at this
        exact ⟨_, rfl, by omega, by simp [hr]; omega, this.1, fin _ this.2⟩
    · have Hi : ¬ H i.val := fun x => ‹¬ _› (hb.2 x)
      exact (spec_ok _).2 ⟨_, rfl, by omega, by omega, h2, fin _ (skip _ _ _ (skip _ _ _ h3' fun p => Hi (d0 ▸ p.2.2))
        fun p => Hi (d1 ▸ p.2.2))⟩
  · rintro it it' t e ⟨-, -, h1, h2⟩
    simp only [Challenge.opened_nodes_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, h1, h2⟩
@[step] theorem opened_nodes_spec (c : Challenge) : Challenge.opened_nodes c ⦃ r => Rising r.val (chal c.val 0) ⦄ := by
  unfold Challenge.opened_nodes
  simp only [LEAVES_eq, bind_tc_ok, params.GROUPS]
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  step with marks_spec as ⟨w, w1, w2⟩
  refine spec_mono (scan_spec _ w w1 w2) fun r ⟨a, b⟩ => ⟨a, (List.perm_ext_iff_of_nodup (a.imp ne_of_lt) (nodup_opened _)).2 fun q => ?_⟩
  rw [b, mem_opened]
theorem chal_eq {a b : ℕ} : chal a 0 = chal b 0 ↔ a % 2 ^ 121 = b % 2 ^ 121 := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, fun h => funext fun p => ?_⟩
  · simp only [Nat.testBit_mod_two_pow]
    by_cases l : i < 121
    · have := congrFun h ⟨⟨(⟨i / 11, by omega⟩ : Fin 11), (⟨i % 11, by omega⟩ : Fin 11)⟩, trivial⟩
      simp only [chal, bit, zero_add, Nat.div_add_mod] at this
      revert this; cases a.testBit i <;> cases b.testBit i <;> simp
    · simp [l]
  · have := congrArg (·.testBit (11 * p.1.1.val + p.1.2.val)) h
    have l : 11 * p.1.1.val + p.1.2.val < 121 := by have : p.1.1.val < 11 := p.1.1.2; have : p.1.2.val < 11 := p.1.2.2; omega
    simp only [Nat.testBit_mod_two_pow, l, decide_true, Bool.true_and] at this
    simp only [chal, bit, zero_add, this]
theorem chal_zero {a : ℕ} : chal a 0 = 0 ↔ a % 2 ^ 121 = 0 := by
  rw [← (show chal 0 0 = 0 from funext fun p => by simp [chal, bit]), chal_eq]; rfl
theorem Rising.length {v c} (h : Rising v c) : v.length = (opened c).length := by rw [← h.2.length_eq, nats, List.length_map]
@[step] theorem new_spec (b : U128) : Challenge.new b ⦃ r => r = if Allowed (chal b.val 0) then some b else none ⦄ := by
  unfold Challenge.new
  simp only [CHALLENGE_BITS_eq, bind_tc_ok, params.MAX_OPENED_SEEDS]
  step as ⟨i, hi, _⟩
  have e : i.val = 2 ^ 121 := by rw [hi]; simp [U128.size, U128.numBits]
  step as ⟨j, hj⟩
  rw [e] at hj
  split
  · exact (spec_ok _).2 (if_neg fun h => h.1 (chal_zero.2 (by scalar_tac))).symm
  · step as ⟨v, hv⟩
    have := hv.length
    split
    · exact (spec_ok _).2 (if_neg fun h => by have := h.2; scalar_tac).symm
    · exact (spec_ok _).2 (if_pos ⟨fun h => by have := chal_zero.1 h; scalar_tac, by scalar_tac⟩).symm
end VrfRefine.AsconRing
