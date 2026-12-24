import VrfRefine.Rotatable.Proof.List.Base
/-! # Multilinear tables -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

@[step] theorem variables_spec (n : Usize) (h : n.val ≤ 2 ^ 30) : list.multilinear.variables n ⦃ r => r.val = Nat.clog 2 n.val ⦄ := by
  have hc : Nat.clog 2 n.val ≤ 30 := (Nat.clog_le_iff_le_pow (by omega)).2 h
  refine loop.spec_decr_nat (fun c => 30 - c.val) (fun c => c.val ≤ Nat.clog 2 n.val) _ _ _ ?_ (by simp)
  intro c hc'
  unfold list.multilinear.variables_loop.body
  step as ⟨i, hi⟩
  split_ifs with c1
  · have : c.val < Nat.clog 2 n.val := (Nat.lt_clog_iff_pow_lt (by omega)).2 (by scalar_tac)
    step*
  · have : Nat.clog 2 n.val ≤ c.val := (Nat.clog_le_iff_le_pow (by omega)).2 (by scalar_tac)
    simp; omega
theorem wn_succ (a : ℕ → Bool → K) {k i : ℕ} (h : i < 2 ^ k) :
    wn a (k + 1) i = wn a k i * a k false ∧ wn a (k + 1) (2 ^ k + i) = wn a k i * a k true := by
  have h0 := wn_split a k 1 h 0
  have h1 := wn_split a k 1 h 1
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1
  rw [Nat.add_comm (2 ^ k), h0, h1]; simp [wn, from']
@[step] theorem eq_table_spec (p : Slice arch.poly.Gf128) (h : p.val.length ≤ 30) : list.multilinear.eq_table p
    ⦃ r => r.val.length = 2 ^ p.val.length ∧ ∀ i < 2 ^ p.val.length, fv r.val i = wn (eqs (fv p.val)) p.val.length i ⦄ := by
  unfold list.multilinear.eq_table
  step as ⟨g, hg⟩
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec as ⟨t, ht, _⟩
  · rfl
  simp only [Slice.len_val, Slice.length] at hi
  refine index_loop _ (fun k (s : alloc.vec.Vec U128) => s.val.length = 2 ^ p.val.length ∧ ∀ i < 2 ^ k, fv s.val i = wn (eqs (fv p.val)) k i)
    _ _ _ _ (by simp) ⟨by simp [ht, hi], fun j hj => ?_⟩ ?_ ?_
  · obtain rfl : j = 0 := by simpa using hj
    rw [fv, ht, replicate_at (by rw [hi]; positivity), hg]; simp [wn]
  · rintro k it it' s hk e ⟨hl, hs⟩
    loop_body list.multilinear.eq_table_loop0.body e
    have hk' : k.val < p.val.length := by simpa using hk
    step as ⟨half, hh⟩
    have hp : 2 * 2 ^ k.val ≤ 2 ^ p.val.length := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hk'
    have : list.multilinear.eq_table_loop0_loop0 ⟨0#usize, half⟩ p s k half ⦃ r => r.val.length = 2 ^ p.val.length ∧
        ∀ i < 2 ^ (k.val + 1), fv r.val i = wn (eqs (fv p.val)) (k.val + 1) i ⦄ := by
      refine index_loop _ (fun j r => r.val.length = 2 ^ p.val.length ∧ ∀ i < 2 ^ k.val, (j ≤ i → fv r.val i = fv s.val i) ∧
        (i < j → fv r.val i = fv s.val i * (1 - fv p.val k) ∧ fv r.val (2 ^ k.val + i) = fv s.val i * fv p.val k))
        _ _ _ _ (by simp) ⟨hl, fun i _ => ⟨fun _ => rfl, by simp⟩⟩ ?_ ?_
      · rintro j it it' r hj e ⟨hl', hr⟩
        loop_body list.multilinear.eq_table_loop0_loop0.body e
        step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨i1, h1⟩; step as ⟨_, b1, _, hb1⟩
        step as ⟨d, hd⟩
        step as ⟨f, hf⟩; step as ⟨_, b2, _, hb2⟩
        refine ⟨_, rfl, by simp [hb1, hb2, hl'], fun i hi => ?_⟩
        have ea : fe a = fv s.val j := by rw [ha]; exact (hr j (by omega)).1 le_rfl
        have ed : d = a := by rw [hd, hb1, set_at (by omega), if_neg (by omega), ha]
        rw [hb2, hb1, fv_set (by simp; omega), fv_set (by omega), hf, hc, ed, ea, h1, hh, show fe b = fv p.val k from hb ▸ rfl]
        obtain ⟨u, v⟩ := hr i hi
        refine ⟨fun c => ?_, fun c => ?_⟩
        · rw [update_of_ne (by omega), update_of_ne (by omega), u (by omega)]
        by_cases c' : i = j.val
        · subst c'; rw [update_self, update_of_ne (by omega), update_self]
          exact ⟨by linear_combination (fv s.val j * fv p.val k) * two_zero, rfl⟩
        · simp only [update_of_ne c', update_of_ne (show i ≠ 2 ^ k.val + j.val by omega),
            update_of_ne (show 2 ^ k.val + i ≠ 2 ^ k.val + j.val by omega), update_of_ne (show 2 ^ k.val + i ≠ j.val by omega)]
          exact v (by omega)
      · rintro it it' r e ⟨hl', hr⟩
        loop_body list.multilinear.eq_table_loop0_loop0.body e
        refine ⟨_, rfl, hl', fun i hi => ?_⟩
        by_cases c : i < 2 ^ k.val
        · rw [(wn_succ _ c).1, ((hr i c).2 (by omega)).1, hs i c]; rfl
        · obtain ⟨i, rfl⟩ : ∃ j, i = 2 ^ k.val + j := ⟨i - 2 ^ k.val, by omega⟩
          have c : i < 2 ^ k.val := by omega
          rw [(wn_succ _ c).2, ((hr i c).2 (by omega)).2, hs i c]; rfl
    step with this as ⟨r, h1, h2⟩
    exact ⟨_, rfl, h1, h2⟩
  · rintro it it' s e hs
    loop_body list.multilinear.eq_table_loop0.body e
    exact ⟨_, rfl, by simpa using hs⟩
@[step] theorem fold_spec (v : alloc.vec.Vec arch.poly.Gf128) (t : arch.poly.Gf128) : list.multilinear.fold v t ⦃ r => r.val.length = v.val.length / 2 ∧
    ∀ i < v.val.length / 2, fv r.val i = fv v.val (2 * i) + fe t * (fv v.val (2 * i) + fv v.val (2 * i + 1)) ⦄ := by
  unfold list.multilinear.fold
  step as ⟨n, hn⟩
  have hn : n.val = v.val.length / 2 := by simpa using hn
  have : list.multilinear.fold_loop ⟨0#usize, n⟩ v t ⦃ r => r.val.length = v.val.length ∧
      ∀ i < n.val, fv r.val i = fv v.val (2 * i) + fe t * (fv v.val (2 * i) + fv v.val (2 * i + 1)) ⦄ := by
    refine index_loop _ (fun j r => r.val.length = v.val.length ∧ (∀ i, j ≤ i → fv r.val i = fv v.val i) ∧
      ∀ i < j, fv r.val i = fv v.val (2 * i) + fe t * (fv v.val (2 * i) + fv v.val (2 * i + 1)))
      _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
    · rintro j it it' r hj e ⟨hl, h1, h2⟩
      loop_body list.multilinear.fold_loop.body e
      have := v.property
      step*
      refine ⟨_, rfl, by simp [*], fun i hi => ?_, fun i hi => ?_⟩ <;> rw [‹∀ y, (index_mut_back y).val = _›, fv_set (by omega)]
      · rw [update_of_ne (by omega), h1 i (by omega)]
      by_cases c : i = j.val
      · subst c
        rw [update_self, ← h1 _ (by omega), ← h1 (2 * j.val + 1) (by omega)]; simp only [fv, *]
      · rw [update_of_ne c, h2 i (by omega)]
    · rintro it it' r e ⟨hl, -, hr⟩
      loop_body list.multilinear.fold_loop.body e
      exact ⟨_, rfl, hl, hr⟩
  step with this as ⟨r, h1, h2⟩
  step as ⟨s, hs⟩
  refine ⟨by simp [hs, h1, hn]; omega, fun i hi => ?_⟩
  rw [← h2 i (by omega), fv, hs, take_at _ (by omega)]; rfl
end VrfRefine.Rotatable
