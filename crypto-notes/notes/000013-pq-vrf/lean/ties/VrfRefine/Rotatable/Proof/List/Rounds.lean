import VrfRefine.Rotatable.Proof.List.Folds
import VrfRefine.Rotatable.Proof.Loops
/-! # The rounds of the prover -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

/-- Inv k holds before the round of variable k, and a round on the true values leads to Inv (k + 1). -/
structure Rounds [Ext] (G : ℕ) (A B : ℕ → ℕ → K) (ν : ℕ) (Inv : ℕ → list.prover.Claim → vole.channel.Sender → Prop) : Prop where
  length : ∀ {k c s}, Inv k c s → c.point.val.length = ν
  round : ∀ (k : Usize) c s (x : Array U128 3#usize) m, k.val + 1 + m = ν → Inv k.val c s →
    fv x.val 0 = rd (eqs (fv c.point.val)) G A B (fv c.point.val) k m 0 →
    (fv c.point.val k = 0 → fv x.val 1 = rd (eqs (fv c.point.val)) G A B (fv c.point.val) k m 1) →
    fv x.val 2 = rd (eqs (fv c.point.val)) G A B (fv c.point.val) k m 2 →
    list.prover.Claim.round c k x s ⦃ t c' s' => c'.point.val = c.point.val.set k t ∧ Inv (k.val + 1) c' s' ⦄
theorem fold_grid_spec (v : Slice arch.poly.Gf128) (t) : list.prover.fold_grid v t ⦃ r => r.val.length = v.val.length / 3 ∧
    ∀ y < v.val.length / 3, fv r.val y = fv v.val (3 * y) + fe t * (fv v.val (3 * y) + fv v.val (3 * y + 1) + fv v.val (3 * y + 2) +
      fe t * fv v.val (3 * y + 2)) ⦄ := by
  unfold list.prover.fold_grid
  step as ⟨n, hn⟩; step as ⟨n', hn'⟩
  have hn' : n'.val = v.val.length / 3 := by simpa using hn'
  refine spec_mono (push_each (·.val) _ (fun y (a : U128) => fe a = fv v.val (3 * y) + fe t * (fv v.val (3 * y) + fv v.val (3 * y + 1) +
    fv v.val (3 * y + 2) + fe t * fv v.val (3 * y + 2))) _ _ ?_ (by loop_done list.prover.fold_grid_loop.body))
    fun r ⟨l, h1, h2, h3⟩ => by rw [h1, ← hn']; exact ⟨h2, h3⟩
  intro i it it' y hi e ly
  have := v.property
  simp only [with_capacity_val, List.length_nil] at ly
  loop_body list.prover.fold_grid_loop.body e
  step*
  exact ⟨_, _, rfl, ‹_›, by simp only [fv, *]⟩
variable [X : Ext] {G : ℕ} {A B : ℕ → ℕ → K} {ν m : ℕ} {Inv : ℕ → list.prover.Claim → vole.channel.Sender → Prop}
theorem grid_rounds_spec (h : Rounds G A B ν Inv) (hν : 6 + m = ν) (v : alloc.vec.Vec U128) (c s) (h0 : Inv 0 c s) (lv : v.val.length = 3 ^ 6)
    (hv : ∀ y < 3 ^ 6, fv v.val y = gv G A B (fv c.point.val) 0 6 m y) : list.prover.grid_rounds v c s ⦃ c' s' => Inv 6 c' s' ⦄ := by
  simp only [list.prover.grid_rounds, global_simps]
  refine index_loop _ (fun k (z : alloc.vec.Vec U128 × list.prover.Claim × vole.channel.Sender) => Inv k z.2.1 z.2.2 ∧
    z.1.val.length = 3 ^ (6 - k) ∧ ∀ y < 3 ^ (6 - k), fv z.1.val y = gv G A B (fv z.2.1.point.val) k (6 - k) m y) _ _ _ _ (by simp)
    ⟨h0, lv, hv⟩ ?_ ?_
  · rintro k it it' ⟨v, c, s⟩ hk e ⟨h1, h2, h3⟩
    obtain ⟨n, hn⟩ : ∃ n, k.val + 1 + n = 6 := ⟨5 - k.val, by simp at hk; omega⟩
    rw [show 6 - k.val = n + 1 by omega] at h2 h3
    dsimp only at h1 h2 h3
    have := h.length h1
    loop_body list.prover.grid_rounds_loop0.body e
    step as ⟨i, hi⟩; step as ⟨p, hp, lp⟩; step as ⟨q, lq, hq⟩; step as ⟨z0, e0⟩; step as ⟨z1, e1⟩; step as ⟨z2, e2⟩
    have lp : p.val.length = n := by scalar_tac
    rw [lp] at lq hq
    replace hq (j) (hj : j < 2 ^ n) : fv q.val j = wn (from' (eqs (fv c.point.val)) (k.val + 1)) n j :=
      (hq j hj).trans (wn_congr (fun j hj => by rw [eqs, hp, fv_slice _ (by omega), hi]; rfl) _)
    let f (d j : ℕ) := wn (from' (eqs (fv c.point.val)) (k.val + 1)) n j * gv G A B (fv c.point.val) k (n + 1) m (3 * gi n j + d)
    let P (j : ℕ) (z : U128 × U128 × U128) := fe z.1 = ∑ i ∈ range j, f 0 i ∧ fe z.2.1 = ∑ i ∈ range j, f 1 i ∧ fe z.2.2 = ∑ i ∈ range j, f 2 i
    refine spec_bind (index_loop _ P (P (2 ^ n)) _ _ _ (by simp) ⟨e0, e1, e2⟩ ?_ ?_) fun ⟨a, b, d⟩ ⟨ha, hb, hd⟩ => ?_
    · rintro j it it' ⟨a, b, d⟩ hj e ⟨ha, hb, hd⟩
      have hj : j.val < 2 ^ n := by simpa [lq] using hj
      have := gi_lt n j.val
      have : 3 ^ n ≤ 3 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      loop_body list.prover.grid_rounds_loop0_loop0.body e
      step with grid_index_spec as ⟨u, hu⟩
      rw [gi_six n (by omega) _ hj] at hu
      step*
      refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [sum_range_succ] <;> simp only [f, ← hq _ hj]
      · rw [← ha, ← h3 _ (by omega)]; simp only [fv, Nat.add_zero, *]
      · rw [← hb, ← h3 _ (by omega)]; simp only [fv, *]
      · rw [← hd, ← h3 _ (by omega)]; simp only [fv, *]
    · rintro it it' ⟨a, b, d⟩ e h
      loop_body list.prover.grid_rounds_loop0_loop0.body e
      exact ⟨_, rfl, by simpa [lq] using h⟩
    refine spec_bind (h.round k c s _ (n + m) (by omega) h1 (ha.trans (gv_round _ _ _ _ _ _ _ (by omega)))
      (fun _ => hb.trans (gv_round _ _ _ _ _ _ _ (by omega))) (hd.trans (gv_round _ _ _ _ _ _ _ (by omega)))) fun ⟨t, c', s'⟩ ⟨k1, k2⟩ => ?_
    refine spec_bind (fold_grid_spec _ t) fun v' ⟨l1, l2⟩ => (spec_ok _).2 ⟨_, rfl, k2, ?_⟩
    rw [deref_val, h2, pow_succ, Nat.mul_div_cancel _ (by omega)] at l1 l2
    rw [show 6 - (k.val + 1) = n by omega]
    refine ⟨l1, fun y hy => ?_⟩
    rw [l2 y hy, h3 _ (by omega), h3 _ (by omega), h3 _ (by omega), ← gv_fold, ← fv_set (by omega)]
    exact congrArg (fun l => gv G A B (fv l) _ _ _ _) k1.symm
  · rintro it it' ⟨v, c, s⟩ e h
    loop_body list.prover.grid_rounds_loop0.body e
    exact ⟨_, rfl, h.1⟩
omit X in
theorem product_ends_spec (a b q : Slice arch.poly.Gf128) {w f g} (ha : Tab a.val (m + 1) f) (hb : Tab b.val (m + 1) g)
    (hq : Tab q.val m (wn w m)) : list.prover.product_ends a b q
    ⦃ x y => fe x = ws w m (fun i => cut 0 f i * cut 0 g i) ∧ fe y = ws w m fun i => cut 2 f i * cut 2 g i ⦄ := by
  have := ha.1; have := hb.1; have lq := hq.1; have := a.property
  unfold list.prover.product_ends
  step as ⟨i, hi⟩; step as ⟨a', ea, la⟩; step as ⟨j, hj⟩; step as ⟨b', eb, lb⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
  let P (k : ℕ) (z : arch.poly.Unreduced × arch.poly.Unreduced) := Primitives.Sums z.1 (∑ i ∈ range k, wn w m i * (cut 0 f i * cut 0 g i)) ∧
    Primitives.Sums z.2 (∑ i ∈ range k, wn w m i * (cut 2 f i * cut 2 g i))
  refine spec_bind (index_loop _ P (P (2 ^ m)) _ _ _ (by simp) ⟨hu, hv⟩ ?_ ?_) fun ⟨u, v⟩ ⟨hu, hv⟩ => ?_
  · rintro k it it' ⟨u, v⟩ hk e ⟨hu, hv⟩
    have hk : k.val < 2 ^ m := by simpa [lq] using hk
    dsimp only at hu hv
    have ra (n) (h : n < 2 ^ (m + 1)) : fe a'.val[n]! = f n := by rw [ea, slice_at' _ (by scalar_tac), zero_add]; exact ha.2 n h
    have rb (n) (h : n < 2 ^ (m + 1)) : fe b'.val[n]! = g n := by rw [eb, slice_at' _ (by scalar_tac), zero_add]; exact hb.2 n h
    have q0 : fe q.val[k.val]! = _ := hq.2 _ hk
    loop_body list.prover.product_ends_loop.body e
    step*
    refine ⟨_, rfl, ?_, ?_⟩ <;> rw [sum_range_succ]
    · rwa [g1_post, g_post, q0, a0_post, b0_post, i1_post, i4_post, ra _ (by omega), rb _ (by omega)] at at_zero1_post
    · rwa [g5_post, g4_post, g3_post, g2_post, q0, a0_post, b0_post, a1_post, b1_post, i1_post, i4_post, i3_post, i2_post, i6_post, i5_post,
        ra _ (by omega), rb _ (by omega), ra _ (by omega), rb _ (by omega)] at at_infinity1_post
  · rintro it it' ⟨u, v⟩ e h
    loop_body list.prover.product_ends_loop.body e
    exact ⟨_, rfl, by simpa [lq] using h⟩
  · step as ⟨x, hx⟩; step as ⟨y, hy⟩; exact ⟨hx, hy⟩
variable {S : list.prover.Summand} {n k : ℕ} {O : ℕ → ℕ → K} {Λ p : ℕ → K} {F : list.prover.Folded}
omit X in
theorem rd_tabs (a : ℕ → Bool → K) (d : ℕ) : rd a (S.gate_weights.val.length + 1) (tA S O Λ) (tB S O) p k m d =
    ∑ g ∈ range S.gate_weights.val.length, fv S.gate_weights.val g *
      ws (from' a (k + 1)) m (fun i => cut d (pf k p (O (go S g 0))) i * cut d (pf k p (O (go S g 1))) i) +
    if d < 2 then ws (from' a (k + 1)) m (cut d (pf k p Λ)) else 0 := by
  have one : pf k p (fun _ => 1) = fun _ => 1 := funext fun _ => ml_one ..
  have (i) (c f) : cut d (pf k p fun j => c * f j) i = c * cut d (pf k p f) i := by
    simp only [cut, pf, ws_mul]; split_ifs <;> ring
  simp only [rd, sum_tabs S O Λ (fun f => cut d (pf k p f) _) (this _), one, cut_one, ws_add, ws_sum, ws_mul]
  split_ifs <;> simp [ws]
omit X in
theorem value_at_one_spec (h : Wired S n) (hF : Folds F n O Λ k p (m + 1)) (hm : m ≤ 20) (q : Slice arch.poly.Gf128) {a}
    (hq : Tab q.val m (wn (from' a (k + 1)) m)) : list.prover.value_at_one S F q
    ⦃ x => fe x = rd a (S.gate_weights.val.length + 1) (tA S O Λ) (tB S O) p k m 1 ⦄ := by
  have := hF.lin.1; have lq := hq.1; have := h.1; have := hF.count; have := usize_big
  have : 2 ^ m ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) hm
  unfold list.prover.value_at_one
  step as ⟨z, hz⟩
  let f (g i : ℕ) := fv S.gate_weights.val g * (pf k p (O (go S g 0)) (2 * i + 1) * pf k p (O (go S g 1)) (2 * i + 1))
  refine spec_mono (sum_loop _ fe (fun i => wn (from' a (k + 1)) m i * (pf k p Λ (2 * i + 1) + ∑ g ∈ range S.gate_weights.val.length, f g i))
    (fun _ => True) _ _ trivial ?_ (by loop_done list.prover.value_at_one_loop0.body)) fun r hr => ?_
  · intro i it it' y hi e _
    have hi : i.val < 2 ^ m := by simpa [lq] using hi
    loop_body list.prover.value_at_one_loop0.body e
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨v, hv⟩
    refine spec_bind (sum_loop _ fe (f · i.val) (fun _ => True) _ _ trivial ?_ (by loop_done list.prover.value_at_one_loop0_loop0.body))
      fun v' ⟨hv', _⟩ => ?_
    · intro g it it' y hg e _
      obtain ⟨g0, g1⟩ := h.2 g (by simpa using hg)
      obtain ⟨a1, a2⟩ := hF.ops _ g0; obtain ⟨b1, b2⟩ := hF.ops _ g1
      loop_body list.prover.value_at_one_loop0_loop0.body e
      step as ⟨a, ha⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
      have eu : u.val = go S g 0 := by rw [hu, ha]; rfl
      have ev : v.val = go S g 1 := by rw [hv, ha]; rfl
      step as ⟨c, hc⟩
      rw [← eu, ← hc] at a1 a2
      step as ⟨j1, e1⟩; step as ⟨j2, e2⟩; step as ⟨c0, hc0⟩; step as ⟨d, hd⟩
      rw [← ev, ← hd] at b1 b2
      step as ⟨j3, e3⟩; step as ⟨j4, e4⟩; step as ⟨d0, hd0⟩; step as ⟨y1, hy1⟩; step as ⟨y2, hy2⟩; step as ⟨y3, hy3⟩; step as ⟨y4, hy4⟩
      refine ⟨_, rfl, ?_⟩
      simp only [f, ← eu, ← ev, ← a2 _ (show 2 * i.val + 1 < _ by omega), ← b2 _ (show 2 * i.val + 1 < _ by omega), fv, hy4, hy3, hy2, hy1,
        hc0, hd0, e4, e3, e2, e1]
    step as ⟨g, hg⟩; step as ⟨y1, hy1⟩; step as ⟨y2, hy2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy2, hy1, hv', ← hq.2 _ hi, ← hF.lin.2 _ (by omega), hg, hv, h2, h1, vec_len_val]; rfl
  · rw [hr.1, hz, zero_add, rd_tabs, if_pos (by omega), Slice.len_val, Slice.length, lq]
    simp only [← ws_mul, ← ws_sum]
    rw [← ws_add, ws]
    exact sum_congr rfl fun i _ => by simp only [cut, f, one_ne_zero, if_false, if_true]; rw [add_comm (pf k p Λ _)]
theorem field_rounds_spec (h : Wired S n) (hR : Rounds (S.gate_weights.val.length + 1) (tA S O Λ) (tB S O) ν Inv) (hν : 6 + m = ν)
    (hm : ν ≤ 20) (c s) (h0 : Inv 6 c s) (hF : Folds F n O Λ 6 (fv c.point.val) m) : list.prover.field_rounds S F c s
      ⦃ F' c' s' => Inv ν c' s' ∧ Folds F' n O Λ ν (fv c'.point.val) 0 ⦄ := by
  have l0 := hR.length h0; have := h.1
  simp only [list.prover.field_rounds, global_simps]
  refine index_loop _ (fun k (z : list.prover.Folded × list.prover.Claim × vole.channel.Sender) => Inv k z.2.1 z.2.2 ∧
    Folds z.1 n O Λ k (fv z.2.1.point.val) (ν - k)) _ _ _ _ (by simp; omega) ⟨h0, by rwa [show ν - (6#usize).val = m by simp; omega]⟩ ?_ ?_
  · rintro k it it' ⟨F, c, s⟩ hk e ⟨h1, hF⟩
    obtain ⟨m, hm'⟩ : ∃ m, k.val + 1 + m = ν := ⟨ν - k.val - 1, by simp at hk; omega⟩
    rw [show ν - k.val = m + 1 by omega] at hF
    dsimp only at h1 hF
    have := hR.length h1; have := hF.lin.1; have := hF.count; have := F.linear.property
    loop_body list.prover.field_rounds_loop0.body e
    step as ⟨i, hi⟩; step as ⟨p, hp, lp⟩; step as ⟨q, lq, hq⟩; step as ⟨z0, e0⟩; step as ⟨z2, e2⟩
    have lp : p.val.length = m := by scalar_tac
    rw [lp] at lq hq; rw [hp, hi, fv_drop] at hq
    let w := from' (eqs (fv c.point.val)) (k.val + 1)
    have hq : Tab q.val m (wn w m) := ⟨lq, hq⟩
    refine spec_bind (index_loop _ (fun j (y : U128) => fe y = ∑ i ∈ range j, wn w m i * cut 0 (pf k (fv c.point.val) Λ) i)
      (fun z => z.1 = F ∧ fe z.2 = ws w m (cut 0 (pf k (fv c.point.val) Λ))) _ _ _ (by simp) e0 ?_ ?_) fun ⟨F1, a⟩ ⟨eF, ha⟩ => ?_
    · intro j it it' y hj e hy
      have hj : j.val < 2 ^ m := by simpa [lq] using hj
      loop_body list.prover.field_rounds_loop0_loop0.body e
      step*
      exact ⟨_, rfl, by rw [sum_range_succ, ← hy, ← hq.2 _ hj, cut, if_pos rfl, ← hF.lin.2 _ (by omega)]; simp only [fv, *]⟩
    · intro it it' y e hy
      loop_body list.prover.field_rounds_loop0_loop0.body e
      exact ⟨_, rfl, rfl, by simpa [lq, ws] using hy⟩
    obtain rfl : F = F1 := eF.symm
    let f (d g : ℕ) := fv S.gate_weights.val g *
      ws w m fun i => cut d (pf k (fv c.point.val) (O (go S g 0))) i * cut d (pf k (fv c.point.val) (O (go S g 1))) i
    refine spec_bind (index_loop _ (fun j (y : U128 × U128) => fe y.1 = fe a + ∑ g ∈ range j, f 0 g ∧ fe y.2 = ∑ g ∈ range j, f 2 g)
      (fun z => z.1 = F ∧ fe z.2.1 = fe a + ∑ g ∈ range S.gate_weights.val.length, f 0 g ∧
        fe z.2.2 = ∑ g ∈ range S.gate_weights.val.length, f 2 g) _ _ _ (by simp) ⟨by simp, e2⟩ ?_ ?_) fun ⟨F1, a', b'⟩ ⟨eF, ha', hb'⟩ => ?_
    · rintro g it it' ⟨y, y'⟩ hg e ⟨hy, hy'⟩
      obtain ⟨g0, g1⟩ := h.2 g (by simpa using hg)
      have a1 := hF.ops _ g0; have b1 := hF.ops _ g1
      loop_body list.prover.field_rounds_loop0_loop1.body e
      step as ⟨a, ha⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
      have eu : u.val = go S g 0 := by rw [hu, ha]; rfl
      have ev : v.val = go S g 1 := by rw [hv, ha]; rfl
      step as ⟨c1, hc⟩; step as ⟨d1, hd⟩
      rw [eu] at hc; rw [ev] at hd
      refine spec_bind (product_ends_spec (m := m) (f := pf k (fv c.point.val) (O (go S g 0))) (g := pf k (fv c.point.val) (O (go S g 1))) _ _ _
        (by rw [deref_val, hc]; exact a1) (by rw [deref_val, hd]; exact b1) (w := w) (by rwa [deref_val])) fun ⟨x0, x2⟩ ⟨k0, k2⟩ => ?_
      step as ⟨y1, hy1⟩; step as ⟨y2, hy2⟩; step as ⟨y3, hy3⟩; step as ⟨y4, hy4⟩; step as ⟨y5, hy5⟩; step as ⟨y6, hy6⟩
      exact ⟨_, rfl, by rw [sum_range_succ, ← add_assoc, ← hy, hy3, hy2, hy1, k0]; rfl, by rw [sum_range_succ, ← hy', hy6, hy5, hy4, k2]; rfl⟩
    · rintro it it' ⟨y, y'⟩ e hy
      loop_body list.prover.field_rounds_loop0_loop1.body e
      exact ⟨_, rfl, rfl, by simpa using hy⟩
    obtain rfl : F = F1 := eF.symm
    step as ⟨r, hr⟩; step as ⟨b, hb⟩
    have : (if b = true then list.prover.value_at_one S F q.deref else field.gf128.Gf128.zero) ⦃ y => fv c.point.val k = 0 →
        fe y = rd (eqs (fv c.point.val)) (S.gate_weights.val.length + 1) (tA S O Λ) (tB S O) (fv c.point.val) k m 1 ⦄ := by
      split_ifs with z
      · exact spec_mono (value_at_one_spec h hF (by omega) _ (by rwa [deref_val])) fun _ h _ => h
      · exact spec_mono zero_spec fun _ _ h => absurd (by rw [hb, hr]; exact decide_eq_true h) z
    refine spec_bind this fun o ho => spec_bind (hR.round k c s _ m hm' h1 ?_ ho ?_) fun ⟨t, c', s'⟩ ⟨k1, k2⟩ => ?_
    · rw [rd_tabs, if_pos (by omega), add_comm]; exact ha'.trans (congrArg₂ _ ha rfl)
    · rw [rd_tabs, if_neg (by omega), add_zero]; exact hb'
    have k1 : fv c'.point.val = update (fv c.point.val) k (fe t) := by rw [← fv_set (by omega)]; exact congrArg fv k1
    refine spec_bind (tab_fold hF.lin t) fun l hl => spec_bind (write_loop (·.val) _ (fun o (a : alloc.vec.Vec U128) =>
      Tab a.val m (pf (k.val + 1) (update (fv c.point.val) k (fe t)) (O o))) _ F.operands (by simp) ?_
      (by loop_done list.prover.field_rounds_loop0_loop2.body)) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, k2, ?_⟩
    · intro o it it' y ho e ly ey
      loop_body list.prover.field_rounds_loop0_loop2.body e
      step as ⟨u, back, hu, hback⟩
      refine spec_bind (tab_fold (by rw [hu, ey]; exact hF.ops o (by simpa [hF.count] using ho)) t) fun u' hu' =>
        (spec_ok _).2 ⟨_, _, rfl, hback _, hu'⟩
    · rw [show ν - (k.val + 1) = m by omega, k1]
      exact ⟨r1.trans hF.count, fun o ho => r2 o (by simpa [hF.count] using ho), hl⟩
  · rintro it it' ⟨F, c, s⟩ e h
    loop_body list.prover.field_rounds_loop0.body e
    exact ⟨_, rfl, by simpa [l0] using h⟩
end VrfRefine.Rotatable
