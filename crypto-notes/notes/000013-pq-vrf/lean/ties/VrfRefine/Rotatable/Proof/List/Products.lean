import VrfRefine.Rotatable.Proof.List.Summand
import VrfRefine.Rotatable.Proof.List.Grid
/-! # The summand on the grid -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

instance : Inhabited list.bitslice.Planes := ⟨⟨default, default⟩⟩
theorem slopes_spec (a b o : Slice Blk) (ha : o.val.length ≤ a.val.length) (hb : o.val.length ≤ b.val.length) : list.prover.slopes a b o
    ⦃ r => r.val.length = o.val.length ∧ ∀ i < o.val.length, ∀ k, bk r.val[i]! k = bk a.val[i]! k + bk b.val[i]! k ⦄ := by
  unfold list.prover.slopes
  step as ⟨a', ea, la⟩; step as ⟨b', eb, lb⟩
  refine spec_mono (write_loop (·.val) _ (fun i (y : Blk) => ∀ k, bk y k = bk a.val[i]! k + bk b.val[i]! k) _ o (by simp) ?_
    (by loop_done list.prover.slopes_loop.body)) fun r h => by simpa using h
  intro i it it' y hi e ly _
  loop_body list.prover.slopes_loop.body e
  step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩; step as ⟨y', hy⟩
  exact ⟨_, _, rfl, hy, fun k => by rw [hw, hu, hv, ea, eb, slice_at' _ (by omega), slice_at' _ (by omega), zero_add]⟩
variable {S : list.prover.Summand} {n : ℕ}
/-- The operands of the gates are among the first n. -/
def Wired (S : list.prover.Summand) (n : ℕ) : Prop := S.gate_operands.val.length = S.gate_weights.val.length ∧
  ∀ g < S.gate_weights.val.length, go S g 0 < n ∧ go S g 1 < n
theorem multiply_spec (h : Wired S n) (x o : Slice Blk) (hx : n ≤ x.val.length) (ho : o.val.length = S.gate_weights.val.length) :
    list.prover.Summand.multiply S x o ⦃ r => r.val.length = o.val.length ∧
      ∀ g < o.val.length, ∀ k, bk r.val[g]! k = bk x.val[go S g 0]! k * bk x.val[go S g 1]! k ⦄ := by
  refine spec_mono (write_loop (·.val) _ (fun g (y : Blk) => ∀ k, bk y k = bk x.val[go S g 0]! k * bk x.val[go S g 1]! k) _ o (by simp) ?_
    (by loop_done list.prover.Summand.multiply_loop.body)) fun r h => by simpa using h
  intro i it it' y hi e ly _
  have hi : i.val < o.val.length := by simpa using hi
  obtain ⟨g0, g1⟩ := h.2 i (ho ▸ hi)
  have := h.1
  loop_body list.prover.Summand.multiply_loop.body e
  step as ⟨a, ha⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
  have eu : u.val = go S i 0 := by rw [hu, ha]; rfl
  have ev : v.val = go S i 1 := by rw [hv, ha]; rfl
  step as ⟨p, hp⟩; step as ⟨q, hq⟩; step as ⟨w, hw⟩; step as ⟨y', hy⟩
  exact ⟨_, _, rfl, hy, fun k => by rw [hw, hp, hq, eu, ev]⟩
/-- The weighted products at the point y of the grid, on row r, from all operands at each of 2^k corners. -/
def prods (S : list.prover.Summand) (w : List U128) (n k : ℕ) (x : List Blk) (y r : ℕ) : K := ∑ g ∈ range w.length, fv w g *
  (gr k y (fun c => bk x[c * n + go S g 0]! r) 0 * gr k y (fun c => bk x[c * n + go S g 1]! r) 0)
theorem prods_top (h : Wired S n) {w} (lw : w.length = S.gate_weights.val.length) {k y : ℕ} (hy : y < 3 ^ k) {d : ℕ} (hd : d < 3)
    {x x' : List Blk} (hx : ∀ i < 2 ^ k * n, ∀ r, bk x'[i]! r = cut d (fun b => bk x[2 ^ k * n * b + i]! r) 0) (r : ℕ) :
    prods S w n k x' y r = prods S w n (k + 1) x (y + 3 ^ k * d) r := by
  have key (o) (ho : o < n) : gr k y (fun c => bk x'[c * n + o]! r) 0 = gr (k + 1) (y + 3 ^ k * d) (fun c => bk x[c * n + o]! r) 0 := by
    have (b : ℕ) : gr k y (fun c => bk x[c * n + o]! r) b = gr k y (fun c => bk x[2 ^ k * n * b + (c * n + o)]! r) 0 :=
      gr_congr fun c _ => by congr 2; ring
    rw [gr_top hy hd, gr_congr (j := 0) (g := fun c => cut d (fun b => bk x[2 ^ k * n * b + (c * n + o)]! r) 0) fun c hc => by
      simpa using hx _ (by nlinarith) r]
    unfold cut; split_ifs
    exacts [(this _).symm, (this _).symm, by rw [gr_add, this (2 * 0), this (2 * 0 + 1)]]
  exact sum_congr rfl fun g hg => by rw [key _ (h.2 g (lw ▸ mem_range.1 hg)).1, key _ (h.2 g (lw ▸ mem_range.1 hg)).2]
theorem products_spec (h : Wired S n) {C w} (hC : Ready C w) (lw : w.length = S.gate_weights.val.length) (hw : w.length ≤ 2 ^ 30) (k : ℕ) :
    ∀ T (o x sp : Slice Blk) (s : Slice list.bitslice.Planes), o.val.length = w.length → x.val.length = 2 ^ k * n →
      2 ^ k * n ≤ sp.val.length → s.val.length = 3 ^ k → list.prover.Summand.products S C T o x sp s ⦃ _ o' sp' s' =>
        o'.val.length = o.val.length ∧ sp'.val.length = sp.val.length ∧ s'.val.length = s.val.length ∧
        ∀ y < 3 ^ k, ∀ r, pv s'.val[y]! r = pv s.val[y]! r + prods S w n k x.val y r ⦄ := by
  induction k with
  | zero =>
    intro T o x sp s lo lx _ ls
    rw [list.prover.Summand.products]
    simp only [show s.len = 1#usize by scalar_tac, if_true]
    step with multiply_spec h as ⟨o', lo', ho⟩; step as ⟨p, back, hp, hb⟩; step as ⟨T', p', hp'⟩
    refine ⟨lo', by simp [hb], fun y hy r => ?_⟩
    obtain rfl : y = 0 := by simpa using hy
    rw [hb, set_at (by simp [ls]), if_pos (by simp), hp', hp]
    exact congrArg₂ _ rfl (sum_congr rfl fun g hg => by rw [ho g (lo ▸ mem_range.1 hg)]; simp [gr])
  | succ k ih =>
    intro T o x sp s lo lx lsp ls
    rw [pow_succ, Nat.mul_right_comm] at lx lsp; rw [pow_succ] at ls
    have : 0 < 3 ^ k := by positivity
    have := s.property
    rw [list.prover.Summand.products]
    simp only [show s.len ≠ 1#usize by scalar_tac, if_false]
    step as ⟨hf, e1⟩; step as ⟨th, e2⟩
    have e1 : hf.val = 2 ^ k * n := by scalar_tac
    have e2 : th.val = 3 ^ k := by scalar_tac
    step as ⟨x0, h0, l0⟩; step as ⟨x1, h1, l1⟩; step as ⟨a, sp1, back, la, lsp1, _, _, hback⟩
    simp only [Slice.length] at l0 l1 la lsp1 hback
    have : x0.val.length = hf.val ∧ x1.val.length = hf.val ∧ a.val.length = hf.val := by omega
    step with slopes_spec as ⟨x2, l2, h2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
    step as ⟨s0, b0, g0, m0, k0⟩
    simp only [Slice.length] at m0
    refine spec_bind (ih T o x0 sp1 s0 lo (by omega) (by omega) (by omega)) fun ⟨T1, o1, sp2, s1⟩ ⟨p1, q1, r1, t1⟩ => ?_
    step as ⟨s2, b1, g1, m1, k1⟩
    · simp [k0]; omega
    simp only [Slice.length] at m1
    refine spec_bind (ih T1 o1 x1 sp2 s2 (by omega) (by omega) (by omega) (by omega))
      fun ⟨T2, o2, sp3, s3⟩ ⟨p2, q2, r2, t2⟩ => ?_
    step as ⟨s4, b2, g2, m2, k2⟩
    · simp [k0, k1]; omega
    simp only [Slice.length] at m2
    refine spec_bind (ih T2 o2 x2 sp3 s4 (by omega) (by omega) (by omega) (by omega))
      fun ⟨T3, o3, sp4, s5⟩ ⟨p3, q3, r3, t3⟩ => (spec_ok _).2 ⟨by omega, (hback x2 sp4 (by omega) (by omega)).2, by simp [k0, k1, k2],
        fun y hy r => ?_⟩
    have a0 (y) := prods_top h lw (y := y) (d := 0) (x := x.val) (x' := x0.val) (k := k) (hd := by omega) (r := r)
      (hx := fun i hi r => by rw [h0, slice_at' _ (by omega)]; simp [cut])
    have a1 (y) := prods_top h lw (y := y) (d := 1) (x := x.val) (x' := x1.val) (k := k) (hd := by omega) (r := r)
      (hx := fun i hi r => by rw [h1, drop_at, e1]; simp [cut])
    have a2 (y) := prods_top h lw (y := y) (d := 2) (x := x.val) (x' := x2.val) (k := k) (hd := by omega) (r := r)
      (hx := fun i hi r => by rw [h2 i (by omega), h0, h1, slice_at' _ (by omega), drop_at, e1]; simp [cut])
    have n1 : s1.val.length = 3 ^ k := by omega
    have n3 : s3.val.length = 3 ^ k := by omega
    have n5 : s5.val.length = 3 ^ k := by omega
    simp only [k0, k1, k2, Slice.setSlice!_val, e2, e3, e4, e5] at g0 g1 g2 ⊢
    by_cases c : y < 3 ^ k
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), List.getElem!_setSlice!_prefix _ _ _ _ c,
        List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, t1 y c, a0 y c, g0, slice_at' _ (by omega)]; simp
    by_cases c' : y < 2 * 3 ^ k
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      rw [List.getElem!_setSlice!_prefix _ _ _ _ c', List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), Nat.add_sub_cancel_left,
        t2 y (by omega), a1 y (by omega), g1, slice_at' _ c', List.getElem!_setSlice!_suffix _ _ _ _ (by omega), mul_one, Nat.add_comm y]
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c')
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), Nat.add_sub_cancel_left, t3 y (by omega), a2 y (by omega), g2,
        slice_at' _ (by omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega),
        Nat.mul_comm (3 ^ k), Nat.add_comm y]
theorem grid_index_spec (c : Usize) : list.prover.grid_index c ⦃ r => r.val = gi 6 c.val ⦄ := by
  simp only [list.prover.grid_index, global_simps]
  refine index_loop _ (fun k (r : Usize) => r.val = gi k (c.val / 2 ^ (6 - k))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < 6 := by simpa using hi
    have := (gi_lt i.val (c.val / 2 ^ (6 - i.val))).trans_le (Nat.pow_le_pow_right (by omega) hi.le)
    loop_body list.prover.grid_index_loop.body e
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨d, hd⟩; step as ⟨f, hf⟩
    · cases System.Platform.numBits_eq <;> scalar_tac
    have : (f &&& 1#usize).val = c.val / 2 ^ (6 - (i.val + 1)) % 2 := by
      rw [UScalar.val_and, hf, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]; congr 3; omega
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, ha, this, gi, h, Nat.div_div_eq_div_mul, ← pow_succ, Nat.add_comm]; congr 5; omega
  · intro it it' r e h
    loop_body list.prover.grid_index_loop.body e
    exact ⟨_, rfl, by simpa using h⟩
end VrfRefine.Rotatable
