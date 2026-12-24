import VrfRefine.Rotatable.Proof.List.Bitslice
/-! # Planes, and the value of a combination -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

def xp (j : ℕ) : K := Gf.ofWord 2 ^ j
theorem fe_bits (x : U128) : fe x = ∑ j ∈ range 128, bt x.val j * xp j := by
  have h : (poly x.val).degree < 128 := degree_poly_lt x.hBounds
  rw [fe_eq, ← Gf.ev_poly, Gf.ev, Polynomial.aeval_eq_sum_range' (n := 128)]
  · exact sum_congr rfl fun j _ => by rw [coeff_poly, Algebra.smul_def, bt_eq]; rfl
  · by_cases z : poly x.val = 0
    · simp [z]
    · exact (Polynomial.natDegree_lt_iff_degree_lt z).2 h
/-- The element of row r, and the row at a place of a block in the sumcheck's order. -/
def pv (P : list.bitslice.Planes) (r : ℕ) : K := ∑ j ∈ range 64, (bk P.low.val[j]! r * xp j + bk P.high.val[j]! r * xp (64 + j))
def rr (p : ℕ) : ℕ := 128 * (p % 4) + p / 4
theorem rr_done {p i : ℕ} (hp : p < 512) (c : rr p % 64 < i + 1) : rr p % 64 < i ∨ rr p % 64 = i ∧ rr p / 64 < 8 := by
  unfold rr at *; omega
theorem rr_other {p i w : ℕ} (hp : p < 512) (c : rr p % 64 < i ∨ rr p % 64 = i ∧ rr p / 64 < w + 1)
    (n : p ≠ 4 * (64 * (w % 2) + i) + w / 2) : rr p % 64 < i ∨ rr p % 64 = i ∧ rr p / 64 < w := by
  unfold rr at *; omega
@[step] theorem planes_zero_spec : list.bitslice.Planes.zero ⦃ P => ∀ r, pv P r = 0 ⦄ := by
  unfold list.bitslice.Planes.zero
  step as ⟨a, _, ha⟩; step as ⟨b, _, hb⟩
  intro r
  exact sum_eq_zero fun j hj => by
    simp only [Array.repeat_val, replicate_at (n := (64#usize).val) (mem_range.1 hj), ha trivial, hb trivial, zero_mul, add_zero]
@[step] theorem into_elements_spec (P : list.bitslice.Planes) :
    list.bitslice.Planes.into_elements P ⦃ v => ∀ p < 512, fv v.val p = pv P (rr p) ⦄ := by
  unfold list.bitslice.Planes.into_elements
  step as ⟨lo, hlo⟩; step as ⟨hi, hhi⟩; step as ⟨z, _⟩
  refine index_loop _ (fun k (v : Array U128 512#usize) => ∀ p < 512, rr p % 64 < k → fv v.val p = pv P (rr p))
    _ _ _ _ (by simp) (fun _ _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · intro i it it' v hi' e h
    have hi' : i.val < 64 := by simpa using hi'
    loop_body list.bitslice.Planes.into_elements_loop.body e
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    have : list.bitslice.scatter v i a b ⦃ v => ∀ p < 512, rr p % 64 < i.val + 1 → fv v.val p = pv P (rr p) ⦄ := by
      simp only [list.bitslice.scatter, arch.block.Block.words, bind_tc_ok]
      refine index_loop _ (fun k (v : Array U128 512#usize) => ∀ p < 512, rr p % 64 < i.val ∨ rr p % 64 = i.val ∧ rr p / 64 < k →
        fv v.val p = pv P (rr p)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
      · intro w it it' v hw e h
        have hw : w.val < 8 := by simpa using hw
        loop_body list.bitslice.scatter_loop.body e
        step as ⟨q, hq⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨j, hj⟩; step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨s, hs⟩
        step as ⟨g, hg⟩; step as ⟨i9, h9⟩; step as ⟨n, hn⟩; step as ⟨v', hv⟩
        refine ⟨_, rfl, fun p hp c => ?_⟩
        rw [hv, fv_set (by simp; omega)]
        by_cases c' : p = n.val
        · have : rr p = 64 * w.val + i.val := by unfold rr; omega
          have hx' : x.val < 2 ^ 64 := x.hBounds
          have hy' : y.val < 2 ^ 64 := y.hBounds
          have gv : g.val = 2 ^ 64 * y.val + x.val := by
            rw [hg, Scalar.or_high (k := 64) (v := y.val) (by simpa using hx')]
            · simp; ring
            · rw [hs, Nat.shiftLeft_eq]; simp [U128.size, U128.numBits]; omega
          rw [c', update_self, ← c', this, fe_bits, show range 128 = range (64 + 64) from rfl, sum_range_add, ← sum_add_distrib]
          refine sum_congr rfl fun c hc => ?_
          have hc := mem_range.1 hc
          simp only [bt, bk, gv, Nat.testBit_two_pow_mul_add _ hx', if_pos hc, show ¬ 64 + c < 64 by omega, if_false,
            Nat.add_sub_cancel_left, show (64 * w.val + i.val) / 64 = w.val by omega, show (64 * w.val + i.val) % 64 = i.val by omega,
            ← hlo _ hw _ hi' _ hc, ← hhi _ hw _ hi' _ hc]
          simp only [tb, ← ha, ← hb, ← hx, ← hy]
        · rw [update_of_ne c']; exact h p hp (rr_other hp c (by omega))
      · intro it it' v e h
        loop_body list.bitslice.scatter_loop.body e
        exact ⟨_, rfl, fun p hp c => h p hp (rr_done hp c)⟩
    step with this as ⟨v', hv⟩
    exact ⟨_, rfl, hv⟩
  · intro it it' v e h
    loop_body list.bitslice.Planes.into_elements_loop.body e
    exact ⟨_, rfl, fun p hp => h p hp (by simp; omega)⟩
/-- The weighted sum of wires on row r. -/
def comb (w : List U128) (x : List Blk) (r : ℕ) : K := ∑ i ∈ range w.length, fv w i * bk x[i]! r
theorem batch_sum {S : Picks} {T x b} (hT : ∀ t < 4, ∀ m < 64, ∀ r, bk (entry T t m) r = subset x (24 * b + 6 * t) 6 m r) {w : List U128}
    {p q : ℕ} (hS : ∀ t < 4, ∀ u < 6, (pick S p t).testBit u = w[24 * b + 6 * t + u]!.val.testBit q) (r : ℕ) :
    ∑ t ∈ range 4, bk (entry T t (pick S p t % 64)) r = ∑ i ∈ range 24, bt w[24 * b + i]!.val q * bk x[24 * b + i]! r := by
  rw [show 24 = 6 * 4 from rfl, sum_range_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [hT t (mem_range.1 ht) _ (by omega)]
  refine sum_congr rfl fun u hu => ?_
  rw [bt, show 64 = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow, hS t (mem_range.1 ht) u (mem_range.1 hu),
    show 6 * 4 * b + (u + 6 * t) = 24 * b + 6 * t + u by omega]
  simp [bt, mem_range.1 hu]
@[step] theorem accumulate_spec {w} (c : list.bitslice.Combination) (T) (x : Slice Blk) (P) (h : Ready c w) (hw : w.length ≤ 2 ^ 30) :
    list.bitslice.Combination.accumulate c T x P ⦃ _ P' => ∀ r, pv P' r = pv P r + comb w x.val r ⦄ := by
  have := consts
  have := usize_big
  obtain ⟨hl, h⟩ := h
  refine index_loop _ (fun k (s : list.bitslice.Tables × list.bitslice.Planes) => ∀ r,
    pv s.2 r = pv P r + ∑ i ∈ range (24 * k), fv w i * bk x.val[i]! r) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro b it it' ⟨T, Q⟩ hb e hQ
    have hb : b.val < (w.length + 23) / 24 := by simpa [hl] using hb
    loop_body list.bitslice.Combination.accumulate_loop.body e
    step as ⟨i, hi⟩; step with fill_spec' as ⟨T', hT⟩; step as ⟨a, ha⟩; step as ⟨a1, h1⟩; step with add_to_spec as ⟨lo, hlo⟩
    step as ⟨a', ha'⟩; step as ⟨a4, h4⟩; step with add_to_spec as ⟨hi', hhi⟩
    rw [show i.val = 24 * b.val by simp [hi]] at hT
    refine ⟨_, rfl, fun r => ?_⟩
    have := hQ r
    rw [Nat.mul_succ, sum_range_add, ← add_assoc, ← this, pv, pv]
    simp only [fv, fe_bits, show range 128 = range (64 + 64) from rfl, sum_range_add, add_mul, sum_mul, sum_add_distrib]
    rw [sum_comm (s := range 24), sum_comm (s := range 24), add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_range.1 hp
    rw [hlo p hp, hhi p hp, batch_sum hT (w := w) (q := p) (by simpa [h1, ha] using h _ hb 0 (by omega) p hp),
      batch_sum hT (w := w) (q := 64 + p) (by simpa [h4, ha'] using h _ hb 1 (by omega) p hp)]
    simp only [add_mul, sum_mul, mul_right_comm]
  · rintro it it' ⟨T, Q⟩ e hQ
    loop_body list.bitslice.Combination.accumulate_loop.body e
    refine ⟨_, rfl, fun r => ?_⟩
    rw [hQ r, comb]; congr 1
    refine (sum_subset (range_subset_range.2 (by simp [hl]; omega)) fun i _ hi => ?_).symm
    rw [fv_ge (by simpa using hi), zero_mul]
@[step] theorem evaluate_spec {w} (c : list.bitslice.Combination) (T) (x : Slice Blk) (h : Ready c w) (hw : w.length ≤ 2 ^ 30) :
    list.bitslice.Combination.evaluate c T x ⦃ v _ => ∀ p < 512, fv v.val p = comb w x.val (rr p) ⦄ := by
  unfold list.bitslice.Combination.evaluate
  step as ⟨P, hP⟩; step as ⟨T', P', h'⟩; step as ⟨v, hv⟩
  intro p hp
  rw [hv p hp, h', hP, zero_add]
@[step] theorem tables_new_spec : list.bitslice.Tables.new ⦃ _ => True ⦄ := by
  unfold list.bitslice.Tables.new; step*
end VrfRefine.Rotatable
