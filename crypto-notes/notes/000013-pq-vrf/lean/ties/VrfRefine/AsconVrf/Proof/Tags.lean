import VrfRefine.AsconVrf.Proof.Params
import VrfRefine.Vole.Sums
/-! # Tags of the witness -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf bit_xor bit_of_lt)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire)
open VrfRefine.Primitives (el)
open VrfRefine.Vole
open Gadget Shape
open lean lean.vole ascon.statement
variable {s : Size} {p : lean.params.Params}

/-- Bit n of a witness string. -/
def wbit (w : WitnessBits) (n : ℕ) : F2 := bit w.val[n / 128]!.val (n % 128)
theorem wire_num (x : Bits Wit) (k : Wit) : wire x k.num = x k := by
  rcases k with k | k
  · exact dif_pos k.2
  · have := k.2
    rw [Vrf.Symmetric.AsconVrf.Wit.num, wire, dif_neg (by omega), dif_pos (by omega)]; simp
theorem num_lt (k : Wit) : k.num < 840 := by rcases k with k | k <;> have := k.2 <;> simp only [Vrf.Symmetric.AsconVrf.Wit.num] <;> omega
theorem add_to_planes_spec (a : Array WitnessBits 128#usize) (w : WitnessBits) (c : U128) : add_to_planes a w c ⦃ r =>
    ∀ j < 128, ∀ n < 896, wbit r.val[j]! n = wbit a.val[j]! n + bit c.val j * wbit w n ⦄ := by
  unfold add_to_planes add_to_planes_loop
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => ∀ j < 128, ∀ n < 896,
    wbit x.1.val[j]! n + bit x.2.val j * wbit w n = wbit a.val[j]! n + bit c.val j * wbit w n) _ _ _ ?_ fun _ _ _ _ => by dsimp only
  rintro ⟨r, x⟩ h
  dsimp only at h ⊢
  unfold add_to_planes_loop.body
  split
  · have z : x.val ≠ 0 := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step as ⟨t, ht⟩
    obtain ⟨t1, t2, t3⟩ := lowest z (n := 128) x.hBounds
    rw [← ht] at t1 t2 t3
    have t5 : (UScalar.cast .Usize t).val = t.val := by simp
    step as ⟨y, back, hy, hb⟩
    step as ⟨y', hy'⟩
    step as ⟨z, hz⟩
    have lt : (x &&& z).val < x.val := by rw [UScalar.val_and]; have := @Nat.and_le_right x.val z.val; omega
    refine ⟨fun j hj n hn => ?_, lt⟩
    rw [← h j hj n hn, UScalar.val_and, hz, clear_lowest t2 t3, hb]
    by_cases e : j = t.val
    · have : (r.set (UScalar.cast .Usize t) y').val[j]! = y' := by rw [e, ← t5]; simp_lists
      rw [this, if_pos e, e, bit, if_pos t2, wbit, hy' _ (by omega), UScalar.val_xor, bit_xor, hy, ← getElem!_pos, t5]
      simp [wbit]
    · have : (r.set (UScalar.cast .Usize t) y').val[j]! = r.val[j]! := by simp_lists
      rw [this, if_neg e]
  · have z : x.val = 0 := by scalar_tac
    simpa [z] using h
theorem planes_spec (v : Vole) (l : alloc.vec.Vec U128) (h : v.rows.val.length = l.val.length) :
    Vole.witness_tags_loop0 ⟨0#usize, l.len⟩ v l (Array.repeat 128#usize WitnessBits.ZERO) ⦃ r => ∀ j < 128, ∀ n < 896,
      wbit r.val[j]! n = ∑ i ∈ Finset.range l.val.length, bit l.val[i]!.val j * wbit v.rows.val[i]!.witness n ⦄ := by
  unfold Vole.witness_tags_loop0
  refine index_loop _ (fun k (r : Array WitnessBits 128#usize) => ∀ j < 128, ∀ n < 896,
    wbit r.val[j]! n = ∑ i ∈ Finset.range k, bit l.val[i]!.val j * wbit v.rows.val[i]!.witness n) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro j hj n hn
    rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate, wbit, wit_zero n hn]
    simp [wire]
  · intro i it it' r hi e hr
    unfold Vole.witness_tags_loop0.body
    simp only [e, bind_tc_ok]
    step with vget as ⟨x, hx⟩
    step with vget as ⟨y, hy⟩
    step with add_to_planes_spec as ⟨t, ht⟩
    exact ⟨_, rfl, fun j hj n hn => by rw [ht j hj n hn, hr j hj n hn, Finset.sum_range_succ, hx, hy]⟩
  · intro it it' r e hr
    unfold Vole.witness_tags_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem columns_spec (a : Array WitnessBits 128#usize) (b : Usize) (hb : b.val = 7) (v : alloc.vec.Vec U128) (hv : v.val = []) :
    Vole.witness_tags_loop1 ⟨0#usize, b⟩ a v ⦃ r => r.val.length = 896 ∧ ∀ n < 896, ∀ j < 128, bit r.val[n]!.val j = wbit a.val[j]! n ⦄ := by
  have := usize_big
  unfold Vole.witness_tags_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U128) => r.val.length = 128 * k ∧
    ∀ n < 128 * k, ∀ j < 128, bit r.val[n]!.val j = wbit a.val[j]! n) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro w it it' r hw e ⟨h1, h2⟩
    unfold Vole.witness_tags_loop1.body
    simp only [e, bind_tc_ok]
    have one : Vole.witness_tags_loop1_loop0 ⟨0#usize, 128#usize⟩ a w (Array.repeat 128#usize 0#u128) ⦃ x =>
        ∀ j < 128, x.val[j]! = a.val[j]!.val[w.val]! ⦄ := by
      unfold Vole.witness_tags_loop1_loop0
      refine spec_mono (fill_loop _ (fun j (y : U128) => y = a.val[j]!.val[w.val]!) _ _ _ (by simp) (by simp) ?_ ?_)
        fun x hx j hj => hx.1 j (by simp) hj
      · intro i it it' x _ hi e _ _
        unfold Vole.witness_tags_loop1_loop0.body
        simp only [e, bind_tc_ok]
        step with aget as ⟨y, hy⟩
        step with aget as ⟨z, hz⟩
        step as ⟨t, ht⟩
        rw [ht, hz, hy]
      · intro it it' x e
        unfold Vole.witness_tags_loop1_loop0.body
        simp [e]
    step with one as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have two : Vole.witness_tags_loop1_loop1 ⟨0#usize, 128#usize⟩ r y ⦃ t => t.val.length = r.val.length + 128 ∧
        (∀ j < r.val.length, t.val[j]! = r.val[j]!) ∧ ∀ j < 128, t.val[r.val.length + j]! = y.val[j]! ⦄ := by
      unfold Vole.witness_tags_loop1_loop1
      refine append_loop _ (fun j (z : U128) => z = y.val[j]!) _ _ (by scalar_tac) ?_ ?_
      · intro i it it' x hi e hx
        unfold Vole.witness_tags_loop1_loop1.body
        simp only [e, bind_tc_ok]
        step with aget as ⟨z, hz⟩
        step as ⟨z', hz'⟩
        step as ⟨t, ht⟩
        exact ⟨_, _, hz'.trans hz, rfl, ht⟩
      · intro it it' x e
        unfold Vole.witness_tags_loop1_loop1.body
        simp [e]
    step with two as ⟨t, t1, t2, t3⟩
    refine ⟨_, rfl, by omega, fun n hn j hj => ?_⟩
    by_cases c : n < 128 * w.val
    · rw [t2 n (by omega), h2 n c j hj]
    · rw [show n = r.val.length + n % 128 by omega, t3 _ (by omega), hy _ (by omega) j hj, hx j hj, wbit]
      congr 3 <;> omega
  · rintro it it' r e ⟨h1, h2⟩
    unfold Vole.witness_tags_loop1.body
    simp only [e, bind_tc_ok]
    rw [hb] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
@[step] theorem witness_tags_spec (hp : size p = s) (v : Vole) {r} (h : RowsIs s v.rows.val r) :
    v.witness_tags p ⦃ l => PointIs l.val fun k => s.G.lift fun q => (r q.1).1 k ⦄ := by
  unfold Vole.witness_tags
  step as ⟨l, l1, l2⟩
  step with planes_spec v l (h.1.trans l1.symm) as ⟨a, ha⟩
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  step as ⟨n', hn'⟩
  step with columns_spec a n' hn' _ (with_capacity_val m) as ⟨t, t1, t2⟩
  step as ⟨u, hu⟩
  have e : WitnessBits.LEN.val = 840 := by unfold WitnessBits.LEN; rfl
  rw [e] at hu
  refine ⟨by simp [hu, t1], fun k => ?_⟩
  have hk := num_lt k
  have e1 : u.val[k.num]! = t.val[k.num]! := by rw [hu]; simp_lists
  have e2 : blk t.val[k.num]! = ∑ i ∈ Finset.range s.b, wbit v.rows.val[i]!.witness k.num • blk l.val[i]! := by
    funext j
    rw [blk, t2 _ (by omega) j j.2, ha j j.2 _ (by omega), l1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, el_of_blk e2, ← sum_chal s]
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (l2 _).symm
  rw [← wire_num (r q.1).1, ← (h.2 q.1).1 _ (by omega)]; rfl
end VrfRefine.AsconVrf
