import VrfRefine.LatticeVrf.Proof.SampleWeight
import VrfRefine.LatticeVrf.Proof.Pack
/-! # Draws from a stream -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
variable [X : Ext] {g : Oracle} (V : Views X g)
/-- The stream has given t tries and `held` more, which the block holds. -/
def Held (f : cat1.Stream) (size t : ℕ) (s : X.Stream) (left : ℕ) (block : Array U8 176#usize) (held place : ℕ) : Prop :=
  V.At s f (size * t + size * held) ∧ held ≤ left ∧ place + size * held ≤ 168 ∧ Ahead f (size * t) (bytes block.val) place (size * held)
theorem uniform_loop_spec (f) (m : I64) (b rank size : Usize) (M : ℕ) (hm : m.val = M) (hb : b.val = bits M) (b0 : 0 < b.val) (hb' : b.val ≤ 48)
    (hs : size.val = (b.val + 7) / 8) (hr : rank.val ≤ 648) (s e filled left block held place t)
    (h : Held V f size.val t s left.val block held.val place.val)
    (ht : t + left.val = (2 ^ 21 - 0) / size.val) (hk : Kept f 0 M (↑) rank.val t filled.val e.val) :
    sample.uniform_loop s m b rank size e filled left block held place ⦃ e _ => e.val.length = rank.val ∧
      ∀ k < 256 * rank.val, co e.val k = uniform f 0 M k ⦄ := by
  unfold sample.uniform_loop
  refine loop.spec_decr_nat (fun x => x.2.2.2.1.val) (fun x => ∃ t,
    Held V f size.val t x.1 x.2.2.2.1.val x.2.2.2.2.1 x.2.2.2.2.2.1.val x.2.2.2.2.2.2.val ∧
    t + x.2.2.2.1.val = (2 ^ 21 - 0) / size.val ∧ Kept f 0 M (↑) rank.val t x.2.2.1.val x.2.1.val) _ _ _ ?_ ⟨t, h, ht, hk⟩
  clear h ht hk
  rintro ⟨s, e, filled, left, block, held, place⟩ ⟨t, h, ht, hk⟩
  dsimp only at h ht hk ⊢
  unfold sample.uniform_loop.body
  simp only [ring.DEGREE, hash.Stream.fill, sample.BLOCK_BYTES]
  step as ⟨n, hn⟩
  have fin (c : ¬ filled.val < 256 * rank.val ∨ (2 ^ 21 - 0) / size.val ≤ t) : e.val.length = rank.val ∧
      ∀ k < 256 * rank.val, co e.val k = uniform f 0 M k :=
    ⟨hk.1, fun k h => by rw [hk.done (hb ▸ hs) c k h, Int.toNat_of_nonneg (uniform_nonneg ..)]⟩
  split
  swap
  · exact (WP.spec_ok _).2 <| fin (.inl (by scalar_tac))
  split
  swap
  · exact (WP.spec_ok _).2 <| fin (.inr (by scalar_tac))
  have ht' : t < (2 ^ 21 - 0) / size.val := by scalar_tac
  refine WP.spec_bind (Pₘ := fun x => 0 < x.2.2.1.val ∧ Held V f size.val t x.1 left.val x.2.1 x.2.2.1.val x.2.2.2.val) ?_ ?_
  · split
    swap
    · exact (WP.spec_ok _).2 ⟨by scalar_tac, h⟩
    step as ⟨most, hmost⟩
    have : 0 < 168 / size.val := Nat.div_pos (by omega) (by omega)
    refine WP.spec_bind (Pₘ := fun x => 0 < x.val ∧ x.val ≤ left.val ∧ x.val ≤ 168 / size.val) ?_ fun k ⟨k0, k1, k2⟩ => ?_
    · split
      · exact (WP.spec_ok _).2 (by scalar_tac)
      · step as ⟨x, hx⟩
        scalar_tac
    have k3 : size.val * k.val ≤ 168 := (Nat.mul_le_mul_left _ k2).trans (Nat.mul_div_le _ _)
    have k4 : size.val * (t + k.val) ≤ 2 ^ 21 - 0 := (Nat.mul_le_mul_left _ (by omega)).trans (Nat.mul_div_le _ _)
    step as ⟨l, hl⟩
    rw [mul_comm] at hl
    step as ⟨x, back, _, hx, hback⟩
    have lx : x.val.length = size.val * k.val := hl ▸ hx
    have h0 := h.1
    rw [show held.val = 0 by scalar_tac, mul_zero, add_zero] at h0
    step with V.fill s f _ x h0 (by rw [lx, ← mul_add]; exact k4) as ⟨s', y, hs', hy⟩
    rw [lx] at hs' hy
    have ly : y.val.length = size.val * k.val := by simpa using congrArg List.length hy
    refine ⟨k0, hs', k1, by simpa using k3, ?_⟩
    rw [Ahead, ← hy, hback y, ← ly]
    simp [List.setSlice!, show y.val.length ≤ 176 by omega]
  rintro ⟨s', block, held, place⟩ ⟨h0, h1, h2, h3, h4⟩
  dsimp only at h0 h1 h2 h3 h4
  obtain ⟨more, hmore⟩ : ∃ k, held.val = k + 1 := ⟨held.val - 1, by omega⟩
  rw [hmore, mul_add, mul_one, add_comm _ size.val] at h1 h3 h4
  step as ⟨y, hy⟩
  step as ⟨i3, e3⟩
  have : y.val.length = 176 := by rw [hy, to_slice_val]; exact block.property
  step with unpack_spec as ⟨c, hc⟩
  rw [hy, to_slice_val, e3, ← pow_256, ← le_drop, ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show b.val ≤ 8 * size.val by omega)), ← pow_256,
    ← le_take, h4.next.1, read_word, ← zero_add (size.val * t), hb] at hc
  step as ⟨held', hh⟩
  step as ⟨place', hp⟩
  step as ⟨left', hl⟩
  have hA : Held V f size.val (t + 1) s' left'.val block held'.val place'.val := by
    rw [Held, show held'.val = more by omega, hp, mul_add, mul_one, add_assoc]; exact ⟨h1, by omega, by omega, h4.next.2⟩
  have := hk.1
  split
  · step as ⟨i, hi⟩
    step as ⟨a, back', ha, hback'⟩
    step as ⟨j, hj⟩
    step as ⟨a', ha'⟩
    step as ⟨filled', hf⟩
    refine ⟨⟨t + 1, hA, by scalar_tac, ?_⟩, by scalar_tac⟩
    simp only [hback', ha', ha, hf, alloc.vec.Vec.set_val_eq, ← getElem!_pos]
    exact hk.keep (hb ▸ hs) ht' (by scalar_tac) (by scalar_tac) i j hi hj c hc
  · exact (WP.spec_ok _).2 ⟨⟨t + 1, hA, by scalar_tac, hk.skip (hb ▸ hs) ht' (by scalar_tac)⟩, by scalar_tac⟩
omit X in
theorem Kept.start {ty L} {f : Stream L} {start M rank} {φ : ℕ → ℤ} {l : List (Elt ty)} (hl : l.length = rank)
    (h : ∀ k < 256 * rank, co l k = φ 0) : Kept f start M φ rank 0 0 l := ⟨hl, rfl, Nat.zero_le _, h⟩
theorem uniform_spec (s f) (h : V.At s f 0) (sh : params.Shape) (hr : sh.rows.val * sh.columns.val ≤ 648)
    (hq : (sh.modulus.val, sh.bits.val) ∈ [(2 ^ 15, 15), (2 ^ 20, 20), (qq, 48)]) :
    sample.uniform s sh ⦃ e _ => e.val.length = sh.rows.val * sh.columns.val ∧ Within 0 (sh.modulus.val - 1) e.val ∧
      ∀ k < 256 * e.val.length, co e.val k = uniform f 0 sh.modulus.val.toNat k ⦄ := by
  have hq : 0 < sh.modulus.val ∧ 0 < sh.bits.val ∧ sh.bits.val ≤ 48 ∧ sh.bits.val = bits sh.modulus.val.toNat := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide +kernel
  obtain ⟨q0, b0, b1, b2⟩ := hq
  unfold sample.uniform
  simp only [params.STREAM_BYTES]
  step as ⟨rank, hrank⟩
  step as ⟨size, hs⟩
  step with fresh_spec (inst := core.clone.CloneI64) (fun _ => rfl) as ⟨e, he, he'⟩
  step as ⟨left, hl⟩
  refine WP.spec_mono (uniform_loop_spec V f _ _ rank size _ (Int.toNat_of_nonneg q0.le).symm b2 b0 b1 (by scalar_tac) (by omega) s e _ left _ _ _ 0
    ⟨h, Nat.zero_le _, Nat.zero_le _, rfl⟩ (by rw [hl]; simp) (.start he he')) ?_
  rintro ⟨e, s⟩ ⟨h1, h2⟩
  refine ⟨h1.trans hrank, within_iff.2 fun k hk => ?_, fun k hk => h2 k (h1 ▸ hk)⟩
  have := uniform_lt f 0 (M := sh.modulus.val.toNat) (by omega) k
  rw [h2 k (h1 ▸ hk)]
  exact ⟨uniform_nonneg .., by omega⟩

theorem ternary_loop_spec (f) (rank : Usize) (used : ℕ) (hr : rank.val ≤ 324) (hu : used ≤ 2 ^ 21) (s e filled left t)
    (h : V.At s f (used + 1 * t)) (ht : t + left.val = (2 ^ 21 - used) / 1)
    (hk : Kept f used 255 (fun x => x % 3 - 1) rank.val t filled.val e.val) :
    sample.ternary_loop s rank e filled left ⦃ e _ => e.val.length = rank.val ∧ ∀ k < 256 * rank.val, co e.val k = ternary f used k ⦄ := by
  unfold sample.ternary_loop
  refine loop.spec_decr_nat (fun x => x.2.2.2.val) (fun x => ∃ t, V.At x.1 f (used + 1 * t) ∧
    t + x.2.2.2.val = (2 ^ 21 - used) / 1 ∧ Kept f used 255 (fun x => x % 3 - 1) rank.val t x.2.2.1.val x.2.1.val) _ _ _ ?_ ⟨t, h, ht, hk⟩
  clear h ht hk
  rintro ⟨s, e, filled, left⟩ ⟨t, h, ht, hk⟩
  dsimp only at h ht hk ⊢
  unfold sample.ternary_loop.body
  simp only [ring.DEGREE, hash.Stream.fill]
  step as ⟨n, hn⟩
  have hb : bits 255 = 8 := by decide +kernel
  have hs : 1 = (bits 255 + 7) / 8 := by rw [hb]
  have fin (c : ¬ filled.val < 256 * rank.val ∨ (2 ^ 21 - used) / 1 ≤ t) : e.val.length = rank.val ∧
      ∀ k < 256 * rank.val, co e.val k = ternary f used k :=
    ⟨hk.1, fun k h => by rw [hk.done hs c k h, Int.toNat_of_nonneg (uniform_nonneg ..), ternary]⟩
  split
  swap
  · exact (WP.spec_ok _).2 <| fin (.inl (by scalar_tac))
  split
  swap
  · exact (WP.spec_ok _).2 <| fin (.inr (by scalar_tac))
  have ht' : t < (2 ^ 21 - used) / 1 := by scalar_tac
  step as ⟨x, back, hx, hback⟩
  have hx : x.val.length = 1 := by simp [hx]
  step with V.fill s f _ x h (by omega) as ⟨s', y, hs', hy⟩
  rw [hx] at hs' hy
  have ly : y.val.length = 1 := by simpa using congrArg List.length hy
  step as ⟨left', hl⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = word f (used + 1 * t) 1 % 2 ^ bits 255 := by
    obtain ⟨z, ez⟩ := List.length_eq_one_iff.1 ly
    have : (back y).val = [z] := by rw [hback, Array.from_slice_val _ _ (by simpa using ly), ez]
    rw [← read_word, ← hy, hb, ez]
    simp only [this] at h1
    simp [h1, Vrf.Lattice.le]
  step with UScalar.hcast_inBounds_spec as ⟨byte, hbyte⟩
  step with IScalar.cast_inBounds_spec as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨c, hc⟩
  step with declassify_spec c hc as ⟨b, hb⟩
  have hA : V.At s' f (used + 1 * (t + 1)) := by rwa [mul_add, mul_one, ← add_assoc]
  have := hk.1
  split
  · step as ⟨i4, h4⟩
    step as ⟨third, h3'⟩
    have : i1.val < 256 := by scalar_tac
    rw [Scalar.shr_eq] at h3'
    have h3' : third.val = i1.val / 3 := by simp at h3'; omega
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨c, hc⟩
    step as ⟨i, hi⟩
    step as ⟨a, back', ha, hback'⟩
    step as ⟨j, hj⟩
    step as ⟨a', ha'⟩
    step as ⟨filled', hf⟩
    refine ⟨⟨t + 1, hA, by scalar_tac, ?_⟩, by scalar_tac⟩
    simp only [hback', ha', ha, hf, alloc.vec.Vec.set_val_eq, ← getElem!_pos]
    exact hk.keep hs ht' (by scalar_tac) (by scalar_tac) i j hi hj c (by rw [← e1]; scalar_tac)
  · exact (WP.spec_ok _).2 ⟨⟨t + 1, hA, by scalar_tac, hk.skip hs ht' (by scalar_tac)⟩, by scalar_tac⟩
theorem ternary_spec (s f) (rank used : Usize) (h : V.At s f used.val) (hr : rank.val ≤ 324) (hu : used.val ≤ 2 ^ 21) :
    sample.ternary s rank used ⦃ v _ => Tern rank.val v.val ∧ ∀ k < 256 * rank.val, co v.val k = ternary f used.val k ⦄ := by
  unfold sample.ternary
  simp only [params.STREAM_BYTES]
  step with fresh_spec (inst := core.clone.CloneI32) (fun _ => rfl) as ⟨e, he, he'⟩
  step as ⟨left, hl⟩
  refine WP.spec_mono (ternary_loop_spec V f rank _ hr hu s e _ left 0 h (by rw [hl]; simp) (.start he he')) ?_
  rintro ⟨e, s⟩ ⟨h1, h2⟩
  exact ⟨⟨h1, within_iff.2 fun k hk => by rw [h2 k (h1 ▸ hk)]; exact abs_le.1 (abs_ternary ..)⟩, h2⟩

end VrfRefine.LatticeVrf
