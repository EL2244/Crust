import VrfRefine.LatticeVrf.Proof.CoderDigits
import Vrf.Lattice.Proof.Bytes.Table
/-! # The entropy coder: reading -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow
theorem digits_val : coder.DIGITS.val = 426 := by simp [coder.DIGITS]
theorem total_val : coder.TOTAL.val = 65536 := by simp [coder.TOTAL]
theorem decoder_new_spec (body : Array U8 852#usize) : coder.Decoder.new body ⦃ d => dec d = Vrf.Lattice.le (bytes body.val) ⦄ := by
  have D := digits_val
  have lb : body.val.length = 852 := body.property
  unfold coder.Decoder.new coder.Decoder.new_loop
  refine spec_bind (index_loop _ (fun k (x : Array U16 426#usize) => lo 65536 x.val k = lo 256 body.val (2 * k))
    (fun x => lo 65536 x.val 426 = lo 256 body.val 852) _ _ _ (by simp) rfl ?_ ?_) fun x hx => ?_
  · intro i it it' x hi en hx
    have lx : x.val.length = 426 := x.property
    simp only [coder.Decoder.new_loop.body, en, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have e1 : i3.val = body.val[2 * i.val].val := by simp only [i3_post, i2_post, i1_post]; scalar_tac
    have e2 : i7.val = body.val[2 * i.val + 1].val := by simp only [i7_post, i6_post, i5_post, i4_post]; scalar_tac
    rw [a_post, Array.set_val_eq, lo_set_succ _ _ (by omega), Nat.mul_succ, lo_succ _ _ (by omega), lo_succ _ _ (by omega), hx,
      i9_post, i8_post, e1, e2, pow_succ, two_digits]
    ring
  · intro it it' x en hx
    simp only [coder.Decoder.new_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, by rwa [D] at hx⟩
  · rw [spec_ok, dec_eq_lo, hx, le_bytes, lo_all _ _ lb]
theorem read_spec (d : coder.Decoder) (t : Slice U32) {f} (h : IsTable t.val f) :
    d.read t ⦃ s d' => (s.val, dec d') = f.read.run (dec d) ∧ s.val < f.length ⦄ := by
  have D := digits_val
  have T := total_val
  have ld : d.digits.val.length = 426 := d.digits.property
  have lt := h.length
  unfold coder.Decoder.read coder.Decoder.read_loop0 coder.Decoder.read_loop1
  step as ⟨a, ha⟩
  step as ⟨p, hp⟩
  have ep : p.val = d.digits.val[0].val := by scalar_tac
  have bp : p.val < 65536 := by scalar_tac
  have fl : f.below f.length = 65536 := by rw [Table.below, List.take_length, h.total]
  refine spec_bind (loop.spec_decr_nat (fun s : Usize => f.length - s.val) (fun s => s.val < f.length ∧ f.below s.val ≤ p.val)
    (fun s : Usize => s.val < f.length ∧ f.below s.val ≤ p.val ∧ p.val < f.below (s.val + 1)) _ _ ?_
    ⟨Nat.pos_of_ne_zero fun e => by simp [e] at fl, by simp⟩) fun s ⟨s1, s2, s3⟩ => ?_
  · rintro s ⟨s1, s2⟩
    have := t.property
    unfold coder.Decoder.read_loop0.body
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    have ex : x.val = f.below (s.val + 1) := by rw [hx, h.get, hi]
    split
    · step as ⟨j, hj⟩
      have : x.val ≤ p.val := by scalar_tac
      have : j.val ≠ f.length := fun e => by rw [← hj, e] at ex; omega
      exact ⟨by omega, by rw [hj]; omega, by omega⟩
    · simp only [spec_ok]
      exact ⟨s1, s2, by scalar_tac⟩
  · have := t.property
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x.val = f.below (s.val + 1) := by rw [hx, h.get, hi]
    have ey : y.val = f.below s.val := by rw [hy, h.get]
    have bx : f.below (s.val + 1) ≤ 65536 := h.total ▸ f.below_le _
    have e := f.below_succ s.val
    step as ⟨q, hq⟩
    step as ⟨y', hy'⟩
    have ey' : y'.val = f.below s.val := by rw [hy', h.get]
    step as ⟨c, hc⟩
    step as ⟨n, hn⟩
    refine spec_bind (index_loop _ (fun k (x : U32 × Array U16 426#usize) => x.1.val < q.val ∧
      lo 65536 x.2.val k + 65536 ^ k * (x.1.val + q.val * LatticeVrf.hi 65536 d.digits.val (k + 1)) = c.val + q.val * LatticeVrf.hi 65536 d.digits.val 1)
      (fun x => x.1.val < q.val ∧ lo 65536 x.2.val 425 + 65536 ^ 425 * x.1.val = c.val + q.val * LatticeVrf.hi 65536 d.digits.val 1)
      _ _ _ (by simp) ⟨by dsimp only; omega, by simp [lo_zero]⟩ ?_ ?_) ?_
    · rintro i it it' ⟨k, x⟩ hi en ⟨hk, hx⟩
      have lx : x.val.length = 426 := x.property
      dsimp only at hk hx
      simp only [coder.Decoder.read_loop1.body, en, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have bv : v.val ≤ 65535 := by scalar_tac
      have : v.val * q.val ≤ 65535 * q.val := Nat.mul_le_mul_right _ bv
      step as ⟨m, hm⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      step as ⟨x', hx'⟩
      step as ⟨k', hk'⟩
      have ez : z.val = w.val % 65536 := by rw [hz, UScalar.cast_val_eq]; rfl
      have ev : v.val = d.digits.val[i.val + 1].val := by simp only [hv, hu, hj]; scalar_tac
      rw [T] at hk'
      refine ⟨_, rfl, by dsimp only; omega, ?_⟩
      dsimp only
      rw [hx', Array.set_val_eq, lo_set_succ _ _ (by omega), ← hx, hi_succ _ _ (k := i.val + 1) (by omega), ← ev, ez, hk',
        show k.val + q.val * (v.val + 65536 * LatticeVrf.hi 65536 d.digits.val (i.val + 1 + 1)) =
          w.val % 65536 + 65536 * (w.val / 65536) + q.val * (65536 * LatticeVrf.hi 65536 d.digits.val (i.val + 1 + 1)) by
          rw [Nat.mod_add_div, hw, hm]; ring]
      ring
    · rintro it it' ⟨k, x⟩ en ⟨hk, hx⟩
      simp only [coder.Decoder.read_loop1.body, en, bind_tc_ok, spec_ok]
      rw [show n.val = 425 by omega, hi_all _ _ ld] at hx
      exact ⟨_, rfl, hk, by simpa using hx⟩
    · rintro ⟨k, x⟩ ⟨hk, hx⟩
      have lx : x.val.length = 426 := x.property
      dsimp only at hk hx
      step as ⟨m, hm⟩
      step as ⟨z, hz⟩
      step as ⟨x', hx'⟩
      have ez : z.val = k.val := by scalar_tac
      have e0 := hi_succ 65536 d.digits.val (k := 0) (by omega)
      rw [← dec_eq_hi, ← ep, zero_add] at e0
      have es : f.find (dec d % 2 ^ 16) = s.val := by rw [show dec d % 2 ^ 16 = p.val by omega]; exact f.find_eq s2 (by omega)
      refine ⟨Prod.ext es.symm ?_, s1⟩
      show _ = (f.read (dec d)).2
      rw [Table.read_snd, Table.read_fst, es, dec_eq_lo, hx', Array.set_val_eq, show m.val = 425 by omega,
        lo_set_succ _ _ (by omega), ez, hx, show dec d / 2 ^ 16 = LatticeVrf.hi 65536 d.digits.val 1 by omega,
        show q.val = f.getD s.val 0 by omega, mul_comm]
      omega
theorem is_exhausted_spec (d : coder.Decoder) : d.is_exhausted ⦃ b => b = true ↔ dec d = 0 ⦄ := by
  have D := digits_val
  have ld : d.digits.val.length = 426 := d.digits.property
  unfold coder.Decoder.is_exhausted coder.Decoder.is_exhausted_loop
  refine spec_bind (index_loop _ (fun k (x : U16) => x.val = 0 ↔ lo 65536 d.digits.val k = 0)
    (fun x : U16 => x.val = 0 ↔ dec d = 0) _ _ _ (by simp) (by simp [lo_zero]) ?_ ?_) fun x hx => ?_
  · intro i it it' x hi en hx
    simp only [coder.Decoder.is_exhausted_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [lo_succ _ _ (by omega), hb, UScalar.val_or, Nat.or_eq_zero_iff, hx, ha]
    simp
  · intro it it' x en hx
    simp only [coder.Decoder.is_exhausted_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [D, ← dec_eq_lo] at hx⟩
  · rw [spec_ok, ← hx, decide_eq_true_iff]; scalar_tac
theorem hint_table_spec (b : Usize) (h : b.val < 32) : coder.hint_table b ⦃ t => IsTable t.val (hintTable b.val) ⦄ := by
  have T := total_val
  have e : nats tables.HINT_FREQUENCIES.val = hintOnes := by unfold tables.HINT_FREQUENCIES; decide +kernel
  have r := hintOnes_range b.val
  unfold coder.hint_table
  step as ⟨a, ha⟩
  have ea : a.val = hintOnes.getD b.val 0 := by rw [← e, ha]; simp [nats, h]
  step as ⟨c, hc⟩
  refine ⟨?_, sum_hintTable _, ?_⟩ <;> rw [hintTable, ← ea] <;> rw [← ea] at r
  · simp [nats, Table.below, List.range_succ, hc, T]; omega
  · simp; omega
end VrfRefine.LatticeVrf
