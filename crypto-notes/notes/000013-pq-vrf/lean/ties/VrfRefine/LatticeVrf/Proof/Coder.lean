import VrfRefine.LatticeVrf.Proof.CoderRead
/-! # The entropy coder -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow
theorem encoder_new_spec : coder.Encoder.new ⦃ e => IsWritten e [] ⦄ := by
  unfold coder.Encoder.new; rw [spec_ok]; exact ⟨rfl, by simp⟩
/-- write appends one symbol, whatever the encoder holds. -/
theorem write_spec (e : coder.Encoder) (t : Slice U32) {f} (h : IsTable t.val f) (s : Usize) (hs : s.val < f.length)
    (hl : e.symbols.val.length < 2 ^ 31) : e.write t s ⦃ e' => e'.symbols.val.length = e.symbols.val.length + 1 ∧
      ∀ l, IsWritten e l → IsWritten e' ((f, s.val) :: l) ⦄ := by
  have lt := h.length
  have := t.property
  have := usize_big
  unfold coder.Encoder.write
  step as ⟨y, hy⟩
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  have ex : x.val = f.below (s.val + 1) := by rw [hx, h.get, hi]
  have ey : y.val = f.below s.val := by rw [hy, h.get]
  have bx : f.below (s.val + 1) ≤ 65536 := h.total ▸ f.below_le _
  have e1 := f.below_succ s.val
  step as ⟨q, hq⟩
  step as ⟨v, hv⟩
  have eq : q.val = f.getD s.val 0 := by omega
  refine ⟨by simp [hv], fun l hw => ⟨?_, ?_⟩⟩
  · simp only [hv, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, hw.symbols, ey, eq]
  · rw [List.forall_mem_cons]
    refine ⟨⟨?_, by dsimp only; omega⟩, hw.fits⟩
    rw [List.getD_eq_getElem _ _ hs]; exact h.pos _ (List.getElem_mem _)
/-- Table.write, on F(s) and f(s). -/
def put (M : ℕ) (p : ℕ × ℕ) : ℕ := M / p.2 * 65536 + M % p.2 + p.1
theorem le_put (M : ℕ) {p : ℕ × ℕ} (h : p.2 ≤ 65536) : M ≤ put M p := by
  have := Nat.div_add_mod' M p.2; have := Nat.mul_le_mul_left (M / p.2) h; unfold put; omega
theorem le_foldl_put {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, p.2 ≤ 65536) (M : ℕ) : M ≤ l.foldl put M := by
  induction l generalizing M with
  | nil => rfl
  | cons p l ih => exact (le_put M (h p (by simp))).trans (ih (fun q hq => h q (by simp [hq])) _)
theorem prepend_spec (d : Array U16 426#usize) (s : coder.Interval) (h0 : 0 < s.frequency.val)
    (h1 : s.start.val + s.frequency.val ≤ 65536) : coder.prepend d s ⦃ b d' =>
      if b then dec ⟨d'⟩ = put (dec ⟨d⟩) (s.start.val, s.frequency.val) else 256 ^ 852 ≤ put (dec ⟨d⟩) (s.start.val, s.frequency.val) ⦄ := by
  have D := digits_val
  have T := total_val
  have ld : d.val.length = 426 := d.property
  unfold coder.prepend coder.prepend_loop
  step as ⟨n, hn⟩
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  have er : r.val = d.val[425].val := by simp only [hr, ha, show n.val = 425 by omega]; scalar_tac
  split
  · simp only [spec_ok, uncurry', Bool.false_eq_true, if_false]
    have : s.frequency.val ≤ r.val := by scalar_tac
    have e := lo_succ 65536 d.val (k := 425) (by omega)
    rw [← er, ← dec_eq_lo ⟨d⟩] at e
    rw [put, show 852 = 2 * (425 + 1) from rfl, two_digits, pow_succ, e]
    generalize 65536 ^ 425 = W
    have : W ≤ (lo 65536 d.val 425 + W * r.val) / s.frequency.val :=
      (Nat.le_div_iff_mul_le h0).2 ((Nat.mul_le_mul_left W this).trans (Nat.le_add_left ..))
    dsimp only; omega
  · have : r.val < s.frequency.val := by scalar_tac
    have e0 : hi 65536 d.val 425 = hi 65536 (Array.repeat 426#usize 0#u16).val 426 * s.frequency.val + r.val := by
      rw [hi_succ _ _ (by omega), hi_all _ _ ld, hi_all _ _ (k := 426) (Array.repeat 426#usize 0#u16).property, er]; simp
    refine spec_bind (span_loop stepsSize _ (fun k (x : U32 × Array U16 426#usize) => x.1.val < s.frequency.val ∧
      hi 65536 d.val (426 - k) = hi 65536 x.2.val (427 - k) * s.frequency.val + x.1.val)
      (fun x => x.1.val < s.frequency.val ∧ hi 65536 d.val 0 = hi 65536 x.2.val 1 * s.frequency.val + x.1.val) _ _ _ ⟨this, e0⟩ ?_ ?_) ?_
    · rintro i it it' ⟨k, x⟩ h1 hi' en ⟨hk, hx⟩
      have lx : x.val.length = 426 := x.property
      have h1 : 1 ≤ i.val := by simpa using h1
      dsimp only at hk hx
      simp only [coder.prepend_loop.body, en, bind_tc_ok]
      have : k.val * coder.TOTAL.val = k.val * 65536 := by rw [T]
      step as ⟨m, hm⟩
      step as ⟨j', hj'⟩
      step as ⟨j, hj⟩
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have bv : v.val ≤ 65535 := by scalar_tac
      step as ⟨w, hw⟩
      step as ⟨q, hq⟩
      step as ⟨c, hc⟩
      step as ⟨z, hz⟩
      step as ⟨x', hx'⟩
      step as ⟨k', hk'⟩
      have bq : q.val < 65536 := by rw [hq, Nat.div_lt_iff_lt_mul h0]; omega
      have ez : z.val = q.val := by scalar_tac
      have ev : v.val = d.val[j.val].val := by simp only [hv, hu]; scalar_tac
      refine .inl ⟨_, rfl, hk' ▸ Nat.mod_lt _ h0, ?_⟩
      dsimp only
      rw [show 426 - (i.val + 1) = j.val by omega, show 427 - (i.val + 1) = c.val by omega, hx', Array.set_val_eq,
        hi_set_self _ _ (by omega), hi_succ _ _ (by omega), ← ev, show j.val + 1 = 426 - i.val by omega, hx,
        show c.val + 1 = 427 - i.val by omega, ez, hq, hk']
      have := Nat.div_add_mod' w.val s.frequency.val
      generalize w.val / s.frequency.val = A at *
      linarith
    · rintro it it' ⟨k, x⟩ en ⟨hk, hx⟩
      simp only [coder.prepend_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hk, by simpa [D] using hx⟩
    · rintro ⟨k, x⟩ ⟨hk, hx⟩
      have lx : x.val.length = 426 := x.property
      dsimp only at hk hx
      step as ⟨m, hm⟩
      step as ⟨z, hz⟩
      step as ⟨x', hx'⟩
      have ez : z.val = m.val := by scalar_tac
      rw [if_pos trivial, dec_eq_hi, dec_eq_hi, put, hx, hx', Array.set_val_eq]
      dsimp only
      rw [show (0#usize).val = 0 from rfl, hi_set_self _ _ (by omega), ez, hm, add_comm (_ * _) k.val, Nat.add_mul_div_right _ _ h0,
        Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      ring
theorem body_spec (d : Array U16 426#usize) (b : Array U8 852#usize) :
    coder.Encoder.finish_loop0_loop0 ⟨0#usize, coder.DIGITS⟩ d b ⦃ r => bytes r.val = toLE 852 (dec ⟨d⟩) ⦄ := by
  have D := digits_val
  have ld : d.val.length = 426 := d.property
  unfold coder.Encoder.finish_loop0_loop0
  refine index_loop _ (fun k (x : Array U8 852#usize) => lo 256 x.val (2 * k) = lo 65536 d.val k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi en hx
    have lx : x.val.length = 852 := x.property
    simp only [coder.Encoder.finish_loop0_loop0.body, en, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have e1 : i3.val = i1.val % 256 := by rw [i3_post, UScalar.cast_val_eq]; rfl
    have e2 : i8.val = i1.val / 256 := by scalar_tac
    rw [a_post, Array.set_val_eq, body1_post, Array.set_val_eq, i7_post, i6_post, i2_post, Nat.mul_succ, lo_set_succ _ _ (by simp; omega),
      lo_set_succ _ _ (by omega), lo_succ _ _ (by omega), hx, e1, e2, pow_succ, two_digits, ← i1_post]
    conv_rhs => rw [← Nat.mod_add_div i1.val 256]
    ring
  · intro it it' x en hx
    have lx : x.val.length = 852 := x.property
    simp only [coder.Encoder.finish_loop0_loop0.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [D, lo_all _ _ lx, ← le_bytes] at hx
    rw [dec_eq_lo, ← hx]; exact (toLE_le _).symm.trans (by rw [bytes_length, lx])
theorem finish_spec {e l} (h : IsWritten e l) : e.finish ⦃ o => o.map (fun b => bytes b.val) =
    let M := l.foldl (fun M s => s.1.write s.2 M) 0; if M < 256 ^ 852 then some (toLE 852 M) else none ⦄ := by
  obtain ⟨L, hL⟩ : ∃ L, L = l.map fun s => (s.1.below s.2, s.1.getD s.2 0) := ⟨_, rfl⟩
  have e1 : l.foldl (fun M s => s.1.write s.2 M) 0 = L.foldl put 0 := by rw [hL, List.foldl_map]; rfl
  have e2 : ∀ p ∈ L, 0 < p.2 ∧ p.1 + p.2 ≤ 65536 := by rw [hL, List.forall_mem_map]; exact h.fits
  have e3 := h.symbols.trans hL.symm
  have e4 : L.length = e.symbols.val.length := by simp [← e3]
  rw [e1]
  unfold coder.Encoder.finish coder.Encoder.finish_loop0
  refine span_loop stepsSize _ (fun k (x : Array U16 426#usize) => dec ⟨x⟩ = (L.take k).foldl put 0) _ _ _ _ ?_ ?_ ?_
  · rw [dec, nats, Array.repeat_val, List.map_replicate]; exact Nat.ofDigits_replicate_zero ..
  · intro i it it' x _ hi en hx
    have hi : i.val < e.symbols.val.length := by simpa using hi
    have lv : e.symbols.len.val = e.symbols.val.length := by simp
    simp only [coder.Encoder.finish_loop0.body, en, bind_tc_ok]
    step as ⟨m, hm⟩
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    have es : (s.start.val, s.frequency.val) = L[i.val] := by
      simp only [← e3, List.getElem_map, List.getElem_reverse, hs, show j.val = e.symbols.val.length - 1 - i.val by omega]
    have := e2 _ (es ▸ List.getElem_mem _)
    have et : (L.take (i.val + 1)).foldl put 0 = put (dec ⟨x⟩) (s.start.val, s.frequency.val) := by
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_concat, hx, es]
    step with prepend_spec as ⟨b, y, hy⟩
    cases b
    · simp only [Bool.false_eq_true, if_false, spec_ok] at hy ⊢
      refine .inr ⟨_, rfl, ?_⟩
      rw [if_neg (not_lt.2 (hy.trans ?_)), Option.map_none]
      rw [← List.take_append_drop (i.val + 1) L, List.foldl_append, et]
      exact le_foldl_put (fun p hp => by have := e2 p (List.mem_of_mem_drop hp); omega) _
    · simp only [if_true, spec_ok] at hy ⊢
      exact .inl ⟨_, rfl, hy.trans et.symm⟩
  · intro it it' x en hx
    simp only [coder.Encoder.finish_loop0.body, en, bind_tc_ok]
    rw [List.take_of_length_le (by simp [e4])] at hx
    step with body_spec as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [← hx, if_pos (dec_lt _), Option.map_some, hb]
end VrfRefine.LatticeVrf
