import VrfRefine.LatticeVrf.Proof.PackLe
/-! # Packing -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem unpack_loop_spec (b : Slice U8) (f e : Usize) (hf : f.val ≤ e.val) (he : e.val ≤ b.val.length) (h8 : e.val ≤ f.val + 8) :
    pack.unpack_loop ⟨f, e⟩ b f 0#u64 ⦃ r => r.val = Vrf.Lattice.le (bytes b.val) / 256 ^ f.val % 256 ^ (e.val - f.val) ⦄ := by
  refine index_loop _ (fun k x => f.val ≤ k ∧ x.val = Vrf.Lattice.le (bytes b.val) / 256 ^ f.val % 256 ^ (k - f.val)) _ f e _ hf
    ⟨le_rfl, by simp [Nat.mod_one]⟩ ?_ ?_
  · rintro i it it' x hi n ⟨h1, h2⟩
    simp only [pack.unpack_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨d, hd⟩
    step as ⟨s, hs⟩
    step as ⟨t, ht, _⟩
    step as ⟨u, hu, _⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have p : 2 ^ s.val = 256 ^ (i.val - f.val) := by rw [pow_256, hs, hd]
    have q : 256 ^ (i.val - f.val) ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : y.val < 256 := by scalar_tac
    rw [hz, U8.cast_U64_val_eq, Nat.shiftLeft_eq, size64, Nat.mod_eq_of_lt (by rw [p]; nlinarith)] at ht
    rw [hu, UScalar.val_or, ht, or_up _ (by rw [h2, p]; exact Nat.mod_lt _ (by positivity)), h2, p,
      show i.val + 1 - f.val = i.val - f.val + 1 by omega, Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← pow_add,
      show f.val + (i.val - f.val) = i.val by omega, hy, le_get, mul_comm]
  · rintro it it' x n ⟨-, h⟩
    simp only [pack.unpack_loop.body, n, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem unpack_tail (x : U64) (s w : Usize) (L n : ℕ) (hw : w.val ≤ 56) (hx : x.val = L / 256 ^ (s.val / 8) % 256 ^ n)
    (hn : s.val % 8 + w.val ≤ 8 * n) : (do
      let k ← s % 8#usize; let y ← x >>> k; let m ← 1#u64 <<< w; let m' ← m - 1#u64; let z ← lift (y &&& m')
      ok (UScalar.hcast .I64 z)) ⦃ r => r.val = (L / 2 ^ s.val % 2 ^ w.val : ℕ) ⦄ := by
  step as ⟨k, hk⟩
  step as ⟨y, hy, _⟩
  step as ⟨m, hm, _⟩
  have p : 2 ^ w.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) hw
  have p0 : 0 < 2 ^ w.val := by positivity
  rw [Nat.shiftLeft_eq, one_mul, size64, Nat.mod_eq_of_lt (by omega)] at hm
  step as ⟨m', hm'⟩
  step as ⟨z, hz, _⟩
  rw [Scalar.and_low (k := w.val) (by rw [hm', hm]), hy, hx, Nat.shiftRight_eq_div_pow, pow_256, pow_256,
    show 8 * n = k.val + (8 * n - k.val) by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, ← pow_add, show 8 * (s.val / 8) + k.val = s.val by omega] at hz
  have := Nat.mod_lt (L / 2 ^ s.val) p0
  rw [hcast64 _ (by omega), hz]
@[step] theorem unpack_spec (b : Slice U8) (s w : Usize) (h0 : 0 < w.val) (hw : w.val ≤ 56) (h : s.val + w.val ≤ 8 * b.val.length)
    (hs : s.val + w.val < 2 ^ 32) : pack.unpack b s w ⦃ r => r.val = (Vrf.Lattice.le (bytes b.val) / 2 ^ s.val % 2 ^ w.val : ℕ) ⦄ := by
  unfold pack.unpack
  step as ⟨f, hf⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨l, hl⟩
  step as ⟨r, hr⟩
  split
  · have : f.val + 8 ≤ b.val.length := by scalar_tac
    step as ⟨t, back, ht, hback⟩
    step as ⟨e, he⟩
    step as ⟨t1, h1⟩
    step as ⟨t2, h2⟩
    step as ⟨x, hx⟩
    refine unpack_tail x s w _ 8 hw ?_ (by omega)
    rw [show x.val = _ from (congrArg BitVec.toNat hx).trans (fromLE_toNat _), hback, h2, Array.from_slice_val _ _ (by scalar_tac), h1, number_eq, ← hf, ← le_drop, ← le_take,
      ← bytes_drop, ← bytes_take, List.slice, he, Nat.add_sub_cancel_left]
  · step as ⟨e, he⟩
    step with unpack_loop_spec as ⟨x, hx⟩
    exact unpack_tail x s w _ _ hw (hf ▸ hx) (by omega)
theorem flush_spec (b : alloc.vec.Vec U8) (x : U64) (h : Usize) (hl : b.val.length + h.val / 8 < 2 ^ 32) :
    pack.pack_loop0_loop0 b x h ⦃ r => bytes r.1.val = bytes b.val ++ toLE (h.val / 8) x.val ∧
      r.2.1.val = x.val / 256 ^ (h.val / 8) ∧ r.2.2.val = h.val % 8 ⦄ := by
  refine loop.spec_decr_nat (fun s => s.2.2.val) (fun s => ∃ n, bytes s.1.val = bytes b.val ++ toLE n x.val ∧
    s.2.1.val = x.val / 256 ^ n ∧ h.val = s.2.2.val + 8 * n) _ _ _ ?_ ⟨0, by simp [toLE], by simp, rfl⟩
  rintro ⟨c, y, k⟩ ⟨n, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have hc := congrArg List.length h1
  simp only [bytes_length, List.length_append, toLE_length] at hc
  have := usize_big
  simp only [pack.pack_loop0_loop0.body]
  split
  · step as ⟨i, hi⟩
    step as ⟨c', hc'⟩
    step as ⟨y', hy', _⟩
    step as ⟨k', hk'⟩
    refine ⟨⟨n + 1, ?_, ?_, by scalar_tac⟩, by scalar_tac⟩
    · rw [hc', bytes_append, h1, toLE_add, List.append_assoc, ← h2, toLE_succ, hi]
      congr 3
    · rw [hy', h2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ]; rfl
  · rw [WP.spec_ok, show h.val / 8 = n by scalar_tac]
    exact ⟨h1, h2, by scalar_tac⟩
@[step] theorem pack_spec (b : alloc.vec.Vec U8) (l : Slice I64) (w : Usize) (hw : w.val ≤ 56) (h8 : l.val.length * w.val % 8 = 0)
    (h : ∀ x ∈ l.val, 0 ≤ x.val ∧ x.val < 2 ^ w.val) (hl : b.val.length + l.val.length * w.val / 8 < 2 ^ 32) :
    pack.pack b l w ⦃ r => bytes r.val = bytes b.val ++ Vrf.Lattice.pack w.val (l.val.map (·.val.toNat)) ⦄ := by
  unfold pack.pack pack.pack_loop0
  set a := l.val.map (·.val.toNat) with ha
  have hb : ∀ x ∈ a, x < 2 ^ w.val := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := h y hy
    zify; rw [Int.toNat_of_nonneg this.1]; exact this.2
  refine index_loop _ (fun k s => bytes s.1.val = bytes b.val ++ toLE (k * w.val / 8) (Nat.ofDigits (2 ^ w.val) (a.take k)) ∧
    s.2.1.val = Nat.ofDigits (2 ^ w.val) (a.take k) / 256 ^ (k * w.val / 8) ∧ s.2.2.val = k * w.val % 8) _ _ _ _ (by simp)
    (by simp [toLE]) ?_ ?_
  · rintro i it it' ⟨c, x, k⟩ hi n ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [pack.pack_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    rw [Slice.len_val] at hi
    have hc := congrArg List.length h1
    simp only [bytes_length, List.length_append, toLE_length] at hc
    have lt := ofDigits_lt (B := 2 ^ w.val) (a := a.take i.val) fun x hx => hb x (List.mem_of_mem_take hx)
    have li : (a.take i.val).length = i.val := by simp [ha]; exact hi.le
    have m : (i.val + 1) * w.val ≤ l.val.length * w.val := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at m
    have e : (2 ^ w.val) ^ i.val = 256 ^ (i.val * w.val / 8) * 2 ^ k.val := by
      rw [pow_256, ← pow_mul, ← pow_add, mul_comm w.val]; congr 1; omega
    rw [li, e] at lt
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨t, ht, _⟩
    step as ⟨u, hu, _⟩
    step as ⟨k', hk'⟩
    have hy' := h y (hy ▸ List.getElem_mem _)
    have p : 2 ^ w.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) hw
    have p' : 2 ^ k.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hv : y.val.toNat < 2 ^ w.val := hb _ (List.mem_map_of_mem (hy ▸ List.getElem_mem _))
    have ez : z.val = y.val.toNat := by rw [hz, IScalar.hcast_val_eq, Int.emod_eq_of_lt hy'.1 (by simp; omega)]
    rw [ez, Nat.shiftLeft_eq, size64, Nat.mod_eq_of_lt (by nlinarith)] at ht
    rw [UScalar.val_or, ht, or_up _ (by rw [h2]; exact Nat.div_lt_of_lt_mul lt), h2] at hu
    have e' : Nat.ofDigits (2 ^ w.val) (a.take (i.val + 1)) =
        Nat.ofDigits (2 ^ w.val) (a.take i.val) + 256 ^ (i.val * w.val / 8) * (y.val.toNat * 2 ^ k.val) := by
      rw [List.take_add_one, Nat.ofDigits_append, li, e, List.getElem?_eq_getElem (by simpa [ha] using hi)]
      simp only [ha, List.getElem_map, ← hy, Option.toList_some, Nat.ofDigits_singleton]; ring
    rw [← Nat.add_mul_div_left _ _ (by positivity), ← e'] at hu
    refine WP.spec_bind (flush_spec c u k' (by omega)) ?_
    rintro ⟨c', x', j⟩ ⟨g1, g2, g3⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    have s : (i.val + 1) * w.val / 8 = i.val * w.val / 8 + k'.val / 8 := by rw [add_mul]; omega
    refine ⟨_, rfl, ?_, ?_, by rw [add_mul]; dsimp only at g3 ⊢; omega⟩
    · rw [g1, h1, s, toLE_add, hu, List.append_assoc, toLE_congr _ (x := Nat.ofDigits _ (a.take (i.val + 1))) (y := Nat.ofDigits (2 ^ w.val) (a.take i.val))
        (by rw [e', Nat.add_mul_mod_self_left])]
    · rw [g2, hu, s, pow_add, Nat.div_div_eq_div_mul]
  · rintro it it' ⟨c, x, k⟩ n ⟨h1, -⟩
    simp only [pack.pack_loop0.body, n, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, h1.trans ?_⟩
    rw [Slice.len_val, Vrf.Lattice.pack, List.take_of_length_le (by simp [ha])]
    simp [ha]
end VrfRefine.LatticeVrf
