import VrfRefine.LatticeVrf.Proof.FunctionDot
/-! # The vector of an input -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open function
theorem read_length {L : ℕ} (f : Stream L) (i n : ℕ) : (read f i n).length = n := List.length_ofFn
theorem word_lt {L : ℕ} (f : Stream L) (i n : ℕ) : word f i n < 256 ^ n := by
  have := le_lt (read f i n); rwa [le_read, read_length] at this
theorem uniform_whole (f : cat1.Stream) {k : ℕ} (hk : k < 9216) : uniform f 0 cat1.Q k = word f (25 * k) 25 := by
  have hb : bits cat1.Q = 200 := by decide +kernel
  have hq : cat1.Q = 2 ^ 200 := rfl
  have hl : k < (cat1.stream - 0) / 25 := hk.trans (by decide)
  rw [uniform, List.filter_eq_self.2]
  · simp only [tries, hb, show (200 + 7) / 8 = 25 by rfl, zero_add]
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range,
      Nat.mod_eq_of_lt ((word_lt ..).trans_eq (by norm_num))]
  · simp only [tries, hb, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨_, _, rfl⟩
    rw [hq]; exact Nat.mod_lt _ (by positivity)
abbrev Split := alloc.vec.Vec (Array Poly 8#usize)
/-- Limb j of coefficient k. -/
def entry (b : Split) (k j : ℕ) : ℤ := (b.val[k / 256]!.val[j]!.val[k % 256]!).val
theorem split_spec (b : Split) (hb : b.val.length = 36) (k : Usize) (hk : k.val < 9216) (w : u256.U256) :
    HashedInput.new_loop0_loop0 ⟨0#usize, LIMBS⟩ b k w ⦃ r => r.val.length = 36 ∧
      ∀ k' j, entry r k' j = if k' = k.val ∧ j < 8 then ((num w / 2 ^ (25 * j) % 2 ^ 25 : ℕ) : ℤ) else entry b k' j ⦄ := by
  have := limbs_val; have := limb_bits_val; have := degree_val
  refine index_loop _ (fun n (r : Split) => r.val.length = 36 ∧ ∀ k' j, entry r k' j =
    if k' = k.val ∧ j < n then ((num w / 2 ^ (25 * j) % 2 ^ 25 : ℕ) : ℤ) else entry b k' j) _ _ _ _ (by simp) (by simp [hb]) ?_ ?_
  · rintro j it it' x hj e ⟨h1, h2⟩
    simp only [HashedInput.new_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i, hi⟩
    replace hi : i.val = j.val := by rw [hi]; scalar_tac
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    step as ⟨p, hp⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨q, hq⟩
    step as ⟨a1, back1, ha1, hback1⟩
    step as ⟨y, hy⟩
    step as ⟨a2, ha2⟩
    rw [limb_bits_val] at hv hs
    rw [degree_val] at hp hq
    replace hy : y.val = v.val := by rw [hy]; exact hcast32 _ (by omega)
    refine ⟨_, rfl, by simp [hback, h1], fun k' j' => ?_⟩
    have := h2 k' j'
    rw [entry] at this
    rw [hback, hback1, ha2, entry, alloc.vec.Vec.set_val_eq, get_set _ (by scalar_tac)]
    split
    · rename_i c1
      rw [Array.set_val_eq, get_set _ (by scalar_tac)]
      split
      · subst j'
        rw [Array.set_val_eq, get_set _ (by scalar_tac)]
        split
        · rw [hy, hv, hs, hi, mul_comm, if_pos (by omega)]
        · rw [get_bang ha1, get_bang ha, ← c1, this]; exact if_congr (by omega) rfl rfl
      · rw [get_bang ha, ← c1, this]; exact if_congr (by omega) rfl rfl
    · rw [this]; exact if_congr (by omega) rfl rfl
  · rintro it it' x e h
    simp only [HashedInput.new_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    rw [limbs_val] at h
    exact ⟨_, rfl, h⟩
variable [X : Ext] {g : Oracle} (V : Views X g)
theorem draw_input_spec (s f) (h : V.At s f 0) (b : Split) (hb : b.val.length = 36) (n : Usize) (hn : n.val = 9216) :
    HashedInput.new_loop0 ⟨0#usize, n⟩ s b ⦃ r => r.val.length = 36 ∧
      ∀ k < 9216, ∀ j < 8, entry r k j = (word f (25 * k) 25 / 2 ^ (25 * j) % 2 ^ 25 : ℕ) ⦄ := by
  have h25 : SCALAR_BYTES.val = 25 := by simp [SCALAR_BYTES]
  refine index_loop _ (fun m (r : X.Stream × Split) => V.At r.1 f (25 * m) ∧ r.2.val.length = 36 ∧
    ∀ k < m, ∀ j < 8, entry r.2 k j = (word f (25 * k) 25 / 2 ^ (25 * j) % 2 ^ 25 : ℕ)) _ _ _ _ (by simp) ⟨h, hb, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro k it it' ⟨t, x⟩ hk e ⟨h1, h2, h3⟩
    simp only [HashedInput.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨o, back, _, ho, hback⟩
    rw [h25, Slice.length] at ho
    refine WP.spec_bind (V.fill t f _ o h1 (by omega)) ?_
    rintro ⟨t', y⟩ ⟨h4, h5⟩
    simp only [uncurry_apply_pair]
    rw [ho] at h4 h5
    have ly : y.val.length = 25 := by rw [← bytes_length, h5, read_length]
    step as ⟨w, hw⟩
    have : (back y).val = y.val ++ List.replicate 7 0#u8 := by
      rw [hback]; simp [List.setSlice!, ly, List.take_of_length_le ly.le]
    rw [this, bytes_append, show bytes (List.replicate 7 0#u8) = List.replicate 7 0 by rfl, le_zeros, h5, le_read] at hw
    refine WP.spec_bind (split_spec x h2 k (by omega) w) ?_
    rintro r ⟨h6, h7⟩
    refine (WP.spec_ok _).2 ⟨_, rfl, h4, h6, fun k' hk' j hj => ?_⟩
    rw [h7]
    split
    · rename_i c; rw [hw, c.1]
    · exact h3 k' (by omega) j hj
  · rintro it it' ⟨t, x⟩ e ⟨-, h⟩
    simp only [HashedInput.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    rw [hn] at h
    exact ⟨_, rfl, h⟩
end VrfRefine.LatticeVrf
