import VrfRefine.AsconRing.Proof.Layout
import VrfRefine.AsconRing.Proof.Rows
/-! # From shares of residues and products to elements of K -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.vole voleith.masks voleith.gadget voleith.gadget.tables Polynomial

/-- The residue of mask m in a string. -/
def res (n m : ℕ) : ℕ := n >>> (1195 + 11 * m) % 2 ^ 11
theorem res_lt (n m : ℕ) : res n m < 2 ^ 11 := Nat.mod_lt _ (by norm_num)
theorem idx_res (n : ℕ) (m) : idx (res n (mask m)) = (strOf n).2 m := funext fun t => by
  simp only [idx, res, strOf, bit_mod t.2]; simp [bit, Nat.testBit_shiftRight]
@[step] theorem residue_spec (a : Array U64 22#usize) (m : Usize) (h : m.val < 12) : residue a m ⦃ r => r.val = res (words a.val) m.val ⦄ := by
  have := @usize_big
  unfold residue
  simp only [WITNESS_BITS_eq, bind_tc_ok, params.INDEX_BITS]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨r, hr⟩
  rw [hr, hj, hi, mul_comm]; rfl
theorem moduli_big : ∀ i, moduli i / 2 ^ 11 = 1 ∧ (moduli i).log2 = 11 := by decide +kernel
/-- Horner's rule on the rows from the top. -/
def horner (ρ : ℕ → ℕ) : ℕ → (ZMod 2)[X]
  | 0 => 0
  | k + 1 => horner ρ k * X + poly (ρ (10 - k))
theorem horner_eq (ρ) : horner ρ 11 = ∑ t : Fin 11, poly (ρ t <<< t.val) := by
  simp only [horner, poly_shiftLeft, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Finset.univ_eq_empty, sum_empty]; ring
theorem share_spec (s : TapeSums) (hl : s.rows.val.length = 121) (g m : Usize) (hg : g.val < 11) (hm : m.val < 12) :
    residue_share s g m ⦃ x => x.val < 2 ^ 11 ∧ ∀ b, bit x.val b =
      ∑ t : Fin 11, bit (Faest.pmod (res (words s.rows.val[11 * g.val + t]!.val) m.val <<< t.val) (moduli ⟨g.val, hg⟩)) b ⦄ := by
  have := @usize_big
  obtain ⟨p1, p2⟩ := moduli_big ⟨g.val, hg⟩
  set p := moduli ⟨g.val, hg⟩ with hp
  have p0 : p ≠ 0 := by omega
  have mon := poly_isMonicOfDegree p0
  unfold residue_share residue_share_loop
  refine index_loop _ (fun k x => x.val < 2 ^ 11 ∧ poly p ∣ poly x.val - horner (fun t => res (words s.rows.val[11 * g.val + t]!.val) m.val) k)
    _ _ _ _ (by simp) (by simp [horner]) ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < 11 := by simpa using hk
    simp only [residue_share_loop.body, e, bind_tc_ok, lift, params.INDEX_BITS]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨r, hr⟩
    step as ⟨y, hy, _⟩
    have hy : y.val = x.val <<< 1 := by rw [hy, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits, Nat.shiftLeft_eq]; omega)]
    step as ⟨z, hz⟩
    rw [hr, ← getElem!_pos s.rows.val, show i3.val = 11 * g.val + (10 - k.val) by omega] at hz
    have hz' : z.val < 2 ^ 12 := hz ▸ (res_lt ..).trans (by norm_num)
    have s1 : (y ^^^ z).val < 2 ^ 12 := Nat.xor_lt_two_pow (by rw [hy, Nat.shiftLeft_eq]; omega) hz' |>.trans_eq' (UScalar.val_xor ..).symm
    step as ⟨q, hq⟩
    have hq : q.val = p := by rw [hq, ← getElem!_pos MODULI.val]; exact moduli_eq ⟨g.val, hg⟩
    step as ⟨u, hu, _⟩
    have hu : u.val = (y ^^^ z).val / 2 ^ 11 := by rw [hu, Nat.shiftRight_eq_div_pow]
    have : u.val ≤ 1 := by omega
    step as ⟨w, hw⟩
    have key : poly p ∣ poly (y ^^^ z).val - horner (fun t => res (words s.rows.val[11 * g.val + t]!.val) m.val) (k.val + 1) := by
      rw [UScalar.val_xor, poly_xor, hy, poly_shiftLeft, hz, horner, add_sub_add_right_eq_sub, pow_one, ← sub_mul]; exact h2.mul_right _
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_xor (y ^^^ z), hw.and_right, hq]
    split
    · refine ⟨Nat.lt_of_div_eq_zero (by norm_num) ?_, ?_⟩
      · rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← hu, p1, ‹u.val = 1›]; rfl
      · rw [poly_xor, add_sub_right_comm]; exact dvd_add key dvd_rfl
    · rw [Nat.xor_zero]; exact ⟨by omega, key⟩
  · rintro it it' x e ⟨h1, h2⟩
    simp only [residue_share_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun b => ?_⟩
    have : poly x.val = poly x.val %ₘ poly p := ((modByMonic_eq_self_iff mon.monic).2 (by
      rw [degree_eq_natDegree mon.monic.ne_zero, mon.natDegree_eq, p2]; exact degree_poly_lt h1)).symm
    rw [← coeff_poly, this, modByMonic_eq_of_dvd_sub mon.monic h2]
    simp only [params.INDEX_BITS, ← coeff_poly, poly_pmod p0, ← finsetSum_coeff]
    exact congrArg (coeff · b) ((congrArg (· %ₘ poly p) (horner_eq _)).trans (map_sum (modByMonicHom (poly p)) _ _))
theorem pack_step {x : U128} {y : U64} {z : U128} {k : ℕ} {σ : ℕ → ℕ → ZMod 2} (hk : k < 11) (hy : y.val < 2 ^ 11)
    (hz : z.val = (UScalar.cast .U128 y).val <<< (k * 11) % U128.size) (h : ∀ b, bit y.val b = σ k b)
    (I : x.val < 2 ^ (11 * k) ∧ ∀ g < k, ∀ b < 11, bit x.val (11 * g + b) = σ g b) :
    (x ||| z).val < 2 ^ (11 * (k + 1)) ∧ ∀ g < k + 1, ∀ b < 11, bit (x ||| z).val (11 * g + b) = σ g b := by
  have lt : y.val <<< (11 * k) < 2 ^ (11 * (k + 1)) := by
    rw [Nat.shiftLeft_eq, mul_add, add_comm, pow_add]; exact Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos _)
  have hz : z.val = y.val <<< (11 * k) := by
    rw [hz, show (UScalar.cast .U128 y).val = y.val by simp, mul_comm, Nat.mod_eq_of_lt]
    exact lt.trans_le ((Nat.pow_le_pow_right two_pos (show _ ≤ 128 by omega)).trans_eq (by simp [U128.size, U128.numBits]))
  rw [UScalar.val_or, hz]
  refine ⟨Nat.or_lt_two_pow (I.1.trans_le (Nat.pow_le_pow_right two_pos (by omega))) lt, fun g hg b hb => ?_⟩
  by_cases c : g = k
  · rw [c, ← h, bit, bit, Nat.testBit_or, Nat.testBit_lt_two_pow (I.1.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
    simp [Nat.testBit_shiftLeft]
  · rw [← I.2 g (by omega) b hb, bit, bit, Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_false (by omega)]; simp
theorem residue_part_spec {s r} (h : Rowed s r) (m : Usize) (hm : m.val < 12) :
    residue_part s m ⦃ x => ∀ k, mask k = m.val → el x = ∑ p, G.treeWeight p ((r p).2 k) ⦄ := by
  unfold residue_part
  set σ : ℕ → ℕ → ZMod 2 := fun g b => ∑ t : Fin 11,
    bit (Faest.pmod (res (words s.rows.val[11 * g + t]!.val) m.val <<< t.val) (moduli (Fin.ofNat 11 g))) b with hσ
  have : residue_part_loop ⟨0#usize, params.GROUPS⟩ s m 0#u128 ⦃ x => ∀ g < 11, ∀ b < 11, bit x.val (11 * g + b) = σ g b ⦄ := by
    unfold residue_part_loop
    refine index_loop _ (fun k x => x.val < 2 ^ (11 * k) ∧ ∀ g < k, ∀ b < 11, bit x.val (11 * g + b) = σ g b) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro g it it' x hg e I
      have hg : g.val < 11 := by simpa using hg
      simp only [residue_part_loop.body, e, bind_tc_ok, lift, params.INDEX_BITS]
      step with share_spec s h.1 g m hg hm as ⟨y, y1, y2⟩
      step as ⟨i, hi⟩
      step as ⟨z, hz, _⟩
      exact ⟨_, rfl, pack_step hg y1 (by rw [hz, hi]) (fun b => by rw [y2, hσ, show (⟨g.val, hg⟩ : Fin 11) = Fin.ofNat 11 g.val from
        Fin.ext (Nat.mod_eq_of_lt hg).symm]) I⟩
    · rintro it it' x e I
      simp only [residue_part_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using I.2⟩
  step with this as ⟨x, hx⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (subset_sum_spec _ _ (by simp)) fun y hy k hk => ?_
  rw [hy, to_slice_val, show RESIDUE_WEIGHTS.val.length = 121 from RESIDUE_WEIGHTS.property, ← sum_row, Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun (g : Fin 11) _ => ?_
  have : ∀ t : Fin 11, G.treeWeight ⟨g, t⟩ ((r ⟨g, t⟩).2 k) = _ := fun t => by
    rw [← h.2 ⟨g, t⟩, ← idx_res, treeWeight_eq _ _ (res_lt ..)]
  refine .trans ?_ (sum_congr rfl fun t _ => (this t).symm)
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun (b : Fin 11) _ => ?_
  simp only [row]
  rw [← sum_smul, hx g g.2 b b.2, hk]
  simp only [hσ, Fin.ofNat_val_eq_self]
theorem product_part_spec (z : Array U64 312#usize) (m : Usize) (hm : m.val < 12) :
    product_part z m ⦃ x => el x = ∑ e : G.E, bit z.val[Crt.index e]!.val m.val • G.weight e ⦄ := by
  unfold product_part product_part_loop
  refine index_loop _ (fun k x => el x = ∑ n ∈ range k, bit z.val[n]!.val m.val • el PRODUCT_WEIGHTS.val[n]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e I
    have hi : i.val < 312 := by simpa using hi
    simp only [product_part_loop.body, e, bind_tc_ok, lift]
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb, _⟩
    have c := (and_one hb (o := 1#u64) rfl).1
    have : (b &&& 1#u64).val ≤ 1 := c ▸ Bool.toNat_le _
    step as ⟨g, hg⟩
    step as ⟨x', hx⟩
    exact ⟨_, rfl, by rw [sum_range_succ, hx, I, hg, c, bit_toNat, bang hw, bang ha]⟩
  · rintro it it' x e I
    simp only [product_part_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, show params.PRODUCTS.val = 312 by simp, ← sum_index]
    exact sum_congr rfl fun e _ => congrArg _ (weight_eq e).symm
theorem combine_spec {s r} (h : Rowed s r) (z : Array U64 312#usize) {Z : G.E → Vrf.Vole.Bits W.S.Mask}
    (hz : ∀ e m, bit z.val[Crt.index e]!.val (mask m) = Z e m) :
    combine s z ⦃ x => ∀ m, el x.val[mask (.inl m)]! = (Shape.tags (S := W.S) r Z).2 m ⦄ := by
  unfold combine
  simp only [MASKS_eq, bind_tc_ok]
  unfold combine_loop
  refine spec_mono (fill_loop _ (fun i x => ∀ m, mask (.inl m) = i → el x = (Shape.tags (S := W.S) r Z).2 m) _ _ _
    (by simp) (by simp) ?_ ?_) fun r hr m => hr.1 _ (by simp) (mask_lt _) m rfl
  · intro i it it' x _ hi e _ _
    have hi : i.val < 12 := by simpa using hi
    simp only [combine_loop.body, e, bind_tc_ok]
    step with residue_part_spec h i hi as ⟨a, ha⟩
    step with product_part_spec z i hi as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    refine ⟨c, fun m hm => ?_, by rw [hy]⟩
    rw [hc, ha _ hm, hb, ← hm]; simp only [hz]; rfl
  · intro it it' x e
    simp [combine_loop.body, e]
end VrfRefine.AsconRing
