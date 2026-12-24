import VrfRefine.LatticeVrf.Proof.U256
import VrfRefine.LatticeVrf.Proof.Flat
import Vrf.Lattice.Proof.Bytes.Coef
/-! # The parts of Dot -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open function
theorem degree_val : ring.DEGREE.val = 256 := by simp [ring.DEGREE]
theorem scalars_val : params.SCALARS.val = 4 := by simp [params.SCALARS]
theorem limbs_val : LIMBS.val = 8 := by simp [LIMBS]
theorem limb_bits_val : LIMB_BITS.val = 25 := by simp [LIMB_BITS]
theorem value_bits_val : params.VALUE_BITS.val = 200 := by simp [params.VALUE_BITS]
theorem get_set {α : Type} [Inhabited α] (l : List α) {i : ℕ} (h : i < l.length) (v : α) (k : ℕ) :
    (l.set i v)[k]! = if k = i then v else l[k]! := by
  split
  · subst_vars; simp [h]
  · rename_i e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem get_bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} {h : i < l.length} {x : α} (e : x = l[i]) : x = l[i]! := by
  rw [e, getElem!_pos l i h]
/-- Entry n of the vector whose inner product with f is coefficient i of z·f. -/
def column (z : Poly) (i n : ℕ) : ℤ := if n ≤ i then (z.val[i - n]!).val else -(z.val[256 + i - n]!).val
theorem coefficient_map_spec (z : Poly) (i : Usize) (hi : i.val < 4) (hz : In (-2 ^ 23) (2 ^ 23) z) :
    coefficient_map z i ⦃ r => ∀ n < 256, (r.val[n]!).val = column z i.val n ⦄ := by
  unfold coefficient_map coefficient_map_loop0 coefficient_map_loop1
  have := degree_val
  step as ⟨j, hj⟩
  refine WP.spec_bind (fill_loop _ (fun n v => v.val = column z i.val n) _ _ _ (by simp) (by scalar_tac) ?_ ?_) ?_
  · intro n it it' x _ hn e _ _
    simp only [coefficient_map_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    step as ⟨v, hv⟩
    step as ⟨a, ha⟩
    exact ⟨v, by rw [column, if_pos (by omega), get_bang hv, hk], by rw [ha]⟩
  · intro it it' x e
    simp only [coefficient_map_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  rintro m ⟨h1, -⟩
  step as ⟨j', hj'⟩
  refine WP.spec_mono (fill_loop _ (fun n v => v.val = column z i.val n) _ _ _ (by omega) (by scalar_tac) ?_ ?_) ?_
  · intro n it it' x _ hn e _ _
    simp only [coefficient_map_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k', hk'⟩
    step as ⟨k, hk⟩
    step as ⟨v, hv⟩
    have := hz k.val (by omega)
    rw [← get_bang hv] at this
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    exact ⟨w, by rw [column, if_neg (by omega), hw, get_bang hv, show k.val = 256 + i.val - n.val by omega], by rw [ha]⟩
  · intro it it' x e
    simp only [coefficient_map_loop1.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  rintro r ⟨h2, h3⟩ n hn
  by_cases c : n < j'.val
  · rw [h3 n (.inl c)]; exact h1 n (by simp) (by omega)
  · exact h2 n (by omega) (by omega)
theorem inner_product_spec (a b : Poly) (ha : In 0 (2 ^ 25) a) (hb : In (-2 ^ 23) (2 ^ 23) b) : inner_product a b ⦃ r =>
    r.val = ∑ n ∈ Finset.range 256, (a.val[n]!).val * (b.val[n]!).val ∧ |r.val| ≤ 256 * 2 ^ 48 ⦄ := by
  unfold inner_product inner_product_loop
  have := degree_val
  refine index_loop _ (fun k (s : I64) => s.val = ∑ n ∈ Finset.range k, (a.val[n]!).val * (b.val[n]!).val ∧ |s.val| ≤ (k : ℤ) * 2 ^ 48) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro n it it' s hn e ⟨h1, h2⟩
    simp only [inner_product_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have h3 := ha n.val (by omega); have h4 := hb n.val (by omega)
    rw [← get_bang hx] at h3; rw [← get_bang hy] at h4
    have m : |x.val * y.val| ≤ 2 ^ 25 * 2 ^ 23 := by
      rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by omega, h3.2⟩) (abs_le.2 h4) (abs_nonneg _) (by norm_num)
    rw [abs_le] at m h2
    have ex : (IScalar.cast .I64 x).val = x.val := by simp
    have ey : (IScalar.cast .I64 y).val = y.val := by simp
    step as ⟨p, hp⟩
    rw [ex, ey] at hp
    step as ⟨t, ht⟩
    exact ⟨_, rfl, by rw [Finset.sum_range_succ, ht, hp, h1, get_bang hx, get_bang hy], by rw [abs_le]; push_cast; omega⟩
  · rintro it it' s e h
    simp only [inner_product_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, by rw [this] at h; exact h⟩
theorem column_sum (z a : Poly) {i : ℕ} (hi : i < 256) :
    ∑ n ∈ Finset.range 256, (a.val[n]!).val * column z i n = at' (poly z * poly a) i := by
  rw [at'_of_lt _ hi, Digest.Poly.mul_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [poly, Digest.Poly.of_apply, Digest.Poly.sub_val, Digest.Poly.sign, Fin.le_def, column]
  split_ifs <;> ring
def horner (s : ℕ → ℤ) : ℕ → ℤ | 0 => 0 | k + 1 => horner s k * 2 ^ 25 + s (7 - k)
theorem join_limbs_spec (s : Array I64 8#usize) :
    join_limbs s ⦃ r => (num r : ℤ) = (∑ j ∈ Finset.range 8, 2 ^ (25 * j) * (s.val[j]!).val) % 2 ^ 200 ⦄ := by
  unfold join_limbs join_limbs_loop
  have := limbs_val; have := limb_bits_val; have := value_bits_val
  refine WP.spec_bind (index_loop _ (fun k t => (num t : ℤ) = horner (fun j => (s.val[j]!).val) k % 2 ^ 256)
    (fun t => (num t : ℤ) = horner (fun j => (s.val[j]!).val) 8 % 2 ^ 256) _ _ _ (by simp) (by simp [num_zero, horner]) ?_ ?_) ?_
  · rintro n it it' t hn e h
    simp only [join_limbs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, hu, horner, limb_bits_val, show 7 - n.val = j.val by omega, ← get_bang hx]
    push_cast [hv, h]
    exact ((Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul_right _)).add (Int.mod_modEq _ _)
  · rintro it it' t e h
    simp only [join_limbs_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, by rwa [limbs_val] at h⟩
  intro t ht
  step as ⟨r, hr⟩
  rw [hr, value_bits_val, Int.natCast_mod, ht, Nat.cast_pow, Nat.cast_ofNat, Int.emod_emod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]
  congr 1
  simp only [horner, Finset.sum_range_succ, Finset.sum_range_zero]
  ring
end VrfRefine.LatticeVrf
