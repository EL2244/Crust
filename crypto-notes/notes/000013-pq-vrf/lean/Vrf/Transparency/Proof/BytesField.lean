import Vrf.Transparency.Statement.Bytes.Builder
/-! The labels' field and its 320 bits. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Vrf.Math Vrf.Vole Polynomial Finset

theorem testBit_sum {ι : Type} [DecidableEq ι] {pos : ι → ℕ} (h : pos.Injective) (b : ι → F2) (s : Finset ι) (i : ℕ) :
    (∑ k ∈ s, (b k).val * 2 ^ pos k).testBit i = decide (∃ k ∈ s, pos k = i ∧ b k = 1) := by
  have e : ∑ k ∈ s, (b k).val * 2 ^ pos k = ∑ n ∈ (s.filter (b · = 1)).image pos, 2 ^ n := by
    rw [sum_image fun _ _ _ _ e => h e, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) (b k) with c | c <;> rw [c]
    · exact (zero_mul _).trans (if_neg (by decide)).symm
    · exact (one_mul _).trans (if_pos rfl).symm
  rw [e, Bool.eq_iff_iff, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp only [mem_image, mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨k, h, e⟩ => ⟨k, h.1, e, h.2⟩, fun ⟨k, h, e, e'⟩ => ⟨k, ⟨h, e'⟩, e⟩⟩
theorem numb_at {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) (b : Bits ι) (k : ι) : bit (numb pos b) (pos k) = b k := by
  classical
  rw [bit, numb, testBit_sum h]
  simp only [mem_univ, true_and, h.eq_iff, exists_eq_left, decide_eq_true_eq]
  generalize b k = c; revert c; decide
theorem numb_off {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) (b : Bits ι) {i : ℕ} (n : ∀ k, pos k ≠ i) :
    bit (numb pos b) i = 0 := by
  classical
  rw [bit, numb, testBit_sum h]; simp [n]
theorem ext_bit {x y : ℕ} (h : ∀ i, bit x i = bit y i) : x = y := poly_injective (by ext i; simp [h])
theorem bit_low (x n i : ℕ) : bit (x % 2 ^ n) i = if i < n then bit x i else 0 := by
  simp only [bit, Nat.testBit_mod_two_pow]; by_cases h : i < n <;> simp [h]
theorem testBit_iff (x i : ℕ) : x.testBit i = true ↔ bit x i = 1 := by unfold bit; cases x.testBit i <;> simp

theorem place_injective : Function.Injective fun b : Fin 5 × ZMod 64 => 64 * b.1.val + b.2.val := fun a b h => by
  have := a.2.val_lt; have := b.2.val_lt
  exact Prod.ext (Fin.ext (by dsimp only at h; omega)) (ZMod.val_injective _ (by dsimp only at h; omega))
theorem lanes_el (x : ℕ) (i : Fin 5) (j : ZMod 64) : F320.lanes (el x) i j = bit x (64 * i + j.val) := by
  rw [el, LinearEquiv.apply_symm_apply]
theorem bit_num320 (a : F320) (i : Fin 5) (j : ZMod 64) : bit (num320 a) (64 * i + j.val) = F320.lanes a i j :=
  numb_at place_injective (fun b => F320.lanes a b.1 b.2) (i, j)
theorem el_num320 (a : F320) : el (num320 a) = a := F320.lanes.injective (by ext i j; rw [lanes_el, bit_num320])
theorem split320 {n : ℕ} (h : n < 320) : ∃ (i : Fin 5) (j : ZMod 64), n = 64 * i + j.val :=
  ⟨⟨n / 64, by omega⟩, n, by rw [ZMod.val_natCast]; dsimp only; omega⟩
theorem num320_el (x : ℕ) : num320 (el x) = x % 2 ^ 320 := ext_bit fun n => by
  rw [bit_low]; split
  · obtain ⟨i, j, rfl⟩ := split320 ‹_›; rw [bit_num320, lanes_el]
  · exact numb_off place_injective _ fun k => by have := k.2.val_lt; omega
theorem num320_lt_pow (a : F320) : num320 a < 2 ^ 320 := by
  rw [← el_num320 a, num320_el]; exact Nat.mod_lt _ (by positivity)
theorem el_mod (x : ℕ) : el (x % 2 ^ 320) = el x := by rw [← num320_el, el_num320]
theorem poly_sum {w n : ℕ} (h : w < 2 ^ n) : poly w = ∑ j ∈ range n, bit w j • X ^ j := by
  ext i
  simp only [coeff_poly, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split
  · rfl
  · exact bit_of_lt h (by omega)
/-- An element from five words. -/
theorem el_words (x : ℕ) (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 64) (h : ∀ i < 5, ∀ j < 64, bit x (64 * i + j) = bit (w i) j) :
    el x = ∑ i ∈ range 5, AdjoinRoot.mk f320 (poly (w i)) * AdjoinRoot.root f320 ^ (64 * i) := by
  rw [el, F320.lanes_symm, ← Fin.sum_univ_eq_sum_range fun i => AdjoinRoot.mk f320 (poly (w i)) * AdjoinRoot.root f320 ^ (64 * i)]
  refine sum_congr rfl fun i _ => ?_
  rw [poly_sum (hw i), map_sum, sum_mul, ← Fin.sum_univ_eq_sum_range fun j =>
    AdjoinRoot.mk f320 (bit (w i) j • X ^ j) * AdjoinRoot.root f320 ^ (64 * i.val)]
  refine sum_congr rfl fun (j : Fin 64) _ => ?_
  rw [← AdjoinRoot.smul_mk, map_pow, AdjoinRoot.mk_X, smul_mul_assoc, ← pow_add, add_comm j.val, ← h i i.2 j j.2]; rfl
theorem root_320 : AdjoinRoot.root f320 ^ 320 = AdjoinRoot.mk f320 (poly 27) := by
  have : AdjoinRoot.mk f320 (poly m320) = 0 := by rw [poly_320, AdjoinRoot.mk_self]
  rw [show m320 = 2 ^ 320 ^^^ 27 by decide +kernel, poly_xor, poly_two_pow, map_add, map_pow, AdjoinRoot.mk_X] at this
  exact CharTwo.add_eq_zero.1 this
theorem inv_eq_pow (a : F320) : a ^ (2 ^ 320 - 2) = a⁻¹ := by
  by_cases h : a = 0
  · rw [h, inv_zero, zero_pow (by decide +kernel)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 ^ 320 - 2 + 1 = 2 ^ 320 - 1 by decide +kernel, ← F320.card, FiniteField.pow_card_sub_one_eq_one a h]
end Vrf.Transparency.Bytes
