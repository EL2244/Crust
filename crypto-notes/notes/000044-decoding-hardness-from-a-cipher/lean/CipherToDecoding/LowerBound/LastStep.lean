import CipherToDecoding.LowerBound.LeadingTerms
import CipherToDecoding.LowerBound.Order
import CipherToDecoding.LowerBound.Patterns
import Shared.Probability.Triangular

/-!
# Undoing the last step lowers the order

Lemma 17.5. The first half of the block is divided into places, each with one even position on top and a pattern of `m`
odd positions below it. The key bit on top reaches the bit of `u` that lies `2 l` positions lower exactly if ciphertext
and key agree on the first `l` bits of the pattern, and it reaches no higher place. So these tests are the leading
coefficients of bits of `u`, and tests that isolate one text give a polynomial in `u` with an odd sum.
-/

noncomputable section
namespace CipherToDecoding.LowerBound
open Complexity Finset Function

variable {I : Type} [Fintype I] {n m J N H : ℕ}

/-- The top position of the place `a`, and the positions of its pattern from the top down. -/
def position (m a : ℕ) : Option (Fin m) → ℕ
  | none => 2 * (a * (m + 1) + m)
  | some j => 2 * (a * (m + 1) + (m - 1 - j)) + 1

/-- The pattern of a block at the place `a`. -/
def pattern (m a : ℕ) (z : Block n) : Fin m → F2 := fun j => z (position m a (some j))

theorem place_le {a b : ℕ} (h : a < b) : a * (m + 1) + (m + 1) ≤ b * (m + 1) :=
  (Nat.succ_mul a _).ge.trans (Nat.mul_le_mul_right _ h)

/-- The places do not overlap. -/
theorem position_distinct (fits : 4 * (J * (m + 1)) ≤ n) :
    Injective2 fun (a : Fin J) o => (position m a o : ZMod n) := by
  intro a b o o' (same : (position m a o : ZMod n) = position m b o')
  have := place_le (m := m) a.2
  have := place_le (m := m) b.2
  have := @place_le m a b
  have := @place_le m b a
  rw [natCast_inj_of_lt (by cases o <;> simp only [position] <;> omega)
    (by cases o' <;> simp only [position] <;> omega)] at same
  obtain rfl : a = b := by cases o <;> cases o' <;> simp only [position] at same <;> omega
  cases o <;> cases o' <;> simp only [position] at same <;> simp <;> omega

/-! ## The bits of `u` as functions of the key bits on top -/

/-- The first `N` terms of formula (2.1) for the bit of `u` at the position `2 h`. -/
def truncated (N : ℕ) (z : Block n) (h : ℕ) : F2 :=
  ∑ l ∈ range N, vanishes (chain (2 * h : ℕ) l) z * z ((2 * h : ℕ) + (2 * l : ℕ))

theorem vanishes_chain (z : Block n) (h l : ℕ) :
    vanishes (chain (2 * h : ℕ) l) z = if ∀ j < l, z (2 * (h + j) + 1 : ℕ) = 0 then 1 else 0 := by
  rw [vanishes_eq_ite]
  refine if_congr ?_ rfl rfl
  simp only [chain, forall_mem_image, mem_range, ← Nat.cast_add, mul_add, add_assoc]

/-- Flipping an even position does not affect the chains of even positions, as long as they do not wrap around. -/
theorem truncated_flip (fits : 4 * N ≤ n) (z : Block n) {h c : ℕ} (hh : h < N) (hc : c < N) :
    truncated N (z + Pi.single ((2 * c : ℕ) : ZMod n) 1) h =
      truncated N z h + if h ≤ c then vanishes (chain (2 * h : ℕ) (c - h)) z else 0 := by
  obtain ⟨z', hz', flip⟩ : ∃ z' : Block n, z + Pi.single ((2 * c : ℕ) : ZMod n) 1 = z' ∧
      ∀ p : ℕ, p < n → z' p = z p + if p = 2 * c then 1 else 0 := by
    refine ⟨_, rfl, fun p hp => ?_⟩
    simp only [Pi.add_apply, Pi.single_apply, natCast_inj_of_lt hp (by omega : 2 * c < n)]
  have term (l : ℕ) (hl : l ∈ range N) : vanishes (chain (2 * h : ℕ) l) z' * z' ((2 * h : ℕ) + (2 * l : ℕ)) =
      vanishes (chain (2 * h : ℕ) l) z * z ((2 * h : ℕ) + (2 * l : ℕ)) +
        if 2 * h + 2 * l = 2 * c then vanishes (chain (2 * h : ℕ) l) z else 0 := by
    rw [mem_range] at hl
    have same : vanishes (chain (2 * h : ℕ) l) z' = vanishes (chain (2 * h : ℕ) l) z := by
      rw [vanishes_chain, vanishes_chain]
      refine if_congr (forall₂_congr fun j hj => ?_) rfl rfl
      rw [flip (2 * (h + j) + 1) (by omega), ite_eq_right (by omega), add_zero]
    rw [same, ← Nat.cast_add, flip (2 * h + 2 * l) (by omega)]
    split_ifs <;> ring
  have single : ∑ l ∈ range N, (if 2 * h + 2 * l = 2 * c then vanishes (chain (2 * h : ℕ) l) z else 0) =
      if h ≤ c then vanishes (chain (2 * h : ℕ) (c - h)) z else 0 := by
    rw [sum_eq_single_of_mem (c - h) (mem_range.2 (by omega : c - h < N))]
    · exact if_congr (by omega) rfl rfl
    · exact fun l _ ne => ite_eq_right (by omega)
  rw [hz', truncated, sum_congr rfl term, sum_add_distrib, single, truncated]

/-- The chain that leads to the top of a place compares the starts of the patterns. -/
theorem vanishes_pattern (C k : Block n) (a : ℕ) {l : ℕ} (hl : l ≤ m) :
    vanishes (chain (2 * (a * (m + 1) + (m - l)) : ℕ) l) (C + k) =
      if start l (pattern m a C) = start l (pattern m a k) then 1 else 0 := by
  rw [vanishes_chain]
  refine if_congr ?_ rfl rfl
  simp only [start_eq_iff, Pi.add_apply, LinearBits.add_eq_zero, pattern, position]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · have := h (l - 1 - j) (by omega)
    rwa [show a * (m + 1) + (m - l) + (l - 1 - j) = a * (m + 1) + (m - 1 - j) by omega] at this
  · have := h ⟨l - 1 - j, by omega⟩ (by dsimp only; omega)
    rwa [show a * (m + 1) + (m - l) + j = a * (m + 1) + (m - 1 - (l - 1 - j)) by omega]

/-- Flipping the key bit on top of the place `c` changes the bit of `u` that lies `2 l` positions lower exactly if the
patterns start alike, and changes no bit of `u` in a higher place. -/
theorem truncated_flip_top (hN : N = J * (m + 1)) (fits : 4 * N ≤ n) (C k : Block n) {c a : Fin J} (le : c ≤ a)
    (l : Fin (m + 1)) : truncated N (C + (k + Pi.single (position m c none : ZMod n) 1)) (a * (m + 1) + (m - l)) =
      truncated N (C + k) (a * (m + 1) + (m - l)) +
        if a = c then if start l (pattern m a C) = start l (pattern m a k) then 1 else 0 else 0 := by
  have := place_le (m := m) a.2
  have := place_le (m := m) c.2
  rw [position, ← add_assoc C, truncated_flip fits _ (by omega) (by omega)]
  rcases le.eq_or_lt with same | lt
  · rw [same, ite_eq_left (by omega), ite_eq_left rfl, show a * (m + 1) + m - (a * (m + 1) + (m - l)) = l.val by omega,
      vanishes_pattern _ _ _ l.is_le]
  · have := place_le (m := m) (a := c) (b := a) lt
    rw [ite_eq_right (by omega), ite_eq_right lt.ne']

/-! ## The lemma -/

variable [NeZero n]

/-- Most lists of ciphertexts are varied. -/
theorem pr_not_varied_patterns (fits : 4 * (2 * H * (m + 1)) ≤ n) (few : Fintype.card I ≤ 2 ^ H) :
    ((unif (I → Block n)).pr fun C => ¬Varied fun (a : Fin (2 * H)) s => pattern m a (C s)) ≤ Real.exp 1 / 2 ^ H :=
  (pr_unif_comp ((law_comp (law_pi_unif fun _ : I => law_table (Ω := F2)
    (e := fun (a : Fin (2 * H)) (j : Fin m) => (position m a (some j) : ZMod n)) fun _ _ _ _ same =>
      (position_distinct fits same).imp_right fun h => Option.some.inj h) (Equiv.piComm _)).trans
        (law_bijective (Equiv.bijective _))) fun Y => ¬Varied Y).trans_le (pr_not_varied few)

/-- Under most keys, some product of at most `d` truncated bits of `u` has an odd sum. -/
theorem Varied.pr_not_oddProduct {C : I → Block n} (varied : Varied fun (a : Fin (2 * H)) s => pattern m a (C s))
    {r d : ℕ} (hN : N = 2 * H * (m + 1)) (long : r + 18 ≤ m) (fits : 4 * (2 * H * (m + 1)) ≤ n)
    (few : Fintype.card I ≤ (2 ^ r) ^ d) {w : I → F2} (nonzero : w ≠ 0) :
    ((unif (Block n)).pr fun k => ¬OddProduct w d fun (a : Fin (2 * H)) (l : Fin (m + 1)) s =>
      truncated N (C s + k) (a * (m + 1) + (m - l))) ≤ 2 ^ d * (1 - 1 / 2 ^ 20 / 2) ^ H := by
  let u (k : Block n) (a : Fin (2 * H)) (l : Fin (m + 1)) (s : I) := truncated N (C s + k) (a * (m + 1) + (m - l))
  have flip (k : Block n) (c a : Fin (2 * H)) (o) :
      (k + Pi.single (position m c none : ZMod n) 1 : Block n) (position m a o) =
        k (position m a o) + if a = c ∧ o = none then 1 else 0 := by
    rw [Pi.add_apply, Pi.single_apply]
    exact congrArg _ (if_congr ⟨fun h => position_distinct fits h, fun h => by rw [h.1, h.2]⟩ rfl rfl)
  have leading := pr_oddProduct_leading_le w d (fun c => (Pi.single (position m c none : ZMod n) 1 : Block n))
    (fun k a => k (position m a none)) u
    (fun k a l s => if start l (pattern m a (C s)) = start l (pattern m a k) then 1 else 0)
    (fun k c a => by simp only [flip, and_true])
    (fun k c a l s => by
      have : pattern m a (k + Pi.single (position m c none : ZMod n) 1) = pattern m a k :=
        funext fun j => (flip k c a (some j)).trans (by simp [pattern])
      rw [this])
    fun k c a l s le => truncated_flip_top hN (hN ▸ fits) (C s) k le l
  -- the leading terms are the tests that isolate a text
  obtain ⟨s, hs⟩ := ne_iff.1 nonzero
  have isolated := varied.pr_not_isolated long
    (T := {s | w s = 1}) ⟨s, mem_filter.2 ⟨mem_univ _, F2.eq_one_of_ne_zero hs⟩⟩ ((card_le_univ _).trans few)
  have key : (law fun (k : Block n) (a : Fin (2 * H)) => (k (position m a none), pattern m a k)) = unif _ :=
    (law_comp (law_table (Ω := F2) (position_distinct fits))
      (Equiv.piCongrRight fun _ => Equiv.piOptionEquivProd (β := fun _ : Option (Fin m) => F2))).trans
        (law_bijective (Equiv.bijective _))
  rw [← pr_unif_comp key] at isolated
  simp only [← F2.sum_smul_eq, smul_eq_mul] at isolated
  rw [Law.pr_not] at isolated ⊢
  exact (sub_le_sub_left leading 1).trans isolated

/-- **Lemma 17.5.** For a varied list, every non-empty set of the ciphertexts has order at most `d` once the last
step is undone, under most final keys. -/
theorem Varied.pr_order (odd : n % 2 = 1) {C : I → Block n}
    (varied : Varied fun (a : Fin (2 * H)) s => pattern m a (C s))
    {r d : ℕ} (pos : 0 < H) (long : r + 18 ≤ m) (fits : 4 * (2 * H * (m + 1)) ≤ n) (few : Fintype.card I ≤ (2 ^ r) ^ d)
    {w : I → F2} (nonzero : w ≠ 0) :
    ((unif (Block n)).pr fun k => ¬OrderLE w (fun s => chiInv (C s + k)) d) ≤
      2 ^ d * (1 - 1 / 2 ^ 20 / 2) ^ H + Fintype.card I * (n * (1 / 2 ^ (H + 1))) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * H * (m + 1) := ⟨_, rfl⟩
  have large : 2 * H ≤ N := hN ▸ Nat.le_mul_of_pos_right _ m.succ_pos
  let u (k : Block n) (a : Fin (2 * H)) (l : Fin (m + 1)) (s : I) := truncated N (C s + k) (a * (m + 1) + (m - l))
  refine (Law.pr_le_add _ (F := fun k => ¬OddProduct w d (u k))
    (G := fun k => ∃ s i, vanishes (chain i N) (C s + k) ≠ 0) fun k high => ?_).trans (add_le_add ?_ ?_)
  · -- without long chains the truncated bits are the bits of `u`
    by_contra! both
    obtain ⟨⟨A, l, small, sum⟩, short⟩ := both
    have exact (s h) : chiInv (C s + k) (2 * h : ℕ) = truncated N (C s + k) h := by
      rw [chi_unroll (chiInv (C s + k)) _ N, chi_chiInv odd, short, zero_mul, add_zero, truncated]
    exact high ⟨fun v => ∏ a ∈ A, v (2 * (a * (m + 1) + (m - l a)) : ℕ),
      (DegLE.prod A fun a _ => DegLE.apply _).mono (by simpa), by simpa only [exact] using sum⟩
  · exact varied.pr_not_oddProduct hN long fits few nonzero
  · refine Law.pr_exists_le_card_mul_const _ fun s => (Law.pr_exists_le_card_mul_const _ fun i => ?_).trans_eq
      (congrArg (· * _) (congrArg _ (ZMod.card n)))
    exact (pr_unif_comp (law_add_left (C s)) fun z => vanishes (chain i N) z ≠ 0).trans_le
      (pr_vanishes_le (by rw [card_chain i (by omega)]; omega))

end CipherToDecoding.LowerBound
