import RandomizedEncodings.Narrowing.Crossing
import RandomizedEncodings.Sums.ShortSums
import RandomizedEncodings.SmallCircuits

/-! # Crossing a wide slice (Lemma 11.2)

Everything is measured in one parameter `t = 2 ^ l`, the paper's `√m`. Slices of depth `t⁴` are small circuits, and one
link crosses them. After `s` rounds of narrowing we cross slices of depth `t ^ (s + 4)` and width `2 ^ t ^ (s + 6)`,
still with about one link for every `t⁴` layers. The rate of a link is only about `2 ^ t²`. -/

noncomputable section

namespace RandomizedEncodings.Narrowing

open Complexity Finset Filter

/-- The bottom of the recursion: Proposition 9.4 crosses a small slice by one link. -/
theorem crosses_small : ∃ C : ℕ, ∀ ϰ ρ m h d : ℕ, 2 ≤ d → h + (m * h + 1) ≤ d → d ^ C ≤ ϰ → d ^ C ≤ 2 ^ ρ →
    CrossesSlices ϰ ρ (d ^ C) 1 m h := by
  classical
  obtain ⟨C, small⟩ := link_of_hasDepth
  refine ⟨C, fun ϰ ρ m h d hd hsize hϰ hρ Y O S hO => ?_⟩
  obtain ⟨V, hV, leaves, formulas⟩ := HasDepth.exists_layer (d := 0) (e := h) fun f hf =>
    (hO.hasDepth f hf).mono (zero_add h).ge
  obtain ⟨Z, hZ, hcard, link⟩ := small d hd Y V <|
    calc #V ≤ 2 ^ (m * h) * 2 ^ h := hV.trans (Nat.mul_le_mul_right _ hO.card_le)
      _ ≤ 2 ^ d := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have spans : Submodule.span F2 (V : Set (Y → F2)) ≤ parities S :=
    Submodule.span_le.2 fun v hv => mem_parities_of_hasDepth_zero (leaves v hv)
  refine ⟨Z, fun z hz => spans (hZ z hz), hcard, fun ψ hψ => .of_link ((link ψ ?_).mono hϰ hρ subset_rfl)⟩
  refine (HasDepth.of_mem_span (v := fun o : ↥(insert 1 O) => o.1)
    (Submodule.span_mono (fun o ho => ?_) hψ) ?_ fun ⟨o, ho⟩ => ?_).mono hsize
  · exact ⟨⟨o, by simpa using ho⟩, rfl⟩
  · have := card_insert_le 1 O; have := hO.card_le; have := Nat.two_pow_pos (m * h)
    rw [Fintype.card_coe]
    omega
  · obtain rfl | ho := mem_insert.1 ho
    exacts [.const 1, formulas o ho]

/-- Narrowing a slice of depth `t ^ (i + 4)` takes `8 tⁱ` links and multiplies the depth by `L = O(log t)`. -/
theorem narrows : ∃ C : ℕ, ∀ ϰ ρ l t i L : ℕ, t = 2 ^ l → C < l → t ^ (2 * C) ≤ ϰ → 4 * C * l ^ 2 * t ^ 2 ≤ ρ →
    16 * (C + i + 4) * l ≤ L →
    Narrows ϰ ρ (8 * C * t ^ (i + 6)) (8 * t ^ i) (t ^ 2) (t ^ (i + 4)) (L * t ^ (i + 4)) := by
  obtain ⟨C, short_sums⟩ := Sums.short_sums
  refine ⟨C, fun ϰ ρ l t i L ht hl hϰ hρ hL => ?_⟩
  have power (i : ℕ) : 2 ^ (l * i) = t ^ i := by rw [ht, pow_mul]
  have hlt : l < t ^ 2 := (ht ▸ Nat.lt_two_pow_self : l < t).trans_le (Nat.le_self_pow two_ne_zero t)
  have hlog : Nat.log 2 (t ^ 2) = l * 2 := by rw [← power, Nat.log_pow one_lt_two]
  obtain ⟨K, _, _, _, card, short⟩ := short_sums (t ^ 2) ϰ ρ (l * i + 2) (by omega) (by omega) (by rwa [← pow_mul])
    (by rw [hlog]; linarith)
  let _ := ZMod.algebra K 2
  have passes : 2 ^ (l * i + 2 + 1) = 8 * t ^ i := by rw [← power]; ring
  rw [passes] at card short
  rw [show C * (t ^ 2) ^ 3 * (8 * t ^ i) = 8 * C * t ^ (i + 6) by ring,
    show (t ^ 2) ^ 2 * 2 ^ (l * i + 2) = 4 * t ^ (i + 4) by rw [pow_add 2, power]; ring] at short
  rw [show (t ^ 2) ^ 2 * (8 * t ^ i) = 8 * t ^ (i + 4) by ring] at card short
  have hh : 1 ≤ t ^ (i + 4) := power _ ▸ Nat.one_le_two_pow
  have hC : C ≤ C * l := Nat.le_mul_of_pos_right C (by omega)
  refine narrows_of_shortens (j := l * (i + 4) + 3) short (by omega)
    (card ▸ Nat.pow_le_pow_right two_pos (by omega)) (by rw [card, pow_add 2, power, mul_comm]; rfl) (by omega) ?_ ?_
  · calc _ ≤ (C + (l * i + 2) + 2) * (8 * t ^ (i + 4)) + (l * (i + 4) + 3) * t ^ (i + 4) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hh) _
      _ = (8 * C + 9 * (l * i) + 4 * l + 35) * t ^ (i + 4) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (l * i), Nat.zero_le C])
  · rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (l * i), Nat.zero_le C])

theorem eventually_mul_pow_le (A k : ℕ) : ∀ᶠ l in atTop, A * l ^ k ≤ 2 ^ l := by
  filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt k one_lt_two).const_mul_left (A : ℝ)).eventuallyLE] with l h
  exact_mod_cast (by simpa using h : (A * l ^ k : ℝ) ≤ 2 ^ l)

/-- **Lemma 11.2**, with the bounds that follow it in the paper. -/
theorem crosses_wide : ∃ C : ℕ, ∀ s > C, ∃ A ≥ 1, ∀ᶠ l in atTop, ∀ t, t = 2 ^ l →
    CrossesSlices (t ^ (C + 1)) (A * l ^ 2 * t ^ 2) (A * t ^ (s + 6)) ((A * l * t) ^ s) (t ^ 2) (t ^ (s + 4)) := by
  obtain ⟨C₁, narrows⟩ := narrows
  obtain ⟨C₂, small⟩ := crosses_small
  refine ⟨2 * C₁ + 8 * C₂, fun s hs => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 32 * (C₁ + s + 4) + 8 * C₂ + 2 ^ s := ⟨_, rfl⟩
  have := Nat.two_pow_pos s
  refine ⟨A, by omega, ?_⟩
  filter_upwards [eventually_gt_atTop C₁, eventually_mul_pow_le (32 * (C₁ + s + 4)) 1] with l hl hlt t ht
  rw [← ht, pow_one] at hlt
  have hL : 8 ≤ 16 * (C₁ + s + 4) * l := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have ht2 : 2 ≤ t := by linarith
  have le_pow {a b : ℕ} (h : a ≤ b) : t ^ a ≤ t ^ b := Nat.pow_le_pow_right (by omega) h
  have size : t ^ 4 + (t ^ 2 * t ^ 4 + 1) ≤ t ^ 8 := by
    linarith [le_pow (by omega : 0 ≤ 6), le_pow (by omega : 4 ≤ 6),
      Nat.mul_le_mul_right (t ^ 6) (Nat.pow_le_pow_left ht2 2)]
  have rate : (t ^ 8) ^ C₂ ≤ 2 ^ (A * l ^ 2 * t ^ 2) :=
    calc (t ^ 8) ^ C₂ = 2 ^ (8 * C₂ * l) := by rw [← pow_mul, ht, ← pow_mul']
      _ ≤ _ := Nat.pow_le_pow_right two_pos <|
        (Nat.mul_le_mul (by omega : 8 * C₂ ≤ A) (Nat.le_self_pow two_ne_zero l)).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have base := small (t ^ (2 * C₁ + 8 * C₂ + 1)) _ (t ^ 2) (t ^ 4) (t ^ 8) (ht2.trans (Nat.le_self_pow (by omega) t))
    size (by rw [← pow_mul]; exact le_pow (by omega)) rate
  refine (base.rounds (L := 16 * (C₁ + s + 4) * l) (C := 8 * C₁) (by omega) (by linarith) s fun i hi =>
    ⟨8 * t ^ i, Nat.mul_le_mul_right _ hL, ?_⟩).mono ?_ ?_
  · exact narrows _ _ l t i _ ht hl (le_pow (by omega)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      (Nat.mul_le_mul_right _ (by omega))
  · calc _ ≤ 2 * (8 * C₁) * t ^ (s + 6) + 2 ^ s * t ^ (s + 6) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (by rw [← pow_mul]; exact le_pow (by omega))) _
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [← mul_assoc 2]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) s

end RandomizedEncodings.Narrowing
