import NearLinearGoldreich.Shallow.Composition
import ThreeXors.IndependentFactors.ShallowCircuit.ShallowLabelsFromHypotheses

/-! # The weak pseudorandom function (Section 10)

Let D be about N^ξ = √z. One application of the generator lengthens the addresses by a fraction of about 1/D, so O(D)
applications double them. After O(D log z) applications they have 4N + 3 bits. Each application adds O(log z) to the
logarithm of the size of the branching program, and O(√z log² z) is less than z. -/
noncomputable section
namespace NearLinearGoldreich
open Filter Finset Pke Pke.WeakPrfs.Lin

/-- `reach m i` means that i steps reach the length m. If a step adds a fraction 1/D, then D steps double the length. -/
theorem doubling {reach : ℕ → ℕ → Prop} {D k₀ J : ℕ} (start : reach (D * k₀) 0)
    (step : ∀ k m i, k₀ ≤ k → D * k ≤ m → i < D * J → reach m i → reach (m + k) (i + 1)) : reach (D * (k₀ * 2 ^ J)) (D * J) := by
  suffices ∀ j ≤ J, reach (D * (k₀ * 2 ^ j)) (D * j) from this J le_rfl
  intro j
  induction j with
  | zero => simpa using start
  | succ j ih =>
    intro hj
    have inner : ∀ i ≤ D, reach (D * (k₀ * 2 ^ j) + i * (k₀ * 2 ^ j)) (D * j + i) := fun i => by
      induction i with
      | zero => simpa using ih (by omega)
      | succ i ih' =>
        intro hi
        have := Nat.mul_le_mul_left D hj
        rw [add_one_mul, ← add_assoc]
        exact step _ _ _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)) (Nat.le_add_right ..)
          (show D * j + i < D * J by rw [mul_add] at this; omega) (ih' (by omega))
    rw [show D * (k₀ * 2 ^ (j + 1)) = D * (k₀ * 2 ^ j) + D * (k₀ * 2 ^ j) by ring, mul_add_one]
    exact inner D le_rfl

/-- Suppose that the parities are hard at all lengths up to n, with addresses longer than pointers by a fraction 1/(2D). Let
2^d bound n, h and K. Then 4 D d applications of the generator give 2^n values. -/
theorem weakFunction_of_parities {b : ℝ} {q h n K D d L : ℕ} (w : Walk b q h) (pos : 0 < K) (hK : K ≤ 2 ^ d) (hh : h ≤ 2 ^ d)
    (hn : n ≤ 2 ^ d) (hd : 0 < d) (hD : 0 < D) (small : 4 * D * (4 * d) + 2 + 7 * d * (4 * D * d) ≤ n)
    (level : L + 13 * n * (4 * D * d) + 26 * n ≤ q)
    (hard : ∀ v m, D ≤ v → v ≤ n → m ≤ v + v / D / 2 → ParitiesHard m v K b (2 ^ q) (lv q)) :
    WeakFunction n (4 * D * (4 * d) + 2 + 7 * d * (4 * D * d)) L := by
  have step (k m m' i) (hk : 4 * d ≤ k) (long : 4 * D * k ≤ m) (hm : m ≤ n) (next : m' ≤ m + k) (hm' : m' ≤ n) (hi : i < 4 * D * d)
      (old : WeakFunction m (4 * D * (4 * d) + 2 + 7 * d * i) (L + 13 * n * (4 * D * d - i))) :
      WeakFunction m' (4 * D * (4 * d) + 2 + 7 * d * (i + 1)) (L + 13 * n * (4 * D * d - (i + 1))) := by
    rw [show 4 * D * d - i = 4 * D * d - (i + 1) + 1 by omega, mul_add_one, ← add_assoc] at old
    have size := Nat.mul_le_mul_left (7 * d) (show i + 1 ≤ _ from hi)
    have left := Nat.mul_le_mul_left (13 * n) (Nat.sub_le (4 * D * d) (i + 1))
    have := Nat.le_mul_of_pos_left k hD
    have := Nat.le_mul_of_pos_right D (show 0 < k by omega)
    rw [mul_assoc] at long
    have gain : 3 * k ≤ (m - 2 * d) / D := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_assoc, mul_comm k]; omega)
    rw [mul_add_one (7 * d)] at size ⊢
    rw [← add_assoc]
    exact old.compose w (hard (m - 2 * d) m' (by omega) (by omega) (by omega)) pos hK hh hd (by omega) hm' (by omega) (by omega) (by omega)
  have enough : n ≤ 4 * D * (4 * d * 2 ^ d) :=
    hn.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have all := doubling (D := 4 * D) (k₀ := 4 * d) (J := d)
    (reach := fun m i => WeakFunction (min m n) (4 * D * (4 * d) + 2 + 7 * d * i) (L + 13 * n * (4 * D * d - i)))
    (by rw [min_eq_left (by omega)]; exact .start _ _) fun k m i hk long hi old => by
      rcases Nat.le_total m n with le | le
      · exact step k _ _ i hk (by omega) (by omega) (by omega) (by omega) hi old
      · exact step (4 * d) _ _ i le_rfl (by omega) (by omega) (by omega) (by omega) hi old
  simpa only [min_eq_right enough, Nat.sub_self, mul_zero, add_zero] using all

/-- **Proposition 6.9.** Noisy parities give a shallow weak pseudorandom function. -/
theorem shallow_of_parities {g : ℕ} (hg : 12 ≤ g) (h : Parities (2 * g)) : AtAllLevels (Shallow g) := fun A => by
  obtain ⟨C, hard⟩ := h (2 * ((A + g) * 4))
  obtain ⟨v₀, hard⟩ := eventually_atTop.1 hard
  obtain ⟨e, he⟩ : ∃ e, e = (A + g) * (2 * C + 7) := ⟨_, rfl⟩
  have small : ∀ᶠ z : ℕ in atTop, 4 * (7 * (z.sqrt + 1)) * (4 * ((Nat.log 2 z + 1) * e)) + 2 +
      7 * ((Nat.log 2 z + 1) * e) * (4 * (7 * (z.sqrt + 1)) * ((Nat.log 2 z + 1) * e)) ≤ z := by growth
  filter_upwards [small, eventually_ge_atTop (v₀ * v₀ + 100)] with z small large
  -- The number D, and the polynomial X in z that bounds all parameters.
  have root : z ≤ (z.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' z).le
  have hv₀ : v₀ ≤ 7 * (z.sqrt + 1) := le_trans (Nat.le_sqrt.2 (by omega) : v₀ ≤ z.sqrt) (by omega)
  have zN : z ≤ z ^ g := Nat.le_self_pow (by omega) z
  have top : 4 * z ^ g + 3 ≤ (7 * (z.sqrt + 1)) ^ (2 * g) := by
    rw [mul_pow, pow_mul (z.sqrt + 1)]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.le_self_pow (show 2 * g ≠ 0 by omega) 7) (Nat.pow_le_pow_left root g))
  replace root := root.trans (Nat.pow_le_pow_left (show _ ≤ 7 * (z.sqrt + 1) by omega) 2)
  have hD : 0 < 7 * (z.sqrt + 1) := by omega
  have hd : 0 < (Nat.log 2 z + 1) * e := Nat.mul_pos (by omega) (he ▸ Nat.mul_pos (by omega) (by omega))
  have bound : (z ^ (A + g)) ^ (2 * C + 7) ≤ 2 ^ ((Nat.log 2 z + 1) * e) := by
    rw [← pow_mul, ← he]
    exact pow_le_pow_mul (Nat.lt_pow_succ_log_self one_lt_two z).le e
  generalize 7 * (z.sqrt + 1) = D at *
  generalize (Nat.log 2 z + 1) * e = d at *
  have high (v) (hv : D ≤ v) : (z ^ (A + g)) ^ 4 ≤ v ^ (2 * ((A + g) * 4)) := by
    rw [← pow_mul]
    exact pow_le_pow_mul (root.trans (Nat.pow_le_pow_left hv 2)) _
  have hL : z ^ A ≤ z ^ (A + g) := Nat.pow_le_pow_right (by omega) (by omega)
  have hN : z ^ g ≤ z ^ (A + g) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold Shallow
  generalize z ^ (A + g) = X at *
  generalize z ^ A = L at *
  generalize z ^ g = N at *
  have hX : 100 ≤ X := by omega
  have steps : 4 * D * d ≤ X := le_trans (Nat.le_mul_of_pos_left _ (show 0 < 7 * d by omega)) (by omega)
  have DX : D ≤ X := le_trans (le_trans (by omega) (Nat.le_mul_of_pos_right (4 * D) hd)) steps
  have below {i} (hi : i ≤ 2 * C + 7) : X ^ i ≤ 2 ^ d := (Nat.pow_le_pow_right (by omega) hi).trans bound
  obtain ⟨w⟩ := exists_walk (q := X ^ 4) hD (Nat.pow_pos (by omega))
  have length : 4 * N + 3 ≤ X ^ 2 := by monomial_bound hX
  refine (weakFunction_of_parities (K := X ^ (2 * C)) w (Nat.pow_pos (by omega)) (below (by omega))
    (le_trans (by monomial_bound hX) (below (i := 7) (by omega))) (length.trans (below (by omega))) hd hD (by omega)
    (by monomial_bound hX) fun v m low short hm Coin _ _ noise rate => ?_).hasWeakPrf small (by omega)
  have := div_le_surplus (r := 2 * g) (by omega) (hD.trans_le low) (short.trans top)
  exact (hard v (by omega) m _ _ (by omega) (pow_le_pow_mul (short.trans length) C) (one_div_pos.2 (Nat.cast_pos.2 hD))
    (bias_allowed hD (short.trans top)) Coin noise rate).mono (Nat.pow_le_pow_right two_pos (high v low)) (lv_le (high v low))

end NearLinearGoldreich
