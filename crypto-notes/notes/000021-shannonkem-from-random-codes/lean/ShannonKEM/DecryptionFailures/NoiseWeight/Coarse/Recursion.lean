import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.SharedPositions
/-! This file proves the two steps of a recursion that bounds the sum of a function of the noise
weight over all vectors with a given number of errors. The step `outStep` passes from `T` to `T + 1`
errors in positions where the vectors of the key have disjoint supports. The step `zoneStep` passes
from `j + 1` to `j` errors in positions where they may overlap. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting Basic Sum
variable {α β : Type} [Fintype α] [Fintype β] {l a e o Q T j t : ℕ} {P X X' W W' φ : ℕ → ℚ} {R z : ℚ}
/-- The function `φ` of the noise weight, when the errors `h` are added to the noise bits `σ`. -/
def val (u : Table (Fin l) β) (φ : ℕ → ℚ) (σ : Fin l → Bit) (h : β → Bit) : ℚ := φ (wt fun i => σ i + u i ⬝ᵥ h)
/-- Flipping one position either adds an error or removes one. -/
theorem sum_flips (u : Table (Fin l) β) (φ : ℕ → ℚ) (σ : Fin l → Bit) (T : ℕ) :
    ∑ x, S T (val u φ fun i => σ i + u i x) = (T + 1) * S (T + 1) (val u φ σ) +
      S T fun h => ∑ x, ind (h x = 1) * val u φ σ (tog h x) := by
  have flip (f x) : val u φ (fun i => σ i + u i x) f = val u φ σ (tog f x) := by
    simp only [val, dot_tog, add_assoc, add_comm (u _ x)]
  rw [S_up, ← S_add]
  simp only [S, flip, ← Finset.sum_add_distrib, ind01, ← add_mul, sub_add_cancel, one_mul,
    Finset.mul_sum]
  exact Finset.sum_comm
/-- For every `σ`, the number `X (wt σ)` bounds the average of `val u φ σ` over the vectors with `T`
errors. If `T` is positive, it exceeds this average by at least half as much as `P (wt σ)` exceeds
the average with one of the errors removed. -/
def Inv (u : Table (Fin l) β) (φ : ℕ → ℚ) (T : ℕ) (P X : ℕ → ℚ) : Prop := ∀ σ, S T (val u φ σ) ≤ Nat.choose (Nat.card β) T * X (wt σ) ∧
  T * Nat.choose (Nat.card β) T * P (wt σ) - (S T fun h => ∑ x, ind (h x = 1) * val u φ σ (tog h x)) ≤ 2 * T * (Nat.choose (Nat.card β) T * X (wt σ) - S T (val u φ σ))
/-- With no errors, the bound is `φ` itself. -/
theorem inv0 (u : Table (Fin l) β) : Inv u φ 0 P φ := fun σ => by
  rw [S_zero, S_zero, Fintype.sum_eq_zero _ fun x => by rw [ind_neg (show (0 : Bit) ≠ 1 by decide), Rat.zero_mul], Nat.choose_zero_right, val,
    show (fun i => σ i + u i ⬝ᵥ (fun _ => 0)) = σ from funext fun i => by rw [dot_zero fun _ => rfl, add_zero]]
  simp only [Rat.natCast_ofNat]; generalize φ _ = x; generalize P _ = y; keep; constructor <;> lin
/-- The condition `Out` carries the invariant from `T` to `T + 1` errors. Outside the zone an error
flips at most one noise bit. -/
theorem outStep {u : Table (Fin l) β} (hN : Nat.card β = l * a + e) (ha : ∀ i, (cn fun x => u i x = 1) = a) (hm : ∀ x, mu u x ≤ 1) (hT : l * a + e + 3 * T ≤ 2 * e)
    (ok : Out l a e T P X X') (h : Inv u φ T P X) : Inv u φ (T + 1) X X' := fun σ => by
  obtain ⟨v, g, h1, h2⟩ := ok
  have c0 := Rat.natCast_nonneg (a := Nat.choose (Nat.card β) T)
  have id := sum_flips u φ σ T
  have pt (x) : S T (val u φ fun i => σ i + u i x) ≤ S T (val u φ σ) + (Nat.choose (Nat.card β) T * v (wt σ) - S T (val u φ σ)) * mu u x - Nat.choose (Nat.card β) T * g (wt σ) * both (fun i => u i x) σ := by
    obtain ⟨p, ρ, e1, e2, e3, e4⟩ := parts σ fun i => u i x
    replace e3 : mu u x = both (fun i => u i x) σ + p := e3
    have b := (h fun i => σ i + u i x).1
    have m := hm x
    by_cases q : mu u x = 0
    · rw [show (fun i => σ i + u i x) = σ from funext fun i => by rw [wt_zero (f := fun i => u i x) q i, add_zero], q, show both (fun i => u i x) σ = 0 by omega, Rat.natCast_ofNat]
      generalize S T (val u φ σ) = s; keep; lin
    · rw [show mu u x = 1 by omega]
      refine Rat.le_trans b ?_
      generalize S T (val u φ σ) = s
      by_cases r : p = 0
      · have d := mul_le_mul_of_nonneg_left (h1 ρ (by omega)).2 c0
        rw [e2, show both (fun i => u i x) σ = 1 by omega, show wt σ = ρ + 1 by omega, r, Nat.zero_add, Rat.natCast_ofNat]; keep d; lin
      · have d := mul_le_mul_of_nonneg_left (h1 ρ (by omega)).1 c0
        rw [e2, show both (fun i => u i x) σ = 0 by omega, show wt σ = ρ by omega, show p + ρ = ρ + 1 by omega, Rat.natCast_ofNat, Rat.natCast_ofNat]; keep d; lin
  have s := Finset.sum_le_sum (s := .univ) fun i _ => pt i
  rw [id, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_const_eq_mul_card, ← Finset.mul_sum, ← Finset.mul_sum, sum_mu ha, sum_both ha] at s
  have d := mul_le_mul_of_nonneg_left (h2 (wt σ) (cn_le _)) c0
  have r := cast_choose_succ (Nat.card β) T
  obtain ⟨b1, b2⟩ := h σ
  have n1 : (Nat.card β : ℚ) = l * a + e := by rw [hN, Rat.natCast_add, Rat.natCast_mul]
  have n2 : (Nat.card β : ℚ) + 3 * T ≤ 2 * e := by rw [hN]; exact_mod_cast hT
  have n3 : (T : ℚ) ≤ Nat.card β := Rat.natCast_le_natCast.2 (by omega)
  have T0 := Rat.natCast_nonneg (a := T)
  rw [S_down, Nat.cast_succ]
  generalize (S T fun h => ∑ x, ind (h x = 1) * val u φ σ (tog h x)) = B at *
  generalize S T (val u φ σ) = s0 at *; generalize S (T + 1) (val u φ σ) = s1 at *
  generalize ((Nat.choose (Nat.card β) T : ℕ) : ℚ) = c at *; generalize ((Nat.choose (Nat.card β) (T + 1) : ℕ) : ℚ) = c' at *
  generalize X (wt σ) = x at *; generalize X' (wt σ) = x' at *; generalize P (wt σ) = p at *; generalize v (wt σ) = v' at *; generalize g (wt σ) = g' at *
  rw [n1] at s r n2 n3 ⊢
  generalize (l : ℚ) * a = m at *
  have k1 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ c * x - s0 by keep b1; lin)
  have k2 := mul_le_mul_of_nonneg_left n3 (show 0 ≤ c * x - s0 by keep b1; lin)
  have r1 := le_of_eq (congrArg (· * x) r)
  have r2 := le_of_eq (congrArg (· * x') r).symm
  exact ⟨Rat.le_of_mul_le_mul_left (c := T + 1) (by keep s d b2 k1 k2 r2; lin) (by keep T0; lin), by keep s d b2 k1 r1 r2; lin⟩
/-- This is the value assigned to a vector `f` of errors in the positions where the vectors of the
key may overlap. -/
def worth (u : Table (Fin l) α) (W : ℕ → ℚ) (s : ℚ) (f : α → Bit) : ℚ := W (noiseWeight u f) - s / 2 * pw u fun i k => u i ⬝ᵥ f ≠ (u k ⬝ᵥ f)
/-- The condition `Zone` moves a charge `R` on the vectors with `j + 1` errors in the zone to those
with `j`, and adds the new terms `G`. The limits on overlaps bound the effect of one error on
average over its position. -/
theorem zoneStep {u : Table (Fin l) α} {c s s' : ℚ} {cc : ℕ} {G : (α → Bit) → ℚ} (hD : Nat.card α = l * o) (ho : ∀ i, (cn fun x => u i x = 1) = o) (hQ : (∑ x, (2 : ℚ) ^ mu u x) ≤ 2 * (l * o) + Q)
    (hc : ∀ i k, i ≠ k → (cn fun x => u i x = 1 ∧ u k x = 1) ≤ cc) (hT : T ≤ l * a + e) (ok : Zone l a e o cc Q T j X W W' s s') (c0 : 0 ≤ c) (hG : ∀ f, G f ≤ c * X (noiseWeight u f))
    (hR : (l * a + e + 1 - T) * R ≤ T * c * S (j + 1) (worth u W s)) : R + S j G ≤ c * S j (worth u W' s') := by
  obtain ⟨v, g, y, r, δ, η, ⟨s0, -, s1, s2⟩, h1, h2, h3⟩ := ok
  have T0 := Rat.natCast_nonneg (a := T)
  have m : (S j fun f => T * (∑ x, ind (f x = 0) * worth u W s (tog f x)) + (j + 1) * (l * a + e + 1 - T) * X (noiseWeight u f)) ≤ S j fun f => (j + 1) * (l * a + e + 1 - T) * worth u W' s' f := S_le fun f q => by
    obtain ⟨y0, -, k1, k3, k2⟩ := h3 (noiseWeight u f) (cn_le _)
    have pt (x) : ind (f x = 0) * worth u W s (tog f x) ≤ W (noiseWeight u f) - y (noiseWeight u f) + (v (noiseWeight u f) - W (noiseWeight u f) - y (noiseWeight u f)) * mu u x - g (noiseWeight u f) * both (fun i => u i x) (fun i => u i ⬝ᵥ f) +
        y (noiseWeight u f) * 2 ^ mu u x - r * ind (f x = 1) + δ / 2 * (mu u x * (mu u x - 1)) - η * (both (fun i => u i x) (fun i => u i ⬝ᵥ f) * (mu u x - both (fun i => u i x) fun i => u i ⬝ᵥ f)) -
        s / 2 * (ind (f x = 0) * pw u fun i k => (u i ⬝ᵥ f) + u i x ≠ (u k ⬝ᵥ f) + u k x) := by
      obtain ⟨p, ρ, e1, e2, e3, e4⟩ := parts (fun i => u i ⬝ᵥ f) fun i => u i x
      replace e1 : noiseWeight u f = _ := e1
      replace e4 : noiseWeight u f + p ≤ l := e4
      replace e2 : noiseWeight u (tog f x) = p + ρ := (cn_congr fun i => by rw [dot_tog]).trans e2
      have b := place (n := noiseWeight u (tog f x)) h1 h2 y0 k1 k3 p _ (mu u x) (by omega) e3 (by omega) e4
      have d := (h3 (noiseWeight u (tog f x)) (cn_le _)).2.1
      simp only [worth, dot_tog]
      rw [ind01]
      generalize (2 : ℚ) ^ mu u x = Y at *; generalize W (noiseWeight u (tog f x)) = n at *; generalize pw u _ = Z
      generalize δ / 2 * _ = A at b ⊢; generalize η * _ = B at b ⊢
      by_cases z : f x = 1
      · rw [ind_pos z]; keep b d; lin
      · rw [ind_neg z]; keep b; lin
    have m := Finset.sum_le_sum (s := .univ) fun i _ => pt i
    have c1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cut_free ho hc (fun i => u i ⬝ᵥ f) q) s0) T0
    have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (pw_nonneg u fun i k => i ≠ k)) T0
    have c3 := mul_le_mul_of_nonneg_left s2 (pw_nonneg u fun i k => u i ⬝ᵥ f ≠ (u k ⬝ᵥ f))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_const_eq_mul_card, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← all_eq, sum_mu ho, sum_both ho, hD, ← cn_eq,
      show cn _ = j from q, Rat.natCast_mul, show (wt fun i => u i ⬝ᵥ f) = noiseWeight u f from rfl] at m
    have m := mul_le_mul_of_nonneg_left m T0
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ y0) T0
    rw [hD, Rat.natCast_mul] at c1
    generalize (∑ x, ind (f x = 0) * worth u W s (tog f x)) = n at *
    rw [worth]
    rw [cut_eq u fun i => u i ⬝ᵥ f] at c1 c3 ⊢
    generalize (∑ x, (2 : ℚ) ^ mu u x) = Y at *; generalize (pw u fun i k => i ≠ k) = A at *
    generalize (∑ x, ind (f x = 0) * pw u fun i k => (u i ⬝ᵥ f) + u i x ≠ (u k ⬝ᵥ f) + u k x) = Z at *
    generalize (∑ x, (both (fun i => u i x) (fun i => u i ⬝ᵥ f) : ℚ) * (mu u x - both (fun i => u i x) fun i => u i ⬝ᵥ f)) = B at *
    generalize noiseWeight u f = w at *; generalize ((j : ℚ) + 1) * (l * a + e + 1 - T) = k at *; generalize (l : ℚ) * o = D at *
    generalize (2 : ℚ) * o - 2 * cc - j = d1 at *; generalize D - 4 * o + 2 * cc = d2 at *
    keep m b k2 c1 c2 c3; lin
  rw [S_add, S_mul, S_mul, S_mul, ← S_up (worth u W s)] at m
  have b := S_le (j := j) fun f _ => hG f
  rw [S_mul] at b
  have n0 : (0 : ℚ) < l * a + e + 1 - T := by
    have := Rat.natCast_le_natCast.2 hT
    rw [Rat.natCast_add, Rat.natCast_mul] at this; keep this; lin
  have j0 : (0 : ℚ) < j + 1 := by have := Rat.natCast_nonneg (a := j); keep this; lin
  have m := mul_le_mul_of_nonneg_left m c0
  have b := mul_le_mul_of_nonneg_left b (Rat.le_of_lt (Rat.mul_pos j0 n0))
  have d := mul_le_mul_of_nonneg_left hR (Rat.le_of_lt j0)
  refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos j0 n0)
  generalize (l : ℚ) * a + e + 1 - T = n at *; generalize (j : ℚ) + 1 = i at *
  generalize S (j + 1) (worth u W s) = x1 at *; generalize S j (worth u W' s') = x2 at *; generalize (S j fun f => X (noiseWeight u f)) = x3 at *; generalize S j G = x4 at *
  keep m b d; lin
end ShannonKEM.NoiseLaw
