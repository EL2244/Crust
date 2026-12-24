import ThreeXors.IndependentFactors.ShallowCircuit.EncryptingUnderLabelPairs
import ThreeXors.IndependentFactors.ShallowCircuit.LabelsOfSmallDepth
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses

/-! # Shallow labels and the selection of tables, at given levels of security

Proposition 16.11 (`labels`) and Corollary 16.21 (`carriesAll_of_weakPrf`). They restate Lemma 16.10 and Proposition
16.20 with all sizes and losses bounded by powers of two, which is how the choice of parameters uses them. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs.Lin
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

/-- A loss of `X ≤ 2 ^ x`, added to the size and multiplied into the advantage, costs at most `x + 2` bits of
security. -/
theorem loss {a b x X : ℕ} (hX : X ≤ 2 ^ x) (h : a + x + 2 ≤ b) : 3 * 2 ^ a + X ≤ 2 ^ b ∧ (X : ℝ) * lv b ≤ lv a := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  constructor
  · have h₁ := pow h
    have h₂ := pow (show a ≤ a + x by omega)
    have h₃ := pow (show x ≤ a + x by omega)
    rw [pow_add 2 (a + x)] at h₁
    omega
  · have h₁ : X * 2 ^ a ≤ 2 ^ b := (Nat.mul_le_mul_right _ hX).trans ((pow_add ..).ge.trans (pow (by omega)))
    rw [lv, lv, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h₁

/-- The advantage 2^-L decreases as L grows. -/
theorem lv_le {a b : ℕ} (h : a ≤ b) : lv b ≤ lv a :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_le_pow_right two_pos h)

/-- A form of **Proposition 16.11.** A generalized weak pseudorandom function `f` and a hard hint problem, both with
`L'` bits of security and of dimensions at most `2 ^ y`, give labels that are about as shallow as `f` and whose hint
problem is hard. The loss is O(y) bits of security. -/
theorem labels : ∃ k y₀ : ℕ, 1 ≤ y₀ ∧ ∀ {y l π B m L L' : ℕ} (f : V l → V π → F2),
    y₀ ≤ y → l ≤ 2 ^ y → π ≤ 2 ^ y → B ≤ 2 ^ y → k * y ≤ m → L + k * y + 2 ≤ L' →
    Helped (V m) f (2 ^ L') (lv L') → HasProg (fun p : V l × V π => f p.1 p.2) B → HintHardAt y L' →
    ∃ (r v : ℕ) (φ : V r × V v → Fin v → V l) (v₀ : Fin v), r + v ≤ 2 ^ (k * y) ∧ HasProgs φ (8 * B + 29) ∧
      (∀ D S, HasTower (fun p : V l × V π => f p.1 p.2) D S → 1 ≤ S → HasTowers φ (D + 7) (14 * S + 38 ^ 2)) ∧
      ¬Solved φ v₀ (2 ^ L) (lv L) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨k, shallow⟩ := hint_problem_reduces_to_shallow
  obtain ⟨M₀, shallow⟩ := eventually_atTop.1 shallow
  refine ⟨3 * k + 1, M₀ + 1, by omega, fun {y l π B m L L'} f hy hl hπ hB hm room prf prog hint => ?_⟩
  -- Apply Lemma 16.10 with the bound 2^(3y) on all dimensions.
  have cube : 2 ^ y ≤ (2 ^ y) ^ 3 := Nat.le_self_pow (by omega) _
  have size : ((2 ^ y) ^ 3) ^ k = 2 ^ (3 * k * y) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have e : (3 * k + 1) * y = 3 * k * y + y := by ring
  have big := y.lt_two_pow_self
  obtain ⟨v, hv, r, hr, φ, v₀, progs, tower, reduce⟩ :=
    shallow ((2 ^ y) ^ 3) (by omega) (n := 2 ^ y) (t := (2 ^ y) ^ 3) prf prog
      (pow (i := 1) (by omega)) hl cube le_rfl (hB.trans cube) (hπ.trans cube) (by simpa [size] using pow (by omega))
  -- Its loss of 2^(3ky) fits between the two levels of security.
  have more : 2 ^ (3 * k * y) + 2 ^ (3 * k * y) ≤ 2 ^ ((3 * k + 1) * y) := by
    have := pow (show 3 * k * y + 1 ≤ (3 * k + 1) * y by omega)
    rw [pow_succ] at this; omega
  have pos := Nat.two_pow_pos (3 * k * y)
  have l₁ := loss (X := 2 ^ (3 * k * y) + 1) (le_trans (by omega) more) room
  rw [size] at hv hr
  refine ⟨r, v, φ, v₀, by omega, progs, tower, fun solved => hint ?_⟩
  refine reduce _ (pow (by omega)) _ _ (by rw [size]; omega) (le_trans (le_of_eq ?_) l₁.2) solved
  rw [← Nat.cast_pow, size]
  simp only [lv]
  rw [Nat.cast_add, add_mul, Nat.cast_one, one_mul, add_comm]

/-- A form of **Corollary 16.21.** If the labels and a generalized weak pseudorandom function have branching programs of
size O(2^w), then tables on `n` coordinates can be selected with `2 ^ u` gates for each item, where u need only be
linear in w. -/
theorem carriesAll_of_weakPrf : ∃ K : ℕ, ∀ {n u w : ℕ}, 22 * (w + 6) ≤ u → 22 * (w + 6) ≤ n →
    ∀ {R V Car : Type} [Bits R] [Fintype V] [Fintype Car] {l π : ℕ} (f : Pke.V l → Pke.V π → F2)
      (φ : R × (V → F2) → V → Pke.V l) (pair : Car → V × V) (s s' : ℕ) (ε : ℝ), len R ≤ 2 ^ n →
      Fintype.card V ≤ 2 ^ n → Fintype.card Car ≤ 2 ^ n → l ≤ 2 ^ w → π ≤ 2 ^ w →
      HasProgs φ (8 * 2 ^ w + 29) → HasProg (fun p : Pke.V l × Pke.V π => f p.1 p.2) (2 ^ w) →
      Helped (Pke.V (4 * n + 3)) f s ε → s' + 2 ^ (K * n) ≤ s →
      CarriesAll φ (Fin n) Car pair (2 ^ u * Fintype.card Car) (2 ^ (K * n)) s' ((2 ^ n : ℕ) * ε) := by
  obtain ⟨k, carry⟩ := carry_helped
  refine ⟨2 * k, fun {n u w} le le' R V Car _ _ _ l π f φ pair s s' ε hR hV hCar hl hπ hφ prog prf hs win => ?_⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have one := Nat.two_pow_pos w
  have small : 2 ^ (w + 6) ≤ 2 ^ n := pow (by omega)
  have big : 8 ≤ 2 ^ n := pow (i := 3) (by omega)
  have size : (2 ^ (2 * n)) ^ k = 2 ^ (2 * k * n) := by
    rw [← pow_mul]
    congr 1
    ring
  -- Proposition 16.20, with the bound 2^(w+6) on the branching programs and 2^(2n) on all sizes.
  obtain ⟨wr, item, gates, h⟩ := carry (y := 2 ^ (w + 6)) (Z := 2 ^ (2 * n)) (e := n) (s' := s')
    win pair hφ prog prf hCar (by simp; omega) (by rw [pow_add]; omega)
    (by rw [Fintype.card_fin, two_mul, pow_add 2 n n]; have := Nat.mul_le_mul_right (2 ^ n) big; omega) (size ▸ hs)
  refine ⟨wr, item, gates.trans ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ ?_)), h.mono size.le le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hV) prf.nonneg)⟩
  -- It uses at most 2^(22(w+6)) gates for each item.
  refine le_trans ?_ (pow le)
  have two : 2 ≤ 2 ^ (w + 6) := pow (i := 1) (by omega)
  rw [mul_comm 22, pow_mul]
  generalize 2 ^ (w + 6) = Y at two ⊢
  monomial_bound two

end Pke.WeakPrfs.Lin
