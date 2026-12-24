import OneHardCode.Pads.FromCode
import OneHardCode.Pads.Copies
import OneHardCode.Pads.Diagonal
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Pads on single matrices

The given code hides any matrix `U` as a combination of few public matrices, up to low rank (Section 11). Masking `U` with
syndromes, then masking their errors, and so on, makes `U` a function of a short secret, but one of high degree. So `U` is
kept as a product of matrices that are each affine in the secret.

1. Products for small matrices are packed into a product for a large one (`Larger`).
2. The secret of a product is shortened (`Shorten`), and then its factors are merged (`Merge`), on copies of the product.
3. Alternating these gives a pad on `U ⊗ I` (`Phases`, `Copies`).
4. That gives a pad on `U` itself (`Tall`, `Diagonal`).

This file chooses the numbers. With `L = log N`, the code has about `N ^ (1 + 1 / q)` bits of security, and only
`N · poly(L)` of them are lost. Relative rank `2 ^ (-g)` takes `2 ^ (L ^ 554 · g)` public matrices, where the paper has the
exponent 40. We treat only `g ≥ N / poly(L)`, which is all that Step 1 needs.
-/

noncomputable section
namespace OneHardCode
open Complexity Filter Fintype
namespace Pads

theorem Spanned.matrixPad {l s r : ℕ} {ε : ℝ} (h : Spanned (fun U : Square l => U) s r ε) : MatrixPad l (2 ^ s) r ε := by
  obtain ⟨ι, _, few, h⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (few.trans (card_fin _).ge)
  refine h.map id (fun A j => ∑ i, if e i = j then A i else 0) fun U A ⟨ψ, low⟩ => ⟨Function.extend e ψ 0, ?_⟩
  simp only [codeword_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  simpa [codeword_def, e.injective.extend_apply] using low

/-- The matrix units span everything. -/
theorem spanned_by_units (l κ : ℕ) : Spanned (fun U : Square l => U) (l + l) 0 (loss κ 0) := by
  refine ⟨Fin (2 ^ l) × Fin (2 ^ l), inferInstance, by simp [pow_add],
    (Hides.const (fun v => .single v.1 v.2 1) fun U => ⟨fun v => U v.1 v.2, ?_⟩).mono loss_nonneg⟩
  simp [codeword_def, sum_prod_type, ← Matrix.matrix_eq_sum_single, F2.module_add_self]

/-- **The construction at one size.** Small matrices are spanned by the matrix units. Large ones have pads on copies, and the
copies can be removed. -/
theorem spanned_of_tools {κ N s₀ steps j K X R D g l : ℕ} (shortens : ∀ s ≤ N, s₀ ≤ s → ShortensTo κ j s₀ steps s)
    (merges : ∀ a, g ≤ a → a ≤ N → CanMerge κ s₀ (K * a) a) (pos : 0 < j) (secure : 0 < κ)
    (large : 10 * (steps * j) + 576 * j + K + 1000 ≤ X) (stages : N ≤ R * g) (log : R + 1 < 2 ^ X) (root : N ≤ D * D)
    (overhead : (R + 1) * ((X ^ 33 + 6) * (D + 1) + 10) ≤ g) (secret : s₀ ≤ X) (rare : N + κ ≤ 2 ^ X) (fits : 2 * l ≤ N) :
    Spanned (fun U : Square l => U) (X * ((X ^ 69) ^ 4 * g)) (2 ^ (l - g))
      (loss κ (14 * (X ^ 69) ^ 2 * ((R + 44) * (X ^ 33 * N) + 14 * N))) := by
  have := Nat.mul_le_mul_right ((X ^ 69) ^ 4 * g) (show 800 ≤ X by omega)
  rcases le_total l (400 * ((X ^ 69) ^ 4 * g)) with small | big
  · exact (spanned_by_units l κ).mono (by omega) (Nat.zero_le _) (Nat.zero_le _)
  have packing := (Nat.le_mul_of_pos_left _ (show 0 < R + 1 by omega)).trans overhead
  have := Nat.le_mul_of_pos_right (X ^ 33 + 6) (show 0 < D + 1 by omega)
  have := Nat.mul_le_mul_right (D + 1) (Nat.le_add_left 6 (X ^ 33))
  have := Nat.le_self_pow (n := 33) (by omega) X
  refine (remove_copies (ϱ := X ^ 69) (N := N) (κ := κ) (y := (R + 44) * (X ^ 33 * N)) (fun b l' le wide fits' => ?_)
    (Nat.pow_pos (by omega)) big fits root (by omega) secure (rare.trans (two_pow_le (by omega)))).mono (by omega) le_rfl le_rfl
  have gain : X ^ 2 * (X ^ 32 * b) = X ^ 34 * b := by ring
  have := Nat.le_mul_of_pos_left b (Nat.pow_pos (n := 34) (show 0 < X by omega))
  have := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (show 0 < X by omega) (show 34 ≤ 69 by omega))
  let T : Tools := ⟨κ, N, s₀, steps, j, X ^ 2 * (X ^ 32 * b), _, pos, shortens, merges _ (by omega) (by omega)⟩
  exact Scale.spanned (T := T) ⟨X, b, _, R, D, _, rfl, show 10 * (steps * j) + 576 * j + 1000 ≤ X by omega,
    stages.trans (Nat.mul_le_mul_left R le), log, root, le_rfl, overhead.trans le, show s₀ ≤ b by omega, rfl,
    (Nat.mul_le_mul_right (X ^ 2 * (X ^ 32 * b)) (show K ≤ X by omega)).trans_eq (by ring)⟩ wide fits'

/-- Half of `2 ^ (L + L / q)` bits of security are beyond every polynomial in `2 ^ N`. -/
theorem loss_le_beyondPolynomial {κ x N L q : ℕ} (pos : 0 < q) (size : N ≤ 2 ^ (L + 1)) (large : 5 ≤ L / q)
    (secure : 2 ^ (L + L / q) ≤ κ) (half : 2 * x ≤ κ) : loss κ x ≤ beyondPolynomial (1 / (2 * q)) N := by
  have round : (L + 1 : ℝ) * (1 / (2 * q)) ≤ ((L / q : ℕ) + 1) / 2 := by
    have : (L + 1 : ℝ) ≤ q * ((L / q : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ L pos
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  generalize L / q = m at *
  have large : (5 : ℝ) ≤ m := by exact_mod_cast large
  have half : (2 * x : ℝ) ≤ κ := by exact_mod_cast half
  have enough : (N : ℝ) ^ (1 + 1 / (2 * q) : ℝ) * 2 ≤ κ :=
    calc _ ≤ ((2 : ℝ) ^ (L + 1)) ^ (1 + 1 / (2 * q) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by exact_mod_cast size) (by positivity)) two_pos.le
      _ ≤ 2 ^ (L + m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add_one two_ne_zero]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
      _ ≤ κ := by exact_mod_cast secure
  rw [loss, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem eventually_le_two_pow {q : ℕ} (pos : 0 < q) (p : ℕ → ℕ) (h : Shared.PolyBounded p := by fun_prop) :
    ∀ᶠ L in atTop, p L ≤ 2 ^ (L / q) := by
  replace h : Shared.PolyBounded p := h
  growth

end Pads
open Pads

/-- **Pads on single matrices, from the given code** (Proposition 11.1). -/
theorem matrixPads {C : ℕ} (family : MaskFamily C) : MatrixPads := by
  have posC := family.constant_pos
  obtain ⟨K, merges⟩ := eventually_canMerge family
  obtain ⟨u₁, tools⟩ := eventually_atTop.1 ((eventually_shortensTo family).and merges)
  obtain ⟨q, pos, degree⟩ : ∃ q, 0 < q ∧ 2 * K ≤ q := ⟨2 * K + 1, by omega, by omega⟩
  refine ⟨2 + 2 * (69 * 4), 1 / (2 * q), by positivity, fun c => ?_⟩
  have log := Nat.tendsto_log_atTop (b := 2) one_lt_two
  filter_upwards [eventually_gt_atTop 0, log.eventually (eventually_ge_atTop (3 * C * u₁ + 3 * C + 5 * q)),
    log.eventually (eventually_ge_atTop (1000 + (650 * ((3 * C + 2) * (6 * C * C + 1)) + K))),
    log.eventually (eventually_le_two_pow one_pos fun L => 4 * L ^ c + 2),
    log.eventually (eventually_le_two_pow two_pos fun L => L ^ c * (4 * L ^ c + 1) * (5 * (L ^ 2) ^ 33 + 40)),
    log.eventually (eventually_le_two_pow pos fun L => L ^ c * 2 ^ (3 * C)),
    log.eventually (eventually_le_two_pow pos fun L => 8 * (14 * ((L ^ 2) ^ 69) ^ 2 * ((4 * L ^ c + 44) * (L ^ 2) ^ 33 + 14)))]
    with N posN start large ratio overhead spare lost l g dense _ fits
  have below := Nat.pow_log_le_self 2 posN.ne'
  have above : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  generalize Nat.log 2 N = L at *
  replace dense := below.trans dense
  have size : 2 ^ (L + 2) = 4 * 2 ^ L := by ring
  have square : 1000 * L ≤ L ^ 2 := (Nat.mul_le_mul_right L (le_self_add.trans large)).trans_eq (sq L).symm
  have five : 5 ≤ L / q := (Nat.le_div_iff_mul_le pos).2 (by omega)
  have := Nat.div_le_self L q
  -- Take the code with `2 ^ (3Cu)` bits of security, which is about `N ^ (1 + 1 / q)`.
  obtain ⟨u, lower, upper⟩ : ∃ u, L + L / q ≤ 3 * C * u ∧ 3 * C * u ≤ L + L / q + 3 * C :=
    ⟨_, (Nat.lt_mul_div_succ _ (by omega)).le, Nat.add_le_add_right (Nat.mul_div_le _ _) _⟩
  have := Nat.le_mul_of_pos_left u (show 0 < 3 * C by omega)
  obtain ⟨shortens, merges⟩ := tools u (Nat.le_of_mul_le_mul_left (c := 3 * C) (by omega) (by omega))
  -- These bits exceed `g` only by a small power of `N`, so the code can merge with every gain from `g` up.
  have close : 2 ^ (3 * C * u) ≤ 2 ^ (L / q * 2) * g :=
    calc _ ≤ 2 ^ L * 2 ^ (L / q) * 2 ^ (3 * C) := by simpa only [pow_add] using two_pow_le upper
      _ ≤ L ^ c * g * 2 ^ (L / q) * 2 ^ (3 * C) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ dense)
      _ = L ^ c * 2 ^ (3 * C) * (2 ^ (L / q) * g) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ spare).trans_eq (by ring)
  have root : L / q * 2 * K ≤ L := (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ degree).trans (Nat.div_mul_le_self L q))
  have pad := spanned_of_tools (K := K) (X := L ^ 2) (R := 4 * L ^ c) (D := 2 ^ (L / 2 + 2)) (g := g) (l := l)
    (shortens := shortens (L + 2))
    (merges := fun a le small => merges a _ (small.trans (two_pow_le (by omega))) (close.trans (Nat.mul_le_mul_left _ le))
      (by omega))
    (pos := Nat.succ_pos _) (secure := Nat.two_pow_pos _) (large := ?large) (stages := by rw [mul_assoc]; omega)
    (log := lt_of_lt_of_le (Nat.lt_succ_self _) (ratio.trans (two_pow_le (by omega))))
    (root := pow_add 2 _ _ ▸ two_pow_le (by omega)) (overhead := ?overhead) (secret := by rw [add_mul]; omega)
    (rare := ?rare) (fits := by omega)
  · rw [pow_add L, pow_mul L, pow_mul (L ^ 2), mul_assoc]
    refine Hides.mono pad.matrixPad (loss_le_beyondPolynomial pos above.le five (two_pow_le lower) ?_)
    refine le_of_eq_of_le ?_ ((mul_le_two_pow (le_refl (2 ^ L)) lost).trans (two_pow_le lower))
    generalize (L ^ 2) ^ 69 = ϱ
    ring
  case large =>
    have one := Nat.le_mul_of_pos_left (6 * C * C + 1) (show 0 < 3 * C + 2 by omega)
    have grow (n) := Nat.le_mul_of_pos_right n (show 0 < L by omega)
    linarith only [one, grow ((3 * C + 2) * (6 * C * C + 1)), grow (K + 1000), Nat.mul_le_mul_right L large, (C * C).zero_le]
  case overhead =>
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ (((mul_le_two_pow overhead (le_refl (2 ^ (L / 2)))).trans
      (two_pow_le (by omega))).trans dense)) (Nat.pow_pos (by omega))
    rw [mul_assoc, mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    rw [pow_add]
    linarith only [Nat.le_mul_of_pos_right ((L ^ 2) ^ 33 + 16) (Nat.two_pow_pos (L / 2))]
  case rare =>
    have := two_pow_le (show L + 2 ≤ 3 * C * u by omega)
    exact le_trans (by omega) (two_pow_le (show 3 * C * u + 1 ≤ L ^ 2 by omega))

end OneHardCode
