import OilAndVinegar.Background.Powers
import OilAndVinegar.Forms
import OilAndVinegar.Statements.Steps
import OilAndVinegar.Transposes.Hybrids
import OilAndVinegar.Transposes.SixProducts

/-!
# Step 2: removing the transposes (Section 6.3)

The decision assumption is used twice: at side `s₁ = s / 16` to hide a transpose inside a random-looking matrix
(`Disguise`), and at a slightly smaller side `s₂` to produce the output (`Reduction`). The resulting map looks random on
uniform inputs (`Hybrids`) and is a sum of six products (`SixProducts`). This file chooses the sizes.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Transposes

variable {F : Type} [Field F] [Fintype F] [Bits F] {σ : F}

/-- The decision assumption at sizes that are powers of `n`, against circuits of size polynomial in `n`. -/
theorem DecisionIsHard.at_powers {a b x y z : ℝ} {s t : ℕ → ℕ} (hard : DecisionIsHard σ a b) (L : ℕ → Type)
    [∀ n, Finite (L n)] (side : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ x ≤ s n) (output : ∀ᶠ n : ℕ in atTop, t n ≤ (n : ℝ) ^ y)
    (count : ∀ᶠ n : ℕ in atTop, Nat.card (L n) ≤ (n : ℝ) ^ z) (ha : 0 ≤ a := by linarith) (hb : 0 ≤ b := by linarith)
    (hx : 1 / 2 < x := by linarith) (hy : y ≤ x * a := by linarith) (hz : z ≤ x * b := by linarith) :
    LooksRandom fun n => (unif (Key F (Fin (s n)) (Fin (t n)))).bind fun κ => samples (L n) (Φ σ κ) := by
  have large : ∀ᶠ n in atTop, n ≤ s n ^ 2 := by growth
  refine Polynomially.imp (Level.comp (L := Polynomially) hard
    (fun _ _ _ _ _ h smaller weaker t k ht hk => Indist.mono (h t k ht hk) smaller weaker) large) ?_
  filter_upwards [side, output, count, eventually_ge_atTop 1] with n side output count one size ε covered
  have le_power {u v : ℝ} (nonneg : 0 ≤ v) (le : u ≤ x * v) : (n : ℝ) ^ u ≤ (s n : ℝ) ^ v := calc
    _ ≤ (n : ℝ) ^ (x * v) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) le
    _ ≤ _ := by rw [Real.rpow_mul n.cast_nonneg]; gcongr
  exact pseudorandom_fewer_samples (L := Fin (Nat.card (L n)))
    (covered _ _ (output.trans (le_power ha hy)) (count.trans (le_power hb hz))) (by simp)

variable [Coded F] [Faithful F] {g c : ℝ} {t k : ℕ → ℕ}

/-- Operators of side `s`, for any output side `t ≤ s ^ (1 - 6.4 c)` and any number `k ≤ s ^ (0.3 g)` of samples. -/
theorem DecisionIsHard.hasOperators (hard : DecisionIsHard σ (1 - 3 * c) (g / 2)) (hσ : σ * σ = 1) (g_pos : 0 < g)
    (c_pos : 0 < c) (c_small : c ≤ 1 / 10) (ht : PTime enc t) (hk : PTime enc k)
    (t_small : ∀ᶠ s : ℕ in atTop, t s ≤ (s : ℝ) ^ (1 - 6.4 * c))
    (k_small : ∀ᶠ s : ℕ in atTop, k s ≤ (s : ℝ) ^ (0.3 * g)) :
    HasOperators F (fun s => Fin s) (fun s => Fin (t s)) k := by
  have c_squared := mul_pos c_pos c_pos
  have g_times_c := mul_le_mul_of_nonneg_left c_small g_pos.le
  obtain ⟨s₂, hs₂, s₂_large, s₂_small⟩ :=
    exists_ptime_between (a := 1 - 3.4 * c) (b := 1 - 3.2 * c) (by linarith) (by linarith)
  -- The two uses of the assumption: 𝒟(s₁, s₂, 2k) and 𝒟(s₂, t, k) are pseudorandom.
  have first := hard.at_powers (z := 0.4 * g) (fun s => Fin (k s) × Bool)
    (rpow_le_div (x := 1 - 0.1 * c) (by linarith) 16) s₂_small
    (by simpa [mul_comm] using const_mul_le_rpow (y := 0.4 * g) 2 k_small (by linarith))
  have second := hard.at_powers (z := 0.3 * g) (fun s => Fin (k s)) s₂_large t_small
    (by simpa only [Nat.card_fin] using k_small)
  have no_transposes := Ψ_looksRandom hσ (by polytime) (.fin hs₂) (.fin ht) (.fin hk) first second
  have six_products := hasOperators_of_Ψ (by polytime) (by polytime) (.fin hs₂) (.fin ht) hk no_transposes
  -- The three blocks fit into a matrix of side `s`.
  refine six_products.resize ?_ (.of_forall fun _ => le_rfl)
  filter_upwards [const_mul_le_self 16 s₂_small (by linarith), const_mul_le_self 16 t_small (by linarith)] with s _ _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- **Step 2.** -/
theorem operators_from_decision : OperatorsFromDecision := by
  intro F _ _ _ _ _ type g c g_pos c_pos c_small hard
  obtain ⟨t, _, t_large, t_small⟩ :=
    exists_ptime_between (a := 1 - 6.8 * c) (b := 1 - 6.4 * c) (by linarith) (by linarith)
  obtain ⟨k, hk, k_large, k_small⟩ := exists_ptime_between (a := g / 4) (b := 0.3 * g) (by linarith) (by linarith)
  obtain ⟨keys, drawn, random⟩ := hard.hasOperators (t := fun s => min (t s) s) type.sign_mul_self g_pos c_pos c_small
    (by polytime) hk (t_small.mono fun s => (Nat.cast_le.2 (min_le_left ..)).trans) k_small
  have large_output : ∀ᶠ s : ℕ in atTop, 6 * (s : ℝ) ^ (1 - 7 * c) ≤ t s := by growth
  refine ⟨⟨fun s => min (t s) s, fun s => min_le_right .., keys⟩, by polytime, samplableOver_iff.2 drawn, ?_, ?_⟩
  · filter_upwards [large_output, const_mul_le_self 1 t_small (by linarith)] with s large small
    exact large.trans (Nat.cast_le.2 (le_min le_rfl (by omega)))
  · exact random.fewer_samples (fun s => Fin ⌊(s : ℝ) ^ (g / 4)⌋₊)
      (k_large.mono fun s many => by simpa using Nat.floor_le_of_le many)

end OilAndVinegar
