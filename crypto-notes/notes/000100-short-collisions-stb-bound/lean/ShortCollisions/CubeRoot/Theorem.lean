import ShortCollisions.Statements
import ShortCollisions.CubeRoot.Paths
import ShortCollisions.Deletion.Proposition
import ShortCollisions.MerkleDamgard.FromTrees

/-!
# From the square root to the cube root

Deleting about `S √κ + S T (S T B / N) ^ h` edges leaves a narrow graph. Then all but about that many roots, and `S B` more, are good.
The online run has `T` tries at the others, and the selection lemma deals with the vertices that are not roots.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype MD

namespace MD
variable {N M S T B h : ℕ} [NeZero N] [NeZero M]

/-- **If deleting `x` edges leaves a narrow graph, then each deleted edge adds about `T / N` to the conjectured bound.** This is the
paper's proposition on graphs with few maximal paths. -/
theorem advantage_le_of_narrow (adm : Admissible N S T B) (birthday : 9 * (T ^ 2 / N : ℝ) ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (narrow : Overwhelmingly (Fin N) (Fin N × Fin N) S (3 * T) fun H G =>
      ∃ X : _ → Prop, Narrow H (fun e => G e ∧ ¬X e) (3 * B) h ∧ count X ≤ x) :
    (mdGame N M B).advantage S T ≤ 2 ^ 101 * (h + 1) ^ 3 * lg N ^ 5 * stb N S T B + 2 ^ 13 * (h + 1) * lg N * (T * x / N) := by
  have hℓ : 1 ≤ lg N := one_le_logb one_lt_two (by have := adm.sixteen_le; exact_mod_cast (by omega : 2 ≤ N))
  have hA : (1 : ℝ) ≤ h + 1 := by simp
  -- All but about `S B + x` roots are good, and the selection lemma asks no more than that.
  have trees := trees_of_tame (concerned := IsRoot) (by have := adm.sixteen_le; simp; omega) (by simp [sq]) adm.advice_pos
    (by have := adm.blocks_pos; have := adm.blocks_le; omega) (K := (h + 1) * (2 * (3 * T : ℕ) * ((h + 1) * (B + 1))))
    (by positivity) le_rfl (narrow.imp fun _ _ ⟨X, narrow, size⟩ => ⟨X, size, narrow.tame (fun _ h => h.1) (3 * T)⟩)
  rw [card_fin] at trees
  have hv : (0 : ℝ) ≤ T ^ 2 / N := by positivity
  have long : (S * T / N * B : ℝ) ≤ stb N S T B := by unfold stb; linear_combination hv
  have short : (S * T / N : ℝ) ≤ stb N S T B :=
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 adm.blocks_pos)).trans long
  have hV : 0 ≤ stb N S T B := le_trans (by positivity) short
  have power {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 5) : (h + 1) ^ i * lg N ^ j * stb N S T B ≤ (h + 1) ^ 3 * lg N ^ 5 * stb N S T B :=
    mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hA hi) (pow_le_pow_right₀ hℓ hj) (by positivity) (by positivity)) hV
  calc _ ≤ _ := advantage_le_of_good_roots adm hA (by positivity) trees
    _ = 2 ^ 100 * (h + 1) ^ 2 * lg N ^ 5 * stb N S T B + 2 ^ 10 * (h + 1) *
          (7 * lg N * (S * T / N + T * x / N) + 8 * (h + 1) ^ 2 * (S * T / N * B + S * T / N) * (9 * (T ^ 2 / N))) := by
        push_cast; ring
    _ ≤ 2 ^ 100 * (h + 1) ^ 2 * lg N ^ 5 * stb N S T B + 2 ^ 10 * (h + 1) *
          (8 * lg N * (stb N S T B + T * x / N) + 8 * (h + 1) ^ 2 * (stb N S T B + stb N S T B) * 1) := by
        have : (7 : ℝ) ≤ 8 := by norm_num
        gcongr
    _ ≤ _ := by
        linarith [power (i := 2) (j := 5) (by omega) le_rfl, power (i := 1) (j := 1) (by omega) (by omega),
          power (i := 3) (j := 0) le_rfl (by omega), power (i := 0) (j := 0) (by omega) (by omega)]

end MD

/-- **The bound that reaches the cube root.** It is `advantage_le_of_narrow` for the deletions of `few_deletions`. -/
theorem cube_root_bound : CubeRootBound := by
  refine ⟨123, fun N M S T B h _ _ adm hh => ?_⟩
  intro κ
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hℓ : 1 ≤ lg N := one_le_logb one_lt_two (by have := adm.sixteen_le; exact_mod_cast (by omega : 2 ≤ N))
  have hh' : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  have hB : (1 : ℝ) ≤ B := Nat.one_le_cast.2 adm.blocks_pos
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hV : 0 ≤ stb N S T B := by unfold stb; positivity
  have second : 0 ≤ √κ * (S * T / N) := by positivity
  have third : 0 ≤ κ * (S * T * B / N) ^ h := by positivity
  -- `Z` bounds each of the terms that will arise.
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ((2 * h : ℝ) ^ 18) ^ h * (stb N S T B + √κ * (S * T / N) + κ * (S * T * B / N) ^ h) := ⟨_, rfl⟩
  have sum : stb N S T B + √κ * (S * T / N) + κ * (S * T * B / N) ^ h ≤ Z :=
    hZ ▸ le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ (by linarith)))
  have nonneg : 0 ≤ Z := by linarith
  have power {i j : ℕ} (hi : i ≤ 105) (hj : j ≤ 5) : h ^ i * lg N ^ j * Z ≤ h ^ 105 * lg N ^ 5 * Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hh' hi) (pow_le_pow_right₀ hℓ hj) (by positivity) (by positivity)) nonneg
  suffices bound : (mdGame N M B).advantage S T ≤ 2 ^ 105 * (h ^ 105 * lg N ^ 5 * Z) from
    calc _ ≤ (2 * h : ℝ) ^ 105 * (lg N ^ 5 * Z) := bound.trans (le_of_eq (by ring))
      _ ≤ ((2 * h : ℝ) ^ 105) ^ h * (lg N ^ 5 * Z) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) (by omega)) (by positivity)
      _ = _ := by
        rw [hZ, show (123 * h : ℝ) = (105 * h + 18 * h : ℕ) by push_cast; ring, rpow_natCast, pow_add (2 * h : ℝ) (105 * h), pow_mul,
          pow_mul]
        ac_rfl
  have base := power (i := 0) (j := 0) (by omega) (by omega)
  rcases le_total 1 (9 * (T ^ 2 / N : ℝ)) with trivial | birthday
  · have : (T ^ 2 / N : ℝ) ≤ stb N S T B := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hN.le
    linarith [(mdGame N M B).advantage_le_one S T]
  -- Delete about `S √κ + S T χ ^ h` edges, where `χ` is about `S T B / N`. A run has `3 T` queries.
  have deletions := few_deletions (V := Fin N) (Block := Fin N × Fin N) (T := 3 * T) (by simpa using adm.sixteen_le) adm.advice_pos
    (by have := adm.blocks_pos; have := adm.blocks_le; omega) hh
    (by rw [card_fin, ← Nat.cast_le (α := ℝ), ← div_le_one hN]; exact le_trans (le_of_eq (by push_cast; ring)) birthday) (3 * B)
  have root : √(S * ((3 * T : ℕ) : ℝ) ^ 2 / N) = 3 * √κ := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← sqrt_mul (by norm_num)]
    congr 1; unfold κ; push_cast; ring
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 ^ 14 * h ^ 2 * ((3 * B : ℕ) + 1) * (S * (3 * T : ℕ)) / N := ⟨_, rfl⟩
  rw [card_fin, root, ← hχ] at deletions
  have χ_nonneg : 0 ≤ χ := by rw [hχ]; positivity
  have chains : κ * χ ^ h ≤ Z := by
    have : χ ≤ (2 * h : ℝ) ^ 18 * (S * T * B / N) :=
      calc χ ≤ 2 ^ 14 * h ^ 18 * (4 * B) * (S * (4 * T)) / N := by
            have : (h : ℝ) ^ 2 ≤ h ^ 18 := pow_le_pow_right₀ hh' (by omega)
            rw [hχ]; push_cast
            gcongr 2 ^ 14 * ?_ * ?_ * (_ * (?_ * _)) / _ <;> linarith
        _ = _ := by ring
    calc κ * χ ^ h ≤ κ * ((2 * h : ℝ) ^ 18 * (S * T * B / N)) ^ h := by gcongr
      _ ≤ Z := by rw [hZ, mul_pow _ _ h, mul_left_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have short : (S * T / N : ℝ) ≤ Z := le_trans (b := stb N S T B) (div_le_div_of_nonneg_right
    ((le_mul_of_one_le_right (by positivity) hB).trans (le_add_of_nonneg_right (by positivity))) hN.le) (by linarith)
  -- Each deleted edge costs `T / N`, which gives the second and third terms of the bound.
  calc _ ≤ _ := advantage_le_of_narrow adm birthday (by positivity) deletions
    _ = 2 ^ 101 * (h + 1) ^ 3 * lg N ^ 5 * stb N S T B +
          2 ^ 30 * (h + 1) * lg N * h ^ 3 * (lg N ^ 2 * (S * T / N + 3 * (√κ * (S * T / N))) + 3 * (κ * χ ^ h)) := by
        generalize √κ = s; unfold κ; push_cast; ring
    _ ≤ 2 ^ 101 * (2 * h) ^ 3 * lg N ^ 5 * Z + 2 ^ 30 * (2 * h) * lg N * h ^ 3 * (lg N ^ 2 * (Z + 3 * Z) + 3 * Z) := by
        gcongr <;> linarith
    _ ≤ _ := by
        linarith [power (i := 3) (j := 5) (by omega) le_rfl, power (i := 4) (j := 3) (by omega) (by omega),
          power (i := 4) (j := 1) (by omega) (by omega)]

end ShortCollisions
