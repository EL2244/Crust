import ThreeXors.Paper.General.PadStatements
import ThreeXors.Pads

/-! # Two-part decompositions exist

The mathematics is in two steps of `ThreeXors.Pads`. The first, `one_lookup`, splits a single lookup between a referee
and T players, and the second, `two_part_decomposition`, passes to any function of many lookups. Here their parameters
are chosen. The first step holds along a sparse sequence of sizes, indexed by w, so s is rounded down to about
w 2^(22 w). Then log T is about 2^(6 w), which is below s^(3/10). -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography

/-- Number the blocks. -/
theorem hasDecomposition_of_blocks {K f T A B : ℕ} {Block : Type} [Fintype Block] (number : Block ≃ Fin T)
    (h : Pke.Halving.TwoPartDecomposition K f Block A B) : HasDecomposition K f T A B := by
  obtain ⟨e, identity⟩ := h
  refine ⟨fun c p y => e c p (y ∘ number), fun (Φ, S) => ?_⟩
  obtain ⟨W, h, ignores, eq⟩ := identity Φ fun pointer y => S (y ∘ number.symm) pointer
  refine ⟨fun c y => W c (y ∘ number), fun ι i p y => h ι (number.symm i) p (y ∘ number),
    fun ι i p y y' same => ignores _ _ _ _ _ fun j ne => same _ (mt number.eq_symm_apply.2 ne), fun p y => ?_⟩
  simpa [Function.comp_def, ← number.prod_comp] using eq p (y ∘ number)

/-- Going from one lookup to fewer than 2^Q multiplies T and τ by about Q, and the part of the second exponent that
grows with f by less than 2^(2Q + 1). -/
theorem hasDecomposition_of_one_lookup {T Q r l : ℕ} (τ : ℕ) (pos : 0 < T) (room : 2 * Q + 1 + r ≤ l) :
    ∃ B, ∀ᶠ f in atTop, ∀ K < 2 ^ Q, Pke.LookupMatrices.FMerge K f T (f * τ) (2 ^ (f / 2 ^ l)) (2 ^ (f / 2 ^ l)) →
      HasDecomposition K f ((Q + 1) * T + 1) (((Q + 1) * τ + 2) * f) (B + f / 2 ^ r) := by
  refine ⟨Q + (Q + 1) ^ 2 * 2 ^ Q + (T + 3) * 2 ^ Q, ?_⟩
  filter_upwards [eventually_ge_atTop ((Q + 1) ^ 2 * 2 ^ Q)] with f long K few merge
  have small : (Q + 2) * K * (f / 2 ^ l) ≤ f / 2 ^ r := (Nat.le_div_iff_mul_le r.two_pow_pos).2 <| calc
    _ ≤ 2 ^ (Q + 1) * 2 ^ Q * (f / 2 ^ l) * 2 ^ r := by gcongr; exact (Q + 1).lt_two_pow_self
    _ = 2 ^ (2 * Q + 1 + r) * (f / 2 ^ l) := by ring
    _ ≤ 2 ^ l * (f / 2 ^ l) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos room)
    _ ≤ f := Nat.mul_div_le ..
  have constant := Nat.mul_le_mul_left ((Q + 1) ^ 2) few.le
  refine hasDecomposition_of_blocks (Fintype.equivFinOfCardEq (by simp))
    (Pads.two_part_decomposition K f T _ _ _ Q _ _ pos few merge ?_ ?_)
  · linarith [f.div_le_self (2 ^ r), (K * (f / 2 ^ l)).zero_le]
  · linarith [Nat.mul_le_mul_left (T + 3) few.le]

/-- Every large number lies between two consecutive terms of an increasing sequence, with a large index. -/
theorem eventually_between {g : ℕ → ℕ} {large : ℕ → Prop} (mono : StrictMono g) (h : ∀ᶠ w in atTop, large w) :
    ∀ᶠ s in atTop, ∃ w, large w ∧ g w ≤ s ∧ s < g (w + 1) := by
  obtain ⟨w₀, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (g w₀)] with s above
  suffices ∃ w ≥ w₀, g w ≤ s ∧ s < g (w + 1) from this.imp fun w => And.imp_left (h w)
  induction s, above using Nat.le_induction with
  | base => exact ⟨w₀, le_rfl, le_rfl, mono w₀.lt_add_one⟩
  | succ s _ ih =>
    obtain ⟨w, hw, low, high⟩ := ih
    have := mono (w + 1).lt_add_one
    rcases lt_or_ge (s + 1) (g (w + 1)) with same | next
    exacts [⟨w, hw, by omega, same⟩, ⟨w + 1, by omega, next, by omega⟩]

/-- The bound on the number of players, in terms of s. It holds because 6/22 is less than 3/10. -/
theorem le_two_pow_root {w s T : ℕ} (five : 5 ≤ w) (low : 2 ^ (22 * w) ≤ s) (few : T ≤ 2 ^ (23 * w + 2 ^ (6 * w + 1))) :
    T ≤ (2 : ℝ) ^ (s : ℝ) ^ (3 / 10 : ℝ) := by
  have logarithm : 23 * w + 2 ^ (6 * w + 1) ≤ 2 ^ (6 * w + 3) := by
    simp only [pow_add]
    linarith only [(6 * w).lt_two_pow_self, w.zero_le]
  have power : (2 ^ (6 * w + 3)) ^ 10 ≤ s ^ 3 := by
    refine le_trans ?_ (Nat.pow_le_pow_left low 3)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ (6 * w + 3) = e at logarithm power
  have root : (e : ℝ) ≤ (s : ℝ) ^ (3 / 10 : ℝ) := by
    rw [div_eq_mul_inv, Real.rpow_mul s.cast_nonneg,
      Real.le_rpow_inv_iff_of_pos e.cast_nonneg (Real.rpow_nonneg s.cast_nonneg _) (by norm_num)]
    exact_mod_cast power
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two root)
  exact_mod_cast few.trans (Nat.pow_le_pow_right two_pos logarithm)

/-- **Two-part decompositions exist.** -/
theorem decompositions_exist : DecompositionsExist := by
  intro i c
  have sparse : StrictMono fun w : ℕ => 46 * w * 2 ^ (22 * w) := fun _ _ lt => by dsimp only; gcongr; norm_num
  have linear : ∀ᶠ w : ℕ in atTop, (2 * i + c) * (46 * (w + 1) * 2 ^ 22) + 4 ≤ 2 ^ w := by growth
  filter_upwards [eventually_between sparse (Pads.one_lookup.and (linear.and (eventually_ge_atTop 5)))]
    with s ⟨w, ⟨⟨T, τ, f₀, pos, players, overhead, merge⟩, linear, five⟩, low, high⟩
  -- The first step allows 2^(2^(23 w)) lookups, and that exponent is above any fixed multiple of s.
  have room : (2 * i + c) * s + 4 ≤ 2 ^ (23 * w) := calc
    _ ≤ (2 * i + c) * (46 * (w + 1) * 2 ^ (22 * (w + 1))) + 4 * 2 ^ (22 * w) :=
      add_le_add (Nat.mul_le_mul_left _ high.le) (Nat.le_mul_of_pos_right 4 (Nat.two_pow_pos _))
    _ = ((2 * i + c) * (46 * (w + 1) * 2 ^ 22) + 4) * 2 ^ (22 * w) := by ring
    _ ≤ 2 ^ w * 2 ^ (22 * w) := Nat.mul_le_mul_right _ linear
    _ = _ := by ring
  -- So the second step adds at most 23 w to the logarithms of T and τ.
  have longer {x e : ℕ} (h : x ≤ 2 ^ e) : (i * s + 1 + 1) * x + 2 ≤ 2 ^ (23 * w + e) := calc
    _ ≤ (i * s + 4) * 2 ^ e := by linarith only [Nat.mul_le_mul_left (i * s + 2) h, e.two_pow_pos]
    _ ≤ _ := pow_add 2 _ e ▸ Nat.mul_le_mul_right _ (by linarith only [room, (i * s).zero_le, (c * s).zero_le])
  obtain ⟨B, decompose⟩ := hasDecomposition_of_one_lookup (Q := i * s + 1) (r := c * s) (l := 2 ^ (23 * w)) τ pos
    (by linarith only [room])
  refine ⟨(i * s + 1 + 1) * T + 1, (i * s + 1 + 1) * τ + 2, B, Nat.succ_pos _, ?players, ?overhead, ?_⟩
  case players =>
    exact le_two_pow_root five ((Nat.le_mul_of_pos_left _ (by omega)).trans low) (Nat.le_of_succ_le (longer players))
  case overhead =>
    refine (longer overhead).trans (Nat.pow_le_pow_right two_pos ?_)
    linarith only [low, Nat.le_mul_of_pos_right w (22 * w).two_pow_pos]
  filter_upwards [decompose, eventually_ge_atTop f₀] with f decompose long K few
  refine decompose K (few.trans_lt (Nat.pow_lt_pow_succ one_lt_two)) (merge K (few.trans ?_) f long)
  exact Nat.pow_le_pow_right two_pos (by linarith only [room, (i * s).zero_le, (c * s).zero_le])

end ThreeXors.Paper
