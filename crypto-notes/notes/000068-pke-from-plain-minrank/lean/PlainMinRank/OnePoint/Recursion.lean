import PlainMinRank.OnePoint.Step

/-!
# The recursion (Proposition 9.4)

A step produces more members than it consumes, so the next step can use a smaller instance. The instances shrink geometrically
to a smallest size, and stay there until the uniform matrices are so small that their entries can be the secret.

All sizes are powers of a base `q`. With `q = 2` this is the paper's form, in which the smallest instance may be subpolynomial.
-/

noncomputable section
namespace PlainMinRank.Tests

/-- Support learning is hard on matrices of side `q ^ (A u)`, with `q ^ ((2V + 1) u)` public matrices. The number of noisy
codewords, times a spare factor by which the rank could grow and still be `q ^ u` below full, is `q ^ ((V + 1) u)`. That is more
than the square root of the number of public matrices. Plain MinRank is the case `v = 0`. -/
def HasInstance (𝒟 : Tests) (ε : ℝ) (q A V u : ℕ) : Prop :=
  ∃ r v spare, spare + v = (V + 1) * u ∧ r + spare + u ≤ A * u ∧
    𝒟.Near ε (supportLearning (q ^ (A * u)) (q ^ (A * u)) (q ^ ((2 * V + 1) * u)) (q ^ r) (q ^ v)) (unif _)

/-- The size of the next instance: the smallest one, or smaller by a constant factor, but large enough to supply this step. -/
theorem exists_next_size {V u₀ u : ℕ} (large : V + 2 ≤ u₀) (hu : u₀ ≤ u) : ∃ u', u₀ ≤ u' ∧ u' ≤ u ∧
    (V + 1) * u ≤ (V + 2) * u' ∧ (u' = u₀ ∨ 2 * (V + 2) * u' + u ≤ 2 * (V + 2) * u) := by
  obtain ⟨t, pos, below, above⟩ : ∃ t, 1 ≤ t ∧ (V + 2) * t ≤ u ∧ u < (V + 2) * (t + 1) :=
    ⟨u / (V + 2), Nat.div_pos (by omega) (by omega), Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by omega)⟩
  obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ u by nlinarith)
  rcases le_total u' u₀ with h | h
  · exact ⟨u₀, le_rfl, hu, by linarith [Nat.mul_le_mul_left (V + 2) h], .inl rfl⟩
  · exact ⟨u', h, by omega, by linarith, .inr (by linarith [Nat.mul_le_mul_left (V + 2) pos])⟩

variable {𝒟 : Tests} {ε : ℝ} {q A V T l d : ℕ}

/-- Pads on families of tall matrices, with `q ^ size` rows and the aspect ratio `q ^ v`. The first step has the size `u`. -/
theorem relativePad_of_instances {u₀ : ℕ} (hq : 0 < q) (hA : 2 * V + 3 ≤ A) (large : V + 2 ≤ u₀)
    (tiling : ∀ n ≤ l, HasTiling (q ^ n) (T * q ^ n)) (hard : ∀ u, u₀ ≤ u → u ≤ d → 𝒟.HasInstance ε q A V u) (size : ℕ) :
    size ≤ l → ∀ u H v, H + v = size → v ≤ (V + 2) * u → u₀ ≤ u → u ≤ d → (u = u₀ ∨ A * (2 * (V + 2) * u) ≤ size) →
      𝒟.RelativePad (size * ((q ^ l * q ^ l : ℕ) * ε)) (size * (T / (q : ℝ) ^ u₀)) (q ^ size) (q ^ (v + (V + 1) * u)) (q ^ H)
        (q ^ (3 * A * u₀)) := by
  induction size using Nat.strong_induction_on with | _ size ih => ?_
  intro hl u H v split aspect hu hd room
  obtain ⟨r, v', spare, enough, thin, instance_⟩ := hard u hu hd
  have hε := instance_.nonneg
  have fits : v + (V + 1) * u ≤ A * u := by linarith [Nat.mul_le_mul_right u hA]
  rcases lt_or_ge size (A * u) with small | big
  -- When not even the smallest instance fits, the entries are the secret.
  · obtain rfl : u = u₀ := room.resolve_right fun h => by linarith [Nat.zero_le (A * V * u), Nat.zero_le (A * u)]
    refine ⟨0, 0, by push_cast; positivity, by push_cast; positivity, .of_entries (by positivity) ?_⟩
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hq (by linarith [Nat.zero_le v])
  -- Otherwise one step is made. The wide matrices that it consumes are the transposes of a smaller pad.
  obtain ⟨H', hH'⟩ := Nat.exists_eq_add_of_le' big
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le fits
  obtain ⟨u', hu', le, aspect', room'⟩ := exists_next_size large hu
  have smaller : H' + (V + 1) * u + 1 ≤ size := by linarith [Nat.mul_le_mul_right u hA, Nat.zero_le (V * u), Nat.zero_le V]
  have inner := ((ih _ smaller (by omega) u' H' _ rfl aspect' hu' (le.trans hd) (by
    rcases room with rfl | room
    · exact .inl (le.antisymm hu')
    · exact room'.imp_right fun h => by linarith [Nat.mul_le_mul_left A h, Nat.zero_le ((V + 1) * u)])).mono le_rfl le_rfl
    (Nat.pow_le_pow_right hq (show (2 * V + 1) * u ≤ _ by linarith))).transpose
  rw [show q ^ (H' + (V + 1) * u) = q ^ (H' + spare) * q ^ v' by rw [← enough]; ring] at inner
  have instance' : 𝒟.Near ε (supportLearning (q ^ (A * u)) (q ^ (v + (V + 1) * u) * q ^ c) _ _ _) (unif _) :=
    (show q ^ (A * u) = q ^ (v + (V + 1) * u) * q ^ c by rw [hc, pow_add]).subst
      (motive := fun b => 𝒟.Near ε (supportLearning (q ^ (A * u)) b (q ^ ((2 * V + 1) * u)) (q ^ r) (q ^ v')) (unif _)) instance_
  have outer := inner.step (θ := T / (q : ℝ) ^ u₀) instance' (tiling _ (by omega)) (Nat.pow_le_pow_right hq (by omega))
    (by positivity) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      norm_cast
      simp only [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left T (Nat.pow_le_pow_right hq (by omega)))
  rw [← pow_add q H' (A * u), ← hH', ← pow_add q (H' + spare), ← pow_add q _ c, show H' + spare + v' + c = H by omega] at outer
  -- There are at most `size` steps, and each adds the same amounts to the advantage and to the relative inner dimension.
  have count {x : ℝ} (hx : 0 ≤ x) : (H' + (V + 1) * u : ℕ) * x + x ≤ size * x := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast smaller) hx
  refine outer.mono (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hε)) (count (by positivity)))
    (count (by positivity)) le_rfl
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (by omega)) (Nat.pow_le_pow_right hq (by omega))

/-- **Proposition 9.4.** Here `T` bounds the number of classes per row in a blow-up. -/
theorem familyPad_of_instances {g : ℕ} (hq : 2 ≤ q) (hA : 2 * V + 3 ≤ A) (large : V + 2 ≤ 2 * g) (hd : 2 * g ≤ d)
    (hl : 2 * A * (V + 2) * d ≤ l) (tiling : ∀ n ≤ l, HasTiling (q ^ n) (T * q ^ n)) (few : l * T ≤ q ^ g)
    (hard : ∀ u, 2 * g ≤ u → u ≤ d → 𝒟.HasInstance ε q A V u) :
    𝒟.FamilyPad ((q ^ (3 * l) : ℕ) * ε) (q ^ l) (q ^ d) (q ^ l) (q ^ (6 * A * g)) (q ^ (l - g)) (q ^ (l - g)) := by
  have pos : 0 < q := by omega
  obtain ⟨_, _, _, -, -, instance_⟩ := hard d hd le_rfl
  obtain ⟨a, w, ha, hw, pad⟩ := relativePad_of_instances pos hA large tiling hard l le_rfl d l 0 rfl (Nat.zero_le _) hd le_rfl
    (.inr (by linarith))
  have gl : g ≤ l := by linarith [Nat.mul_le_mul_right d hA, Nat.zero_le (A * V * d), Nat.zero_le (V * d), Nat.zero_le g]
  have thin : l * (T / (q : ℝ) ^ (2 * g)) * (q ^ l : ℕ) ≤ (q ^ (l - g) : ℕ) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    norm_cast
    exact (Nat.mul_le_mul_right _ few).trans_eq (by rw [← pow_add, ← pow_add]; congr 1; omega)
  refine pad.mono ?_ le_rfl (Nat.pow_le_pow_right pos (by linarith [Nat.zero_le (V * d)])) le_rfl
    (Nat.pow_le_pow_right pos (by linarith)) (Nat.cast_le.1 (ha.trans thin)) (Nat.cast_le.1 (hw.trans thin))
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.lt_pow_self hq).le).trans_eq (by ring)))
    instance_.nonneg

/-- A number is far below two to the power of its square root. -/
theorem le_two_pow_sqrt (n : ℕ) : n ≤ 2 ^ (Nat.sqrt n + 2) := by
  have (s : ℕ) : (s + 1) * (s + 1) ≤ 2 ^ (s + 2) := by
    induction s with
    | zero => decide
    | succ s ih => have := @Nat.lt_two_pow_self s; simp only [pow_succ] at ih ⊢; linarith [Nat.zero_le s]
  exact (Nat.lt_succ_sqrt n).le.trans (this _)

/-- Lemma 8.2, with one bound for all grids up to the side `2 ^ l`. -/
theorem hasTiling_two_pow_of_le {n l : ℕ} (h : n ≤ l) : HasTiling (2 ^ n) (2 ^ (4 * (Nat.sqrt l + 2)) * 2 ^ n) :=
  (hasTiling_two_pow n).tiling _ _ _ (by simp) (by simp) <| by
    rw [Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by have := Nat.sqrt_le_sqrt h; omega)

/-- **Proposition 9.4** in base 2, where `g` may be as small as a multiple of `√l`. -/
theorem familyPad_of_instances_two {g : ℕ} (hA : 2 * V + 3 ≤ A) (large : V + 2 ≤ 2 * g) (hd : 2 * g ≤ d)
    (hl : 2 * A * (V + 2) * d ≤ l) (root : 5 * (Nat.sqrt l + 2) ≤ g) (hard : ∀ u, 2 * g ≤ u → u ≤ d → 𝒟.HasInstance ε 2 A V u) :
    𝒟.FamilyPad ((2 ^ (3 * l) : ℕ) * ε) (2 ^ l) (2 ^ d) (2 ^ l) (2 ^ (6 * A * g)) (2 ^ (l - g)) (2 ^ (l - g)) :=
  familyPad_of_instances le_rfl hA large hd hl (fun _ => hasTiling_two_pow_of_le)
    ((Nat.mul_le_mul_right _ (le_two_pow_sqrt l)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))) hard

end PlainMinRank.Tests
