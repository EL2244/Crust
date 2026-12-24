import PlainMinRank.Region.Powers

/-!
# Pads with few public matrices (Lemmas 16.2 and 16.4(b))

The rank of a square pad can be brought a little below its side with very few public matrices. Blow-ups do this when the instances
are small in comparison with the pad, and Lemma 16.3 does it when they are not. Together they give one bound that does not depend
on the point (`HighPoint.square_pad`), so the paper's two cases for `ζ` do not occur later.
-/

noncomputable section
namespace PlainMinRank

/-- There is a pad with a public part on `q ^ p × q ^ m` matrices, with `q ^ k` public matrices and noise of rank `q ^ w`. -/
def HasMatrixPad (l : Filter Scale) (p m k w : ℕ) : Prop :=
  ∀ᶠ s in l, s.tests.HasPublicPad s.ε (Fin (s.q ^ p)) (Fin (s.q ^ m)) (s.q ^ k) (s.q ^ w)

/-- MinRank is hard at a point of high rank just above the line. An instance whose rank is `q ^ γ` times smaller than its side has
side `q ^ (ζ γ)`, and `q ^ ((2 + ε) γ)` matrices. -/
structure HighPoint (l : Filter Scale) (y ε ζ : ℝ) : Prop where
  hard : HardAt l ((2 + ε) * (1 - y)) y
  high : 4 / 5 ≤ y
  lt_one : y < 1
  inverse : ζ * (1 - y) = 1
  nonneg : 0 ≤ ε
  small : ε ≤ 1 / 1000

variable {l : Filter Scale} {y ε ζ : ℝ} {p m k w g n κ r : ℕ}

namespace HighPoint
variable (point : HighPoint l y ε ζ)
include point

theorem five_le : 5 ≤ ζ := by nlinarith [point.high, point.lt_one, point.inverse]

theorem le_iff (a b : ℝ) : ζ * a ≤ b ↔ a ≤ (1 - y) * b := by
  rw [← mul_le_mul_iff_of_pos_left (sub_pos.2 point.lt_one), ← mul_assoc, mul_comm _ ζ, point.inverse, one_mul]

theorem ge_iff (a b : ℝ) : b ≤ ζ * a ↔ (1 - y) * b ≤ a := by simpa using point.le_iff (-a) (-b)

/-- The instance of side `q ^ n`. -/
theorem of_size {γ : ℕ} (pos : 0 < n) (rank : n ≤ r + γ) (gain : ζ * γ ≤ n) (many : (2 + ε) * n ≤ ζ * κ) :
    HasInstance l n κ r := by
  rw [point.le_iff] at gain
  rw [point.ge_iff] at many
  have : (n : ℝ) ≤ r + γ := by exact_mod_cast rank
  exact point.hard n κ r pos (by linarith) (by linarith)

/-- The smallest instance whose rank is `q ^ γ` times smaller than its side. -/
theorem of_gain (γ κ : ℕ) (pos : 0 < γ) (many : (2 + ε) * γ + 1 ≤ κ) :
    ∃ n : ℕ, ζ * γ ≤ n ∧ n ≤ ζ * γ + 1 ∧ 5 * γ ≤ n ∧ HasInstance l n κ (n - γ) := by
  have five := point.five_le
  have lower := Nat.le_ceil (ζ * γ)
  have upper := Nat.ceil_lt_add_one (show 0 ≤ ζ * γ by positivity)
  have big : 5 * γ ≤ ⌈ζ * γ⌉₊ := by exact_mod_cast (mul_le_mul_of_nonneg_right five γ.cast_nonneg).trans lower
  exact ⟨_, lower, upper.le, big, point.of_size (by omega) (by omega) lower (by nlinarith [point.nonneg, point.small])⟩

end HighPoint

variable [Regime l]

namespace HasMatrixPad

theorem mono {p' m' k' w' : ℕ} (h : HasMatrixPad l p m k w) (sizes : p' ≤ p ∧ m' ≤ m ∧ k ≤ k' ∧ w ≤ w' := by omega) :
    HasMatrixPad l p' m' k' w' := by
  filter_upwards [h, Regime.large (l := l) 8] with s h hq
  refine h.mono le_rfl ?_ ?_ ?_ ?_ <;> power_bound hq

/-- A uniform matrix is a pad with noise of full rank. -/
theorem of_full_rank (h : m ≤ w) : HasMatrixPad l p m k w := by
  filter_upwards [Regime.pos l, Regime.large (l := l) 8] with s pos hq
  exact Tests.HasUniformLeftPad.trivial.hasPublicPad.mono pos.le le_rfl le_rfl le_rfl (by power_bound hq)

omit [Regime l] in
theorem transpose (h : HasMatrixPad l p m k w) : HasMatrixPad l m p k w := Filter.Eventually.mono h fun _ h => h.transpose

/-- **Lemma 16.3.** The pad is substituted for the left factor of the noise of an instance. -/
theorem nest (pad : HasMatrixPad l p r k w) (hard : HasInstance l n κ r) (sizes : r < n ∧ p < n := by omega) :
    HasMatrixPad l p n (k + κ + 2) (w + 2) := by
  refine Regime.absorb 1 ?_
  filter_upwards [pad, hard, Regime.pos l, Regime.small (l := l), Regime.large (l := l) 8] with s pad hard pos small hq
  have := pad.nest (hard.minRank_on _ (_ ⊕ Fin s.q) (Fin (s.q ^ n)) (by power_bound hq) (by simp) (by simp))
  rw [Fintype.card_fin] at this
  exact this.mono (loss_le pos 3 (by power_bound hq)) le_rfl le_rfl (by power_bound hq) (by power_bound hq)

end HasMatrixPad

/-- One member of a common-support pad. -/
theorem Reaches.hasMatrixPad {d : ℕ} (h : Reaches l k g p d p) (rank : p + 2 ≤ w + g) : HasMatrixPad l p p (k + 1) w := by
  obtain ⟨c, h⟩ := h
  filter_upwards [h, Regime.large (l := l) 8, Regime.large (l := l) c] with s h hq hc
  refine (h.hasPublicPad ⟨0, by positivity⟩ ?_).mono le_rfl le_rfl le_rfl (by power_bound hq) le_rfl
  rw [Fintype.card_fin, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by positivity)]
  exact_mod_cast (by rw [← pow_add]; power_bound hq : c * s.q ^ p + c * s.q ^ p ≤ s.q ^ w * s.q ^ g)

namespace HighPoint
variable (point : HighPoint l y ε ζ)
include point

/-- Each blow-up makes the matrices smaller and the exponent `e` a little larger. There is room for `J` of them before `e` has
doubled, and by then the matrices are small enough. -/
theorem blow_ups {e₀ : ℕ} (small : 3 * g + 3 ≤ e₀) (near : 3 * (ε * e₀) ≤ g) (J e H : ℕ) (lower : e₀ ≤ e)
    (upper : e + J * (3 * g + 3) ≤ 2 * e₀) (large : 3 * (ζ * e₀) ≤ H) (bounded : H ≤ (7 + J / 2) * (ζ * e₀)) :
    ReachesWide l (18 * e₀ - 1) g H e := by
  induction J using Nat.strong_induction_on generalizing e H with | _ J ih => ?_
  have five := point.five_le
  have e₀_large : (3 : ℝ) ≤ e₀ := by exact_mod_cast (by omega : 3 ≤ e₀)
  have γ_le : (e + g + 1 : ℝ) + 1 ≤ 3 * e₀ := by exact_mod_cast (by omega : e + g + 1 + 1 ≤ 3 * e₀)
  have e_le : (e : ℝ) ≤ 2 * e₀ := by exact_mod_cast (by omega : e ≤ 2 * e₀)
  have le_γ : (e₀ : ℝ) ≤ e + g + 1 := by exact_mod_cast (by omega : e₀ ≤ e + g + 1)
  have ζγ_le := mul_le_mul_of_nonneg_left γ_le (by linarith : 0 ≤ ζ)
  have le_ζγ := mul_le_mul_of_nonneg_left le_γ (by linarith : 0 ≤ ζ)
  have ζe₀ := mul_le_mul_of_nonneg_right five e₀.cast_nonneg
  have e_nonneg : (0 : ℝ) ≤ e := e.cast_nonneg
  have g_nonneg : (0 : ℝ) ≤ g := g.cast_nonneg
  by_cases last : H ≤ 7 * (ζ * e₀)
  · -- The whole family is cut from one instance, whose secret is short enough.
    have : e ≤ H := by exact_mod_cast (by linarith : (e : ℝ) ≤ H)
    have hard := point.of_size (n := H + e) (κ := 15 * e₀) (r := H + e - (e + g + 1)) (γ := e + g + 1) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith [mul_le_mul_of_nonneg_right point.small (by linarith : (0 : ℝ) ≤ H + e)])
    have : e + g + 1 ≤ H := by exact_mod_cast (by linarith : (e + g + 1 : ℝ) ≤ H)
    exact ((Reaches.of_entries (k := 18 * e₀ - 1) (g := g) (p := 0) (m := e) (by omega)).move (d := 2 * e) hard (by omega)
      (by omega)).transpose.mono
  · -- One more blow-up.
    obtain _ | J := J
    · simp [last] at bounded
    obtain ⟨n, le_n, n_le, big, hard⟩ := point.of_gain (e + g + 1) (2 * e + 3 * g + 3) (by omega)
      (by push_cast; linarith [mul_le_mul_of_nonneg_left γ_le point.nonneg, point.nonneg])
    have : (3 * g + 3 : ℝ) ≤ e₀ := by exact_mod_cast small
    push_cast at le_n n_le bounded
    obtain ⟨H', eq⟩ := Nat.exists_eq_add_of_le (show n + (3 * g + 3) ≤ H + e by
      exact_mod_cast (by linarith : (n + (3 * g + 3) : ℝ) ≤ H + e))
    have : (H + e : ℝ) = n + (3 * g + 3) + H' := by exact_mod_cast eq
    rw [Nat.succ_mul J] at upper
    exact (Reaches.of_wide (e := e) (ih J (by omega) (e + (3 * g + 3)) H' (by omega) (by omega) (by linarith) (by linarith)) hard
      (by omega)).transpose

/-- **Lemma 16.2.** With `q ^ k` public matrices, blow-ups lower the rank by a factor `q ^ (ζk² / 4000p)`. -/
theorem thin (pos : 0 < k) (few : ζ * k ≤ 5 * p) (gain : 4000 * p * g ≤ ζ * k ^ 2) (near : ε * k ≤ g) (large : 20 ≤ g)
    (rank : p ≤ w + g) : HasMatrixPad l p p k w := by
  have five := point.five_le
  have ζk : 0 < ζ * k := by positivity
  have small : 800 * g ≤ k := by
    exact_mod_cast le_of_mul_le_mul_left (a := ζ * k) (b := 800 * g) (c := k)
      (by linarith [mul_le_mul_of_nonneg_right few g.cast_nonneg]) ζk
  obtain ⟨e, he⟩ : ∃ e, e = k / 18 := ⟨_, rfl⟩
  have e_le : (18 * e : ℝ) ≤ k := by exact_mod_cast (by omega : 18 * e ≤ k)
  have le_e : (k : ℝ) ≤ 20 * e := by exact_mod_cast (by omega : k ≤ 20 * e)
  have ζe_le := mul_le_mul_of_nonneg_left e_le (by linarith : 0 ≤ ζ)
  have ζe := mul_le_mul_of_nonneg_right five e.cast_nonneg
  have e_nonneg : (0 : ℝ) ≤ e := e.cast_nonneg
  obtain ⟨H, rfl⟩ := Nat.exists_eq_add_of_le' (show e ≤ p by exact_mod_cast (by linarith : (e : ℝ) ≤ p))
  obtain ⟨J, room, steps⟩ : ∃ J, J * (3 * (g + 2) + 3) ≤ e ∧ e ≤ 4 * g * (J + 1) :=
    ⟨e / _, Nat.div_mul_le_self _ _, (Nat.lt_mul_div_succ e (b := 3 * (g + 2) + 3) (by omega)).le.trans
      (Nat.mul_le_mul_right _ (by omega))⟩
  replace steps : (e : ℝ) ≤ 4 * g * (J + 1) := by exact_mod_cast steps
  push_cast at few gain
  have enough : 4000 * (H + e : ℝ) ≤ 1600 * (J + 1) * (ζ * e) := le_of_mul_le_mul_right (a := (g : ℝ)) (by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k.cast_nonneg le_e 2) (by linarith : 0 ≤ ζ),
      mul_le_mul_of_nonneg_left steps (by linarith : 0 ≤ ζ * e)]) (by positivity)
  have wide := point.blow_ups (g := g + 2) (e₀ := e) (by omega)
    (by push_cast; linarith [mul_le_mul_of_nonneg_left e_le point.nonneg, mul_nonneg point.nonneg e_nonneg]) J e H le_rfl
    (by omega) (by linarith) (by linarith [mul_nonneg J.cast_nonneg (by linarith : 0 ≤ ζ * e)])
  exact ((Reaches.fill (p := H + e) (d := 0) (m := H + e) wide).hasMatrixPad (w := w) (by omega)).mono

/-- **Lemma 16.4(b),** for square matrices: Lemma 16.3 is applied to the columns and then to the rows, again and again. -/
theorem nested_squares (large : 100 ≤ (1 - y) * (w - g)) (many : 5 * g + 5 * ((1 - y) * (w + g)) ≤ k) :
    HasMatrixPad l (w + g) (w + g) k w := by
  induction g using Nat.strong_induction_on generalizing w k with | _ g ih => ?_
  have z_pos := sub_pos.2 point.lt_one
  have zg := mul_nonneg z_pos.le g.cast_nonneg
  obtain ⟨γ, γ_le, le_γ⟩ : ∃ γ : ℕ, γ ≤ (1 - y) * (w + g) ∧ (1 - y) * (w + g) < γ + 1 :=
    ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have γ_large : 99 ≤ γ := by exact_mod_cast (by linarith : (99 : ℝ) ≤ γ)
  have γ_small : 5 * γ ≤ w + g := by
    exact_mod_cast (by linarith [mul_le_mul_of_nonneg_right point.high (by positivity : (0 : ℝ) ≤ w + g)] : (5 * γ : ℝ) ≤ w + g)
  have g_le : g ≤ w := by exact_mod_cast le_of_mul_le_mul_left (a := 1 - y) (b := g) (c := w) (by linarith) z_pos
  have k_large : 5 * g + 5 * γ ≤ k := by exact_mod_cast (by linarith : (5 * g + 5 * γ : ℝ) ≤ k)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 9 * γ / 4 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r + γ = w + g + 1 := ⟨w + g + 1 - γ, by omega⟩
  have hard : HasInstance l (w + g + 1) κ r := by
    have : (r + γ : ℝ) = w + g + 1 := by exact_mod_cast hr
    have : (21 * (γ + 2) : ℝ) ≤ 10 * κ := by exact_mod_cast (by omega : 21 * (γ + 2) ≤ 10 * κ)
    have nonneg : 0 ≤ (1 - y) * (w + g + 1) := by positivity
    exact point.hard _ _ _ (by omega) (by push_cast; linarith [mul_le_mul_of_nonneg_right point.small nonneg, point.high])
      (by push_cast; linarith)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ w)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 * κ + 4 ≤ k)
  have inner : HasMatrixPad l r r k w := by
    rcases le_total r w with full | le
    · exact .of_full_rank full
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le le
    have smaller : (g' + 4 : ℝ) ≤ g := by exact_mod_cast (by omega : g' + 4 ≤ g)
    have : (5 * g' + (2 * κ + 4) : ℝ) ≤ 5 * g := by exact_mod_cast (by omega : 5 * g' + (2 * κ + 4) ≤ 5 * g)
    have := mul_le_mul_of_nonneg_left smaller z_pos.le
    push_cast at large many
    exact ih g' (by omega) (by linarith) (by linarith)
  have tall : HasMatrixPad l (w + 4 + g) r (k + κ + 2) (w + 2) := (inner.nest hard).transpose.mono
  exact (tall.nest hard).mono

/-- With `q ^ k` public matrices, the rank of a square pad of side `q ^ p` is smaller by a factor `q ^ (k² / 4000p)`. -/
theorem square_pad (pos : 0 < k) (few : k ≤ w + g) (gain : 4000 * (w + g) * g ≤ k ^ 2) (near : ε * k ≤ g) (large : 200 * ζ ≤ g) :
    HasMatrixPad l (w + g) (w + g) k w := by
  have five := point.five_le
  have small : 4000 * g ≤ k := Nat.le_of_mul_le_mul_left (c := k) (by nlinarith) pos
  have g_large : 20 ≤ g := by exact_mod_cast (by linarith : (20 : ℝ) ≤ g)
  rcases le_total (ζ * k) (10 * (w + g)) with blow | nest
  · have half : (2 * (k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
    have square : 4000 * (w + g) * g ≤ 5 * (k / 2) ^ 2 := by nlinarith [Nat.pow_le_pow_left (by omega : 10 * k ≤ 21 * (k / 2)) 2]
    refine (point.thin (p := w + g) (k := k / 2) (g := g) (w := w) (by omega) ?_ ?_ ?_ g_large le_rfl).mono
    · rw [Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_left half (by linarith : 0 ≤ ζ)]
    · exact le_trans (by exact_mod_cast square) (mul_le_mul_of_nonneg_right five (by positivity))
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.div_le_self k 2)) point.nonneg).trans near
  · have : (4000 * g : ℝ) ≤ k := by exact_mod_cast small
    have : (k : ℝ) ≤ w + g := by exact_mod_cast few
    rw [point.ge_iff] at nest
    exact point.nested_squares ((point.le_iff _ _).1 (by linarith)) (by linarith)

end HighPoint

end PlainMinRank
