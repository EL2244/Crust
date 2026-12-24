import EKEX.Masks.Core.Minorant
import EKEX.Masks.Core.Second

/-! # Guessing only the marked coordinates

Bob's masks have the most marked coordinates, and we cannot afford to guess more for resampling. A code is a base and a frame.
The isometries of the marked coordinates already average over the frame, so it remains to deal with the base. Let `Θ` be the mean
gap over a base. If `Θ` were large on nearly all bases, an inverter would succeed. So it is small on some. A second distinguisher
shows that it varies little, and therefore it is small on average. -/

noncomputable section
namespace EKEX.Masks
open Geometry
variable {p : ℕ} [Modulus p] {O : Observers} {T : ℝ}

variable (p) in
/-- A distinguisher whose `u` marked coordinates mix the frames has advantage at most `τ ρ + ε`. -/
def SmallIfMixed (O : Observers) (T : ℝ) (n H u : ℕ) (l τ ε : ℝ) : Prop :=
  0 ≤ τ ∧ 0 ≤ ε ∧
  ∀ (I : Type) [Coordinates I] (A : Finset I) (f : Pointed p I → Pointed p I → ℝ) (o o' : I) (ρ : ℝ),
    Fintype.card I = n → A.card = u → O.Distinguisher T A f → o ∉ A → o' ∉ A → o ≠ o' →
    Mixes H (space p A) (gap f o o') l → (∀ U, |gap f o o' U| ≤ 2 * ρ) → |(randomCode p I H).ex (gap f o o')| ≤ τ * ρ + ε

variable (p) in
/-- A layer for `Θ`, from one for the second distinguisher. -/
def BaseLayer (O : Observers) (T : ℝ) (c h : ℕ) (κ q y : ℝ) : Prop :=
  ∃ q' y', O.Weak p (T + overhead + overhead) (1 + c) (h + 1) 2 q' y' ∧ 1 / 2 ^ 60 ≤ q' ∧ q' ≤ 1.74 * κ * q ∧
    4 * y' ^ 2 ≤ 1.74 * κ * y ^ 2

/-- **The bound through the shortened code.** -/
theorem smallIfMixed {u c h d k : ℕ} {l β y n m ω θ κ q₁ y₁ ε₁ q ε : ℝ}
    (sizes : 8 ≤ u ∧ 65 ≤ h ∧ 2 * h + u ≤ c ∧ u + c < 2 ^ 14)
    -- the inverter for the first distinguisher
    (inverter : O.Refutes p T (u + c) (h + u) u β y) (l0 : 0 ≤ l) (n0 : 0 < n) (n1 : n ≤ 1) (m0 : 0 < m)
    (common : 1 / 2 ^ 44 ≤ n * (1 - ω - θ)) (hβ : 1 / 2 ^ 100 ≤ β)
    (enough : l + ω * n ≤ 0.99 * β * n * (1 - ω - θ) ^ 2) (loss : y ^ 2 ≤ θ * m ^ 2)
    -- the correlation of two shortenings
    (decays : Decays p c (c - h) d k 130) (κ0 : 0 < κ) (rate : κ ≤ 0.9998 * d / c)
    -- the second distinguisher, for a quantile of Θ and for the part above it
    (weak : O.Weak p (T + overhead + overhead) (1 + c) (h + 1) 2 q₁ y₁) (ω0 : 1 / 2 ^ 60 ≤ ω) (ω1 : ω ≤ 1 / 1000)
    (q0 : 1 / 2 ^ 60 ≤ q₁) (q1 : q₁ ≤ 1.96 * κ * ω) (ε0 : 0 < ε₁) (loss₁ : 4 * y₁ ^ 2 < q₁ * ε₁ ^ 2)
    (layers : Layers (BaseLayer p O T c h κ) (1 / 8) q ε) :
    SmallIfMixed p O T (u + c) (h + u) u l (2 * (n + q) + 1 / 2 ^ 60) (m + ε₁ + ε) := by
  obtain ⟨hq, hε⟩ := layers.nonneg (by norm_num)
  refine ⟨by positivity, by positivity, fun I _ A f o o' ρ hI hA dist ho ho' ne mixes bound => ?_⟩
  obtain ⟨e, first⟩ := exists_markedFirst hA hI
  have unmarked {i : I} (out : i ∉ A) : ∃ a, e (.inr a) = i := by
    obtain ⟨a | a, rfl⟩ := e.surjective i
    exacts [absurd ((first _).2 rfl) out, ⟨a, rfl⟩]
  have symmetric (π : Equiv.Perm I) (fix : ∀ i ∈ A, π i = i) (fo : π o = o) (fo' : π o' = o') (Y : Code p I) :
      gap f o o' (Y.restrict π) = gap f o o' Y := by rw [dist.gap_restrict fix ho ho', fo, fo']
  obtain ⟨a, ha⟩ := unmarked ho
  obtain ⟨b, hb⟩ := unmarked ho'
  have two : ({a, b} : Finset (Fin c)).card ≤ 2 := Finset.card_le_two
  obtain ⟨x, free⟩ : ({a, b}ᶜ : Finset (Fin c)).Nonempty := by rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  rw [Finset.mem_compl] at free
  have ρ0 : 0 ≤ 2 * ρ := (abs_nonneg _).trans (bound ⊥)
  set Θ : Code p (Fin c) → ℝ := fun X => (lengthened h A e X).ex (gap f o o') with hΘ
  have ex : ∃ Y, Regular (h + u) (space p A) Y := exists_detects (by omega) (by rw [dim_space]; omega)
  have bases : (uniformOn (Regular (h + u) (space p A))).map (rest e) = randomCode p (Fin c) h := by
    rw [← map_minor (J := Fin u) (H := h + u) (L := ⊥) (g := 0) ⟨bot_le, dim_bot⟩ (by simp) ⟨_, first.regular.1 ex.choose_spec⟩,
      ← map_uniformOn_equiv ex ⟨fun Y : Code p I => Y.restrict e, fun Y : Code p _ => Y.restrict e.symm, restrict_restrict_symm e,
        restrict_restrict_symm e.symm⟩ fun _ => first.regular.symm]
    rfl
  -- Θ is small on some bases, or else the inverter would succeed
  have low : ω ≤ (randomCode p (Fin c) h).pr fun X => |Θ X| < n * (2 * ρ) + m := by
    refine le_of_not_ge fun rare => ?_
    obtain ⟨g, scale, z, steady⟩ := steady_of_mixes (by omega) (by omega) mixes bound symmetric (by
      refine le_trans ?_ rare
      rw [← bases, Law.pr_map]
      exact Law.pr_mono _ fun Y small => (Law.abs_ex_le _ _).trans_lt (by rwa [first.lengthened_rest]))
      l0 n0 n1 m0 common hβ enough loss
    exact inverter I A f o o' hI hA dist ho ho' ne g scale z steady
  -- and it varies little, or else the second distinguisher would
  have controls := controls_second (Θ := Θ) two (first.ex_lengthened_restrict (by rw [ha, hb]; exact symmetric)) decays sizes.2.1
    (by omega) free rate
  have dist' := distinguisher_second (h := h) (e := e) dist sizes.2.2.2 {a, b} o o'
  simp only [← first.lengthened_eq sizes.2.2.1 sizes.2.1] at dist'
  have small (q y : ℝ) (weak : O.Weak p (T + overhead + overhead) (1 + c) (h + 1) 2 q y) :=
    weak _ _ _ (.inl 0) (.inr x) (by simp) (by rw [Finset.card_disjSum]; simpa using two) dist' (by simp) (by simpa using free) (by simp)
  have mean := controls.ex_le (B := 2 * ρ) (controls.quantile (small _ _ weak) low κ0.le (le_trans (by positivity) ω0) ω1 q0
    (by nlinarith only [q1, κ0, ω0]) ε0 loss₁) κ0 (by positivity) ρ0 (fun X => Law.abs_ex_le_const _ bound) small layers
  have exact : (uniformOn (Regular (h + u) (space p A))).ex (gap f o o') = (randomCode p (Fin c) h).ex Θ := by
    rw [← ex_overBase ex, ← bases, Law.ex_map]
    simp only [hΘ, first.lengthened_rest]
  have near := (show Close tiny (randomCode p I (h + u)) (uniformOn (Regular (h + u) (space p A))) from
    close_detects (by omega) (by rw [dim_space]; omega)).abs_ex_sub_le_mul (fun U => (abs_le.1 (bound U)).1) fun U => (abs_le.1 (bound U)).2
  rw [exact] at near
  linarith [abs_sub_abs_le_abs_sub ((randomCode p I (h + u)).ex (gap f o o')) ((randomCode p (Fin c) h).ex Θ),
    (randomCode p (Fin c) h).abs_ex_le Θ, mul_le_mul_of_nonneg_left tiny_small ρ0]

end EKEX.Masks
