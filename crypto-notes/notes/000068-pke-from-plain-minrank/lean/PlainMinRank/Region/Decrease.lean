import PlainMinRank.Region.FiveStages
import PlainMinRank.Region.TallInstance

/-!
# The step that makes the families narrower (Proposition 16.9)

The paper's `q ^ ε₂` is about `q ^ (8τ)` here. A wide family with the exponent `δ` is expressed by seven with the exponent
`δ - τ`. One of them is the secret of the taller instance, and six are the secrets of the pad of Lemma 16.6.
-/

noncomputable section
namespace PlainMinRank

/-- The three scales of the step, `τ ≪ η ≪ δ`. The distance `ε` of the point from the line has to be below `τ / δ`. -/
structure Margins (ε ζ : ℝ) (δ η τ : ℕ) : Prop where
  τ_large : 1000 * ζ ≤ τ
  near : 2 * (ε * δ) ≤ τ
  τ_small : 100 * τ ≤ η
  square : 200000 * (δ * τ) ≤ η ^ 2
  η_small : 8 * η * excessDivisor 5 ≤ δ

namespace HighPoint
variable {l : Filter Scale} {y ε ζ : ℝ} {δ η τ : ℕ} (point : HighPoint l y ε ζ) (hints : ∀ k, HasHints l (k + 3) k)
  (margins : Margins ε ζ δ η τ)
include point margins

theorem scales : 1000 ≤ τ ∧ 100 * τ ≤ η ∧ 8 * η * 32 ≤ δ :=
  ⟨by exact_mod_cast (by linarith [margins.τ_large, point.five_le] : (1000 : ℝ) ≤ τ), margins.τ_small,
    (Nat.mul_le_mul_left _ (le_excessDivisor 5)).trans margins.η_small⟩

/-- At the sizes that occur, the number of matrices of an instance is within a factor `q ^ τ` of the line. -/
theorem near_line (γ : ℕ) (pos : 0 < γ) (lt : γ + 1 ≤ δ) :
    ∃ n r : ℕ, HasInstance l n (2 * γ + τ) r ∧ ζ * γ ≤ n ∧ n ≤ ζ * δ ∧ 5 * γ ≤ n ∧ r + γ = n := by
  obtain ⟨lt, _⟩ : (γ + 1 : ℝ) ≤ δ ∧ (1000 : ℝ) ≤ τ := by exact_mod_cast And.intro lt (point.scales margins).1
  obtain ⟨n, le_n, n_le, big, hard⟩ := point.of_gain γ (2 * γ + τ) pos
    (by push_cast; linarith [mul_le_mul_of_nonneg_left lt point.nonneg, point.nonneg, margins.near])
  have five := point.five_le
  exact ⟨n, _, hard, le_n, by linarith [mul_le_mul_of_nonneg_left lt (by linarith : 0 ≤ ζ)], big, by omega⟩

variable [Regime l]

/-- The thin pad that the garbling of Lemma 16.7 uses for its inputs. -/
theorem short_pad {w : ℕ} (lower : ζ * δ ≤ 5 * (w + 7 * τ)) (upper : w + 7 * τ ≤ ζ * δ) :
    ∃ k, 2 * k ≤ η ∧ HasMatrixPad l (w + 7 * τ) (w + 7 * τ) k w := by
  have ζ_nonneg : 0 ≤ ζ := by linarith [point.five_le]
  obtain ⟨τ_ge, τη, ηδ⟩ := point.scales margins
  obtain ⟨k, hk⟩ : ∃ k, k = η / 2 := ⟨_, rfl⟩
  have k_le : (k : ℝ) ≤ δ := Nat.cast_le.2 (by omega)
  have square : (28000 * (δ * τ) : ℝ) ≤ k ^ 2 := by
    norm_cast
    linarith only [margins.square, Nat.pow_le_pow_left (by omega : 10 * η ≤ 21 * k) 2, Nat.zero_le (δ * τ)]
  refine ⟨k, by omega, point.thin (g := 7 * τ) (by omega) ?_ ?_ ?_ (by omega) le_rfl⟩ <;> push_cast
  · exact (mul_le_mul_of_nonneg_left k_le ζ_nonneg).trans lower
  · linarith only [mul_le_mul_of_nonneg_left square ζ_nonneg, mul_le_mul_of_nonneg_right upper τ.cast_nonneg]
  · linarith only [mul_le_mul_of_nonneg_left k_le point.nonneg, margins.near, (τ.cast_nonneg : (0 : ℝ) ≤ τ)]

include hints

/-- **Lemma 16.7,** with its parameters. The instance is made taller with the help of the pad of Lemma 16.6, and its rows are
dealt out to `q ^ 2δ` members. -/
theorem tall_instance {H K κ r : ℕ} (hard : HasInstance l (H + (4 * δ + η)) κ r) (hK : K + 8 * η = 4 * δ)
    (lower : 99 / 100 * (ζ * δ) ≤ H + 4 * δ + η) (upper : H + 4 * δ + η ≤ ζ * δ) (few : κ + 2 ≤ 2 * δ) (rank : r ≤ H + 4 * δ) :
    ∀ᶠ s in l, s.tests.Arrow s.ε ((Fin (s.q ^ (η + 6 * τ)) × Fin (s.q ^ (2 * δ))) × Fin (s.q ^ H)) (Fin (s.q ^ (2 * δ)))
      (Fin (s.q ^ H) × Fin (s.q ^ (4 * δ + η))) 0 (s.q ^ r) 7
      (shapesIn s.q (insert (0, κ, 0) ((squares H K).image fun t => (η + 6 * τ + 2 * δ + t.1, t.2)))) := by
  have five := point.five_le
  have τ_large := margins.τ_large
  obtain ⟨τ_ge, τη, ηδ⟩ := point.scales margins
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le' (by omega : 7 * τ ≤ H + 4 * δ)
  obtain ⟨_, _, _⟩ : (100 * τ : ℝ) ≤ η ∧ (η : ℝ) ≤ w ∧ (H + 4 * δ : ℝ) = w + 7 * τ := by
    exact_mod_cast (⟨τη, by omega, hw⟩ : 100 * τ ≤ η ∧ η ≤ w ∧ H + 4 * δ = w + 7 * τ)
  have base := point.five_stages (by linarith) margins.η_small (by linarith [margins.near]) hK lower
  obtain ⟨k, hk, short⟩ := point.short_pad margins (w := w) (by linarith) (by linarith)
  refine Regime.absorb (11 * δ) ?_
  filter_upwards [hard, base, short, hints k, Regime.hasTiling l (2 * δ), Regime.pos l, Regime.small (l := l),
    Regime.large (l := l) 8] with s hard base short ⟨M, hM, g, hg, hint⟩ tiling pos small hq
  obtain ⟨tiling⟩ := tiling.tiling (Fin (s.q ^ (2 * δ))) (Option (Fin (s.q ^ κ))) (Fin (s.q ^ (2 * δ + 1))) (by simp)
    (by power_bound hq) (by simp)
  refine (base.arrow (c := Fin (s.q ^ (w + 1))) (G := s.q ^ (k + 4)) (Z := s.q ^ (5 * δ)) tiling
    (short.mono le_rfl (by power_bound hq) (by power_bound hq) le_rfl le_rfl) hint (by power_bound hq) hard (by omega) small
    (by power_bound hq) (by power_bound hq) (by power_bound hq) (by power_bound hq) (by power_bound hq) ?_
    ⟨_, Finset.mem_insert_self _ _, by simp⟩).mono (loss_le pos (8 * (s.q ^ (5 * δ) * s.q ^ (5 * δ))) (by power_bound hq))
  rintro r k c ⟨t, ht, rfl, h⟩
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht), by simp [pow_add], h⟩

variable {k g L Z : ℕ}

/-- **Step 1 of Proposition 16.9.** The blow-up of the taller instance expresses a wide family by the secret of the instance and
the six secrets of the pad. Here `Z` is any bound for `ζ δ`. -/
theorem seven_families (hZ : ζ * δ ≤ Z) (hg : g ≤ τ) (hL : Z ≤ L)
    (of_instance : ∀ p d m, p + 6 * τ = m + δ ∧ d + 7 * τ = 2 * δ ∧ p ≤ L ∧ L ≤ p + Z → Reaches l k g p d m)
    (of_pad : ∀ p d m, p = m + 3 * δ + η ∧ d + 8 * η = 4 * δ ∧ p ≤ L ∧ L ≤ p + Z → Reaches l k g p d m) :
    ReachesWide l k g L δ := by
  obtain ⟨τ_ge, τη, ηδ⟩ := point.scales margins
  obtain ⟨γ, hγ⟩ := Nat.exists_eq_add_of_le' (by omega : 4 * τ ≤ δ)
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le' (by omega : 8 * η ≤ 4 * δ)
  obtain ⟨m, r, hard, le_m, m_le, big, rank⟩ := point.near_line margins γ (by omega) (by omega)
  have small : m ≤ Z := Nat.cast_le.1 (m_le.trans hZ)
  obtain ⟨H, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 * δ + η ≤ m)
  have close : (99 * δ : ℝ) ≤ 100 * γ := by exact_mod_cast (by omega : 99 * δ ≤ 100 * γ)
  push_cast at le_m m_le
  have arrow := point.tall_instance hints margins hard hK.symm
    (by linarith only [le_m, mul_le_mul_of_nonneg_left close (le_trans (by norm_num) point.five_le)]) (by linarith only [m_le])
    (by omega) (by omega)
  obtain ⟨h₁, rows⟩ := Nat.exists_eq_add_of_le' (by omega : η + 6 * τ + 2 * δ + H ≤ L)
  obtain ⟨h₂, columns⟩ := Nat.exists_eq_add_of_le' (by omega : H + (4 * δ + η) ≤ L + δ)
  refine (Reaches.of_arrow (p := η + 6 * τ + 2 * δ + H) (m := H + (4 * δ + η)) _ h₁ h₂ (fun t ht => ?_)
    ((arrow.and (Regime.large 8)).mono fun s ⟨h, hq⟩ =>
      ⟨_, _, _, _, _, _, h, by simp [pow_add], by simp [pow_add], by simp, by power_bound hq⟩)).mono rows le_rfl columns
  rcases Finset.mem_insert.1 ht with rfl | others
  · exact of_instance _ _ _ (by dsimp only; omega)
  · obtain ⟨_, square, rfl⟩ := Finset.mem_image.1 others
    obtain ⟨h, le, rfl⟩ := mem_squares.1 square
    exact of_pad _ _ _ (by dsimp only; omega)

/-- **Proposition 16.9.** A pad for a wide family follows from pads for narrower ones with smaller matrices. -/
theorem decrease {δ' : ℕ} (hZ : ζ * δ ≤ Z) (sizes : g ≤ τ ∧ δ' ≤ δ ∧ δ ≤ δ' + τ ∧ 3 * Z ≤ L)
    (smaller : ∀ L' < L, L ≤ L' + 3 * Z → ReachesWide l k g L' δ') : ReachesWide l k g L δ := by
  obtain ⟨τ_ge, τη, ηδ⟩ := point.scales margins
  have le_Z : 5 * δ ≤ Z := by exact_mod_cast (mul_le_mul_of_nonneg_right point.five_le δ.cast_nonneg).trans hZ
  refine point.seven_families hints margins hZ sizes.1 (by omega) (fun p d m shape => ?_) fun p d m shape => ?_
  · -- Step 2: the secret of the instance is already narrow enough.
    obtain ⟨H, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : δ' ≤ p)
    exact (Reaches.fill (smaller H (by omega) (by omega))).transpose
  · -- Step 3: the other six are narrow enough after one more blow-up.
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (by omega : 9 * η ≤ δ)
    obtain ⟨n, r, hard, -, n_le, big, rank⟩ := point.near_line margins (e + η) (by omega) (by omega)
    have small : n ≤ Z := Nat.cast_le.1 (n_le.trans hZ)
    obtain ⟨H, hH⟩ := Nat.exists_eq_add_of_le' (by omega : δ' + n ≤ p + e)
    exact .of_wide (e := e) (smaller H (by omega) (by omega)) hard (by omega)

end HighPoint

end PlainMinRank
