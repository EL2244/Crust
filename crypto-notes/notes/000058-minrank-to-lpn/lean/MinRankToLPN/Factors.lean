import MinRankToLPN.Factors.Sizes
import MinRankToLPN.Factors.Imported

/-!
# More factors (Sections 3 and 10)

We build pads whose noise is a sum of products with many factors. The number of products is a small power of the other sizes.

* `Factors.eventually_splits` is Proposition 7.5, carried over to the field. It gives pads with two factors.
* `HasSplit.keyed` and `HasKeyedPad.hasExtension` make the forms and the left factors of such a pad uniform.
* `Factors.hasKey` gives forms that look uniform and vanish at hidden secrets.
* `HasStage.succ` substitutes these for the forms, and a pad with `g` factors for the left factors. That makes `g + 1` factors.
* `Standing.hasStage` repeats this step.

The paper starts with the factor that has values in the field, and carries its coordinates through all the stages. We add that factor last,
so that each stage ends with a statement of the same form and only the last one leaves a remainder.

In this file we only choose the scales.
-/

noncomputable section
namespace MinRankToLPN
open Complexity PlainMinRank Filter Factors

/-- The tables at one scale. Their sizes are powers of `q ^ c`, which is far above the number `q ^ ρ` of products in Proposition 7.5. -/
theorem Factors.Standing.hasTables {K B S : Type} [Field K] [Algebra F2 K] [Finite K] [Fintype B] [Fintype S]
    {q ρ T c g copies F b v : ℕ} {𝒟 : Tests} {ε : ℝ} (standing : Standing q (q ^ deficit (g + 1)) (q ^ ρ) (q ^ T) 𝒟 ε)
    (large : 2 * copies + 6 * g + 4 ≤ q) (sparse : deficit (g + 1) < ρ) (few : 6 * (ρ * g) + 3 * ρ ≤ c)
    (fits : c * F + c + c * (v + 1) * (g + 1) ≤ T) (hb : b ≤ v) (hK : Module.finrank F2 K ≤ (q ^ c) ^ F)
    (hB : Fintype.card B ≤ (q ^ c) ^ b) (hS : Fintype.card S ≤ (q ^ c) ^ F) :
    HasTables K (Fin ((q ^ c) ^ (v + 1))) B S 𝒟 (q * ε) g (q ^ c) copies ((q ^ c) ^ v) ((q ^ c) ^ (b + 1)) := by
  have le {a b : ℕ} (h : a ≤ b) : q ^ a ≤ q ^ b := Nat.pow_le_pow_right (by omega) h
  have columns := Nat.mul_le_mul_left c hb
  simp only [← pow_mul] at hK hB hS
  have products : (4 * (q ^ ρ) ^ 5) ^ g ≤ q ^ c := calc
    _ ≤ (q ^ ρ * (q ^ ρ) ^ 5) ^ g :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by omega) q))) g
    _ = q ^ (6 * (ρ * g)) := by ring
    _ ≤ _ := le (by omega)
  have cells : q ^ ρ * Fintype.card B ≤ q ^ (ρ + c * b) := pow_add q .. ▸ Nat.mul_le_mul_left _ hB
  have remainder : copies * (2 * (q ^ ρ * Fintype.card B)) ≤ q ^ (ρ + c * b + 1) := by
    rw [← mul_assoc, pow_succ']
    exact Nat.mul_le_mul (by omega) cells
  have stage := standing.hasStage (I := Fin ((q ^ c) ^ (v + 1))) (B := B) (M := q ^ (c * v + (c - deficit (g + 1))))
    (copies := copies) (g := g) (K := K) (S := S) (ι := Empty) (r := q ^ c) (v := (q ^ c) ^ v)
    (few := by omega)
    (size := by rw [Fintype.card_fin, ← pow_mul, ← pow_add, Nat.mul_succ]; congr 1; omega)
    (nM := le (by omega))
    (columns := cells.trans (le (by omega)))
    (remainder := remainder.trans (le (by omega)))
    (sparse := le_rfl)
    (hI := by rw [Fintype.card_fin, ← pow_mul q, ← pow_mul]; exact le (by omega))
    (hK := hK.trans (le (by omega)))
    (hS := (Nat.mul_le_mul hS products).trans (by rw [← pow_add]; exact le (by omega)))
    (hr := products)
    (hι := by simp)
    (hv := by rw [Fintype.card_fin, pow_succ' _ v]; exact Nat.mul_le_mul_right _ (le (by rw [deficit] at sparse; omega)))
  refine (stage.mono ?_ (remainder.trans ?_)).hasTables ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g * 6 ≤ q)) standing.nonneg
  · simp only [← pow_mul, Nat.mul_succ]
    exact le (by omega)
  · simp only [Fintype.card_fin, ← pow_mul, Nat.mul_succ]
    exact le (by omega)

variable {l : Filter Scale} [Regime l]

/-- The standing assumptions hold with `q ^ ρ` products, for some `ρ` that is about any fixed fraction of a large number `c`. -/
theorem Factors.eventually_standing (hard : SupportLearningIsHard l) (z : ℕ) {G T : ℕ} (pos : 0 < G) (room : 6 ≤ T) :
    ∀ᶠ c : ℕ in atTop, ∃ ρ > z, G * ρ ≤ c ∧ c ≤ 2 * G * ρ ∧
      ∀ᶠ s in l, Standing s.q (s.q ^ z) (s.q ^ ρ) (s.q ^ (ρ * T)) s.tests s.ε := by
  obtain ⟨h, h_pos, splits⟩ := eventually_splits hard
  obtain ⟨ν₀, splits⟩ := eventually_atTop.1 (splits z (T + T))
  have step := Nat.mul_pos pos h_pos
  filter_upwards [eventually_ge_atTop ((ν₀ + z + 1) * (G * h))] with c large
  obtain ⟨ν, wide, below, above⟩ : ∃ ν, ν₀ + z + 1 ≤ ν ∧ G * h * ν ≤ c ∧ c < G * h * (ν + 1) :=
    ⟨_, (Nat.le_div_iff_mul_le step).2 large, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ step⟩
  have ρ_gt : z < h * ν := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left ν h_pos)
  refine ⟨h * ν, ρ_gt, by linarith, by linarith [Nat.mul_le_mul_left (G * h) (show 1 ≤ ν by omega)], ?_⟩
  have rare : ∀ᶠ s : Scale in l, ((s.q ^ (h * ν * (T + T)) : ℕ) : ℝ) * (1 / 2 ^ s.q) ≤ s.ε :=
    Regime.absorb (h * ν * (T + T)) (Regime.small.mono fun _ small => mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  filter_upwards [splits ν (by omega), hard (h * ν * (T + T)), rare, Regime.large (l := l) 6] with s splits support rare six
  have le {a b : ℕ} (h : a ≤ b) : s.q ^ a ≤ s.q ^ b := Nat.pow_le_pow_right (by omega) h
  rw [mul_add, pow_add] at splits support rare
  refine ⟨six, Nat.le_self_pow (by omega) _, le ρ_gt.le, (Nat.mul_le_mul_right _ (show 4 ≤ s.q by omega)).trans ?_, splits, support,
    rare⟩
  rw [← pow_mul, ← pow_succ']
  exact le (by have := Nat.mul_le_mul_left (h * ν) room; omega)

/-- **Pads with long products exist.** This does the work of Proposition 10.1, and `Factors.Tables` compares the two. -/
theorem tablesExist (hard : SupportLearningIsHard l) : TablesExist (MinRankToLPN.coarser l) := by
  intro g copies F b v hb
  -- All sizes are at most `(q ^ c) ^ E`.
  obtain ⟨E, hE⟩ : ∃ E, E = F + 1 + (v + 1) * (g + 1) := ⟨_, rfl⟩
  refine MinRankToLPN.eventually_coarser.2 ?_
  filter_upwards [eventually_standing hard (deficit (g + 1)) (G := 6 * g + 3) (T := 2 * (6 * g + 3) * E + 6) (by omega) (by omega)]
    with c ⟨ρ, sparse, below, above, standing⟩
  have fits : c * F + c + c * (v + 1) * (g + 1) ≤ ρ * (2 * (6 * g + 3) * E + 6) := calc
    _ = c * E := by rw [hE]; ring
    _ ≤ _ := by linarith [Nat.mul_le_mul_right E above, ρ.zero_le]
  refine Regime.absorb_one ?_
  filter_upwards [standing, Regime.large (l := l) (2 * copies + 6 * g + 4)] with s standing large K hK B S _ _ hB hS
  exact standing.hasTables large sparse (by linarith) fits hb (K.bits.finrank_eq.trans_le (by simpa using hK)) hB hS

end MinRankToLPN
