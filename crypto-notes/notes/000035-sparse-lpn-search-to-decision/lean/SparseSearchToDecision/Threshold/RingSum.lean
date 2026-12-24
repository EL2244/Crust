import SparseSearchToDecision.Parameters.Polynomial
import SparseSearchToDecision.Threshold.Rings
import SparseSearchToDecision.Tightness.Distinguisher

/-!
# The distinguisher that adds the labels of a ring (Remark 9.6)

Just below the exponent `t / 2`, a long ring is the smallest cover often enough that this distinguisher meets the
hypothesis of the reductions.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset Function

variable {W : Type} {n m k t u : ℕ} {I : Finset (Fin k)} {e₀ : Fin k}

section Distinguisher
variable [Fintype W] [Coded W] {r : W × Fin k → W × Fin k}

open Classical in
/-- The first ring in the hypergraph, if there is one. -/
def firstRing (r : W × Fin k → W × Fin k) (G : Tuples n m k) : Option (W → Fin m) :=
  (allOf (W → Fin m)).find? fun c =>
    (∀ w w', c w = c w' → w = w') ∧ ∀ p q : W × Fin k, G (c p.1) p.2 = G (c q.1) q.2 ↔ r p = r q

/-- The sum of the labels of the first ring, or 0 if there is none. -/
def addRing (r : W × Fin k → W × Fin k) (seen : Samples n m k) : F2 :=
  (firstRing r seen.1).elim 0 fun c => ∑ w, seen.2 (c w)

theorem firstRing_eq_none {G : Tuples n m k} (found : firstRing r G = none) : ¬HasRing r G := fun ⟨c, inj, ring⟩ => by
  classical
  have fails := List.find?_eq_none.1 found c (mem_allOf c)
  rw [decide_eq_true_eq] at fails
  exact fails ⟨fun _ _ h => inj h, ring⟩

theorem firstRing_eq_some {G : Tuples n m k} {c : W → Fin m} (found : firstRing r G = some c) :
    Injective c ∧ Follows r (G ∘ c) := by
  classical
  have passes := List.find?_some found
  rw [decide_eq_true_eq] at passes
  exact ⟨fun _ _ h => passes.1 _ _ h, passes.2⟩

theorem polySize_addRing (r : W × Fin k → W × Fin k) {m : ℕ → ℕ} (few : Shared.PolyBounded m) :
    PolySize fun n (seen : Samples n (m n) k) => addRing r seen := by
  have fast : Efficient fun (p : ℕ × ℕ) (seen : Samples p.1 p.2 k) => addRing r seen := by
    have choices : Listed enc fun p : ℕ × ℕ => W → Fin p.2 := .piConst W (.fin PTime.self.snd)
    unfold addRing firstRing
    efficient
  exact .of_advice m (pbound_of_polyBounded few).size_enc_nat fun e hn hm =>
    ⟨fast.call (n := fun p : Σ n, Samples n (m n) k => (p.1, m p.1)) (x := fun p => p.2) (by ptime) .var,
      by ptime, by ptime⟩

theorem ex_bitSign_sum (μ : Fin m → Law F2) {c : W → Fin m} (inj : Injective c) :
    ((Law.pi μ).ex fun y => bitSign (∑ w, y (c w))) = ∏ w, meanSign (μ (c w)) := by
  simp only [meanSign, ← Law.ex_pi_prod, ← Law.pi_map_comp μ inj, Law.ex_map, ← Cube.chi_eq_bitSign_sum, Cube.chi]

end Distinguisher

/-! ## Its advantage -/

section Advantage
variable [NeZero u]

/-- On a hypergraph with a ring, the sum of its labels has bias `θ ^ (2 u)`. -/
theorem advantageAt_addRing {P : Predicate k} {θ : ℝ} (parity : ActsAsParity P I θ) (G : Tuples n m k) :
    advantageAt P (deterministic (addRing (source (u := u) I e₀))) G =
      -(θ ^ (2 * u) / 2) * ind (HasRing (source (u := u) I e₀) G) := by
  have signs : ((unif (Str n)).ex fun x => (Law.pi fun i => P (x ∘ G i)).ex fun y =>
      bitSign (addRing (source (u := u) I e₀) (G, y))) -
        ((unif (Str m)).ex fun y => bitSign (addRing (source (u := u) I e₀) (G, y))) =
      θ ^ (2 * u) * ind (HasRing (source (u := u) I e₀) G) := by
    simp only [addRing]
    cases found : firstRing (source (u := u) I e₀) G with
    | none => simp [firstRing_eq_none found]
    | some c =>
      obtain ⟨inj, ring⟩ := firstRing_eq_some found
      have planted := parity.ex_prod (A := G ∘ c) (fun w e e' same => (ring.eq_iff.1 same).1)
        (fun w w' other e outside e' same => by
          obtain ⟨rfl, rfl | ⟨mem, -⟩⟩ := ring.eq_iff.1 same
          exacts [other rfl, outside mem]) univ
      simp only [Finset.prod_mul_distrib, ring.prod_chi, mul_one] at planted
      rw [ind_pos ⟨c, inj, ring⟩, unif_fun (Fin m)]
      simp only [Option.elim_some, ex_bitSign_sum _ inj, meanSign_unif]
      simpa [mul_comm u, NeZero.ne u] using planted
  have planted := meanSign_eq (((unif (Str n)).bind fun x => (Law.pi fun i => P (x ∘ G i)).bind fun y =>
    deterministic (addRing (source (u := u) I e₀)) (G, y)))
  have uniform := meanSign_eq ((unif (Str m)).bind fun y => deterministic (addRing (source (u := u) I e₀)) (G, y))
  rw [advantageAt]
  linarith [(congrArg₂ (· - ·) planted uniform).symm.trans signs]

/-- The distinguisher keeps this advantage when it rejects all smaller covers. -/
theorem le_advantage_addRing [NeZero n] {P : Predicate k} {θ : ℝ} (parity : ActsAsParity P I θ) (mem : e₀ ∈ I)
    (two : 2 ≤ #I) (large : 2 * (2 * u * k) ^ 2 ≤ n) (sparse : m * closedBound k #I n (2 * k * (2 * u)) ≤ 1 / 4) :
    θ ^ (2 * u) / 2 * (((m / (2 * u) : ℕ) : ℝ) ^ (2 * u) * (1 / 4 * (1 / n ^ (u * #I)))) ≤
      labelAdvantage (distinctTuples n m k) P
        (rejectCovers #I (2 * u - 2) (deterministic (addRing (source (u := u) I e₀)))) := by
  have bias : 0 ≤ θ ^ (2 * u) / 2 := div_nonneg (Even.pow_nonneg (even_two_mul u) θ) zero_le_two
  have pointwise (G : Tuples n m k) :
      advantageAt P (rejectCovers #I (2 * u - 2) (deterministic (addRing (source (u := u) I e₀)))) G =
        -(θ ^ (2 * u) / 2) * ind (GirthAbove #I (2 * u - 1) G ∧ HasRing (source (u := u) I e₀) G) := by
    rw [advantageAt_rejectCovers, advantageAt_addRing parity, show 2 * u - 2 + 1 = 2 * u - 1 by
      have := NeZero.pos u; omega]
    by_cases h : GirthAbove #I (2 * u - 1) G <;> simp [h]
  simp only [labelAdvantage_eq_abs_ex, pointwise, Law.ex_const_mul, ex_ind]
  rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg bias (Law.pr_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (le_pr_hasRing mem two large sparse) bias

end Advantage

/-! ## Just below the exponent `t / 2`, this distinguisher is not weak -/

variable {θ σ β : ℝ}

theorem eventually_inRange (C : ℕ) {L : ℕ} (L_pos : 0 < L) (β_pos : 0 < β) (lt_one : β < 1) (pos : 0 < σ)
    (below : σ < t / 2) : ∀ᶠ n in atTop, InRange C t n (power n σ) (polynomialBase β n) L := by
  have base : ∀ᶠ n in atTop, 2 ≤ polynomialBase β n ∧ polynomialBase β n ≤ n := by growth
  have some : ∀ᶠ n in atTop, 0 < power n σ := by growth
  have sparse : ∀ᶠ n in atTop, C * L ^ (t + 2) * power n σ ^ 2 ≤ n ^ t := by growth
  filter_upwards [eventually_ge_atTop C, base, some, sparse] with n large ⟨two_le_b, b_le⟩ some sparse
  exact ⟨large, some, L_pos, two_le_b, b_le, sparse⟩

/-- A ring of `u` pairs occurs with probability above `n ^ (-u β / 2)`, and the threshold is about `n ^ (σ - u β)`. -/
theorem exists_not_weak (θ_pos : 0 < θ) (two : 2 ≤ #I) (β_pos : 0 < β) (lt_one : β < 1) (close : σ = #I / 2 - β / 8) :
    ∃ L > 0, ∃ c : ℕ, ∀ᶠ n in atTop, ∀ [NeZero n], ∃ D : Samples n (power n σ) k → F2, HasCirc D (n ^ c) ∧
      ∀ P θ', ActsAsParity P I θ' → θ ≤ |θ'| → ¬Weak .distinct P #I (polynomialBase β n) L (deterministic D) := by
  obtain ⟨e₀, mem⟩ := card_pos.1 (zero_lt_two.trans_le two)
  have σ_pos : 0 < σ := by linarith [show (2 : ℝ) ≤ #I from mod_cast two]
  obtain ⟨u, long⟩ := exists_nat_gt (2 * (σ + β) / β)
  rw [div_lt_iff₀ β_pos] at long
  have two_lt : 2 < u := Nat.cast_lt (α := ℝ).1 (lt_of_mul_lt_mul_right (by push_cast; linarith) β_pos.le)
  have : NeZero u := ⟨by omega⟩
  obtain ⟨size, polynomial, circuits⟩ := polySize_addRing (source (u := u) I e₀) (polyBounded_power σ_pos.le)
  obtain ⟨c, bounded⟩ := Shared.polyBounded_iff_eventually.1 polynomial
  obtain ⟨C, sparse⟩ := (eventually_closedBound_le k #I (ε := 1 / 4) (by norm_num)).exists
  have blocks : ∀ᶠ n : ℕ in atTop, (2 * u) * ((n : ℝ) ^ (σ - β / 8) + 1) ≤ power n σ := by growth
  have gap (x y bias : ℝ) (lt : x < y) (pos : 0 < bias) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ x ≤ bias * (n : ℝ) ^ y := by
    growth
  refine ⟨2 * u - 2, by omega, c, ?_⟩
  filter_upwards [bounded, eventually_inRange (t := #I) C (L := 2 * u) (by omega) β_pos lt_one σ_pos (by linarith),
    blocks, gap (σ - (u - 1) * β) (-(u * β / 2)) (θ ^ (2 * u) / 8) (by linarith) (by positivity),
    eventually_ge_atTop (2 * (2 * u * k) ^ 2)] with n bounded inRange blocks gap large _
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have block : (n : ℝ) ^ (σ - β / 8) ≤ (power n σ / (2 * u) : ℕ) := by
    have division : (power n σ : ℝ) < 2 * u * ((power n σ / (2 * u) : ℕ) + 1) :=
      mod_cast Nat.lt_mul_div_succ _ (by omega)
    linarith [lt_of_mul_lt_mul_left (blocks.trans_lt division) (by positivity)]
  have rare : power n σ * closedBound k #I n (2 * k * (2 * u)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega)))
      (closedBound_nonneg ..)).trans (sparse _ _ _ _ inRange)
  refine ⟨_, (circuits n).mono bounded, fun P θ' parity le =>
    not_lt.2 (le_trans ?_ (le_advantage_addRing parity mem two large rare))⟩
  have bias : θ ^ (2 * u) ≤ θ' ^ (2 * u) := (pow_le_pow_left₀ θ_pos.le le _).trans_eq ((even_two_mul u).pow_abs θ')
  calc power n σ * (polynomialBase β n : ℝ) ^ (-((2 * u - 2 : ℕ) : ℝ) / 2)
      ≤ (n : ℝ) ^ σ * (n : ℝ) ^ (-((u - 1) * β)) := by
        refine mul_le_mul (power_le n σ) (polynomialBase_rpow_le (NeZero.pos n) (le_of_eq ?_)) (by positivity)
          (by positivity)
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
    _ ≤ θ ^ (2 * u) / 8 * (n : ℝ) ^ (-(u * β / 2)) := by rwa [← Real.rpow_add pos, ← sub_eq_add_neg]
    _ = θ ^ (2 * u) / 2 * (((n : ℝ) ^ (σ - β / 8)) ^ (2 * u) * (1 / 4 * (1 / n ^ (u * #I)))) := by
        rw [← Real.rpow_mul_natCast pos.le, ← Real.rpow_natCast _ (u * #I),
          show -(u * β / 2) = (σ - β / 8) * (2 * u : ℕ) - (u * #I : ℕ) by rw [close]; push_cast; ring,
          Real.rpow_sub pos]
        ring
    _ ≤ _ := by gcongr; exact (pow_pos θ_pos _).le.trans bias |> (div_nonneg · zero_le_two)

end SparseSearchToDecision
