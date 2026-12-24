import QuantumEvenMansour.Dependent.SegmentTies
import QuantumEvenMansour.Dependent.Expansion
import QuantumEvenMansour.TwoSegments

/-! # Two segments with dependent round keys (Section 13.1)

Run the attacker with compressed queries, discard the databases for which the key is bad, and expand what is left. The
resulting states follow the attacker closely and have a small influence, so the hybrid argument applies. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset Equiv Ties
open Fintype (card)
open scoped BigOperators
variable {X Key : Type} [Fintype X] [DecidableEq X] [Fintype Key] [Nonempty Key] {ℓ w t : ℕ} {η : ℝ}

theorem sum_join (b : Bool) (F : Database (Bool × Fin ℓ) X → ℝ) : ∑ I, F I = ∑ own, ∑ other, F (join b own other) :=
  ((joinEquiv b).sum_comp F).symm.trans (Fintype.sum_prod_type _)

theorem expand_join (b : Bool) (g : Database (Bool × Fin ℓ) X → ℝ) (own other : Fin ℓ → Perm X) :
    expand g (join b own other) = expand (fun I => expand (fun I' => g (join b I I')) other) own := by
  simp only [expand, sum_mul]
  rw [sum_join b]
  refine sum_congr rfl fun I _ => sum_congr rfl fun I' _ => ?_
  rw [mul_assoc, Fintype.prod_prod_type, Fintype.prod_bool]
  cases b
  exacts [rfl, congrArg _ (mul_comm _ _)]

variable [AddCommGroup X]

/-- The influence in one segment, averaged over the other. -/
theorem expect_influence_le_risk {R A : Finset (Fin ℓ)} {g : Database (Bool × Fin ℓ) X → ℝ} {x : Point (Fin ℓ) X}
    {U : Finset X} (b : Bool) (k : ℕ → X) (few : Few X t) (spaced : Spaced w R) (hx : x.1 ∈ R)
    (hA : A ∈ (R.erase x.1).powersetCard 2) (hU : #U ≤ 4) (bounded : ∀ I, g I ≠ 0 → Bounded t I) :
    𝔼 other : Fin ℓ → Perm X, influence k (fun own => expand g (join b own other)) x A U ≤
      walkFactor ℓ * 8 ^ ℓ * ∑ I, g I ^ 2 * risk 2 w (OnPath ℓ) k x.2 ∅ fun c => I (b, c) := by
  have both {I I'} (ne : g (join b I I') ≠ 0) : Bounded t I ∧ Bounded t I' :=
    ⟨fun c => by simpa [join] using bounded _ ne (b, c), fun c => by simpa [join] using bounded _ ne (!b, c)⟩
  simp only [expand_join]
  refine (expect_le_expect fun other _ => influence_le_risk k few spaced hx hA hU fun I ne => ?_).trans ?_
  · obtain ⟨I', -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact (both (left_ne_zero_of_mul ne)).1
  rw [← mul_expect, mul_assoc, expect_sum_comm, sum_join b, mul_sum _ _ ((8 : ℝ) ^ ℓ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun I _ => ?_) (Nat.cast_nonneg _)
  have own (I' : Database (Fin ℓ) X) : (fun c => join b I I' (b, c)) = I := by simp [join]
  have other := expand_bounded (g := fun I' => g (join b I I')) few fun I' ne => (both ne).2
  rw [Fintype.card_fin] at other
  simp only [own]
  rw [← expect_mul, ← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right other risk_nonneg

/-- The intervals of `w` consecutive rounds inside a segment. -/
abbrev SegmentInterval (ℓ w : ℕ) : Type := Bool × Fin (ℓ + 1 - w)

/-- The bad keys are those of all these intervals. -/
abbrev SegmentSetting (ℓ : ℕ) [NeZero ℓ] (w : ℕ) (k : Key → Bool → ℕ → X) :=
  Setting w (fun (s : SegmentInterval ℓ w) i => (s.1, Fin.ofNat ℓ (s.2 + i))) fun s K i => k K s.1 (s.2 + i)

variable {ι : Type} [Fintype ι] [NeZero ℓ] {s q : ℕ} {k : Key → Bool → ℕ → X} {R : Finset (Fin ℓ)}
  {good : Key → Database (Bool × Fin ℓ) X → Prop} {h : Database (Bool × Fin ℓ) X → ι → ℝ}

/-- The paths of one segment, laid end to end, inherit the setting. -/
theorem safe_segment (setting : SegmentSetting ℓ w k t η good) (fits : w ≤ ℓ) {I : Database (Bool × Fin ℓ) X}
    (bounded : Bounded t I) (b : Bool) :
    Safe w t η (OnPath ℓ) (unroll (fun c => I (b, c)) ∅) (fun K => unrollKeys ℓ (k K b)) (good · I) := by
  have hw := setting.three_le
  have unlikely (i : ℕ) (_ : 0 < i) (_ : i < ℓ) (v : X) : (unif Key).pr (k · b i = v) ≤ η := by
    obtain ⟨a, j, ha, pos, lt, rfl⟩ : ∃ a j, a < ℓ + 1 - w ∧ 0 < j ∧ j < w ∧ i = a + j :=
      ⟨i - (w - 1), min i (w - 1), by omega⟩
    exact setting.unlikely (b, ⟨a, ha⟩) j pos lt v
  have locate {i : ℕ} (h : OnPath ℓ i) : ∃ (a : ℕ) (c : Fin ℓ), i = index ℓ a c :=
    ⟨i / (ℓ + 1), ⟨i % (ℓ + 1), lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.mod_lt _ ℓ.succ_pos)) h⟩, (Nat.div_add_mod _ _).symm⟩
  refine ⟨setting.one_le, setting.few.sq_le, setting.inv_le, fun i => ?_, fun i e he h => ?_, fun i h h' v => ?_,
    fun i all x => ?_⟩
  · by_cases h : i % (ℓ + 1) = ℓ
    · simp [unroll_closing _ _ h, IsMatching]
    · obtain ⟨a, c, rfl⟩ := locate h
      rw [unroll_index]
      exact bounded _
  · simp [unroll_closing _ _ h] at he
  · obtain ⟨a, c, rfl⟩ := locate h
    have next : (index ℓ a c + 1) % (ℓ + 1) = c + 1 := index_mod (a := a) (c := c + 1) c.2
    simp only [unrollKeys, next]
    exact unlikely _ (by omega) (lt_of_le_of_ne c.2 (next.symm.trans_ne h')) v
  · obtain ⟨a, c, rfl⟩ := locate (i := i) (all 0 setting.pos)
    have shift (i : ℕ) : index ℓ a c + i = index ℓ a (c + i) := add_assoc _ _ _
    have fits : c + w ≤ ℓ := by
      by_contra h
      exact all (ℓ - c) (by omega) (by rw [shift, index_mod] <;> omega)
    refine le_trans (Law.pr_mono _ fun K h => ⟨h.1, long_congr h.2 fun i hi => ?_⟩)
      (setting.rule.few_long I bounded (b, ⟨c, by omega⟩) x)
    have inside : c + i < ℓ := by omega
    simp only [shift, unrollKeys, index_mod inside.le, and_true]
    exact (unroll_index _ _ a ⟨c + i, inside⟩).trans (congrArg (fun c => I (b, c)) (Fin.ext (Nat.mod_eq_of_lt inside).symm))

/-- **Lemma 13.2.** Discarding the bad keys and expanding almost commutes with a query. -/
theorem segments_follow (setting : SegmentSetting ℓ w k t η good) (reach : Reachable s h) (le : s + 2 ≤ t)
    (x : ι → Point (Bool × Fin ℓ) X) {φ : ι → X → ℝ} (hφ : ∀ i y, |φ i y| ≤ 1) :
    𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X,
      sqLen (expandState (keep (good K) (compressedQuery x φ h)) P - query x φ (expandState (keep (good K) h)) P) ≤
      224 * 8 ^ (2 * ℓ) * η := by
  refine (expect_le_expect fun K _ => expandState_query (setting.few.mono le) (reachable_keep (good K) reach).bounded
    (reachable_keep (good K) (reachable_compressedQuery x hφ reach)).bounded x hφ).trans ?_
  rw [← mul_expect, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (setting.expect_errors_le reach (by omega) x hφ) (by positivity)).trans_eq (by ring)

/-- The constant in `segments_influence`. There are six ways to choose the two other swap rounds. -/
def influenceFactor (ℓ : ℕ) : ℕ := 6 * walkFactor ℓ * 8 ^ ℓ * riskFactor 2 ℓ

/-- **Proposition 12.4 (a)** for two segments. Once the bad keys are discarded, the influence is O(η). -/
theorem segments_influence (setting : SegmentSetting ℓ w k t η good) (spaced : Spaced w R) (reach : Reachable t h) (i : ι)
    (x : Point (Bool × Fin ℓ) X) :
    InfluenceAtMost k R 2 (fun K P => expandState (keep (good K) h) P i) x (influenceFactor ℓ * η * sqLen (h · i)) := by
  have := setting.nonneg
  refine ⟨by positivity, fun hx U hU => ?_⟩
  obtain rfl | nonempty := U.eq_empty_or_nonempty
  · simp [influence]
  refine (sum_le_card_nsmul _ _ (walkFactor ℓ * 8 ^ ℓ * (sqLen (h · i) * (riskFactor 2 ℓ * η / card X)) : ℝ)
    fun A hA => ?_).trans ?_
  -- For each key the influence is bounded by the risk of a tie, and for each database the mean risk is O(η / N).
  · refine (expect_le_expect fun K _ => expect_influence_le_risk (x := (x.1.2, x.2)) x.1.1 _ setting.few spaced hx hA hU
      ((reachable_keep (good K) reach).bounded i)).trans ?_
    simp only [← mul_expect, keep_apply]
    exact mul_le_mul_of_nonneg_left (draw_key_last fun I ne =>
      expect_risk_le 2 _ setting.pos (safe_segment setting spaced.fits (reach.bounded i I ne) _)) (by positivity)
  · rw [card_powersetCard, card_erase_of_mem hx, spaced.five, show Nat.choose (5 - 1) 2 = 6 from rfl, nsmul_eq_mul]
    calc _ = 1 / (card X : ℝ) * (influenceFactor ℓ * η * sqLen (h · i)) := by rw [influenceFactor]; push_cast; ring
      _ ≤ _ := by gcongr; exact Nat.one_le_cast.2 nonempty.card_pos

/-- The states W† Good_K h of the paper, where `h` runs over the states of compressed oracle experiments. -/
def segmentsApproximation (setting : SegmentSetting ℓ w k (2 * q) η good) (spaced : Spaced w R) :
    Approximation k R 2 q √(224 * 8 ^ (2 * ℓ) * η) (influenceFactor ℓ * η) where
  Mem t ι _ f := ∃ h, Reachable (2 * t) h ∧ f = fun K => expandState (keep (good K) h)
  start t ι _ v hv := ⟨_, .start _ v hv, by funext K P; rw [keep_start (setting.rule.empty K), expandState_start]⟩
  map := by
    rintro t ι κ _ _ f M hM ⟨h, reach, rfl⟩
    exact ⟨_, reachable_control (M := fun _ => M) (fun _ => hM) reach, by funext K P; rw [keep_control, expandState_control]⟩
  query := by
    rintro t ι _ f x φ lt hφ ⟨h, reach, rfl⟩
    exact ⟨_, ⟨_, reachable_compressedQuery x hφ reach, rfl⟩,
      Real.sqrt_le_sqrt (segments_follow setting reach (by omega) x hφ)⟩
  influence := by
    rintro t ι _ f x lt ⟨h, reach, rfl⟩
    refine ⟨_, ?_, fun i => segments_influence setting spaced (reach.mono (by omega)) i (x i)⟩
    rw [← mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) setting.nonneg) (sum_comm.trans_le reach.sum_sqLen_le)

/-- The error of one query to two segments, in units of √η. -/
def segmentsCost (ℓ : ℕ) : ℝ := 2 * √(224 * 8 ^ (2 * ℓ)) + 5 * √(influenceFactor ℓ)

/-- With five well-spaced swap rounds and a rule for the bad keys, each query costs O(√η). -/
theorem segments_secure (setting : SegmentSetting ℓ w k (2 * q) η good) (spaced : Spaced w R) :
    TwoSegmentsSecure k ℓ q (segmentsCost ℓ * q * √η) := by
  refine ((segmentsApproximation setting spaced).secure spaced.five (Real.sqrt_nonneg _)).weaken (le_of_eq ?_)
  rw [Real.sqrt_mul' _ setting.nonneg, Real.sqrt_mul' _ setting.nonneg, segmentsCost]
  ring

end QuantumEvenMansour.Dependent
