import TwoSource.BiasedChoice

/-!
# Splitting the probability space (Lemma 12.3)

Tampered copies of a source need not have any entropy, and may sometimes be equal. All but a sliver of the space splits
into few pieces on which each copy is either constant or a source, and any two are always or never equal.
-/

noncomputable section

namespace TwoSource

variable {Ω J α γ ζ : Type} {μ : Law Ω} {X : J → Ω → α} {L N : ℕ} {R : Ω → Prop}

/-- Each variable is constant or has min-entropy `L`, and any two are equal with probability 0 or 1. -/
structure Regular (μ : Law Ω) (X : J → Ω → α) (L : ℕ) : Prop where
  constant_or_source : ∀ j, (∃ x, ∀ ω ∈ μ.support, X j ω = x) ∨ μ.IsSource (X j) L
  always_or_never : ∀ {j j'}, ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, X j ω = X j' ω → X j ω' = X j' ω'

/-- While some variable has a likely value, fix it to that value. The set `S` holds the variables not yet fixed. -/
theorem exists_constant_or_source (X : J → Ω → α) (L : ℕ) (S : Finset J) (pos : 0 < μ.pr R)
    (fixed : ∀ j ∉ S, ∃ x, ∀ ω, R ω → X j ω = x) :
    ∃ G : Ω → Prop, (∀ ω, G ω → R ω) ∧ μ.pr R * 2⁻¹ ^ (S.card * L) ≤ μ.pr G ∧
      ∀ j, (∃ x, ∀ ω, G ω → X j ω = x) ∨ (μ.cond G).IsSource (X j) L := by
  classical
  induction S using Finset.strongInduction generalizing R with | _ S ih
  by_cases done : ∀ j ∈ S, (μ.cond R).IsSource (X j) L
  · exact ⟨R, fun _ h => h, mul_le_of_le_one_right pos.le (pow_le_one₀ (by norm_num) (by norm_num)),
      fun j => (em' (j ∈ S)).imp (fixed j) (done j)⟩
  simp only [Law.IsSource, not_forall, not_le] at done
  obtain ⟨j, hj, x, heavy⟩ := done
  have likely : μ.pr R * 2⁻¹ ^ L ≤ μ.pr fun ω => R ω ∧ X j ω = x :=
    (mul_le_mul_of_nonneg_left heavy.le pos.le).trans_eq (μ.pr_mul_pr_cond _ _)
  obtain ⟨G, sub, large, regular⟩ := ih (S.erase j) (Finset.erase_ssubset hj)
    (lt_of_lt_of_le (by positivity) likely) fun j' hj' => by
      by_cases e : j' = j
      · exact ⟨x, fun ω h => e ▸ h.2⟩
      · exact (fixed j' fun h => hj' (Finset.mem_erase.2 ⟨e, h⟩)).imp fun x' hx' ω h => hx' ω h.1
  refine ⟨G, fun ω h => (sub ω h).1, le_trans ?_ large, regular⟩
  rw [← Finset.card_erase_add_one hj, add_mul, one_mul, add_comm, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right likely (by positivity)

/-- The pigeonhole principle. -/
theorem exists_likely_value {P : Type} [Fintype P] [Nonempty P] {a : ℕ} (card : Fintype.card P ≤ 2 ^ a)
    (μ : Law Ω) (R : Ω → Prop) (V : Ω → P) : ∃ p, μ.pr R * 2⁻¹ ^ a ≤ μ.pr fun ω => V ω = p ∧ R ω := by
  obtain ⟨p, hp⟩ := (unif P).exists_ex_le fun p => μ.pr fun ω => V ω = p ∧ R ω
  rw [ex_unif, ← μ.pr_eq_sum_fiber, div_eq_mul_inv] at hp
  refine ⟨p, le_trans (mul_le_mul_of_nonneg_left ?_ (μ.pr_nonneg R)) hp⟩
  rw [inv_pow]
  exact inv_anti₀ (Nat.cast_pos.2 Fintype.card_pos) (by exact_mod_cast card)

/-- Every event contains a regular piece that is not much less likely. First fix which of the variables are equal, and
then fix the variables that lack entropy. -/
theorem exists_regular_piece {t : ℕ} (X : Fin t → Ω → α) (L : ℕ) (pos : 0 < μ.pr R) :
    ∃ G : Ω → Prop, (∀ ω, G ω → R ω) ∧ μ.pr R * 2⁻¹ ^ (t * (t + L)) ≤ μ.pr G ∧ Regular (μ.cond G) X L := by
  classical
  obtain ⟨equal, likely⟩ := exists_likely_value (a := t * t) (by simp [pow_mul]) μ R
    fun ω (j j' : Fin t) => decide (X j ω = X j' ω)
  have pos' := lt_of_lt_of_le (by positivity) likely
  obtain ⟨G, sub, large, regular⟩ := exists_constant_or_source X L Finset.univ pos' (by simp)
  have inG {ω} (h : ω ∈ (μ.cond G).support) : G ω :=
    ((Law.mem_support_cond (lt_of_lt_of_le (by positivity) large)).1 h).2
  refine ⟨G, fun ω h => (sub ω h).2, le_trans ?_ large,
    fun j => (regular j).imp_left (.imp fun x hx ω h => hx ω (inG h)), fun {j j'} ω h ω' h' e => ?_⟩
  · rw [mul_add, pow_add, ← mul_assoc, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right likely (by positivity)
  · exact (decide_eq_decide.1 (congrFun₂ ((sub ω (inG h)).1.trans (sub ω' (inG h')).1.symm) j j')).1 e

/-- The event `R` is the disjoint union of the pieces `G l` and the event `rest`. -/
def IsPartition (R : Ω → Prop) (G : Fin N → Ω → Prop) (rest : Ω → Prop) : Prop :=
  ∀ ω, indicator R ω = ∑ l, indicator (G l) ω + indicator rest ω

/-- **Lemma 12.3.** Remove regular pieces one at a time, until what is left has probability at most `2⁻ᵛ`. -/
theorem exists_partition (μ : Law Ω) {t ν a : ℕ} (X : Fin t → Ω → α) (L : ℕ) (ha : ν + t * (t + L) ≤ a) :
    ∃ N ≤ 2 ^ a, ∃ (G : Fin N → Ω → Prop) (rest : Ω → Prop), IsPartition (fun _ => True) G rest ∧
      μ.pr rest ≤ 2⁻¹ ^ ν ∧ ∀ l, 2⁻¹ ^ a ≤ μ.pr (G l) ∧ Regular (μ.cond (G l)) X L := by
  suffices ∀ (K : ℕ) (R : Ω → Prop), μ.pr R ≤ K * 2⁻¹ ^ a → ∃ N ≤ K, ∃ (G : Fin N → Ω → Prop) (rest : Ω → Prop),
      IsPartition R G rest ∧ μ.pr rest ≤ 2⁻¹ ^ ν ∧ ∀ l, 2⁻¹ ^ a ≤ μ.pr (G l) ∧ Regular (μ.cond (G l)) X L from
    this (2 ^ a) _ (by simp [Law.pr_true])
  intro K
  induction K with
  | zero => exact fun R h => ⟨0, le_rfl, Fin.elim0, R, by simp [IsPartition], h.trans (by simp), fun l => l.elim0⟩
  | succ K ih =>
    intro R h
    rcases le_total (μ.pr R) (2⁻¹ ^ ν) with small | likely
    · exact ⟨0, by omega, Fin.elim0, R, by simp [IsPartition], small, fun l => l.elim0⟩
    obtain ⟨G₀, sub, large, regular⟩ := exists_regular_piece X L (lt_of_lt_of_le (by positivity) likely)
    replace large : 2⁻¹ ^ a ≤ μ.pr G₀ :=
      (half_pow_le ha).trans ((pow_add ..).trans_le ((mul_le_mul_of_nonneg_right likely (by positivity)).trans large))
    have split (ω : Ω) : indicator R ω = indicator G₀ ω + indicator (fun ω => R ω ∧ ¬G₀ ω) ω := by
      by_cases hG : G₀ ω
      · simp [indicator, hG, sub ω hG]
      · by_cases hR : R ω <;> simp [indicator, hG, hR]
    have total := μ.ex_congr split
    rw [Law.ex_add, ex_indicator, ex_indicator, ex_indicator] at total
    obtain ⟨N, hN, G, rest, partition, small, pieces⟩ := ih (fun ω => R ω ∧ ¬G₀ ω) (by push_cast at h; linarith)
    refine ⟨N + 1, by omega, Fin.cons G₀ G, rest, fun ω => ?_, small, Fin.cases ⟨large, regular⟩ pieces⟩
    simp [Fin.sum_univ_succ, split ω, partition ω, add_assoc]

/-- An output that is almost uniform on each piece is almost uniform. -/
theorem IsPartition.uniformGiven [Finite γ] [Nonempty γ] {G : Fin N → Ω → Prop} {rest : Ω → Prop}
    (partition : IsPartition (fun _ => True) G rest) {A : Ω → γ} {Z : Ω → ζ} {ε : ℝ} (nonneg : 0 ≤ ε)
    (h : ∀ l, (μ.cond (G l)).UniformGiven A Z ε) : μ.UniformGiven A Z (ε + μ.pr rest) := by
  have total (φ : Ω → ℝ) : μ.ex φ = ∑ l, μ.pr (G l) * (μ.cond (G l)).ex φ + μ.pr rest * (μ.cond rest).ex φ := by
    simp only [← ex_indicator_mul, ← Law.ex_sum, ← Law.ex_add]
    exact μ.ex_congr fun ω => by rw [← Finset.sum_mul, ← add_mul, ← partition ω]; simp [indicator]
  have one := total fun _ => 1
  simp only [Law.ex_const, mul_one] at one
  refine Law.uniformGiven_iff.2 fun T => (total _).trans_le (add_le_add ?_ ?_)
  · calc _ ≤ ∑ l, μ.pr (G l) * ε :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (Law.uniformGiven_iff.1 (h l) T) (μ.pr_nonneg _)
      _ ≤ ε := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left nonneg (by linarith [μ.pr_nonneg rest])
  · exact mul_le_of_le_one_right (μ.pr_nonneg _) (Law.ex_le_const _ fun _ => testFunction_le_one _ _)

end TwoSource
