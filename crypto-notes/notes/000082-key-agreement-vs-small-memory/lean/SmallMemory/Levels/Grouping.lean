import SmallMemory.Levels.Paths

/-!
# From given rows to all sets of rows (the first two steps of Section 8.1)

A path that touches more than `s` rows has touched exactly `s + 1` at some moment. So an interval is sparse if, for each set of `s + 1`
rows and each basis state of Eve's memory, the amplitude of touching that set is small enough to be summed over all of these.
-/

noncomputable section
namespace SmallMemory
open Matrix Finset Shared.Quantum
variable {X Y Work Row : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Work] [DecidableEq Work] [DecidableEq Row]

namespace Program
variable (P : Program X Y Work)

/-- **(6.2).** A query is a sum, with one term for each row and one for all other inputs. -/
theorem step_splits (L : Layout X Y Row) (J : X → Option Y) (f : Row → Y) (i : ℕ) :
    ∃ (Q₀ : P.Operator) (D : Row → P.Operator), ∀ B, P.step (L.oracle J f B) i = Q₀ + ∑ ρ ∈ B, D ρ := by
  refine ⟨P.step (L.oracle J f ∅) i, fun ρ => P.step (L.oracle J f {ρ}) i - P.step (L.oracle J f ∅) i, fun B => funext fun e => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, step, ← sub_mul, ← sum_mul, ← add_mul]
  congr 1
  ext r w
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, query, of_apply, Layout.oracle]
  have (c : Prop) [Decidable c] (y : Y) (g : Y → ℂ) : (if c then some y else none).elim 0 g = if c then g y else 0 := by
    split_ifs <;> rfl
  rcases L.lower w.1.1 <;> rcases L.row w.1.1 <;> simp [this]

/-- **Grouping the paths** by the moment at which they reach `s + 1` rows. -/
theorem gain_sub_truncate_le [Fintype Row] (L : Layout X Y Row) (J : X → Option Y) (f : Row → Y) (s a q : ℕ) :
    gain (P.paths L J f a q univ - truncate s (P.paths L J f a q)) ≤
      2 * ∑ p ∈ range (q + 1) ×ˢ powersetCard (s + 1) univ, gain (touching (P.paths L J f a p.1) p.2) := by
  let U := P.paths L J f a
  let reached (q : ℕ) := ∑ A ∈ powersetCard (s + 1) univ, gain (touching (U q) A)
  have nonneg (q) : 0 ≤ reached q := sum_nonneg fun _ _ => apply_nonneg gain _
  suffices gain (U q univ - truncate s (U q)) ≤ 2 * ∑ i ∈ range q, reached i + reached q by
    rw [sum_product, sum_range_succ]
    linarith [nonneg q]
  induction q with
  | zero =>
    have : truncate s (U 0) = U 0 univ := (sum_eq_single_of_mem ∅ (by simp) fun A _ h =>
      touching_eq_zero (nonempty_iff_ne_empty.2 h).choose_spec fun _ => rfl).trans touching_empty
    simpa [this] using nonneg 0
  | succ q ih =>
    let Q (B) := P.step (L.oracle J f B) (a + q)
    have during (B) : During a (a + q) (U q B) := P.during_run _ a q
    have old : gain (Q univ * (U q univ - truncate s (U q))) ≤ _ := P.gain_step_mul_le _ ((during _).sub (.truncate during s))
    have new : gain (Q univ * truncate s (U q) - truncate s (U (q + 1))) ≤ reached (q + 1) + reached q := by
      rw [show U (q + 1) = fun B => Q B * U q B from rfl, truncate_mul (P.step_splits L J f _), ← sum_add_distrib]
      exact (le_sum_of_subadditive gain (map_zero gain).le (map_add_le_add gain) _ _).trans (sum_le_sum fun A _ =>
        (map_sub_le_add gain _ _).trans (add_le_add le_rfl (P.gain_step_mul_le _ (.touching during A))))
    have := (map_add_le_add gain _ _).trans (add_le_add old new)
    rw [mul_sub, sub_add_sub_cancel] at this
    rw [sum_range_succ]
    exact this.trans (by linarith)

/-- A path touches no more rows than it has queries. -/
theorem touching_paths_eq_zero (L : Layout X Y Row) (J : X → Option Y) (f : Row → Y) (a : ℕ) {q : ℕ} {A : Finset Row}
    (h : q < #A) : touching (P.paths L J f a q) A = 0 := by
  induction q generalizing A with
  | zero => exact touching_eq_zero (card_pos.1 h).choose_spec fun _ => rfl
  | succ q ih =>
    obtain ⟨Q₀, D, splits⟩ := P.step_splits L J f (a + q)
    rw [show P.paths L J f a (q + 1) = fun B => (Q₀ + ∑ ρ ∈ B, D ρ) * P.paths L J f a q B from funext fun B => splits B ▸ rfl,
      touching_mul, ih (by omega), mul_zero, zero_add]
    exact sum_eq_zero fun ρ hρ => by rw [ih (by rw [card_erase_of_mem hρ]; omega), mul_zero]

/-- **(6.4).** An interval of at most `s` queries is sparse. -/
theorem sparse_of_le [Fintype Row] (level : Law (Layout X Y Row)) {s q : ℕ} {ε : ℝ} (ε0 : 0 ≤ ε) (a : ℕ) (h : q ≤ s) :
    P.Sparse level s ε a q := fun J f => by
  refine (level.pr_eq_zero fun L ⟨β, large⟩ => not_le.2 large ((P.gain_sub_truncate_le ..).trans ?_)).trans_le ε0
  rwa [sum_eq_zero fun p hp => ?_, mul_zero]
  rw [P.touching_paths_eq_zero _ _ _ _ (by simp [mem_powersetCard] at hp; omega), map_zero]

variable {P} in
theorem Sparse.mono [Fintype Row] {level : Law (Layout X Y Row)} {s a q : ℕ} {ε ε' : ℝ} (h : P.Sparse level s ε a q)
    (le : ε ≤ ε') : P.Sparse level s ε' a q := fun J f =>
  (level.pr_mono fun _ => Exists.imp fun _ => le.trans_lt).trans ((h J f).trans le)

/-- What follows the first `a` queries depends on only `S` qubits of what went before. -/
def Remembers (a : ℕ) (S : ℝ) : Prop :=
  ∃ states : Finset ((X × Y) × Work), #states ≤ (2 : ℝ) ^ S ∧ ∀ w ∉ states, ∀ O q e, P.run O a (q + 1) e *ᵥ ket w = 0

theorem remembers_memory (a : ℕ) {S : ℝ} (h : Fintype.card ((X × Y) × Work) ≤ (2 : ℝ) ^ S) : P.Remembers a S :=
  ⟨univ, h, fun w hw => (hw (mem_univ w)).elim⟩

theorem remembers_nothing : P.Remembers 0 0 :=
  ⟨{P.start}, by simp, fun _ hw O => P.run_mulVec_ket_eq_zero O (by simpa using hw)⟩

variable {P}

/-- **From one vector to the operator norm.** If `ζ` bounds the chance of touching `A` from each basis state and with each filling, then
the largest squared norm of `U[A]`, over all `β`, has a mean of at most `2 ^ #A · 2 ^ S · ζ`. For `U[A]` depends only on the bits in `A`. -/
theorem Remembers.ex_max_gain_sq_le {level : Law (Layout X Y Row)} {a q : ℕ} {S ζ : ℝ} (memory : P.Remembers a S) (ζ0 : 0 ≤ ζ)
    {J : X → Option Y} {A : Finset Row} (hA : A.Nonempty)
    (rare : ∀ f w, (level.ex fun L => weight (touching (P.paths L J f a q) A) (ket w)) ≤ ζ) (f : Row → Bool → Y) :
    ∃ largest : Layout X Y Row → ℝ, level.ex largest ≤ 2 ^ #A * (2 ^ S * ζ) ∧
      ∀ L (β : Row → Bool), gain (touching (P.paths L J (fun ρ => f ρ (β ρ)) a q) A) ^ 2 ≤ largest L := by
  obtain ⟨states, card, forgets⟩ := memory
  have columns (L : Layout X Y Row) (g : Row → Y) :
      gain (touching (P.paths L J g a q) A) ^ 2 ≤ ∑ w ∈ states, weight (touching (P.paths L J g a q) A) (ket w) := by
    refine (gain_sq_le_sum_weight _).trans (sum_subset (subset_univ states) fun w _ hw => ?_).ge
    rcases q with _ | q
    · simp [P.touching_paths_eq_zero L J g a hA.card_pos, weight, -mulVec_ket]
    · simp only [weight, touching, Finset.sum_apply, Pi.smul_apply, sum_mulVec, smul_mulVec, paths, forgets w hw, smul_zero,
        sum_const_zero, normSq_zero, Law.ex_const]
  obtain ⟨fill, hfill⟩ : ∃ fill : Finset Row → Row → Y, ∀ Γ ρ, fill Γ ρ = f ρ (ρ ∈ Γ) := ⟨_, fun _ _ => rfl⟩
  refine ⟨fun L => ∑ Γ ∈ A.powerset, gain (touching (P.paths L J (fill Γ) a q) A) ^ 2, ?_, fun L β => ?_⟩
  · have one (g) : (level.ex fun L => gain (touching (P.paths L J g a q) A) ^ 2) ≤ 2 ^ S * ζ :=
      calc _ ≤ _ := level.ex_mono (columns · g)
        _ ≤ ∑ _w ∈ states, ζ := (level.ex_sum _ _).trans_le (sum_le_sum fun w _ => rare g w)
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right card ζ0
    rw [Law.ex_sum]
    exact (sum_le_sum fun Γ _ => one (fill Γ)).trans (by simp)
  · obtain ⟨Γ, hΓ, same⟩ : ∃ Γ ∈ A.powerset, ∀ ρ ∈ A, f ρ (β ρ) = fill Γ ρ :=
      ⟨A.filter (β ·), mem_powerset.2 (filter_subset _ _), fun ρ hρ => by simp [hfill, hρ]⟩
    rw [P.touching_paths_congr L J a q same]
    exact single_le_sum (f := fun Γ => gain (touching (P.paths L J (fill Γ) a q) A) ^ 2) (fun _ _ => sq_nonneg _) hΓ

/-- **(8.3) and Markov's inequality.** `ζ` bounds the chance of touching one set of rows from one basis state. -/
theorem sparse_of_ex_weight_le [Fintype Row] {level : Law (Layout X Y Row)} {s a q : ℕ} {S ζ ε : ℝ} (memory : P.Remembers a S)
    (ε0 : 0 < ε) (ζ0 : 0 ≤ ζ)
    (rare : ∀ q' ≤ q, ∀ J f A w, #A = s + 1 → (level.ex fun L => weight (touching (P.paths L J f a q') A) (ket w)) ≤ ζ)
    (small : 4 * ((q + 1) * (Fintype.card Row).choose (s + 1)) ^ 2 * 2 ^ (s + 1) * 2 ^ S * ζ ≤ ε ^ 3) :
    P.Sparse level s ε a q := by
  intro J f
  let terms := range (q + 1) ×ˢ powersetCard (s + 1) (univ : Finset Row)
  have count : (#terms : ℝ) = (q + 1) * (Fintype.card Row).choose (s + 1) := by simp [terms]
  have mem {p} (hp : p ∈ terms) : p.1 ≤ q ∧ #p.2 = s + 1 := by simpa [terms, mem_powersetCard, Nat.lt_succ_iff] using hp
  choose! largest mean bounds using fun p (hp : p ∈ terms) => memory.ex_max_gain_sq_le ζ0
    (card_pos.1 ((mem hp).2 ▸ s.succ_pos)) (fun g w => rare p.1 (mem hp).1 J g p.2 w (mem hp).2) f
  -- Group the paths, and use the Cauchy–Schwarz inequality.
  let total (L : Layout X Y Row) : ℝ := 2 ^ 2 * (#terms * ∑ p ∈ terms, largest p L)
  have le_total (L : Layout X Y Row) (β : Row → Bool) :
      gain (P.paths L J (fun ρ => f ρ (β ρ)) a q univ - truncate s (P.paths L J (fun ρ => f ρ (β ρ)) a q)) ^ 2 ≤ total L := by
    refine (pow_le_pow_left₀ (apply_nonneg gain _) (P.gain_sub_truncate_le ..) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => bounds p hp L β) (Nat.cast_nonneg _))) (by norm_num)
  have moment : level.ex total ≤ 2 ^ 2 * (#terms * ∑ _p ∈ terms, 2 ^ (s + 1) * (2 ^ S * ζ)) := by
    simp only [total, Law.ex_const_mul, Law.ex_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => (mem hp).2 ▸ mean p hp) (Nat.cast_nonneg _)) (by norm_num)
  calc _ ≤ level.pr fun L => ε ^ 2 ≤ total L :=
        level.pr_mono fun L ⟨β, h⟩ => (pow_le_pow_left₀ ε0.le (le_of_lt h) 2).trans (le_total L β)
    _ ≤ level.ex total / ε ^ 2 := level.pr_ge_le (fun L => (sq_nonneg _).trans (le_total L fun _ => false)) (by positivity)
    _ ≤ ε := by
        rw [sum_const, nsmul_eq_mul, count] at moment
        rw [div_le_iff₀ (by positivity)]
        linarith

end Program
end SmallMemory
