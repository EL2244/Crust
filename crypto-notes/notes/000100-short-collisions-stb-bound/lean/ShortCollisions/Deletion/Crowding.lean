import ShortCollisions.Deletion.Accepted

/-!
# Two kinds of luck that are rare

The bets in `Excursions.lean` are cheap only if few edges land on the gambler's run, and if none of his own edges lands on
the trees of many earlier ones. Here we bound the number of edges that spoil this.
-/

noncomputable section
namespace ShortCollisions.Deletion.Setting
open MD Fintype

variable {V Block α : Type} {S T : ℕ} (s : Setting V Block α S T) (W : Scale) (H : V × Block → V)

/-- The recent edge `c`, which the run `ρ` does not query, ends at a vertex of that run. -/
def Lands (ρ : Fin S) (c : Pos S T) : Prop := s.Recent H c ∧ ¬s.Asks H ρ c ∧ Visits s.runs T H ρ (s.head H c)

/-- How many of the first `n` queries had `v` in their shadow when they were made. Compare the paper's `ω`. -/
def shadows (n : ℕ) (v : V) : ℝ := count fun c => rank c < n ∧ s.Shadow W H (rank c) c v

/-- The edge lands in the shadows of `T` earlier ones. These edges are the paper's `X₅`. -/
def Popular (d : Pos S T) : Prop := s.First H d ∧ T ≤ s.shadows W H (rank d + 1) (s.head H d)

variable [Fintype V]

/-- Far more than the expected `2 κ` edges land on the run. -/
def Crowded (ρ : Fin S) : Prop := 32 * (S * T ^ 2 / card V) < count (s.Lands H ρ)

/-- The shadow of an edge is unlikely to be hit by any of the `S T` offline answers. -/
def Thin : Prop := 32 * (S * T) * ((W.h + 1) * (s.depth + 1)) ≤ (card V : ℝ)

variable [Nonempty V] [Finite Block]

/-- Few edges land on crowded runs. The gamblers are not told which runs are crowded, so we try every set of runs. -/
theorem few_crowded : Usually W.z (2 ^ S) fun H => s.Sparse H W.ν →
    (count fun c => ∃ ρ, s.Crowded H ρ ∧ s.Lands H ρ c) ≤ 4 * W.unit := by
  classical
  -- The gambler of each chosen run bets that every edge will land on his run.
  have bets := Usually.all fun chosen : Fin S → Bool => s.lone_gamblers W (fun H ρ _ v => chosen ρ ∧ Visits s.runs T H ρ v)
    fun H H' ρ p _ _ view => by simp only [visits_congr view]
  rw [show (card (Fin S → Bool) : ℝ) = 2 ^ S by simp] at bets
  refine bets.mono fun H bets sparse => ?_
  have won := bets (fun ρ => decide (s.Crowded H ρ)) sparse (fun c ρ => s.Crowded H ρ ∧ s.Lands H ρ c)
    (fun c ρ h => ⟨h.2.1, h.2.2.1, decide_eq_true h.1, h.2.2.2⟩) fun c => by
      by_cases old : s.Old H (s.head H c)
      · rw [count_eq_zero fun ρ h => h.2.1.2 old]; linarith [W.one_le_ν]
      · exact (count_mono fun ρ h => h.2.2.2).trans (sparse _ old)
  rw [sum_count_comm fun c ρ => s.Crowded H ρ ∧ s.Lands H ρ c] at won
  -- If the crowded runs are chosen, the gamblers win sixteen times their stakes, so they cannot win much.
  have stakes : 16 * ((∑ ρ, ∑ _p : Pos S T, count fun v => decide (s.Crowded H ρ) ∧ Visits s.runs T H ρ v) / card V) ≤
      ∑ ρ, count fun c => s.Crowded H ρ ∧ s.Lands H ρ c := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    by_cases crowded : s.Crowded H ρ
    · simp only [crowded, decide_true, true_and]
      refine le_trans ?_ crowded.le
      calc 16 * ((∑ _p : Pos S T, count (Visits s.runs T H ρ)) / card V) ≤ 16 * ((∑ _p : Pos S T, 2 * (T : ℝ)) / card V) := by
            gcongr; exact s.count_visits H ρ
        _ = _ := by simp; ring
    · simp [crowded]
  exact (count_le_sum (r := fun ρ c => s.Crowded H ρ ∧ s.Lands H ρ c) fun _ h => h).trans (by linarith)

/-- The edges land in few shadows altogether, if each is charged for at most `T`. No reordering is needed for this. -/
theorem few_shadows (hT : 1 ≤ T) (thin : s.Thin W) (large : S ≤ W.z) : Usually W.z 1 fun H =>
    ∑ d, ind (s.First H d) * min 1 (s.shadows W H (rank d + 1) (s.head H d) / T) ≤ 2 * W.z := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  have posT : (0 : ℝ) < T := Nat.cast_pos.2 hT
  let bet (H : V × Block → V) (d : Pos S T) (v : V) : ℝ := min 1 (s.shadows W H (rank d + 1) v / T)
  have nonneg (H d v) : 0 ≤ bet H d v := le_min zero_le_one (div_nonneg (count_nonneg _) posT.le)
  have predictable : (offlineQueries s.runs T).Predictable bet := fun H H' d (past : s.Until H H' (rank d)) => funext fun v => by
    have : s.shadows W H' (rank d + 1) v = s.shadows W H (rank d + 1) v :=
      count_congr fun c => and_congr_right fun lt => by rw [(past.mono (Nat.le_of_lt_succ lt)).shadow_eq le_rfl]
    simp only [bet, this]
  refine (usually_le ((offlineQueries s.runs T).betting (by simp) predictable nonneg fun _ _ _ => min_le_left _ _) W.z).mono
    fun H bets => ?_
  -- A uniform vertex lies in at most `1 / 32` shadows on average, so the stakes are at most `S / 32`.
  have mean (n) : (unif V).ex (s.shadows W H n) ≤ 1 / 32 := by
    refine (ex_count _ _).le.trans
      ((Finset.sum_le_sum (g := fun _ => ((W.h : ℝ) + 1) * (s.depth + 1) / card V) fun c _ => ?_).trans ?_)
    · rw [pr_unif_eq_count]
      exact div_le_div_of_nonneg_right ((count_mono fun _ h => h.2).trans (count_shadow le_rfl)) pos.le
    · rw [Thin] at thin
      rw [← Finset.sum_div, div_le_iff₀ pos]
      simp only [Finset.sum_const, Finset.card_univ, card_prod, card_fin, nsmul_eq_mul, Nat.cast_mul]
      linarith
  have stakes := (offlineQueries s.runs T).stakes_le (bet := bet) (p := 1 / 32 / T) (nonneg H) fun d =>
    (Law.ex_mono _ fun v => min_le_right _ _).trans (by rw [Law.ex_div_const]; exact div_le_div_of_nonneg_right (mean _) posT.le)
  rw [show (card (Fin S × Fin T) : ℝ) * (1 / 32 / T) = S / 32 by simp only [card_prod, card_fin, Nat.cast_mul]; field_simp] at stakes
  have winnings : (offlineQueries s.runs T).winnings bet H =
      ∑ d, ind (s.First H d) * min 1 (s.shadows W H (rank d + 1) (s.head H d) / T) :=
    Finset.sum_congr rfl fun d _ => by rw [new_iff_first]; rfl
  linarith [W.z_nonneg, show (offlineQueries s.runs T).winnings bet H - 4 * (offlineQueries s.runs T).stakes bet H ≤ W.z from bets]

end ShortCollisions.Deletion.Setting
