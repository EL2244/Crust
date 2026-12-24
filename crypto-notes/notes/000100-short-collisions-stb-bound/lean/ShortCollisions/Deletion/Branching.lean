import ShortCollisions.Deletion.Accepted

/-!
# The branching process dies out

The coalition runs the greedy rule a second time, on the trees whose probe is its own, so that it knows the probe from the start. A
tree is completed when its latest edge `p` lands on a smaller tree of the coalition, and `p` carries a smaller accepted tree. The
coalition bets on exactly this. Its stakes are a small fraction of the weight that it has tracked, and that weight is at most its
winnings plus the weight of the bare probes. So it tracks little, and since it sees a fraction `θ / 2` of the clean accepted trees,
those are light too. This one inequality replaces the paper's two inductions on the length of a merge sequence.
-/

noncomputable section
namespace ShortCollisions.Deletion.Setting
open MD Fintype

variable {V Block α : Type} {S T : ℕ} (s : Setting V Block α S T) (W : Scale) (Γ : Finset (Fin S)) (H : V × Block → V)

/-- A tree of free edges on a probe of the coalition, each of which found the earlier ones alive. -/
def Candidate (σ : Tree S T) : Prop := σ.1.1.1 ∈ Γ ∧ s.Present W H σ ∧
  ∀ d ∈ σ.2, s.Free Γ H d ∧ W.Fits (s.AcceptedBy W H (rank d)) (σ.2.filter (rank · < rank d))

/-- The candidates that the coalition's own greedy rule accepts. -/
def Tracked : Tree S T → Prop := W.greedy (fun σ => finish σ.2) (s.Candidate W Γ H)

/-- Tracked after at most `n` answers. -/
def TrackedBy (n : ℕ) (σ : Tree S T) : Prop := s.Tracked W Γ H σ ∧ finish σ.2 ≤ n

/-- The weight of the tracked trees on which the edge at `p` lands if its head is `v`. -/
def below (p : Pos S T) (v : V) : ℝ := W.total fun σ => s.TrackedBy W Γ H (rank p) σ ∧ s.Covers H (· ∈ σ.2) σ.1 v

/-- The weight of the accepted trees that it carries. -/
def above (p : Pos S T) : ℝ := W.total fun σ => s.AcceptedBy W H (rank p) σ ∧ σ.1 = (p, false)

/-- The coalition's bet, if joining two trees by an edge multiplies their weights and a further factor `gain`. -/
def joinBet (gain : ℝ) (p : Pos S T) (v : V) : ℝ := min 1 (gain * (s.below W Γ H p v * s.above W H p))

variable {s W Γ H} {gain : ℝ} {p : Pos S T} {σ : Tree S T}

theorem Tracked.candidate (h : s.Tracked W Γ H σ) : s.Candidate W Γ H σ := (Weights.greedy_source h).1

theorem joinBet_nonneg (nonneg : 0 ≤ gain) (v : V) : 0 ≤ s.joinBet W Γ H gain p v :=
  le_min zero_le_one (mul_nonneg nonneg (mul_nonneg (W.total_nonneg _) (W.total_nonneg _)))

/-- The bet at `p` depends only on the earlier answers and on the coalition's own. -/
theorem joinBet_known {H' : V × Block → V} (past : s.Until H H' (rank p))
    (views : ∀ ρ ∈ Γ, (s.runs ρ).view H' T = (s.runs ρ).view H T) : s.joinBet W Γ H' gain p = s.joinBet W Γ H gain p := by
  have knows {b : Pos S T × Bool} (own : b.1.1 ∈ Γ) : s.Knows H H' b := Strategy.view_eq_of_le (views _ own) (appearsInRun_le b)
  have tracked : s.TrackedBy W Γ H' (rank p) = s.TrackedBy W Γ H (rank p) := by
    refine Weights.greedy_congr fun σ le => and_congr_right fun own =>
      and_congr (past.present_iff (knows own) (finish_le.1 le)) (forall₂_congr fun d hd => ?_)
    have lt := finish_le.1 le d hd
    rw [(past.mono lt.le).acceptedBy_eq]
    refine and_congr_left fun _ => and_congr (past.recent_iff lt) (forall₂_congr fun ρ hρ => ?_)
    rw [Asks, Asks, past.edge_eq lt.le, Strategy.asks_eq (views ρ hρ)]
  funext v
  have same : s.below W Γ H' p v = s.below W Γ H p v := by
    rw [below, tracked]
    refine congrArg W.total (funext fun σ => propext (and_congr_right fun h => ?_))
    rw [past.covers_eq (knows h.1.candidate.1) (finish_le.1 h.2)]
  simp only [joinBet, same, above, past.acceptedBy_eq]

/-- The tracked trees whose latest edge is `p` weigh at most twice what the coalition wins at `p`. -/
theorem arrivals_le (nonneg : 0 ≤ gain) (joins : ∀ a b, W.weight (a + b + 1) ≤ gain * (W.weight a * W.weight b)) (p : Pos S T) :
    (W.total fun σ => s.Tracked W Γ H σ ∧ p ∈ σ.2 ∧ ∀ d ∈ σ.2, rank d ≤ rank p) ≤
      2 * (ind (s.Free Γ H p) * s.joinBet W Γ H gain p (s.head H p)) := by
  by_cases free : s.Free Γ H p
  swap
  · rw [W.total_eq_zero fun σ h => free (h.1.candidate.2.2 p h.2.1).1, ind_of_not free]; simp
  rw [ind_of free, one_mul, joinBet]
  -- A full bet pays for the whole load of `p`.
  rcases min_choice 1 (gain * (s.below W Γ H p (s.head H p) * s.above W H p)) with e | e <;> rw [e]
  · exact (W.total_mono fun σ h => ⟨h.1, h.2.1⟩).trans (((W.greedy_capped _ _).2 p).trans (mul_one _).ge)
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg nonneg (mul_nonneg (W.total_nonneg _) (W.total_nonneg _))) (by norm_num))
  -- Otherwise cut each tree at `p`. The whole fitted, so the lower part was tracked and the upper part was accepted.
  refine W.total_le_mul nonneg (fun σ σ' => (σ.1, insert p (σ.2 ∪ σ'.2))) ?_
  rintro ⟨b, E⟩ ⟨tracked, hp, latest⟩
  obtain ⟨own, ⟨tree, small⟩, edges⟩ := tracked.candidate
  obtain ⟨lower, sub, lowerTree, ⟨b', node, merges⟩, upperTree⟩ := tree.split hp
  dsimp only at *
  have early (d) (hd : d ∈ E.erase p) : rank d < rank p :=
    (latest d (Finset.mem_of_mem_erase hd)).lt_of_ne fun e => (Finset.mem_erase.1 hd).1 (rank_injective e)
  have lowerSub : lower ⊆ E := sub.trans (Finset.erase_subset _ _)
  have upperSub : E.erase p \ lower ⊆ E := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  have lowerDone : finish lower ≤ rank p := finish_le.2 fun d hd => early d (sub hd)
  have upperDone : completed ((p, false), E.erase p \ lower) ≤ rank p :=
    completed_le.2 ⟨le_rfl, fun d hd => early d (Finset.sdiff_subset hd)⟩
  refine ⟨(b, lower), ((p, false), E.erase p \ lower), ⟨⟨?_, lowerDone⟩, b', node, merges.2.1⟩, ⟨⟨?_, upperDone⟩, rfl⟩, ?_, ?_⟩
  · refine Weights.greedy_of_fits ⟨own, ⟨lowerTree, (Finset.card_le_card lowerSub).trans small⟩, fun d hd => ?_⟩ lowerDone
      ((Weights.greedy_fits tracked (lt_finish hp)).mono (fun _ => id) lowerSub)
    exact (edges d (lowerSub hd)).imp_right (·.mono (fun _ => id) (Finset.filter_subset_filter _ lowerSub))
  · exact Weights.greedy_of_fits ⟨upperTree, (Finset.card_le_card upperSub).trans small⟩ upperDone
      ((edges p hp).2.mono (fun _ => id) fun d hd => Finset.mem_filter.2 ⟨upperSub hd, early d (Finset.sdiff_subset hd)⟩)
  · rw [Finset.union_sdiff_of_subset sub, Finset.insert_erase hp]
  · rw [← Finset.card_erase_add_one hp, ← Finset.card_sdiff_add_card_eq_card sub, Nat.add_comm _ lower.card]
    exact joins _ _

/-- An accepted tree that the coalition sees is tracked, unless the coalition has saturated one of its edges or its budget. -/
theorem seen_le : (W.total fun σ => s.Accepted W H σ ∧ σ.1.1.1 ∈ Γ ∧ ∀ d ∈ σ.2, s.Free Γ H d) ≤
    5 * W.h * W.total (s.Tracked W Γ H) := by
  have capped : W.Capped (s.Accepted W H) := W.greedy_capped _ _
  have large := le_mul_of_one_le_left (W.total_nonneg (s.Tracked W Γ H)) W.one_le_h
  have := W.total_nonneg (s.Tracked W Γ H)
  rcases le_or_gt W.budget (W.total (s.Tracked W Γ H)) with spent | left
  · exact (W.total_mono fun _ h => h.1).trans (by linarith [capped.1, W.one_le_budget])
  have saturated := W.count_saturated (A := s.Tracked W Γ H) fun σ h => h.candidate.2.1.2
  refine (W.total_le_add (A' := s.Tracked W Γ H) ?_).trans
    ((add_le_add le_rfl (capped.total_meeting fun d => 1 ≤ W.load (s.Tracked W Γ H) d)).trans (by linarith))
  rintro σ ⟨accepted, own, free⟩
  refine or_iff_not_imp_right.2 fun none => Weights.greedy_of_fits
    ⟨own, accepted.present, fun d hd => ⟨free d hd, (accepted.fits hd).mono (fun _ => id) (Finset.filter_subset _ _)⟩⟩ le_rfl ?_
  exact Weights.Fits.mono (A := s.Tracked W Γ H) ⟨left, fun d hd => not_le.1 fun full => none ⟨accepted, d, hd, full⟩⟩
    (fun _ h => h.1) subset_rfl

/-- The coalition sees a fraction `θ / 2` of the clean trees. -/
theorem le_seen (sparse : s.Sparse H W.ν) : W.θ / 2 * (W.total fun σ => s.Accepted W H σ ∧ s.Clean H σ) ≤
    (W.coalition S).ex fun Γ => W.total fun σ => s.Accepted W H σ ∧ σ.1.1.1 ∈ Γ ∧ ∀ d ∈ σ.2, s.Free Γ H d := by
  simp only [Weights.total, Law.ex_sum, Finset.mul_sum, Law.ex_mul_const, ex_ind, ← mul_assoc]
  refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_ (W.nonneg _)
  by_cases h : s.Accepted W H σ ∧ s.Clean H σ
  swap
  · rw [ind_of_not h, mul_zero]; exact Law.pr_nonneg _ _
  have recent (d) (hd : d ∈ σ.2) : s.Recent H d := (h.1.present.1 d hd).elim fun _ h => h.2.1
  have rivals : (count fun ρ => ∃ d ∈ σ.2, Visits s.runs T H ρ (s.head H d)) ≤ W.h * W.ν :=
    (count_le_mul (q := (· ∈ σ.2)) (fun _ h => h) fun d hd => sparse _ (recent d hd).2).trans
      (mul_le_mul_of_nonneg_right ((count_mem _).le.trans (Nat.cast_le.2 h.1.present.2)) (by linarith [W.one_le_ν]))
  rw [ind_of h, mul_one]
  refine (pr_isolates W.θ_pos.le W.θ_le_one σ.1.1.1
    ((mul_le_mul_of_nonneg_left rivals W.θ_pos.le).trans (by linarith [W.θ_mul]))).trans (Law.pr_mono _ ?_)
  exact fun Γ ⟨own, alone⟩ => ⟨h.1, own, fun d hd =>
    ⟨recent d hd, fun ρ hρ asks => h.2 d hd (alone ρ hρ ⟨d, hd, asks.visits⟩ ▸ asks)⟩⟩

variable [Fintype V] [Nonempty V]

/-- The coalition stakes at most a sixteenth of the weight that it tracks. -/
theorem stakes_le (nonneg : 0 ≤ gain) (subcritical : 32 * gain * W.budget * ((W.h + 1) * (s.depth + 1)) ≤ card V) :
    ∑ p, (unif V).ex (s.joinBet W Γ H gain p) ≤ W.total (s.Tracked W Γ H) / 16 := by
  have U := W.total_nonneg (s.Tracked W Γ H)
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  -- The head has at most `h + 1` stems to land on in each tracked tree.
  have landing (p) : ∑ v, s.below W Γ H p v ≤ (W.h + 1) * (s.depth + 1) * W.total (s.Tracked W Γ H) := by
    refine (W.sum_total_le (k := (W.h + 1) * (s.depth + 1)) fun σ h => count_covers ?_).trans
      (mul_le_mul_of_nonneg_left (W.total_mono fun _ h => h.1) (by positivity))
    exact (count_mono fun _ h => h.1).trans ((count_mem _).le.trans (Nat.cast_le.2 h.1.candidate.2.1.2))
  -- An accepted tree is carried by at most one edge, and together they weigh no more than twice the budget.
  have carried : ∑ p, s.above W H p ≤ 2 * W.budget :=
    calc ∑ p, s.above W H p ≤ ∑ p, W.total fun σ => s.Accepted W H σ ∧ p = σ.1.1 :=
          Finset.sum_le_sum fun p _ => W.total_mono fun σ h => ⟨h.1.1, (congrArg Prod.fst h.2).symm⟩
      _ ≤ 1 * W.total (s.Accepted W H) := W.sum_total_le fun σ _ => (count_eq _).le
      _ ≤ _ := by linarith [W.one_le_budget, show W.total (s.Accepted W H) ≤ W.budget + 1 from (W.greedy_capped _ _).1]
  calc ∑ p, (unif V).ex (s.joinBet W Γ H gain p)
      ≤ ∑ p, gain * ((W.h + 1) * (s.depth + 1) * W.total (s.Tracked W Γ H) / card V * s.above W H p) :=
        Finset.sum_le_sum fun p _ => (Law.ex_mono _ fun v => min_le_right _ _).trans <| by
          rw [Law.ex_const_mul, Law.ex_mul_const, ex_unif]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (landing p) pos.le) (W.total_nonneg _)) nonneg
    _ ≤ gain * ((W.h + 1) * (s.depth + 1) * W.total (s.Tracked W Γ H) / card V * (2 * W.budget)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; gcongr
    _ = 32 * gain * W.budget * ((W.h + 1) * (s.depth + 1)) / card V * (W.total (s.Tracked W Γ H) / 16) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one pos).2 subcritical)

/-- **The clean accepted trees weigh little more than the bare probes.** This is the paper's count of merge sequences. -/
theorem clean_light [Finite Block] (nonneg : 0 ≤ gain) (joins : ∀ a b, W.weight (a + b + 1) ≤ gain * (W.weight a * W.weight b))
    (subcritical : 32 * gain * W.budget * ((W.h + 1) * (s.depth + 1)) ≤ card V) :
    Usually W.z 1 fun H => s.Sparse H W.ν →
      (W.total fun σ => s.Accepted W H σ ∧ s.Clean H σ) ≤ 40 * W.h * (S * T * W.weight 0 + W.unit) := by
  refine (s.foresight W (bet := fun Γ H => s.joinBet W Γ H gain) (fun _ _ _ _ _ => joinBet_known)
    (fun _ _ _ => joinBet_nonneg nonneg) fun _ _ _ _ => min_le_left _ _).mono fun H bets sparse => ?_
  -- A tracked tree is a bare probe, or the coalition won when its latest edge arrived.
  have growth (Γ) : W.total (s.Tracked W Γ H) ≤ ∑ b : Pos S T × Bool, ind (b.1.1 ∈ Γ) * W.weight 0 +
      2 * ∑ p, ind (s.Free Γ H p) * s.joinBet W Γ H gain p (s.head H p) := by
    rw [Finset.mul_sum]
    refine (W.total_le_add (A' := fun σ => σ.1.1.1 ∈ Γ ∧ σ.2 = ∅) (A'' := fun σ => s.Tracked W Γ H σ ∧ σ.2.Nonempty)
      fun σ h => σ.2.eq_empty_or_nonempty.imp (⟨h.candidate.1, ·⟩) (⟨h, ·⟩)).trans (add_le_add ?_ ?_)
    · refine (W.total_le_sum (A' := fun (b : Pos S T × Bool) σ => b.1.1 ∈ Γ ∧ σ = (b, ∅))
        fun σ h => ⟨σ.1, h.1, Prod.ext rfl h.2⟩).trans (Finset.sum_le_sum fun b _ => ?_)
      by_cases own : b.1.1 ∈ Γ
      · simp [own, W.total_single]
      · simp [own, Weights.total]
    · exact (W.total_le_sum fun σ h => (σ.2.exists_max_image rank h.2).imp fun p hp => ⟨h.1, hp⟩).trans
        (Finset.sum_le_sum fun p _ => arrivals_le nonneg joins p)
  have mean := (W.coalition S).ex_mono growth
  have probes : ((W.coalition S).ex fun Γ => ∑ b : Pos S T × Bool, ind (b.1.1 ∈ Γ) * W.weight 0) =
      2 * W.θ * (S * T * W.weight 0) := by
    simp only [Law.ex_sum, Law.ex_mul_const, W.pr_mem]; simp; ring
  rw [Law.ex_add, Law.ex_const_mul, probes] at mean
  -- The winnings are at most about four times the stakes, and these are a sixteenth of what is tracked. So little is tracked.
  have stakes := (W.coalition S).ex_mono fun Γ => stakes_le (s := s) (Γ := Γ) (H := H) nonneg subcritical
  rw [Law.ex_div_const] at stakes
  have tracked : ((W.coalition S).ex fun Γ => W.total (s.Tracked W Γ H)) ≤ 4 * W.θ * (S * T * W.weight 0 + W.unit) := by
    linarith [W.θ_mul_unit]
  -- What is tracked accounts for what is seen, and that is a fraction `θ / 2` of the clean trees.
  have seen := (le_seen sparse).trans ((W.coalition S).ex_mono fun Γ => seen_le (Γ := Γ))
  rw [Law.ex_const_mul] at seen
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left tracked (Nat.cast_nonneg W.h)]) W.θ_pos

end ShortCollisions.Deletion.Setting
