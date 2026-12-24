import ConcreteGap.Cut.Certificate.Last
import ConcreteGap.Cut.Rule.Pinned

/-!
# From the computed numbers to a rule

Every table of a run is a lower bound for the law of the messages (`Weights.Sound`), so the last step is a lower bound for the
probability that the center is not pinned and two of its edges are positive. A pinned center adds a Gaussian tail. If the two
together reach `1/2 - c/3`, then the rule makes a vertex bichromatic with probability at most `c`.
-/

namespace ConcreteGap.Certificate
open Messages Real
open ENNReal (ofReal)
open scoped ENNReal

namespace Grid
variable (G : Grid)

/-- A lower bound for what a pinned center contributes. -/
def pinnedCenter : ℚ :=
  chanceBetween (G.N * G.h / sqrtBelow (1 + G.σ ^ 2)) (G.N * G.h / sqrtBelow (1 + G.σ ^ 2) + 5) / 2 ^ 64 -
    expAbove ((G.N * G.h) ^ 2 / (1 + G.σ ^ 2 - G.b₁ / (1 + G.b₂)))

/-- A lower bound for what an unpinned center contributes, if the rows of the last step add up to `sum`. -/
def freeCenter (sum : ℕ) : ℚ := G.keep ^ 2 * (G.b₂ * (1 + G.b₂) * sqrtBelow G.vEdge) * (sum / (2 ^ G.scale * (2 ^ G.scale * 2⁻¹)))

/-- The last check: two edges are both positive with probability at least `1/2 - c/3`. -/
abbrev Reaches (agreements : Table) (c : ℚ) : Prop :=
  0 < sqrtBelow (1 + G.σ ^ 2) ∧ 1 / 2 - c / 3 ≤ G.freeCenter (total (map (nth 0 · 0) agreements)) + G.pinnedCenter

theorem pinnedCenter_le {G : Grid} (valid : G.Valid) (pos : 0 < sqrtBelow (1 + G.σ ^ 2)) :
    G.pinnedCenter ≤ G.lattice.pinnedCenter := by
  have h : (0 : ℝ) < G.h := valid.fine.h_pos
  have ρ : (G.b₁ : ℝ) / (1 + G.b₂) < 1 := (div_lt_one (add_pos one_pos valid.fine.b₂_pos)).2 valid.fine.b₁_lt
  have root := (sqrtBelow_spec (1 + G.σ ^ 2)).2
  have tail := chanceBetween_le (a := G.N * G.h / sqrtBelow (1 + G.σ ^ 2)) (b := G.N * G.h / sqrtBelow (1 + G.σ ^ 2) + 5)
    (by push_cast; linarith)
  have jump := le_expAbove (x := (G.N * G.h) ^ 2 / (1 + G.σ ^ 2 - G.b₁ / (1 + G.b₂)))
    (by push_cast; exact div_nonneg (sq_nonneg _) (by linarith [sq_nonneg (G.σ : ℝ)]))
  change _ ≤ 1 - normalCDF (G.N * G.h / √(1 + (G.σ : ℝ) ^ 2)) - exp (-((G.N * G.h : ℝ) ^ 2 / (1 + G.σ ^ 2 - G.b₁ / (1 + G.b₂))))
  unfold pinnedCenter
  push_cast at root tail jump ⊢
  linarith [normalCDF_mono (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ G.N * G.h) (Rat.cast_pos.2 pos) root),
    normalCDF_le_one (G.N * G.h / (sqrtBelow (1 + G.σ ^ 2) : ℝ) + 5)]

end Grid

theorem ofReal_positiveChance (n : ℤ) : ofReal (positiveChance n) = 2⁻¹ * twiceChance n := by
  have real : positiveChance n = 2⁻¹ * twiceChance n := by
    unfold positiveChance twiceChance
    split_ifs <;> first | omega | norm_num
  simp [real, ENNReal.ofReal_mul, ENNReal.ofReal_inv_of_pos]

/-- **A finished computation gives a rule.** -/
theorem Weights.Sound.hasRule {G : Weights} {s : Stage} {stages : List Stage} {S : State} (sound : G.Sound (s :: stages) S)
    {agreements : Table} (stored : Tabulates agreements fun i => [G.agreement S i]) (R : ℕ) (c : ℚ)
    (checks : stages.length = R ∧ wellFormed (s :: stages) = true ∧ IsVote s (latest stages) ∧ G.Reaches agreements c) :
    MarkovField.HasRule ⟨G.b₁, G.b₂, G.σ⟩ R c := by
  obtain ⟨length, good, vote, root, enough⟩ := checks
  have fine := sound.checked.valid.fine
  have stage : S.stage = s := sound.stage
  let Φ (τ n₀ n₁ n₂ : ℤ) : ℝ≥0∞ :=
    if Free G.N τ then bothPositive (s.total τ n₀ n₁ n₂ + s.difference n₁) (s.total τ n₀ n₁ n₂ + s.difference n₂) else 0
  refine fine.hasRule (Us := pairRounds (s :: stages)) (Φ := Φ) (p := G.freeCenter (total (map (nth 0 · 0) agreements)))
    (rule fine.h_pos G.N (by simp [length]) (rounds_isMonotone good)
      (List.forall_mem_map.2 fun s _ => ⟨s.offset_neg, s.send_neg⟩))
    (by simp [length_pairRounds, length]) (fun τ _ _ _ pinned => ite_eq_right fun free => not_lt.2 pinned free.2)
    (fun Y => ?edges) (fun Y i center neighbor => ite_eq_left (votes_pos good vote Y i center neighbor)) ?sums ?enough
  case edges =>
    simp only [Φ]
    split
    · next free =>
      rw [MonotoneRule.edgePositive, MonotoneRule.edgePositive, ENNReal.ofReal_mul (positiveChance_mem _).1,
        ofReal_positiveChance, ofReal_positiveChance]
      exact (congrArg₂ bothPositive (votes_eq good vote Y free 1) (votes_eq good vote Y free 2)).ge
    · exact bot_le
  case enough =>
    have real := (Rat.cast_le (K := ℝ)).2 enough
    push_cast at real
    linarith [Grid.pinnedCenter_le sound.checked.valid root]
  case sums =>
    have mirror (τ n₀ n₁ n₂ : ℤ) : Φ τ n₀ n₁ n₂ + Φ (-1 - τ) (-n₀) (-n₁) (-n₂) =
        if Free G.N τ then s.agree (s.total τ n₀ n₁ n₂) n₁ n₂ else 0 := by
      simp only [Φ, Stage.agree, Stage.total, Stage.offset_neg, Stage.decode_neg, ← neg_add,
        show Free G.N (-1 - τ) ↔ Free G.N τ by unfold Free; omega]
      split
      exacts [rfl, add_zero 0]
    have b₂ : (0 : ℝ) < G.b₂ := fine.b₂_pos
    have edge := G.cast_vEdge ▸ (sqrtBelow_spec G.vEdge).2
    refine le_trans ?_ (fine.le_center (pairRounds_isOdd _) Φ)
    simp only [mirror, Grid.freeCenter]
    push_cast
    rw [ENNReal.ofReal_mul' (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left edge (by positivity : (0 : ℝ) ≤ G.b₂ * (1 + G.b₂))) (sq_nonneg _))) ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.div_le_of_le_mul' ?_
    rw [ENNReal.ofReal_natCast, total_eq, Nat.cast_sum, ← ENNReal.tsum_mul_left,
      show ofReal (2 ^ G.scale * (2 ^ G.scale * 2⁻¹)) = 2 ^ G.scale * (2 ^ G.scale * 2⁻¹) by
        simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos]]
    refine (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_le_tsum fun i => ?_)
    refine le_trans (Nat.cast_le.2 ?_) (stage ▸ sound.agreement_le (stage ▸ (wellFormed_cons.1 good).2.1) i)
    obtain value | ⟨missing, -⟩ := nth_map_or (nth 0 · 0) [] 0 agreements i
    · exact value.trans_le (stored.elim i (nth 0 · 0 ≤ _) (nth_cons_zero ..).le (Nat.zero_le _))
    · exact missing.trans_le (Nat.zero_le _)

end ConcreteGap.Certificate
