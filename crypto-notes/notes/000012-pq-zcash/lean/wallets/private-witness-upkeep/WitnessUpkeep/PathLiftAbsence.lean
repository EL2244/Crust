import WitnessUpkeep.SkylineLift
import WitnessUpkeep.FoldLookup
import WitnessUpkeep.ArchiveBarrier
namespace WitnessUpkeep.SkylineRefresh
/-- A path held at time t0 = p + α lifts over any absence of at most (ρ-1)(α+1)/2 blocks, ρ = 2s. -/
theorem lift_absence (s t : ℕ) {p t0 : ℕ} (hs : 1 ≤ s) (hp : p < t0)
    (h : 2 * (t - t0) ≤ (2 * s - 1) * (t0 - p + 1)) (l : ℕ) :
    sib p l < t0 / 2 ^ l ∨ 2 * half (2 * s) t l ≤ sib p l := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨h2, h3, h4⟩ := incomplete_level hp hn
  have h5 : (2 * s - 1) * (t0 - p + 1) ≤ (2 * s - 1) * (2 * 2 ^ l) := Nat.mul_le_mul_left _ (by omega)
  have h6 : t / 2 ^ l < p / 2 ^ l + 2 + (2 * s - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), add_mul]
    have : (2 * s - 1) * (2 * 2 ^ l) = 2 * ((2 * s - 1) * 2 ^ l) := by ring
    omega
  simp only [sib, h2, ite_true, half]
  clear h3 h5 h hn h4
  generalize p / 2 ^ l = a at *
  generalize t / 2 ^ l = b at *
  omega
/-- Within age ρ-1 every sibling and the leaf lie at or above the window start. -/
theorem first_path (s t : ℕ) {p : ℕ} (hs : 1 ≤ s) (h : t + 1 ≤ p + 2 * s) (l : ℕ) :
    2 * half (2 * s) t l ≤ sib p l ∧ 2 * half (2 * s) t l ≤ p / 2 ^ l := by
  have h0 : (2 * s - 1) ≤ (2 * s - 1) * 2 ^ l := Nat.le_mul_of_pos_right _ (by positivity)
  have h1 := div_le_of_age (p := p) (t := t) (l := l) (c := 2 * s - 1) (by omega)
  simp only [sib, half]
  clear h0 h
  generalize p / 2 ^ l = a at *
  generalize t / 2 ^ l = b at *
  split <;> omega
/-- From age ρ+1 on, the level-0 sibling lies below the window start. -/
theorem first_path_fails (s t : ℕ) {p : ℕ} (h : p + 2 * s + 1 ≤ t) :
    sib p 0 < 2 * half (2 * s) t 0 := by
  simp only [sib, half, pow_zero, Nat.div_one]
  split <;> omega
/-- Level-l nodes incomplete at t0 are above the window start for (ρ-1) 2^l blocks. -/
theorem table_refresh (s t t0 l i : ℕ) (hs : 1 ≤ s) (h : t ≤ t0 + (2 * s - 1) * 2 ^ l)
    (hi : t0 / 2 ^ l ≤ i) : 2 * half (2 * s) t l ≤ i := by
  have h1 := div_le_of_age (p := t0) (t := t) (l := l) (c := 2 * s - 1) h
  simp only [half]
  clear h
  generalize t0 / 2 ^ l = a at *
  generalize t / 2 ^ l = b at *
  omega
/-- An incomplete sibling is the ancestor of x = t0-1 or its sibling. -/
theorem last_leaf {p t0 l : ℕ} (hp : p < t0) (hn : ¬ sib p l < t0 / 2 ^ l) :
    sib p l = (t0 - 1) / 2 ^ l ∨ sib p l = sib (t0 - 1) l := by
  obtain ⟨h2, h3, -⟩ := incomplete_level hp hn
  have a : p / 2 ^ l ≤ (t0 - 1) / 2 ^ l := Nat.div_le_div_right (by omega)
  have b : (t0 - 1) / 2 ^ l < p / 2 ^ l + 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  simp only [sib, h2, ite_true]
  clear h3 hn
  generalize p / 2 ^ l = u at *
  generalize (t0 - 1) / 2 ^ l = v at *
  split <;> omega
end WitnessUpkeep.SkylineRefresh
#print axioms WitnessUpkeep.SkylineRefresh.lift_absence
#print axioms WitnessUpkeep.SkylineRefresh.cut
#print axioms WitnessUpkeep.SkylineRefresh.size_le
#print axioms WitnessUpkeep.SkylineRefresh.recomp_complete
#print axioms WitnessUpkeep.SkylineRefresh.recomp_sound
#print axioms WitnessUpkeep.SkylineRefresh.list_sound
#print axioms WitnessUpkeep.PaddedFoldLookup.complete_adaptive
#print axioms WitnessUpkeep.PaddedFoldLookup.round_beta
#print axioms WitnessUpkeep.PaddedFoldLookup.round_r
#print axioms WitnessUpkeep.PaddedFoldLookup.sound
#print axioms WitnessUpkeep.PaddedFoldLookup.hides
#print axioms WitnessUpkeep.SkylineRefresh.first_path
#print axioms WitnessUpkeep.SkylineRefresh.first_path_fails
#print axioms WitnessUpkeep.SkylineRefresh.table_refresh
#print axioms WitnessUpkeep.SkylineRefresh.last_leaf
#print axioms WitnessUpkeep.SkylineRefresh.val_stable
#print axioms WitnessUpkeep.PaddedFoldLookup.honest_iff
#print axioms WitnessUpkeep.RetainedStateBound.Worlds.card_divergence_bound
#print axioms WitnessUpkeep.RetainedStateBound.Worlds.card_counting_bound
#print axioms WitnessUpkeep.RetainedStateBound.Worlds.card_divergence_bound_exact
