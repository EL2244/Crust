import WitnessUpkeep.PathLiftAbsence
/-! The refreshed path is the true one, or a node of a window gives a collision, for any hash and the absences of Theorem 10(c). -/
namespace WitnessUpkeep.SkylineRefresh
variable (ρ t : ℕ) {D : Type} (H : ℕ → ℕ → D → D → D) (e : D)
/-- Each sibling, taken from storage (tree lf0 at time t0) or from the recomputation, is the true one at time t, or there is a clash. -/
theorem lift_or_clash (s : ℕ) (hs : 1 ≤ s) (lf0 lf : ℕ → D) {p t0 top : ℕ} (hlf : ∀ x < t0, lf0 x = lf x) (hp : p < t0) (hp' : p < 2 ^ top)
    (h : 2 * (t - t0) ≤ (2 * s - 1) * (t0 - p + 1)) (c : ℕ → ℕ → D) (hroot : recomp (2*s) t H e c top 0 = val H lf top 0) :
    (∀ l < top, (if sib p l < t0 / 2 ^ l then val H lf0 l (sib p l) else recomp (2*s) t H e c l (sib p l)) = val H lf l (sib p l)) ∨
      Clash (2*s) t H e lf c top := by
  refine (recomp_sound (2*s) t H e (by omega) lf c top hroot).imp_left fun g l hl => ?_
  split
  · exact val_stable H lf0 lf t0 hlf _ _ ‹_›
  · rename_i hn
    refine g l _ hl.le ?_ ((lift_absence s t hs hp h l).resolve_left hn)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have : p / 2 ^ l < 2 ^ (d + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; convert hp' using 2; omega
    rw [show l + d + 1 - l = d + 1 by omega]
    rw [pow_succ] at this ⊢
    have := Nat.zero_le (p / 2 ^ l)
    unfold sib; split <;> omega
/-- sib is the sibling: it and the ancestor of p hash to the next ancestor. -/
theorem sib_path (lf : ℕ → D) (p l : ℕ) : val H lf (l+1) (p / 2 ^ (l+1)) = if p / 2 ^ l % 2 = 0
    then H l (p / 2 ^ (l+1)) (val H lf l (p / 2 ^ l)) (val H lf l (sib p l))
    else H l (p / 2 ^ (l+1)) (val H lf l (sib p l)) (val H lf l (p / 2 ^ l)) := by
  rw [val, div_succ, sib]
  generalize p / 2 ^ l = a
  split <;> congr 2 <;> omega
/-- An honest download has no clash, so the second case is not always true. -/
theorem honest_no_clash (lf : ℕ → D) (hlf : ∀ x, t ≤ x → lf x = e) (c : ℕ → ℕ → D) (hc : ∀ l i, Cut ρ t l i → c l i = val H lf l i)
    (top : ℕ) : ¬ Clash ρ t H e lf c top := fun ⟨l, i, _, _, h, _, n⟩ =>
  n (by rw [recomp_complete ρ t H e lf hlf c hc l _ (by omega), recomp_complete ρ t H e lf hlf c hc l _ (by omega)])
/-- The true list passes the comparison with the root. -/
theorem honest_accepts (hρ : 1 ≤ ρ) (lf : ℕ → D) (hlf : ∀ x, t ≤ x → lf x = e) (c : ℕ → ℕ → D)
    (hc : ∀ l i, Cut ρ t l i → c l i = val H lf l i) (top : ℕ) (ht : t ≤ 2 ^ top) : recomp ρ t H e c top 0 = val H lf top 0 := by
  have : t / 2 ^ top ≤ 1 := Nat.div_le_of_le_mul (by omega)
  exact recomp_complete ρ t H e lf hlf c hc top 0 (by unfold half; omega)
/-- Theorem 10(c) is tight at age 1: with ρ = 512, an absence of 512 blocks loses the level-0 sibling. -/
theorem absence_tight : ¬ (sib 0 0 < 1 / 2 ^ 0 ∨ 2 * half 512 513 0 ≤ sib 0 0) := by decide
/-- The picture on the page, and the size at T = 2^24, ρ = 512. -/
theorem picture : (List.range 5).map (fun l => (2 * half 4 22 l, hi 4 22 l)) = [(18, 22), (8, 9), (2, 4), (0, 1), (0, 0)] := by decide
theorem size_attained : ((List.range 25).map fun l => hi 512 (2^24) l - 2 * half 512 (2^24) l).sum = 512 + 256 * 15 := by decide
end WitnessUpkeep.SkylineRefresh
#print axioms WitnessUpkeep.SkylineRefresh.lift_or_clash
#print axioms WitnessUpkeep.SkylineRefresh.honest_no_clash
#print axioms WitnessUpkeep.SkylineRefresh.honest_accepts
#print axioms WitnessUpkeep.SkylineRefresh.sib_path
#print axioms WitnessUpkeep.SkylineRefresh.absence_tight
#print axioms WitnessUpkeep.SkylineRefresh.picture
#print axioms WitnessUpkeep.SkylineRefresh.size_attained
