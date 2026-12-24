import Majority.Circuits.Subcubes

/-!
# Alternation

Case (b) of Proposition 16.2. The changes of a gate are counted by the length of the longest alternating chain below a
point.
-/

namespace Majority
open Complexity Finset

variable {ι κ : Type} [Fintype ι] {f : BoolFn ι}

/-- Each change takes a step upwards, so there are at most n. -/
theorem chain_le_card {m : ℕ} {x : ℕ → ι → Bool} (h : ∀ i < m, x i ≤ x (i + 1) ∧ f (x i) ≠ f (x (i + 1))) :
    m ≤ Fintype.card ι := by
  refine le_trans (b := ones (x m)) ?_ hammingNorm_le_card_fintype
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨le, ne⟩ := h m m.lt_succ_self
    exact (ih fun i hi => h i (by omega)).trans_lt (strictMono_ones (le.lt_of_ne (ne_of_apply_ne f ne)))

theorem le_alternation {m : ℕ} {x : ℕ → ι → Bool} (h : ∀ i < m, x i ≤ x (i + 1) ∧ f (x i) ≠ f (x (i + 1))) : m ≤ alternation f :=
  le_csSup ⟨Fintype.card ι, fun _ ⟨_, h⟩ => chain_le_card h⟩ ⟨x, h⟩

theorem exists_alternation_counter (f : BoolFn ι) : ∃ φ : (ι → Bool) → ℕ, (∀ x, φ x ≤ alternation f) ∧
    ∀ x y, x ≤ y → φ x ≤ φ y ∧ (f x ≠ f y → φ x < φ y) := by
  let below (y : ι → Bool) : Set ℕ :=
    {m | ∃ x : ℕ → ι → Bool, (∀ i < m, x i ≤ x (i + 1) ∧ f (x i) ≠ f (x (i + 1))) ∧ x m ≤ y ∧ f (x m) = f y}
  have bounded (y) : BddAbove (below y) := ⟨alternation f, fun _ ⟨_, h, _⟩ => le_alternation h⟩
  have longest (y) : sSup (below y) ∈ below y := Nat.sSup_mem ⟨0, fun _ => y, by simp⟩ (bounded y)
  refine ⟨fun y => sSup (below y), fun y => (longest y).elim fun _ h => le_alternation h.1, fun y z le => ?_⟩
  obtain ⟨x, chain, under, same⟩ := longest y
  dsimp only
  generalize sSup (below y) = m at *
  by_cases e : f y = f z
  · exact ⟨le_csSup (bounded z) ⟨x, chain, under.trans le, same.trans e⟩, fun ne => (ne e).elim⟩
  suffices h : m + 1 ≤ sSup (below z) from ⟨by omega, fun _ => h⟩
  refine le_csSup (bounded z) ⟨fun i => if i ≤ m then x i else z, fun i hi => ?_, by simp⟩
  obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
  · simpa [lt.le, Nat.succ_le_of_lt lt] using chain i lt
  · simpa [same, e] using under.trans le

namespace Circuits

/-- **Proposition 16.2(b).** There is only one stage. We watch the gates that are not constant. -/
theorem exists_constant_subcube_of_alternation [LinearOrder ι] {C : Circuit ι κ} (binary : C.Over .binary) {W : Finset (Node C)}
    {c k n' μ : ℕ} (hc : 0 < c) (hμ : 0 < μ) (hW : #W ≤ μ) (budget : ∑ j, alternation (C.value · j) ≤ c * n')
    (top : Fintype.card ι = k + n') (room : η c * μ ≤ k) (low : k ≤ 2 * n') :
    ∃ lo hi, Straddles k μ lo hi ∧ ∀ w ∈ W, ConstantOn C w lo hi := by
  choose φ bound counts using fun j => exists_alternation_counter (C.value · j)
  have covered (w : Node C) : Covered C {j | 1 ≤ alternation (C.value · j)} w := by
    rintro j S T rfl differ
    refine mem_filter.2 ⟨mem_univ j, by_contra fun zero => ?_⟩
    have same (S : Finset ι) : val C (.gate j) ∅ = val C (.gate j) S := by_contra fun ne =>
      zero (Nat.zero_lt_of_lt (((counts j _ _ (point_mono (empty_subset S))).2 ne).trans_le (bound j _)))
    exact differ ((same S).symm.trans (same T))
  obtain ⟨lo, hi, -, -, h⟩ := exists_constant_subcube (lo := ∅) (hi := univ) (α := fun j => alternation (C.value · j))
    (stage := fun _ => 0) binary (fun _ _ _ => covered _) (fun _ _ => covered _)
    ⟨monotone_const, fun _ => Nat.zero_le _, fun _ j _ => ⟨fun S => φ j (point S), fun S T h => (counts j _ _ (point_mono h)).1,
      fun _ => bound j _, fun S T h _ _ ne => (counts j _ _ (point_mono h)).2 (by simpa [val] using ne)⟩⟩
    hc hμ hW (fun j hj => (mem_filter.1 hj).2) ((sum_le_sum_of_subset (subset_univ _)).trans budget) (empty_subset _) top
    (by simpa using room) (by simpa using low)
  exact ⟨lo, hi, h⟩

end Circuits

end Majority
