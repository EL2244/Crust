import ThresholdCircuits.Regions.Stats

/-!
# Greedy colours, and the number of labels

Two small facts let us forget the history of a region. That a colour is the first of the least used ones is a system of
linear inequalities, so it can be checked from sums over the regions. And there are not many labels that consist of a
few small integers.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {Gen I K P : Type} [Fintype I]

/-- 1 if `j` comes before `i` in a fixed order, and 0 otherwise. -/
def tieBreak (i j : I) : ℤ := if (Fintype.equivFin I j : ℕ) < Fintype.equivFin I i then 1 else 0

/-- `i` is the first point at which `s` is least. -/
def IsFirstMin (s : I → ℤ) (i : I) : Prop := ∀ j, tieBreak i j ≤ s j - s i

theorem IsFirstMin.le {s : I → ℤ} {i : I} (h : IsFirstMin s i) (j : I) : s i ≤ s j := by
  have := h j
  unfold tieBreak at this
  split_ifs at this <;> omega

theorem existsUnique_isFirstMin [Nonempty I] (s : I → ℤ) : ∃! i, IsFirstMin s i := by
  obtain ⟨i₀, -, least⟩ := exists_min_image univ s univ_nonempty
  obtain ⟨i, hi, first⟩ := exists_min_image {i | s i = s i₀} (fun i => (Fintype.equivFin I i : ℕ)) ⟨i₀, by simp⟩
  simp only [mem_filter, mem_univ, true_and, forall_const] at hi first least
  refine ⟨i, fun j => ?_, fun j h => (Fintype.equivFin I).injective (Fin.ext ?_)⟩ <;>
    have := least j <;> have := first j
  · unfold tieBreak
    split_ifs <;> omega
  · replace h := h i
    unfold tieBreak at h
    split_ifs at h <;> omega

/-- Things that are determined by a few small integers are few. -/
theorem card_le_of_key {M : ℕ} (S : Finset P) (key : P → I → ℤ) (inj : Set.InjOn key S)
    (small : ∀ p ∈ S, ∀ i, |key p i| ≤ M) : Fintype.card S ≤ (2 * M + 1) ^ Fintype.card I := by
  classical
  calc _ = #S := Fintype.card_coe S
    _ ≤ #(Fintype.piFinset fun _ : I => Icc (-M : ℤ) M) :=
      card_le_card_of_injOn key (fun p hp => Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (small p hp i))) inj
    _ = _ := by rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]; congr 1; omega

/-- There are few labels that consist of small statistics for `n` rounds, and of small integers indexed by `K`. -/
theorem card_labels_le [Fintype Gen] [Fintype K] {n B Z M : ℕ} (S : Finset (Stats Gen × (K → ℤ)))
    (trimmed : ∀ p ∈ S, ∀ r, ¬r < n → p.1.counters r = 0) (small : ∀ p ∈ S, p.1.Small B Z)
    (checks : ∀ p ∈ S, ∀ k, |p.2 k| ≤ M) (hB : B ^ 3 ≤ M) (hZ : B * Z ≤ M) :
    Fintype.card S ≤ (2 * M + 1) ^ (Fintype.card K + (n * 3 + (Fintype.card (Gen × Bool) + 2))) := by
  let key (p : Stats Gen × (K → ℤ)) : K ⊕ Fin n × Counter ⊕ Gen × Bool ⊕ Bool → ℤ
    | .inl k => p.2 k
    | .inr (.inl c) => p.1.counters c.1 c.2
    | .inr (.inr (.inl k)) => p.1.length k
    | .inr (.inr (.inr true)) => p.1.size
    | .inr (.inr (.inr false)) => p.1.work
  refine (card_le_of_key (M := M) S key (fun p hp q hq e => ?_) fun p hp => ?_).trans_eq
    (by simp [show Fintype.card Counter = 3 by decide])
  · have counters (r : ℕ) : p.1.counters r = q.1.counters r := by
      by_cases hr : r < n
      · exact funext fun k => congrFun e (.inr (.inl (⟨r, hr⟩, k)))
      · rw [trimmed p hp r hr, trimmed q hq r hr]
    refine Prod.ext (Stats.ext (funext counters) (funext fun k => ?_) ?_ ?_) (funext fun k => congrFun e (.inl k))
    · exact Int.natCast_inj.1 (congrFun e (.inr (.inr (.inl k))))
    · exact Int.natCast_inj.1 (congrFun e (.inr (.inr (.inr true))))
    · exact Int.natCast_inj.1 (congrFun e (.inr (.inr (.inr false))))
  · have natural {x : ℕ} (h : x ≤ B ^ 3) : |(x : ℤ)| ≤ M := (Nat.abs_cast x).trans_le (Nat.cast_le.2 (h.trans hB))
    have cube := Nat.le_self_pow three_ne_zero B
    have h := small p hp
    rintro (k | c | k | _ | _)
    exacts [checks p hp k, h.counters.mono hZ _ _, natural ((h.length_le k).trans cube), natural h.work_le,
      natural (h.size_le.trans cube)]

end ThresholdCircuits
