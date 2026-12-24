import SixRounds.Six.Configuration

/-!
# A new cipher query preserves the invariant

The chain of a new query runs through the table for at most two rounds, and may share its next point with other queries. From
there on it depends on a hidden value, so all its points are new.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] {F : Point K W → W} {T T' Ω : Set (Point K W)} {C : Set (Side K W)}
  {shift : (Point K W → F2) → W → F2} {c : Side K W}

/-- A point whose input is known is interior to no queried chain. -/
theorem Tracks.not_interior (tr : Tracks F T C Ω shift) (sub : T ⊆ T') (sep : Separated F T' C) (chk : Checked F T' C)
    {p : Point K W} (known : ∀ δ, Perturbs F T' C δ → shift δ p.input = 0) :
    ∀ c ∈ C, ∀ j, Interior F T' c j → c.point F j ≠ p := by
  rintro c hc j int rfl
  have := int.bounds
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hδ := sep.perturbs_variableAt chk hc int
  exact zero_ne_one ((known _ hδ).symm.trans
    ((tr.chain (hδ.anti sub fun _ => id) hc _ (by omega)).trans (sep.drift_variableAt chk hc int)))

namespace Invariant
-- The chain `c` is new, and its words are computed from its first side, which is known.
variable (inv : Invariant F T C) (tr : Tracks F T C Ω shift) (new : c ∉ C)
  (own : ∀ δ, Perturbs F T C δ → ∀ j, 1 ≤ j ∧ j ≤ 6 → shift δ (c.word F j) = c.drift F δ j)
include inv tr new own

/-- Beyond its first point outside the table, the chain of a new query has only points that have not been used. -/
theorem fresh : ∀ j ≤ 6, (∃ i, 1 ≤ i ∧ i < j ∧ c.point F i ∉ T) → c.point F j ∉ used F T C
  | 0, _, ⟨_, _, _, _⟩ | 1, _, ⟨_, _, _, _⟩ => by omega
  | j + 2, hj, ⟨i, _, _, hi⟩ => fun old => by
    have sep := inv.separated
    have chk := inv.checked
    by_cases earlier : ∃ i, 1 ≤ i ∧ i < j + 1 ∧ c.point F i ∉ T
    · have unused := fresh (j + 1) (by omega) earlier
      have := (own _ (perturbs_only unused) (j + 2) (by omega)).symm.trans (tr.shift_only unused old)
      rw [Side.drift, Side.drift_eq_zero fun k _ _ => only_of_ne fun e => by
        have := Side.position_eq e; simp at this; omega] at this
      simp at this
    push Not at earlier
    obtain rfl : i = j + 1 := by_contra fun _ => hi (earlier i ‹_› (by omega))
    have before {δ} (hδ : Perturbs F T C δ) (k) (hk : k ≤ j + 1) : c.drift F δ k = 0 :=
      Side.drift_eq_zero fun i _ _ => hδ.table (earlier i ‹_› (by omega))
    have moves {δ} (hδ : Perturbs F T C δ) : shift δ (c.word F (j + 2)) = δ (c.point F (j + 1)) := by
      rw [own δ hδ _ (by omega), Side.drift, before hδ j (by omega), zero_add]
    obtain ⟨δ, hδ, one⟩ := sep.exists_perturbs chk hi
    obtain ⟨c', hc', e⟩ := sep.of_mem_used old fun fixed => zero_ne_one ((tr.table hδ fixed).symm.trans ((moves hδ).trans one))
    have moves' {δ} (hδ : Perturbs F T C δ) : c'.drift F δ (j + 2) = δ (c.point F (j + 1)) := by
      rw [← tr.chain hδ hc' _ (by omega), Side.word_eq e, moves hδ]
    have int : Interior F T c' (j + 1 + 1) := by_contra fun n =>
      zero_ne_one ((hδ.drift_eq_zero hc' (by omega) n).symm.trans ((moves' hδ).trans one))
    obtain ⟨b, hb, l, at_b⟩ := variableAt_ne_zero (p := c.point F (j + 1)) fun zero => one_ne_zero
      ((sep.drift_variableAt chk hc' int).symm.trans ((moves' (sep.perturbs_variableAt chk hc' int)).trans zero))
    replace at_b : c.point F (j + 1) = b.point F (j + 1) := at_b.resolve_right fun h => by
      have := int.bounds
      simpa [l.forward_eq, Side.forward_eq e] using Side.position_eq h
    have apart : b.point F (j + 1) ≠ c'.point F (j + 1) := fun h => new (Side.eq_of_points (j + 1) (at_b.trans h) e.symm ▸ hc')
    refine tr.not_interior (fun _ => id) sep chk (p := c.point F (j + 1))
      (fun δ hδ => (own δ hδ _ (by omega)).trans (before hδ _ le_rfl)) b hb _ ?_ at_b.symm
    exact ((sep.linked chk hc' hb int l fun h => apart (by rw [h])).2.resolve_left fun h => apart h.1).2

theorem interior_unused {j : ℕ} (int : Interior F T c j) : c.point F j ∉ used F T C :=
  inv.fresh tr new own j (by have := int.bounds; omega) int.1

/-- Its last three points are new, since three points of the table in a row would make it complete. -/
theorem late_unused (j : ℕ) (hj : 4 ≤ j ∧ j ≤ 6 := by omega) : c.point F j ∉ used F T C :=
  inv.fresh tr new own j hj.2 <| by_contra fun n => by
    push Not at n
    exact new (inv.queried (inv.closed.liesIn 0 (n 1 le_rfl (by omega)) (n 2 (by omega) (by omega)) (n 3 (by omega) (by omega))))

/-- The new chain and the old ones keep clear of each other's interior points. -/
theorem separated_insert : Separated F T (insert c (insert (c.rev F) C)) := by
  have sep := inv.separated
  have unused {b j} (hb : b = c ∨ b = c.rev F) (int : Interior F T b j) : b.point F j ∉ used F T C := by
    have := int.bounds
    rcases hb with rfl | rfl
    · exact inv.interior_unused tr new own int
    · exact c.point_rev F j (7 - j) ▸ inv.interior_unused tr new own (by simpa using int.rev (7 - j))
  have avoids (i) (hi : 1 ≤ i ∧ i ≤ 6) : ∀ b ∈ C, ∀ j, Interior F T b j → b.point F j ≠ c.point F i := by
    by_cases h : ∃ k, 1 ≤ k ∧ k < i ∧ c.point F k ∉ T
    · exact fun b hb j int e => inv.fresh tr new own i hi.2 h (e ▸ point_mem_used hb j (by have := int.bounds; omega))
    push Not at h
    exact tr.not_interior (fun _ => id) sep inv.checked fun δ hδ =>
      (own δ hδ i hi).trans (Side.drift_eq_zero fun k _ _ => hδ.table (h k ‹_› ‹_›))
  have cases {b} (hb : b ∈ insert c (insert (c.rev F) C)) : (b = c ∨ b = c.rev F) ∨ b ∈ C := or_assoc.2 hb
  refine ⟨?_, ?_, ?_⟩
  · rintro b (rfl | rfl | hb)
    exacts [.inr (.inl rfl), .inl (c.rev_rev F), .inr (.inr (sep.rev_mem hb))]
  · exact fun hb int => (cases hb).elim (fun hb m => unused hb int (.inl m)) (sep.not_mem · int)
  · intro b b' j mem int mem' e
    have := int.bounds
    rcases cases mem with hb | hb <;> rcases cases mem' with hb' | hb'
    · have := Side.forward_eq e
      rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> first | rfl | simp [Side.rev] at this
    · exact (unused hb int (e ▸ point_mem_used hb' j)).elim
    · rcases hb' with rfl | rfl
      · exact (avoids j (by omega) b hb j int e.symm).elim
      · exact (avoids (7 - j) (by omega) b hb j int (e.symm.trans (c.point_rev F j _))).elim
    · exact sep.own hb int hb' e

variable [Finite K] [Finite W] (hΩ : Ω = used F T C ∪ c.point F '' {j | 1 ≤ j ∧ j ≤ 6})
include hΩ

/-- The new points are sampled last, in the order of their rounds. -/
theorem ordered_insert : Ordered F T (insert c (insert (c.rev F) C)) := by
  obtain ⟨rank, rank_eq⟩ : ∃ rank : Point K W → ℕ, ∀ j, 1 ≤ j ∧ j ≤ 6 → rank (c.point F j) = j :=
    ⟨fun p => if c.forward then p.1.val + 1 else 6 - p.1.val, fun j hj => by
      cases h : c.forward <;> simp [Side.point, nthRound, h, Fin.ofNat] <;> omega⟩
  subst hΩ
  obtain ⟨time, now, cfg, before, after⟩ := inv.configuration tr (rank := rank) <| by
    intro p hp q hq np nq le
    obtain ⟨i, hi : 1 ≤ i ∧ i ≤ 6, rfl⟩ := hp.resolve_left np
    obtain ⟨j, hj : 1 ≤ j ∧ j ≤ 6, rfl⟩ := hq.resolve_left nq
    rw [rank_eq i hi, rank_eq j hj] at le
    refine (own _ (perturbs_only np) j hj).trans (Side.drift_eq_zero fun k _ _ => only_of_ne fun e => ?_)
    have := Side.position_eq e
    simp at this
    omega
  have up {j} (int : Interior F T c (j + 1)) : time (c.point F j) < time (c.point F (j + 1)) := by
    have := int.bounds
    rw [after _ (inv.interior_unused tr new own int), rank_eq _ (by omega)]
    by_cases h : c.point F j ∈ used F T C
    · have := before _ h; omega
    · rw [after _ h, rank_eq _ (by omega)]; omega
  refine cfg.good.ordered ?_ ?_
  · rintro p (hp | ⟨b, rfl | rfl | hb, j, hj, rfl⟩)
    exacts [.inl (.inl hp), .inr ⟨j, hj, rfl⟩, .inr ⟨7 - j, show 1 ≤ _ ∧ _ ≤ 6 by omega, (c.point_rev F j _).symm⟩,
      .inl (point_mem_used hb j)]
  · rintro b (rfl | rfl | hb) j int
    · exact .inl (up int)
    · have := int.bounds
      rw [c.point_rev F (j + 2) (5 - j), c.point_rev F (j + 1) (5 - j + 1)]
      exact .inr (up (by simpa using int.rev (5 - j + 1)))
    · exact cfg.fromAnEnd b hb j int

/-- **The invariant holds again after a new cipher query** (Lemma 13.7). No check finds the new chain, because its last point is
not in the table. -/
theorem new_chain : Invariant F T (insert c (insert (c.rev F) C)) where
  separated := inv.separated_insert tr new own
  checked := by
    refine ⟨fun _ h₁ h₂ h₃ => inv.closed.liesIn 0 h₁ h₂ h₃, ?_⟩
    have last := inv.late_unused tr new own 6
    rintro b x₂ x₆ (rfl | rfl | hb) h₁ h₆
    exacts [(last (.inl h₆)).elim, (last (.inl (c.point_rev F 1 6 ▸ h₁))).elim, inv.checked.second hb h₁ h₆]
  closed := inv.closed
  queried h := .inr (.inr (inv.queried h))
  ordered := inv.ordered_insert tr new own hΩ

end Invariant
end SixRounds.Six
