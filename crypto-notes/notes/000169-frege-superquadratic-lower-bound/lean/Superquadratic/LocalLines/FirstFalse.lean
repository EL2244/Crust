import Superquadratic.Parameters
import Superquadratic.LocalLines.Definitions
import Superquadratic.LocalLines.NewIndices
/-!
# The first false line (Section 11.3)

A proof may rule out one index at a time, and so derive false lines long before its end. We therefore read it only as far
as the first line L* that is false for the reference indices. That line very likely remains the first false line when the
new indices are added, so these are still free to select any entries.
-/
noncomputable section
namespace Superquadratic
open Finset
variable [Parameters] {π : Refutation} {W : World} {I I' : Finset Index} {E : Expression Variable} {z : Zone}

theorem World.Local.of_subset (h : W.Local I E) (sub : I' ⊆ I) : W.Local I' E :=
  fun F mem ⟨x, y, far, ⟨hx, j, hj, atx⟩, ⟨hy, j', hj', aty⟩⟩ =>
    h F mem ⟨x, y, far, ⟨hx, j, sub hj, atx⟩, ⟨hy, j', sub hj', aty⟩⟩

theorem World.zones_subset_zones (sub : I' ⊆ I) : W.zones I' E ⊆ W.zones I E :=
  fun _ ⟨α, mem, j, hj, flips⟩ => ⟨α, mem, j, sub hj, flips⟩

theorem World.Covers.of_subset (h : W.Covers I z E) (sub : I' ⊆ I) : W.Covers I' z E :=
  fun z' mem => h z' (zones_subset_zones sub mem)

/-- Two indices are enough to show that an expression is not local, or is not covered by z. -/
theorem World.local_and_covers_iff :
    W.Local I E ∧ W.Covers I z E ↔ AllPairs (fun j j' => W.Local {j, j'} E ∧ W.Covers {j, j'} z E) I := by
  refine ⟨fun ⟨isLocal, covers⟩ j hj j' hj' => ?_, fun h => ⟨?_, ?_⟩⟩
  · have sub : {j, j'} ⊆ I := insert_subset hj (singleton_subset_iff.2 hj')
    exact ⟨isLocal.of_subset sub, covers.of_subset sub⟩
  · rintro F mem ⟨x, y, far, ⟨hx, j, hj, atx⟩, ⟨hy, j', hj', aty⟩⟩
    exact (h j hj j' hj').1 F mem ⟨x, y, far, ⟨hx, j, by simp, atx⟩, ⟨hy, j', by simp, aty⟩⟩
  · rintro z' ⟨α, mem, j, hj, flips⟩
    exact (h j hj j hj).2 z' ⟨α, mem, j, by simp, flips⟩

/-- The number of a line, and two states that are meant to falsify it. -/
structure FalseLine (π : Refutation) where
  number : Fin π.length
  left : State
  right : State

/-- The line is I-false, as the two states show, and no earlier line is. -/
structure FalseLine.IsFirst (f : FalseLine π) (W : World) (I : Finset Index) : Prop where
  isLocal : W.Local I (π.line f.number)
  isPair : W.IsPair I f.left f.right
  covers : W.Covers I f.left.zone (π.line f.number)
  falsified : (π.line f.number).eval (W.pairValue f.left f.right) = false
  earlier : ∀ L < f.number, ¬W.IsFalse I (π.line L)

/-- There is a first false line, because the line 0 is false. -/
theorem exists_isFirst (π : Refutation) (W : World) (nonempty : I.Nonempty) : ∃ f : FalseLine π, f.IsFirst W I := by
  obtain ⟨j, hj⟩ := nonempty
  obtain ⟨last, zero⟩ := π.reaches_false
  have isFalse : W.IsFalse I (π.line last) := by
    rw [zero]
    refine ⟨?_, ⟨0, j, 0⟩, ⟨0 + 1, j, _⟩, ⟨⟨rfl, rfl⟩, hj, hj⟩, ?_, rfl⟩
    · simp [World.Local, World.Split, World.NoticesHigh, Scene.Notices]
    · simp [World.Covers, World.zones]
  obtain ⟨L, ⟨isLocal, ζ, ζ', pair, covers, falsified⟩, least⟩ :=
    wellFounded_lt.has_min {L | W.IsFalse I (π.line L)} ⟨last, isFalse⟩
  exact ⟨⟨L, ζ, ζ'⟩, isLocal, pair, covers, falsified, fun L' lt h => least L' h lt⟩

/-- The 2u reference indices. Their set is I₀. -/
abbrev References := Fin (2 * u) → Index

theorem references_nonempty (ref : References) : (univ.image ref).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_univ ⟨0, Nat.mul_pos two_pos u_pos⟩)⟩

/-- The line L*, with the pair (ζ*, ζ**) that falsifies it. -/
def firstFalse (π : Refutation) (W : World) (ref : References) : FalseLine π :=
  (exists_isFirst π W (references_nonempty ref)).choose

theorem isFirst_firstFalse (π : Refutation) (W : World) (ref : References) :
    (firstFalse π W ref).IsFirst W (univ.image ref) :=
  (exists_isFirst π W (references_nonempty ref)).choose_spec

/-- **Lemma 11.5(a).** A new index makes a line before L* false only if it is one of the two indices that falsify the
first false line of the enlarged set. -/
theorem pr_earlier_line_false (π : Refutation) (W : World) :
    ((unif References).ex fun ref => (unif Index).pr fun i =>
      ∃ L < (firstFalse π W ref).number, W.IsFalse (insert i (univ.image ref)) (π.line L)) ≤ 1 / u := by
  have : Nonempty (FalseLine π) := ⟨firstFalse π W 0⟩
  choose! f isFirst using fun I : Finset Index => exists_isFirst π W (I := I)
  have picked := pr_new_index_picked (n := 2 * u) (fun I => {(f I).left.index, (f I).right.index}) fun _ => card_le_two
  have hu : (0 : ℝ) < u := Nat.cast_pos.2 u_pos
  refine le_trans (Law.ex_mono _ fun ref => Law.pr_mono _ ?_) (picked.trans ?_)
  · rintro i ⟨L, earlier, isFalse⟩
    have new := isFirst _ (insert_nonempty i (univ.image ref))
    have old := isFirst_firstFalse π W ref
    refine ⟨fun mem => old.earlier L earlier (insert_eq_of_mem mem ▸ isFalse), ?_⟩
    by_contra unused
    rw [mem_insert, mem_singleton, not_or] at unused
    exact old.earlier _ ((le_of_not_gt fun lt => new.earlier L lt isFalse).trans_lt earlier)
      ⟨new.isLocal.of_subset (subset_insert _ _), _, _,
        ⟨new.isPair.compatible, mem_of_mem_insert_of_ne new.isPair.left_mem (Ne.symm unused.1),
          mem_of_mem_insert_of_ne new.isPair.right_mem (Ne.symm unused.2)⟩,
        new.covers.of_subset (subset_insert _ _), new.falsified⟩
  · push_cast
    rw [div_le_div_iff₀ (by positivity) hu]
    linarith

/-- **Lemma 11.5(b).** With all seven new indices, L* is probably still local and covered by the same zone. -/
theorem pr_firstFalse_spreads (π : Refutation) (W : World) {D : ℕ} (pos : 0 < D) (many : D * (21 * μ + 4 + D) ≤ u)
    (short : π.length < N ^ 3) :
    ((unif Indices).pr fun ι => ¬(W.Local ι.toFinset (π.line (firstFalse π W ι.1).number) ∧
      W.Covers ι.toFinset (firstFalse π W ι.1).left.zone (π.line (firstFalse π W ι.1).number))) ≤ 28 / D := by
  have few : Fintype.card (Fin π.length × Zone) ≤ 2 ^ (21 * μ + 4) := by
    rw [N_eq_two_pow, ← pow_mul, show 7 * μ * 3 = 21 * μ by omega] at short
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul short.le (by norm_num)
  have spoiled := pr_new_indices_spoil few pos many
    (fun L j j' => W.Local {j, j'} (π.line L.1) ∧ W.Covers {j, j'} L.2 (π.line L.1))
    (fun ref => ((firstFalse π W ref).number, (firstFalse π W ref).left.zone)) univ
  simp only [← World.local_and_covers_iff] at spoiled
  rw [pr_unif_prod]
  refine le_trans (Law.ex_mono _ fun ref => Law.pr_mono _ fun new spreads => ?_) (spoiled.trans_eq ?_)
  · exact ⟨⟨(isFirst_firstFalse π W ref).isLocal, (isFirst_firstFalse π W ref).covers⟩, spreads⟩
  · rw [card_univ, Fintype.card_fin]
    push_cast
    ring

/-- The conclusions of Lemma 11.5. Part (a) is needed for only one new index at a time. -/
structure StaysFirst (π : Refutation) (W : World) (ι : Indices) : Prop where
  earlier : ∀ t, ∀ L < (firstFalse π W ι.1).number, ¬W.IsFalse (insert (ι.2 t) (univ.image ι.1)) (π.line L)
  isLocal : W.Local ι.toFinset (π.line (firstFalse π W ι.1).number)
  covers : W.Covers ι.toFinset (firstFalse π W ι.1).left.zone (π.line (firstFalse π W ι.1).number)

/-- **Lemma 11.5.** L* almost surely remains the first false line when the new indices are added. -/
theorem staysFirst_likely {D : ℕ} (pos : 0 < D) (many : D * (21 * μ + 4 + D) ≤ u) (short : π.length < N ^ 3)
    (W : World) : ((unif Indices).pr fun ι => ¬StaysFirst π W ι) ≤ 35 / D := by
  have earlier (t : Fin 7) : ((unif Indices).pr fun ι =>
      ∃ L < (firstFalse π W ι.1).number, W.IsFalse (insert (ι.2 t) (univ.image ι.1)) (π.line L)) ≤ 1 / D := by
    have le : D ≤ u := le_trans (Nat.le_mul_of_pos_right _ (by omega)) many
    refine le_trans ?_ ((pr_earlier_line_false π W).trans (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 le)))
    rw [pr_unif_prod, unif_fun (Fin 7)]
    exact Law.ex_mono _ fun ref => (Law.pr_pi_apply (fun _ : Fin 7 => unif Index) t fun i =>
      ∃ L < (firstFalse π W ref).number, W.IsFalse (insert i (univ.image ref)) (π.line L)).le
  refine (Law.pr_le_add _ fun ι moves => ?_).trans ((add_le_add (Law.pr_exists_le_card_mul_const _ earlier)
    (pr_firstFalse_spreads π W pos many short)).trans_eq ?_)
  · refine or_iff_not_imp_left.2 fun none ⟨isLocal, covers⟩ => ?_
    exact moves ⟨fun t L lt isFalse => none ⟨t, L, lt, isFalse⟩, isLocal, covers⟩
  · rw [Fintype.card_fin]
    push_cast
    ring

end Superquadratic
