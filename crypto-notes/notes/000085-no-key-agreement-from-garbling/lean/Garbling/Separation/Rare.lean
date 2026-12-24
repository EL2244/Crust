import Garbling.Separation.Collisions

/-!
# Rare events

Lemmas 7.4 and 7.5 both bound the probability of a bad event for each `κ`, and end with the Borel–Cantelli lemma. Only
collision-free tables give implementations, so Lemma 7.4 may disregard the others.
-/

noncomputable section
namespace Garbling.Separation
open MeasureTheory Filter

/-- Almost every table is in only finitely many of a sequence of events of probability `1 / κ²`. -/
theorem ae_eventually_avoids {mode : Mode} {bad : ℕ → Set Table}
    (h : ∀ᶠ κ in atTop, (randomTable mode).real (bad κ) ≤ 1 / (κ : ℝ) ^ 2) :
    ∀ᵐ H ∂randomTable mode, ∀ᶠ κ in atTop, H ∉ bad κ := by
  have summable : Summable fun κ => (randomTable mode).real (bad κ) :=
    hasSum_zeta_two.summable.of_norm_bounded_eventually_nat (by simpa only [Real.norm_of_nonneg measureReal_nonneg])
  exact ae_eventually_notMem (by simpa using summable.tsum_ofReal_ne_top)

/-- With probability at most `p`, the table is collision-free and has the property `E`. -/
def Rare (mode : Mode) (E : Table → Prop) (p : ℝ) : Prop := (randomTable mode).real {H | CollisionFree 0 H ∧ E H} ≤ p

variable {ι : Type} {mode : Mode} {E E' : Table → Prop} {p p' : ℝ}

/-- If an event depends only on the short entries, then it is enough to draw these. -/
theorem rare_of_dependsOn {L : ℕ} (depends : DependsOn E (queriesUpTo L))
    (small : ((tableOn mode (queriesUpTo L)).pr fun H => CollisionFree 0 H ∧ E H) ≤ p) : Rare mode E p := calc
  (randomTable mode).real {H | CollisionFree 0 H ∧ E H}
  _ ≤ (randomTable mode).real {H | (∀ τ, 4 * τ.u ≤ L → ¬Collides τ H) ∧ E H} :=
    measureReal_mono fun _ ⟨free, h⟩ => ⟨fun τ _ => collisionFree_iff.1 free τ, h⟩
  _ = (tableOn mode (queriesUpTo L)).pr fun H => (∀ τ, 4 * τ.u ≤ L → ¬Collides τ H) ∧ E H :=
    randomTable_real fun _ _ same => propext <|
      and_congr (forall₂_congr fun _ short => (collides_dependsOn short same).to_iff.not) (depends same).to_iff
  _ ≤ p := by
    refine le_trans (Law.pr_mono_support _ fun H drawn => And.imp_left fun none => collisionFree_iff.2 ?_) small
    -- The longer entries are errors, and do not collide.
    refine fun τ collides => none τ (by_contra fun long => ?_) collides
    obtain ⟨_, -, z, mem, -, -, answered⟩ := collides
    exact answered (by simpa [Query.length, mem_circuitsOf.1 mem, long] using mem_support_tableOn.1 drawn (.garble z))

namespace Rare

theorem mono (h : Rare mode E p) (sub : ∀ H, E' H → E H) (le : p ≤ p') : Rare mode E' p' :=
  le_trans (measureReal_mono fun H => And.imp_right (sub H)) (le_trans h le)

theorem or (h : Rare mode E p) (h' : Rare mode E' p') : Rare mode (fun H => E H ∨ E' H) (p + p') := by
  simp only [Rare, and_or_left]
  exact (measureReal_union_le _ _).trans (add_le_add h h')

/-- The union bound. -/
theorem exists_mem {s : Finset ι} {E : ι → Table → Prop} (h : ∀ i ∈ s, Rare mode (E i) p) :
    Rare mode (fun H => ∃ i ∈ s, E i H) (s.card * p) := calc
  (randomTable mode).real {H | CollisionFree 0 H ∧ ∃ i ∈ s, E i H}
  _ ≤ (randomTable mode).real (⋃ i ∈ s, {H | CollisionFree 0 H ∧ E i H}) :=
    measureReal_mono (fun _ ⟨free, _, mem, occurs⟩ => Set.mem_biUnion mem ⟨free, occurs⟩) (measure_ne_top _ _)
  _ ≤ s.card • p := (measureReal_biUnion_finset_le _ _).trans (s.sum_le_card_nsmul _ _ h)
  _ = _ := nsmul_eq_mul _ _

end Rare
end Garbling.Separation
