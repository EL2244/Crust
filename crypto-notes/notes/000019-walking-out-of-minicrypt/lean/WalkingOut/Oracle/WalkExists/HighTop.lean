import WalkingOut.Oracle.Forest.Collisions
import WalkingOut.Oracle.Forest.Drops
import WalkingOut.Oracle.WalkExists.DetachedTree
import WalkingOut.Oracle.WalkExists.Tests

/-!
# A high tree looks dead (Section 10.4, condition (Top))

The tree below a new label `Y` stays apart from the rest of the forest. If `Y` is dead, the correctness bits of that
tree are never used, so they are still fresh when a distinguisher has asked its queries. If `Y` is high, an answer
changes only if those bits happen to carry `Y` far down.
-/

namespace WalkingOut.Oracle.Forest
open Finset
variable {W : Forest} {U : Finset W.Cell} {x₀ x x' : W.Config} {h Y : W.Label} {φ : ℕ → Prop} {a t S θ : ℕ} {σ : ℝ}

/-! ## The tree stays apart -/

/-- The label `h` lies below `Y` and below no root, and none of its cells is in `U`. -/
structure InTree (U : Finset W.Cell) (Y : W.Label) (x : W.Config) (h : W.Label) : Prop where
  below : Reach {Y} x h
  unrooted : ¬Reach ∅ x h
  unrevealed : h ∉ U.image W.parent

/-- All the labels below `Y` are of this kind, and they are distinct. -/
structure TreeIsApart (U : Finset W.Cell) (Y : W.Label) (x : W.Config) : Prop where
  top : InTree U Y x Y
  step : ∀ c, InTree U Y x (W.parent c) → InTree U Y x (child x c)
  distinct : ∀ c c', InTree U Y x (W.parent c) → InTree U Y x (W.parent c') → child x c = child x c' → c = c'

theorem InTree.notMem {c : W.Cell} (inside : InTree U Y x (W.parent c)) : c ∉ U :=
  fun mem => inside.unrevealed (mem_image_of_mem _ mem)

/-- The tree stays apart if every new node gets a new label. -/
theorem treeIsApart_of_new_labels (not_root : ∀ t, ¬W.root Y t) (unrevealed : Y ∉ endpoints U x)
    (no_hit : ∀ c ∉ U, Reach {Y} x (W.parent c) → child x c ∉ insert Y (U.image W.parent))
    (no_collision : ∀ c ∉ U, Reach {Y} x (W.parent c) → ¬SharesLabel {Y} c x) : TreeIsApart U Y x := by
  obtain ⟨not_parent, not_child⟩ := notMem_union.1 unrevealed
  have distinct {c c'} (inside : InTree U Y x (W.parent c)) (reachable : Reach {Y} x (W.parent c'))
      (same : child x c = child x c') : c = c' :=
    by_contra fun ne => no_collision c inside.notMem inside.below ⟨c', Ne.symm ne, reachable, same⟩
  refine ⟨⟨.base (mem_singleton_self Y), fun path => ?top, not_parent⟩,
    fun c inside => ⟨.step inside.below, fun path => ?step, mt mem_insert_of_mem (no_hit c inside.notMem inside.below)⟩,
    fun c c' inside inside' => distinct inside inside'.below⟩
  case top =>
    obtain ⟨t, root⟩ | ⟨⟨⟩⟩ | ⟨c, rfl, above⟩ := path.inv
    · exact not_root t root
    · exact no_hit c (mt (mem_image_of_mem _) not_child) (above.mono (empty_subset _)) (mem_insert_self ..)
  case step =>
    obtain ⟨t, root⟩ | ⟨⟨⟩⟩ | ⟨c', same, above⟩ := path.inv
    · exact not_root_child x c t root
    · exact inside.unrooted (distinct inside (above.mono (empty_subset _)) same.symm ▸ above)

theorem pr_not_treeIsApart_le (sparse : W.Sparse 1 σ) (unfixed : ∀ h, W.Unfixed h) (not_root : ∀ t, ¬W.root Y t)
    (unrevealed : Y ∉ endpoints U x₀) : ((outside U x₀).pr fun x => ¬TreeIsApart U Y x) ≤ (#U + 1) * σ + σ * σ := by
  have free {c} (new : c ∉ U) : ¬Fixed U c := by simp [Fixed, new, unfixed]
  have few : (#(insert Y (U.image W.parent)) : ℝ) ≤ #U + 1 := by
    exact_mod_cast (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
  have hits := (pr_hits_le sparse (fun j => Fixed U j.1) x₀ (card_singleton Y).le (insert Y (U.image W.parent))).trans
    (mul_le_mul_of_nonneg_right few sparse.nonneg)
  have collides := pr_collides_le sparse (fun j => Fixed U j.1) x₀ (card_singleton Y).le
  refine le_trans ((unif W.Config).pr_le_add fun y => ?_) (add_le_add hits collides)
  contrapose!
  rintro ⟨no_hit, no_collision⟩
  refine treeIsApart_of_new_labels not_root ?_
    (fun c new reachable mem => no_hit ⟨c, free new, unfixed _, reachable, mem⟩)
    fun c new reachable shares => no_collision ⟨c, free new, unfixed _, reachable, shares⟩
  rwa [endpoints, image_congr (g := child x₀) fun c mem => child_congr (patch_fix (y := y) (.inl mem) _)]

/-- Then a label gets a new height from a top of height at least `a` only along a path inside the tree. -/
theorem TreeIsApart.old_or_drop (apart : TreeIsApart U Y x) (high : ∀ t, φ t → a ≤ t)
    (path : HeightVia (withTop Y φ) (fun _ => True) x h t) :
    HeightLe x h t ∨ InTree U Y x h ∧ FallsFrom a (fun c => InTree U Y x (W.parent c)) x h t := by
  induction path with
  | base start low =>
    obtain root | ⟨rfl, top⟩ := start
    · exact .inl (.base root low)
    · exact .inr ⟨apart.top, .base rfl ((high _ top).trans low)⟩
  | step _ _ correct ih =>
    exact ih.imp (.step trivial · correct) fun ⟨inside, path⟩ => ⟨apart.step _ inside, .step inside path correct⟩

/-! ## Its correctness bits are fresh -/

/-- The two configurations differ only in their correctness bits. -/
def SameLabels (x x' : W.Config) : Prop := child x' = child x

theorem SameLabels.reach_iff (same : SameLabels x x') {Z : Finset W.Label} : Reach Z x' h ↔ Reach Z x h :=
  ⟨(·.congr fun c _ => (congrFun same c).symm), (·.congr fun c _ => congrFun same c)⟩

theorem SameLabels.inTree_iff (same : SameLabels x x') : InTree U Y x' h ↔ InTree U Y x h :=
  ⟨fun inside => ⟨same.reach_iff.1 inside.below, mt same.reach_iff.2 inside.unrooted, inside.unrevealed⟩,
    fun inside => ⟨same.reach_iff.2 inside.below, mt same.reach_iff.1 inside.unrooted, inside.unrevealed⟩⟩

theorem SameLabels.treeIsApart (same : SameLabels x x') (apart : TreeIsApart U Y x) : TreeIsApart U Y x' := by
  obtain ⟨top, step, distinct⟩ := apart
  constructor <;> simpa only [same.inTree_iff, show child x' = child x from same]

/-- The correctness bits of dead trees are never used. -/
theorem SameLabels.answer_eq (same : SameLabels x x')
    (bits : ∀ c, Reach ∅ x (W.parent c) → x' (c, true) = x (c, true)) : answer x' = answer x := by
  have heights (h t) : HeightLe x' h t ↔ HeightLe x h t := by
    constructor <;> refine (·.congr (fun _ _ root => .base root le_rfl) fun c _ _ _ above correct => ⟨trivial, ?_⟩)
    · exact ⟨(congrFun same c).symm, (isCorrect_congr (bits c (same.reach_iff.1 (HeightLe.reach above)))).1 correct⟩
    · exact ⟨congrFun same c, (isCorrect_congr (bits c (HeightLe.reach above))).2 correct⟩
  funext q
  obtain c | ⟨h, θ⟩ := q <;> simp only [answer, answerWith, heights, show child x' = child x from same]

/-- The place `j` does not hold a correctness bit of the tree. -/
def NotTreeBit (U : Finset W.Cell) (Y : W.Label) (x : W.Config) (j : W.Cell × Bool) : Prop :=
  InTree U Y x (W.parent j.1) → j.2 = false

theorem sameLabels_mix (U : Finset W.Cell) (Y : W.Label) (x y : W.Config) : SameLabels x (mix (NotTreeBit U Y x) x y) :=
  funext fun c => child_congr (mix_pos (P := NotTreeBit U Y x) (j := (c, false)) fun _ => rfl)

theorem answer_mix_treeBits (y : W.Config) : answer (mix (NotTreeBit U Y x) x y) = answer x :=
  (sameLabels_mix U Y x y).answer_eq fun c rooted =>
    mix_pos (P := NotTreeBit U Y x) (j := (c, true)) fun inside => (inside.unrooted rooted).elim

/-- Over those bits, a given query is unlikely to notice that the top is not dead. -/
theorem TreeIsApart.pr_answer_changes_le (apart : TreeIsApart U Y x) (high : ∀ t, φ t → a ≤ t) {q : W.Query}
    (shallow : CutOff θ q) :
    ((unif W.Config).pr fun y => answerDetached (mix (NotTreeBit U Y x) x y) Y φ q ≠ answer x q) ≤ 2 ^ θ / 2 ^ a := by
  refine le_trans (Law.pr_mono _ fun y => not_imp_comm.1 fun no_drop => ?_)
    (drops_are_rare (NotTreeBit U Y x) x (fun c => InTree U Y x (W.parent c)) (fun _ _ _ => rfl)
      (fun _ inside kept => nomatch kept inside) apart.distinct a (subject q) θ)
  rw [← answer_mix_treeBits (U := U) (Y := Y) (x := x) y]
  obtain c | ⟨h, θ'⟩ := q
  · rfl
  refine Prod.ext rfl (funext fun t => propext (and_congr_right fun low =>
    ⟨fun path => ?_, (·.imp (fun _ _ => .inl) fun _ => id)⟩))
  have same := sameLabels_mix U Y x y
  exact ((same.treeIsApart apart).old_or_drop high path).resolve_right fun ⟨_, drop⟩ =>
    no_drop ((drop.imp (fun _ _ => id) fun _ => same.inTree_iff.1).mono (low.trans shallow))

/-- **A high top goes unnoticed.** If it has height at least `a`, then `S` queries with cut-off `θ` are unlikely to tell
it from a dead one. -/
theorem high_top_goes_unnoticed (sparse : W.Sparse 1 σ) (unfixed : ∀ h, W.Unfixed h) (not_root : ∀ t, ¬W.root Y t)
    (unrevealed : Y ∉ endpoints U x₀) (high : ∀ t, φ t → a ≤ t) (D : W.Test S θ) :
    ((outside U x₀).pr fun x => D.algorithm.run (answerDetached x Y φ) ≠ D.algorithm.run (answer x)) ≤
      S * (2 ^ θ / 2 ^ a) + ((#U + 1) * σ + σ * σ) := by
  refine le_trans ?_ (add_le_add le_rfl (pr_not_treeIsApart_le sparse unfixed not_root unrevealed))
  -- Draw the correctness bits of the tree last.
  have bits_last := outside_bind_mix (U := U) (x₀ := x₀) (NotTreeBit U Y)
    (fun x j fixed inside => (fixed.elim inside.notMem (· (unfixed _))).elim)
    fun x y => funext fun j => by simp only [NotTreeBit, (sameLabels_mix U Y x y).inTree_iff]
  conv_lhs => rw [← bits_last, Law.pr_bind]
  refine Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun x apart => ?_
  simp only [pr_law, answer_mix_treeBits]
  exact pr_output_changes_le D.few (by positivity) fun q asked =>
    (not_not.1 apart).pr_answer_changes_le high (D.shallow.of_asked asked)

end WalkingOut.Oracle.Forest
