import Bisection.Clusters.Edges
import Bisection.Clusters.Patterns
import Bisection.Rule.Local
import Bisection.Rule.Monotone

/-! # Labels that produce a pattern (Appendix A, Steps 1 and 2)

The colors in a branch depend on its labels and on the message from above. For each pattern we describe an event about
the labels alone that forces the pattern, given the color of the edge above the branch. Being free is not monotone, so
the messages have to be known exactly. They are known where the bounds from below and from above have met. -/

namespace Bisection

variable {k n r : ℕ} {m m' : ℤ} {t : Branch} {ℓ : Vertex → Label} {u : Vertex} {i : Fin 3}

/-! ## Stable branches -/

/-- The branches whose message is `m` from round `k` on, however the messages started. -/
def stable (k : ℕ) (m : ℤ) : Set Branch := {t | ∀ c, seenBy c m ≤ favor c k t}

theorem measurableSet_stable (k : ℕ) (m : ℤ) : MeasurableSet (stable k m) :=
  (Measurable.forall fun c => (Measurable.of_discrete (f := (seenBy c m ≤ ·))).comp (measurable_favor c k)).setOf

theorem stable_mono (h : k ≤ n) : stable k m ⊆ stable n m := fun t ht c => (ht c).trans (favor_mono c h t)

theorem range_of_stable (h : t ∈ stable k m) : m ∈ between (-5) 5 :=
  mem_between.2 ⟨neg_le.1 ((h false).trans (favor_range ..).2), (h true).trans (favor_range ..).2⟩

theorem stable_of_children {a b : ℤ} (ha : t.child false ∈ stable k a) (hb : t.child true ∈ stable k b) :
    t ∈ stable (k + 1) (Ψ (t []) a b) := fun c => Ψ_seenBy .. ▸ Ψ_mono _ (ha c) (hb c)

/-- The bound from below never passes the bound from above. -/
theorem favor_false_le (k : ℕ) (t : Branch) : favor false k t ≤ seenBy false (favor true k t) := by
  induction k generalizing t with
  | zero => simp [favor, seenBy]
  | succ k ih => exact (Ψ_mono _ (ih _) (ih _)).trans_eq (Ψ_seenBy false ..)

theorem stable_unique (h : t ∈ stable k m) (h' : t ∈ stable n m') : m = m' := by
  have first := stable_mono (le_max_left k n) h
  have second := stable_mono (le_max_right k n) h'
  have := favor_false_le (max k n) t
  simp [stable, seenBy] at first second this
  omega

theorem message_of_stable (h : branch ℓ u i ∈ stable k m) (late : k ≤ n) : message ℓ n u i = m :=
  have bound (c) := (h c).trans (favor_le_message c ℓ late u i)
  le_antisymm (neg_le_neg_iff.1 (bound false)) (bound true)

/-! ## The events -/

/-- The branches that send the message `m` and whose top vertex has the color `c` below an edge of the color `e`, with
the events `A` and `B` behind it. These are indexed by the color of their edge and their message. This is (A.2), with
the color `e` in place of the message from above. -/
def above (c : Bool) (A B : Bool → ℤ → Set Branch) (e : Bool) (m : ℤ) : Set Branch :=
  {t | ∃ l a b, Ψ l a b = m ∧ colorOf l a b (pull e) = c ∧
    t ∈ Branch.node l (A (edgeBehind l e a b) a) (B (edgeBehind l e b a) b)}

theorem measurableSet_above {A B : Bool → ℤ → Set Branch} (hA : ∀ e m, MeasurableSet (A e m))
    (hB : ∀ e m, MeasurableSet (B e m)) (c e : Bool) (m : ℤ) : MeasurableSet (above c A B e m) :=
  Measurable.setOf <| .exists fun l => .exists fun _ => .exists fun _ => measurable_const.and <| measurable_const.and
    (Branch.measurableSet_node l (hA ..) (hB ..)).mem

theorem above_subset_stable {A B : Bool → ℤ → Set Branch} (hA : ∀ e m, A e m ⊆ stable k m)
    (hB : ∀ e m, B e m ⊆ stable k m) (c e : Bool) : above c A B e m ⊆ stable (k + 1) m := by
  rintro t ⟨_, a, b, rfl, -, rfl, ha, hb⟩
  exact stable_of_children (hA _ _ ha) (hB _ _ hb)

namespace Pattern

/-- The branches that send the message `m` and, below an edge of the color `e`, match the pattern. The arcs that enter
the pattern are stable from round `k` on. At a leaf that accepts the color of its edge, we need not look that far. -/
def shows (k : ℕ) : {c : Bool} → Pattern c → Bool → ℤ → Set Branch
  | _, leaf c, e, m =>
    if Accepts m e then {t ∈ stable k m | c = e} else above c (fun _ => stable k) (fun _ => stable k) e m
  | _, node c P Q, e, m => above c (P.shows k) (Q.shows k) e m
  | _, or P Q, e, m => P.shows k e m ∪ Q.shows k e m

/-- The number of levels that a pattern looks at. -/
def depth : {c : Bool} → Pattern c → ℕ
  | _, leaf _ => 1
  | _, node _ P Q => max P.depth Q.depth + 1
  | _, or P Q => max P.depth Q.depth

variable {a b c a' b' c' e : Bool}

theorem measurableSet_shows (P : Pattern c) (k : ℕ) (e : Bool) (m : ℤ) : MeasurableSet (P.shows k e m) := by
  induction P generalizing e m with
  | leaf c =>
    rw [shows]
    split
    · exact (measurableSet_stable k m).inter (.const _)
    · exact measurableSet_above (fun _ => measurableSet_stable k) (fun _ => measurableSet_stable k) ..
  | node c P Q left right => exact measurableSet_above left right ..
  | or P Q left right => exact (left e m).union (right e m)

theorem shows_subset_stable (P : Pattern c) (late : k + P.depth ≤ n) (e : Bool) (m : ℤ) :
    P.shows k e m ⊆ stable n m := by
  induction P generalizing n e m <;> rw [depth] at late <;> rw [shows]
  case leaf =>
    split
    · exact fun t ht => stable_mono (by omega) ht.1
    · exact (above_subset_stable (fun _ _ => subset_rfl) (fun _ _ => subset_rfl) _ e).trans (stable_mono late)
  case node left right =>
    exact (above_subset_stable (k := n - 1) (left (by omega)) (right (by omega)) _ e).trans (stable_mono (by omega))
  case or left right => exact Set.union_subset (left (by omega) e m) (right (by omega) e m)

private theorem message_mem : message ℓ r u i ∈ between (-5) 5 := mem_between.2 (message_range ..)

/-- The color of a vertex, if the messages in both directions of one of its edges are stable. -/
private theorem coloring_of_stable (up : branch ℓ u i ∈ stable (r + 1) m) (down : branch ℓ (u.step i) i ∈ stable r m') :
    coloring ℓ r u = colorOf (ℓ u) (message ℓ r (u.step (i + 1)) (i + 1)) (message ℓ r (u.step (i + 2)) (i + 2))
      (pull (0 < m + m')) := by
  rw [coloring_eq ℓ r u i, ← message_of_stable up le_rfl, ← message_of_stable down le_rfl]
  exact (pull_same _ _ message_mem _ message_mem _ message_mem).1.symm

/-- **The event forces the pattern** in the coloring after `r` rounds, if the message `m'` from above is stable early
enough for its effect to reach the leaves. -/
theorem matches_of_shows {P : Pattern c} (h : branch ℓ u i ∈ P.shows k (0 < m + m') m)
    (down : branch ℓ (u.step i) i ∈ stable n m') (late : k + P.depth ≤ n) (early : n + P.depth ≤ r + 1) :
    P.Matches (coloring ℓ r) u i := by
  induction P generalizing n m m' u i
  case or left right =>
    rw [depth] at late early
    exact h.imp (left · down (by omega) (by omega)) (right · down (by omega) (by omega))
  all_goals
    have up : branch ℓ u i ∈ stable (r + 1) m := shows_subset_stable _ (by omega) _ _ h
    rw [depth] at late early
    have color := coloring_of_stable up (stable_mono (by omega) down)
    rw [shows] at h
  case leaf =>
    split_ifs at h with accepts
    · obtain rfl := message_of_stable up le_rfl
      exact color.trans ((colorOf_of_accepts _ _ _ message_mem _ message_mem accepts).trans h.2.symm)
    · obtain ⟨_, a, b, -, rfl, rfl, ha, hb⟩ := h
      rwa [message_of_stable ha (by omega), message_of_stable hb (by omega)] at color
  case node P Q left right =>
    obtain ⟨_, a, b, rfl, rfl, rfl, ha, hb⟩ := h
    have stableA : branch ℓ (u.step (i + 1)) (i + 1) ∈ stable n a := P.shows_subset_stable (by omega) _ _ ha
    have stableB : branch ℓ (u.step (i + 2)) (i + 2) ∈ stable n b := Q.shows_subset_stable (by omega) _ _ hb
    rw [message_of_stable stableA (by omega), message_of_stable stableB (by omega)] at color
    -- One round later, the messages that `u` sends down are stable too.
    have letters : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by decide
    have downA : branch ℓ u (i + 1) ∈ stable (n + 1) (Ψ (ℓ u) b m') :=
      stable_of_children (by simpa only [branch_child_false, letters]) (by simpa only [branch_child_true, letters])
    have downB : branch ℓ u (i + 2) ∈ stable (n + 1) (Ψ (ℓ u) m' a) :=
      stable_of_children (by simpa only [branch_child_false, letters]) (by simpa only [branch_child_true, letters])
    have rangeA := range_of_stable stableA
    have rangeB := range_of_stable stableB
    rw [(pull_same _ a rangeA b rangeB m' (range_of_stable down)).2] at ha
    rw [Ψ_comm _ a b, (pull_same _ b rangeB a rangeA m' (range_of_stable down)).2, Ψ_comm _ a m'] at hb
    exact ⟨color, left ha (n := n + 1) (by rwa [u.step_step]) (by omega) (by omega),
      right hb (n := n + 1) (by rwa [u.step_step]) (by omega) (by omega)⟩

/-! ## Patterns that exclude each other -/

/-- No branch shows both patterns. -/
def Excludes (P : Pattern a) (Q : Pattern b) : Prop := ∀ ⦃k e m t⦄, t ∈ P.shows k e m → t ∉ Q.shows k e m

/-- The color of the top vertex can be read off the labels. -/
private theorem color_of_shows {P : Pattern c} (h : t ∈ P.shows k e m) : if Accepts m e then c = e else
    ∃ n a b, t.child false ∈ stable n a ∧ t.child true ∈ stable n b ∧ c = colorOf (t []) a b (pull e) := by
  induction P with
  | leaf =>
    rw [shows] at h
    split_ifs at h ⊢
    · exact h.2
    · obtain ⟨_, a, b, -, rfl, rfl, ha, hb⟩ := h
      exact ⟨k, a, b, ha, hb, rfl⟩
  | node c P Q =>
    obtain ⟨_, a, b, rfl, rfl, rfl, ha, hb⟩ := h
    replace ha := P.shows_subset_stable (n := k + P.depth + Q.depth) (by omega) _ _ ha
    replace hb := Q.shows_subset_stable (n := k + P.depth + Q.depth) (by omega) _ _ hb
    split_ifs with accepts
    · exact colorOf_of_accepts _ _ a (range_of_stable ha) b (range_of_stable hb) accepts
    · exact ⟨_, a, b, ha, hb, rfl⟩
  | or _ _ left right => exact h.elim left right

namespace Excludes

variable {P : Pattern a} {Q : Pattern b} {P' : Pattern a'} {Q' : Pattern b'}

theorem of_color (differ : a ≠ b := by simp) : P.Excludes Q := fun k e m t hP hQ => by
  have first := color_of_shows hP
  have second := color_of_shows hQ
  split_ifs at first second
  · exact differ (first.trans second.symm)
  · obtain ⟨_, _, _, ha, hb, rfl⟩ := first
    obtain ⟨_, _, _, ha', hb', rfl⟩ := second
    exact differ (by rw [stable_unique ha ha', stable_unique hb hb'])

theorem left (h : P.Excludes P') : (node c P Q).Excludes (node c P' Q') := by
  rintro k e m t ⟨_, _, _, -, -, rfl, ha, hb⟩ ⟨_, _, _, -, -, rfl, ha', hb'⟩
  cases stable_unique (P.shows_subset_stable le_rfl _ _ ha) (P'.shows_subset_stable le_rfl _ _ ha')
  cases stable_unique (Q.shows_subset_stable le_rfl _ _ hb) (Q'.shows_subset_stable le_rfl _ _ hb')
  exact h ha ha'

theorem right (h : Q.Excludes Q') : (node c P Q).Excludes (node c P' Q') := by
  rintro k e m t ⟨_, _, _, -, -, rfl, ha, hb⟩ ⟨_, _, _, -, -, rfl, ha', hb'⟩
  cases stable_unique (P.shows_subset_stable le_rfl _ _ ha) (P'.shows_subset_stable le_rfl _ _ ha')
  cases stable_unique (Q.shows_subset_stable le_rfl _ _ hb) (Q'.shows_subset_stable le_rfl _ _ hb')
  exact h hb hb'

theorem symm (h : P.Excludes Q) : Q.Excludes P := fun _ _ _ _ hQ hP => h hP hQ

theorem or {Q' : Pattern b} (h : P.Excludes Q) (h' : P.Excludes Q') : P.Excludes (Q.or Q') :=
  fun _ _ _ _ hP => not_or.2 ⟨h hP, h' hP⟩

end Excludes

theorem node_excludes_boundary {P Q : Pattern c} : (node c P Q).Excludes (boundary c) :=
  .or (.right .of_color) (.left .of_color)

theorem deep_excludes_boundary : (deep c).Excludes (boundary c) :=
  .symm (.or node_excludes_boundary.symm (.or node_excludes_boundary.symm node_excludes_boundary.symm))

end Pattern

end Bisection
