import ShortCollisions.Sponge.Families

/-!
# Few critical vertices are roots

The selection lemma deals with the critical vertices that are answers in the extended sequence. The others are its roots, and we
count them directly. Apart from two for each accident, they have disjoint trees of forward edges. Few of those trees can be large.
Their labels are random, so few of them repeat a label or show one that the online run has seen.
-/

noncomputable section
namespace ShortCollisions.Sponge
open Real Cryptography Fintype

variable {G V I : Type} [Fintype G] [Fintype V] [Nonempty G] [Nonempty V] [Fintype I] (E : Exploration (randomPermutation G V) I)
  (F : Equiv.Perm (G × V)) (T : ℕ)

/-- `j` is an earlier query of the same family as `i`. -/
def Elder (i j : I) : Prop := E.rank j < E.rank i ∧ ∃ y, Source E F j y ∧ Source E F i y

/-- The query at `i` has at most `T` elders, and `r` has the label of one of them. -/
def Inherited (i : I) (r : G × V) : Prop := count (Elder E F i) ≤ T ∧ ∃ j, Elder E F i j ∧ r.1 = (E.answer F j).1

/-- A new query that repeats a label of its small family. -/
def Twin (i : I) : Prop := E.New F i ∧ Inherited E F T i (E.answer F i)

/-- Few of a family of disjoint sets are large. -/
theorem count_large_le {α β : Type} [Fintype α] [Fintype β] {part : α → β → Prop} {whole : β → Prop} {n : ℝ} (hn : 0 < n)
    (disjoint : ∀ b a a', part a b → part a' b → a = a') (sub : ∀ b a, part a b → whole b) :
    (count fun a => n < count (part a)) ≤ count whole / n := by
  rw [le_div_iff₀ hn, count, Finset.sum_mul]
  calc ∑ a, ind (n < count (part a)) * n ≤ ∑ a, count (part a) :=
        Finset.sum_le_sum fun a _ => (ind_mul_le_ind_mul le_of_lt).trans (ind_mul_le _ (count_nonneg _))
    _ ≤ count whole := (sum_count_comm part).le.trans (Finset.sum_le_sum fun b _ => count_le_ind (disjoint b) (sub b))

theorem count_or_le_add {α : Type} [Fintype α] {p q : α → Prop} {a b : ℝ} (hp : count p ≤ a) (hq : count q ≤ b) :
    (count fun x => p x ∨ q x) ≤ a + b := (count_le_add fun _ h => h).trans (add_le_add hp hq)

variable {E F T} {D : Edge G V → Prop} {d : ℕ} {n : ℝ} {seen : G ⊕ V → Prop} {y : V}

/-- The six ways in which a root can be critical: it is unlucky, its tree is large, its family is large, its family repeats a label,
its family has a label that has been seen, or its tree has a vertex that has been seen. -/
theorem critical_root_cases (sub : ∀ e, D e → graph E F e) (critical : Critical D d n seen y) (root : ¬E.IsAnswer F y) :
    (d ≠ 0 ∧ Unlucky E F y) ∨ (n < count fun e => D e ∧ Belongs E F y e.1.2) ∨ (T < count (Source E F · y)) ∨
      (∃ i, Twin E F T i ∧ Source E F i y) ∨ (∃ i, (E.New F i ∧ seen (.inl (E.answer F i).1)) ∧ Source E F i y) ∨
      ∃ m, seen m ∧ ∃ v, m = .inr v ∧ Belongs E F y v := by
  by_contra none
  simp only [not_or] at none
  obtain ⟨lucky, small, family, twins, labels, vertices⟩ := none
  -- If none of the six holds, every edge below `y` is a forward query of its family.
  have belongs {v} (h : Reaches D y d v) : Belongs E F y v := h.belongs sub root (not_and.1 lucky)
  have grown {e} (h : Below D d y e) : ∃ i, Grown E F y e i := (belongs h.2).grown (sub e h.1)
  have clean {e i} (h : Inner D d y e) (grown : Grown E F y e i) : ¬Spoiled E F e.2.2 :=
    ((belongs h.reaches).resolve_left fun top => root (top.1 ▸ grown.isAnswer)).1
  rcases critical with bad | ⟨label | v, shows, old⟩
  · refine bad ⟨(count_mono fun e h => ⟨h.1, belongs h.2⟩).trans (not_lt.1 small), fun e h e' h' same => ?_,
      fun e (h : Inner ..) e' (h' : Inner ..) (same : e.2.2 = e'.2.2) => ?_,
      fun e h top => (grown h.below).elim fun _ g => root (top ▸ g.isAnswer)⟩
    -- Of two edges with the same label, the later would be a twin.
    · have ordered {e e' i j} (g : Grown E F y e i) (g' : Grown E F y e' j) (same : e.2.1 = e'.2.1) : E.rank i ≤ E.rank j :=
        not_lt.1 fun lt => twins ⟨i, ⟨g.new,
          (count_mono fun k ⟨_, _, hk, hi⟩ => hi.unique g.source ▸ hk).trans (not_lt.1 family),
          j, ⟨lt, y, g'.source, g.source⟩, by rw [g.answer, g'.answer, same]⟩, g.source⟩
      obtain ⟨i, g⟩ := grown h
      obtain ⟨j, g'⟩ := grown h'
      obtain rfl : i = j := E.rank_injective (le_antisymm (ordered g g' same) (ordered g' g same.symm))
      exact g.edge_eq g'
    -- An inner head is not spoiled, so only one query returns it.
    · obtain ⟨i, g⟩ := grown h.below
      obtain ⟨j, g'⟩ := grown h'.below
      obtain rfl : i = j := (g.introduces (clean h g)).unique (same ▸ g'.introduces (clean h' g'))
      exact g.edge_eq g'
  · obtain ⟨e, below, rfl⟩ := shows
    obtain ⟨i, g⟩ := grown below
    exact labels ⟨i, ⟨g.new, g.answer ▸ old⟩, g.source⟩
  · exact vertices ⟨_, old, v, rfl, belongs shows⟩

/-- The critical roots, counted in the order of those six cases. Each query has one source, and each vertex belongs to one root. -/
theorem count_critical_roots_le (sub : ∀ e, D e → graph E F e) (hn : 0 < n) (hT : 1 ≤ T) :
    (count fun y => Critical D d n seen y ∧ ¬E.IsAnswer F y) ≤
      ind (d ≠ 0) * (2 * count (Accident E F)) + (count D / n + (card I / T + (count (Twin E F T) +
        ((count fun i => E.New F i ∧ seen (.inl (E.answer F i).1)) + count seen)))) := by
  have sources (p : I → Prop) : (count fun y => ∃ i, p i ∧ Source E F i y) ≤ count p :=
    (count_le_mul (q := p) (r := Source E F) (fun _ h => h) fun _ _ => count_le_one fun _ _ => Source.unique).trans (mul_one _).le
  refine (count_mono fun y h => critical_root_cases (T := T) sub h.1 h.2).trans (count_or_le_add ?_ (count_or_le_add ?_
    (count_or_le_add ?_ (count_or_le_add (sources _) (count_or_le_add (sources _) ?_)))))
  · by_cases deep : d = 0
    · simp [deep]
    · simpa [deep] using count_unlucky_le
  · exact count_large_le hn (fun _ _ _ h h' => h.2.unique h'.2) fun _ _ h => h.1
  · rw [← count_true]
    exact count_large_le (part := fun y i => Source E F i y) (Nat.cast_pos.2 hT) (fun _ _ _ => Source.unique) fun _ _ _ => trivial
  · refine (count_le_mul (fun _ h => h) fun m _ => count_le_one ?_).trans (mul_one _).le
    rintro y y' ⟨v, rfl, h⟩ ⟨_, ⟨⟩, h'⟩
    exact h.unique h'

/-! ## Three bets -/

theorem pr_label (p : G → Prop) : ((unif (G × V)).pr fun r => p r.1) = count p / card G :=
  (pr_unif_fst p).trans (pr_unif_eq_count p)

section
variable (E T) (room : 2 * (1 * card I) ≤ card (G × V))
include room

/-- Among `P` queries there are about `P² / N` accidents. -/
theorem accidents_tail : ExpTail fun F => count (Accident E F) - 4 * (card I * ((card I + card I) / card V)) :=
  E.hits room (target := fun F i r => Occurred E F i r.2) (fun _ _ _ same => funext fun _ => propext (occurred_congr same))
    fun F i => ((randomPermutation G V).pr_vertex (Occurred E F i)).le.trans <| div_le_div_of_nonneg_right
      (count_or_le_add (count_le_card_of_surj (fun j => (E.answer F j).2) fun _ ⟨j, h⟩ => ⟨j, h.2⟩)
        (count_le_card_of_surj (fun j => (E.query F j).2.2) fun _ ⟨j, h⟩ => ⟨j, h.2⟩)) (Nat.cast_nonneg _)

/-- About `P T / R` of them are twins. -/
theorem twins_tail : ExpTail fun F => count (Twin E F T) - 4 * (card I * (T / card G)) := by
  refine E.hits room (target := fun F => Inherited E F T) (fun F F' i same => ?_) fun F i => ?_
  · have elders : Elder E F' i = Elder E F i := funext fun j => propext <| and_congr_right fun lt =>
      exists_congr fun y => and_congr (source_congr (same.mono lt.le)) (source_congr same)
    ext r
    simp only [Inherited, elders]
    exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun elder => by rw [same.answer_eq elder.1]
  · refine (pr_label (V := V) fun label => count (Elder E F i) ≤ T ∧ ∃ j, Elder E F i j ∧ label = (E.answer F j).1).le.trans
      (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    by_cases few : count (Elder E F i) ≤ T
    · exact (count_le_of_surj (fun j => (E.answer F j).1) fun _ h => h.2).trans few
    · simp [few]

/-- About `P |Z| / R` of them have their label in a fixed set `Z`. -/
theorem labels_tail (Z : G → Prop) :
    ExpTail fun F => (count fun i => E.New F i ∧ Z (E.answer F i).1) - 4 * (card I * (count Z / card G)) :=
  E.hits room (target := fun _ _ r => Z r.1) (fun _ _ _ _ => rfl) fun _ _ => (pr_label Z).le

end

end ShortCollisions.Sponge
