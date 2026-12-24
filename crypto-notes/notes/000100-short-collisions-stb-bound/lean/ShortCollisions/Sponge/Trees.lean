import ShortCollisions.Planting.Guides

/-!
# What lies below a vertex of the offline graph

An edge of the permutation is a pair of points `e = (input, output)`. Its tail is `e.1.2`, its head `e.2.2` and its label `e.2.1`.

A walk of at most `d + 2` blocks that enters the offline graph at `y` makes its last step within distance `d` of `y`, so we look no
further than that. In this way one argument gives both theorems on the sponge: for two blocks `d = 0`, and only the edges out of `y`
matter. The paper uses components for longer messages, where we use descendants.
-/

noncomputable section
namespace ShortCollisions.Sponge
open Cryptography Fintype

/-- An input and an output of the permutation. -/
abbrev Edge (G V : Type) : Type := (G × V) × (G × V)

variable {G V I : Type} (D : Edge G V → Prop) (d : ℕ) (n : ℝ)

/-- A walk of at most `j` edges of `D` leads from `y` to the vertex. -/
inductive Reaches (y : V) : ℕ → V → Prop
  | refl (j : ℕ) : Reaches y j y
  | step {j : ℕ} {e : Edge G V} : Reaches y j e.1.2 → D e → Reaches y (j + 1) e.2.2

/-- The edges that a walk can use after `y`. -/
def Below (y : V) (e : Edge G V) : Prop := D e ∧ Reaches D y d e.1.2

/-- Those that it can use before its last step. -/
def Inner (y : V) (e : Edge G V) : Prop := D e ∧ ∃ j < d, Reaches D y j e.1.2

/-- The labels and the vertices that a walk through `y` can put to use. -/
def Shows (y : V) : G ⊕ V → Prop
  | .inl label => ∃ e, Below D d y e ∧ e.2.1 = label
  | .inr v => Reaches D y d v

section
variable {D d} {y v : V} {e : Edge G V} {i j : ℕ}

theorem Reaches.of_le (h : Reaches D y i v) (le : i ≤ j) : Reaches D y j v := by
  induction h generalizing j with
  | refl => exact .refl j
  | step _ edge ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (ih (by omega)).step edge

theorem Inner.below (h : Inner D d y e) : Below D d y e := ⟨h.1, h.2.elim fun _ h => h.2.of_le h.1.le⟩

theorem Inner.reaches (h : Inner D d y e) : Reaches D y d e.2.2 := h.2.elim fun _ h' => (h'.2.step h.1).of_le h'.1

theorem Reaches.last (h : Reaches D y d v) : v = y ∨ ∃ e, Inner D d y e ∧ v = e.2.2 := by
  cases h with
  | refl => exact .inl rfl
  | step h edge => exact .inr ⟨_, ⟨edge, _, Nat.lt_succ_self _, h⟩, rfl⟩

theorem Reaches.first (h : Reaches D y j v) : (∃ e, D e ∧ v = e.1.2) → ∃ e, D e ∧ y = e.1.2 := by
  induction h with
  | refl => exact id
  | step _ edge ih => exact fun _ => ih ⟨_, edge, rfl⟩

theorem Below.first (h : Below D d y e) : ∃ e, D e ∧ y = e.1.2 := h.2.first ⟨e, h.1, rfl⟩

end

variable [Fintype G] [Fintype V]

/-- Below `y` are at most `n` edges, with distinct labels, and the inner ones form a tree. -/
structure Good (y : V) : Prop where
  small : count (Below D d y) ≤ n
  labels : {e | Below D d y e}.InjOn (·.2.1)
  heads : {e | Inner D d y e}.InjOn (·.2.2)
  acyclic : ∀ e, Inner D d y e → e.2.2 ≠ y

/-- A vertex is critical if it is not good, or shows a label or a vertex that the online run has already seen. -/
def Critical (seen : G ⊕ V → Prop) (y : V) : Prop := ¬Good D d n y ∨ ∃ m, Shows D d y m ∧ seen m

/-- The number of edges below `y`, if it is good. -/
def size (y : V) : ℝ := ind (Good D d n y) * count (Below D d y)

variable {n}

theorem size_nonneg (y : V) : 0 ≤ size D d n y := mul_nonneg (ind_nonneg _) (count_nonneg _)

theorem size_le (hn : 0 ≤ n) (y : V) : size D d n y ≤ n := (ind_mul_le_ind_mul Good.small).trans (ind_mul_le _ hn)

theorem count_tails_le : (count fun y : V => ∃ e, D e ∧ y = e.1.2) ≤ count D := count_le_of_surj (·.1.2) fun _ h => h

/-- Only the tails of `D` have anything below them, and for `d = 0` each edge is below just one vertex. -/
theorem sum_size_le (hn : 0 ≤ n) : ∑ y, size D d n y ≤ count D * (1 + ind (d ≠ 0) * n) := by
  by_cases flat : d = 0
  · subst flat
    calc ∑ y, size D 0 n y ≤ ∑ y, count (Below D 0 y) := Finset.sum_le_sum fun y _ => ind_mul_le _ (count_nonneg _)
      _ ≤ count D := by
          have top {y e} (h : Below D 0 y e) : e.1.2 = y := h.2.last.resolve_right fun ⟨_, ⟨_, _, lt, _⟩, _⟩ => by omega
          rw [sum_count_comm]
          exact Finset.sum_le_sum fun e _ => count_le_ind (fun _ _ h h' => (top h).symm.trans (top h')) fun _ h => h.1
      _ = _ := by simp
  · calc ∑ y, size D d n y ≤ ∑ y : V, ind (∃ e, D e ∧ y = e.1.2) * n := Finset.sum_le_sum fun y _ => by
          by_cases tail : ∃ e, D e ∧ y = e.1.2
          · rw [ind_of tail, one_mul]; exact size_le D d hn y
          · rw [ind_of_not tail, size, count_eq_zero fun e (h : Below D d y e) => tail h.first]; simp
      _ ≤ _ := by
          rw [← Finset.sum_mul, ind_of flat]
          exact mul_le_mul (count_tails_le D) (by linarith) hn (count_nonneg _)

theorem count_labels_le (y : V) : (count fun label => Good D d n y ∧ Shows D d y (.inl label)) ≤ size D d n y := by
  by_cases good : Good D d n y
  · rw [size, ind_of good, one_mul]
    exact count_le_of_surj (·.2.1) fun _ ⟨_, e, below, h⟩ => ⟨e, below, h.symm⟩
  · simp [size, good]

/-! ## The hint -/

/-- The notes on `y` list the inputs of the edges below it and the heads of the inner ones. If there are more than `k` edges, the only
note is the warning `none`. -/
def notes (k : ℝ) (y : V) : Option ((G × V) ⊕ V) → Prop
  | none => k < count (Below D d y)
  | some (.inl x) => count (Below D d y) ≤ k ∧ ∃ e, Below D d y e ∧ x = e.1
  | some (.inr v) => count (Below D d y) ≤ k ∧ ∃ e, Inner D d y e ∧ v = e.2.2

/-- Only a tail has notes: two for each edge below it, or the warning. -/
theorem count_notes_le {k : ℝ} (hk : 0 ≤ k) (y : V) : count (notes D d k y) ≤ ind (∃ e, D e ∧ y = e.1.2) * (1 + 2 * k) := by
  by_cases tail : ∃ e, D e ∧ y = e.1.2
  · rw [ind_of tail, one_mul]
    by_cases small : count (Below D d y) ≤ k
    · have cover := count_le_mul (p := notes D d k y) (q := Below D d y) (k := 2)
        (r := fun e item => item = some (.inl e.1) ∨ item = some (.inr e.2.2))
        (by
          rintro (_ | x | v) h
          · exact (small.not_gt h).elim
          · obtain ⟨e, below, rfl⟩ := h.2; exact ⟨e, below, .inl rfl⟩
          · obtain ⟨e, inner, rfl⟩ := h.2; exact ⟨e, inner.below, .inr rfl⟩)
        fun e _ => (count_le_add fun _ h => h).trans (by rw [count_eq, count_eq]; norm_num)
      linarith
    · have only := count_mono (p := notes D d k y) (q := (· = none)) (by
        rintro (_ | x | v) h
        exacts [rfl, (small h.1).elim, (small h.1).elim])
      rw [count_eq] at only
      linarith
  · have empty (e) : ¬Below D d y e := fun h => tail h.first
    rw [ind_of_not tail, zero_mul]
    refine (count_eq_zero ?_).le
    rintro (_ | x | v) h
    · exact hk.not_gt (lt_of_lt_of_eq h (count_eq_zero empty))
    · exact h.2.elim fun e h => empty e h.1
    · exact h.2.elim fun e h => empty e h.1.below

variable [Nonempty G] [Nonempty V] (E : Exploration (randomPermutation G V) I)

/-- The edges that the sequence `E` queries. -/
def graph (π : Equiv.Perm (G × V)) (e : Edge G V) : Prop := E.Reveals π (true, e.1) ∧ π e.1 = e.2

theorem determines_graph : E.Determines (graph E) := fun π π' same => by
  ext e
  rw [graph, same.reveals_iff]
  exact and_congr_right fun known => by rw [show π' e.1 = π e.1 from same.of_reveals known]

theorem count_graph_le [Fintype I] (π : Equiv.Perm (G × V)) : count (graph E π) ≤ card I :=
  count_le_card_of_surj (fun i => (inputOf π (E.query π i), π (inputOf π (E.query π i)))) fun e ⟨⟨i, same⟩, h⟩ =>
    ⟨i, by rw [show inputOf π (E.query π i) = e.1 from (inputOf_eq_iff π _ (true, e.1)).2 same, h]⟩

/-- A forward query is safe if it starts in the noted tree of `y` and is not one of its edges. -/
def guide (k : ℝ) : Guide E (Option ((G × V) ⊕ V)) where
  notes π := notes (graph E π) d k
  Safe y τ q := ¬τ none ∧ q.1 = true ∧ (q.2.2 = y ∨ τ (some (.inr q.2.2))) ∧ ¬τ (some (.inl q.2))
  determined π π' same := by simp only [determines_graph E π π' same]
  sound := by
    rintro π y ⟨_, x⟩ ⟨noted, rfl, inside, unlisted⟩ known
    refine unlisted ⟨not_lt.1 noted, (x, π x), ⟨⟨known, rfl⟩, ?_⟩, rfl⟩
    rcases inside with top | ⟨_, e, inner, head⟩
    · exact (show x.2 = y from top) ▸ .refl d
    · exact (show x.2 = e.2.2 from head) ▸ inner.reaches

/-- If the tree of `y` is small enough to be noted, every new forward query from it is safe. -/
theorem guide_safe {k : ℝ} {π : Equiv.Perm (G × V)} {y : V} {x : G × V} (small : count (Below (graph E π) d y) ≤ k)
    (inside : Reaches (graph E π) y d x.2) (new : ¬E.Reveals π (true, x)) :
    (guide d E k).Safe y ((guide d E k).notes π y) (true, x) :=
  ⟨small.not_gt, rfl, inside.last.imp_right fun h => ⟨small, h⟩,
    fun ⟨_, _, below, (h : x = _)⟩ => new (h ▸ below.1.1)⟩

/-- A uniform vertex has few notes, since it is rarely a tail. -/
theorem mean_notes_le [Fintype I] {k : ℝ} (hk : 0 ≤ k) (π : Equiv.Perm (G × V)) :
    ((unif V).ex fun y => count ((guide d E k).notes π y)) ≤ card I * (1 + 2 * k) / card V := by
  rw [ex_unif]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun y _ => count_notes_le _ d hk y).trans ?_) (Nat.cast_nonneg _)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((count_tails_le _).trans (count_graph_le E π)) (by positivity)

end ShortCollisions.Sponge
