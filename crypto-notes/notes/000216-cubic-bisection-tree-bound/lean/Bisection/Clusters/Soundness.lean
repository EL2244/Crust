import Bisection.Background.FiniteSums
import Bisection.Certificate.Loops
import Bisection.Certificate.TableBounds
import Bisection.Certificate.WeightBounds
import Bisection.Clusters.Probability
import Bisection.Clusters.Program

/-! # The program for the patterns gives lower bounds

Each of its sums runs over events that exclude each other, because a stable branch sends only one message. -/

open MeasureTheory
open Complexity (sum_map_flatMap)

namespace Bisection.Certificate

section Lists

variable {α ι ι' : Type}

private theorem measurableSet_exists_mem [MeasurableSpace α] {E : ι → Set α} (hE : ∀ i, MeasurableSet (E i))
    (l : List ι) : MeasurableSet {t | ∃ i ∈ l, t ∈ E i} :=
  (l.finite_toSet.measurableSet_biUnion fun i _ => hE i).congr (by ext; simp)

/-- Lower bounds for events add up, if the events have distinct keys and no two keys can occur together. -/
private theorem sum_le_of_exclusive [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {l : List ι} {f : ι → ℝ}
    {key : ι → ι'} {E : ι → Set α} (hE : ∀ i, MeasurableSet (E i)) (distinct : (l.map key).Nodup)
    (exclusive : ∀ i ∈ l, ∀ j ∈ l, ∀ t ∈ E i, t ∈ E j → key i = key j) (bound : ∀ i ∈ l, f i ≤ μ.real (E i)) :
    (l.map f).sum ≤ μ.real {t | ∃ i ∈ l, t ∈ E i} := by
  induction l with
  | nil => exact measureReal_nonneg
  | cons i l ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    have apart : Disjoint (E i) {t | ∃ j ∈ l, t ∈ E j} := Set.disjoint_left.2 fun t ht ⟨j, hj, ht'⟩ =>
      new (exclusive i (.head _) j (.tail _ hj) t ht ht' ▸ List.mem_map_of_mem hj)
    have rest := ih distinct (fun a ha b hb => exclusive a (.tail _ ha) b (.tail _ hb)) fun a ha => bound a (.tail _ ha)
    simp only [List.mem_cons, exists_eq_or_imp]
    exact (add_le_add (bound i (.head _)) rest).trans_eq (measureReal_union apart (measurableSet_exists_mem hE l)).symm

private theorem nth_map_idxOf [BEq ι] [LawfulBEq ι] {l : List ι} {i : ι} (h : i ∈ l) (f : ι → α) (default : α) :
    nth (l.map f) (l.idxOf i) default = f i := by
  simp [List.idxOf_lt_length_of_mem h]

end Lists

/-- Each table of the family is a lower bound for `P` of the event with its edge color and message. -/
structure Family.Bounds (F : Family) (A : Bool → ℤ → Set Branch) : Prop where
  tidy : F.IsTidy
  le : ∀ a ∈ F, ∀ x z, a.table.value x z ≤ (gridP x z).real (A a.edge a.message)

/-- Each of the sums is a lower bound for `D` of the event with its edge color and message. -/
structure Sums.Bounds (s : Sums) (A : Bool → ℤ → Set Branch) : Prop where
  le : ∀ e m x y, total (s e m) x y ≤ (gridD x y).real (A e m)

variable {k : ℕ} {a b c : Bool} {F G : Family} {s s' : Sums} {P : Pattern a} {Q : Pattern b}

/-! ## Stable branches -/

theorem le_densityCeiling {x z : ℤ} (inside : -176 < x ∧ x ≤ 176 ∧ -448 ≤ x + z) :
    density x ≤ densityCeiling.value x z := by
  have small : ∀ x ∈ between (-176) 176, densityAbove x / 2 ^ 20 + 1 < 2 ^ 34 := by decide +kernel
  rw [densityCeiling, Table.value_const _ inside, Nat.mod_eq_of_lt (small x (mem_between.2 (by omega)))]
  have bound := le_densityAbove x
  generalize densityAbove x = n at *
  have : (n : ℝ) ≤ 2 ^ 20 * (n / 2 ^ 20 + 1 : ℕ) := by exact_mod_cast (by omega : n ≤ 2 ^ 20 * (n / 2 ^ 20 + 1))
  linarith

/-- **The inequality (A.1),** for `P` in place of `D`. -/
theorem Family.stable_bounds {tail : Bool → ℤ → Table}
    (h : ∀ c m, -5 ≤ m ∧ m ≤ 5 → ∀ x z, (tail c m).value x z ≤ (gridP x z).real {t | m ≤ favor c k t}) :
    (Family.stable tail).Bounds fun _ => Bisection.stable k := by
  refine ⟨of_decide_eq_true rfl, fun a ha x z => ?_⟩
  simp only [Family.stable, List.mem_flatMap, List.mem_map, mem_between] at ha
  obtain ⟨e, -, m, hm, rfl⟩ := ha
  simp only [Table.value_monus]
  refine max_le ?_ measureReal_nonneg
  by_cases inside : -176 < x ∧ x ≤ 176 ∧ -448 ≤ x + z
  · have blue : MeasurableSet {t | -m ≤ favor false k t} := measurable_favor false k (.of_discrete (s := {n | -m ≤ n}))
    have cover : {t | m ≤ favor true k t} ⊆ Bisection.stable k m ∪ {t | -m ≤ favor false k t}ᶜ :=
      fun t red => or_not_of_imp fun blue => Bool.forall_bool.2 ⟨blue, red⟩
    have union := (measureReal_mono (μ := gridP x z) cover).trans (measureReal_union_le _ _)
    have whole := measureReal_add_measureReal_compl (μ := gridP x z) blue
    rw [gridP_univ] at whole
    linarith [h true m hm x z, h false (-m) (by omega) x z, le_densityCeiling inside,
      le_max_left (densityCeiling.value x z - (tail false (-m)).value x z) 0]
  · rw [Table.value_eq_zero _ inside]
    exact (sub_nonpos.2 (le_max_right _ _)).trans measureReal_nonneg

/-! ## One vertex -/

/-- **The sum (A.2),** for any events that make their branches stable. -/
theorem Family.Bounds.above {A B : Bool → ℤ → Set Branch} {n n' : ℕ} (hF : F.Bounds A) (hG : G.Bounds B)
    (hA : ∀ e m, MeasurableSet (A e m)) (hB : ∀ e m, MeasurableSet (B e m))
    (stableA : ∀ e m, A e m ⊆ Bisection.stable n m) (stableB : ∀ e m, B e m ⊆ Bisection.stable n' m) :
    (Sums.node c F G).Bounds (above c A B) := by
  refine ⟨fun e m x y => ?_⟩
  have partner {l a b} (h : b ∈ partners c e m l a G) := of_decide_eq_true (List.mem_filter.1 h).2
  -- The partners of an entry make up one event for the second branch.
  let second (l a) : Set Branch := {t | ∃ b ∈ partners c e m l a G, t ∈ B b.edge b.message}
  have hsecond (l a) : MeasurableSet (second l a) := measurableSet_exists_mem (fun _ => hB _ _) _
  have second_le (l a x z) :
      (Table.sum ((partners c e m l a G).map (·.table))).value x z ≤ (gridP x z).real (second l a) := by
    have part : (partners c e m l a G).Sublist G := List.filter_sublist
    refine (Table.value_sum_le (by have := part.length_le.trans hG.tidy.2; rw [List.length_map]; omega) x z).trans ?_
    rw [List.map_map]
    refine sum_le_of_exclusive (fun _ => hB _ _) (hG.tidy.1.sublist (part.map _)) (fun b hb b' hb' t ht ht' => ?_)
      fun b hb => hG.le b (part.mem hb) x z
    rw [← (partner hb).2.2.1, ← (partner hb').2.2.1, stable_unique (stableB _ _ ht) (stableB _ _ ht')]
  -- Each term has its event, and a branch determines the label and the entry of the term.
  let event (l) (a : Entry) : Set Branch := Branch.node l (A a.edge a.message) (second l a)
  have hevent (l a) : MeasurableSet (event l a) := Branch.measurableSet_node l (hA _ _) (hsecond l a)
  rw [Sums.node, total, sum_map_flatMap]
  refine (sum_le_of_exclusive (μ := gridD x y) (key := id) (fun l => measurableSet_exists_mem (hevent l) F)
    (by decide) ?_ fun l _ => ?_).trans (measureReal_mono ?_)
  · rintro l - l' - t ⟨_, -, top, -⟩ ⟨_, -, top', -⟩
    exact top.symm.trans top'
  · rw [sum_map_flatMap]
    refine sum_le_of_exclusive (hevent l) hF.tidy.1 ?_ fun a ha => ?_
    · rintro a - a' - t ⟨-, inA, b, hb, inB⟩ ⟨-, inA', b', hb', inB'⟩
      rw [← (partner hb).2.1, ← (partner hb').2.1, stable_unique (stableA _ _ inA) (stableA _ _ inA'),
        stable_unique (stableB _ _ inB) (stableB _ _ inB')]
    · cases (partners c e m l a G).isEmpty
      · exact (add_zero _).trans_le (vertexSum_le (hA _ _) (hsecond l a) l (Table.value_nonneg _) (Table.value_nonneg _)
          (hF.le a ha) (second_le l a) x y)
      · exact measureReal_nonneg
  · rintro t ⟨l, -, a, -, top, inA, b, hb, inB⟩
    obtain ⟨sends, edgeA, edgeB, color⟩ := partner hb
    exact ⟨l, _, _, sends, color, top, edgeA ▸ inA, edgeB ▸ inB⟩

theorem Family.Bounds.node (hF : F.Bounds (P.shows k)) (hG : G.Bounds (Q.shows k)) :
    (Sums.node c F G).Bounds ((Pattern.node c P Q).shows k) :=
  hF.above hG (P.measurableSet_shows k) (Q.measurableSet_shows k) (P.shows_subset_stable le_rfl)
    (Q.shows_subset_stable le_rfl)

theorem Sums.Bounds.or {Q : Pattern a} (h : s.Bounds (P.shows k)) (h' : s'.Bounds (Q.shows k))
    (excludes : P.Excludes Q) : (s.or s').Bounds ((P.or Q).shows k) := by
  refine ⟨fun e m x y => ?_⟩
  rw [Pattern.shows, measureReal_union (Set.disjoint_left.2 fun _ ht => excludes ht) (Q.measurableSet_shows ..),
    Sums.or, total, List.map_append, List.sum_append]
  exact add_le_add (h.le ..) (h'.le ..)

theorem Family.Bounds.mixed (hF : F.Bounds (P.shows k)) (hG : G.Bounds (Q.shows k))
    (excludes : P.Excludes Q := by exact .of_color) : (Sums.mixed c F G).Bounds ((Pattern.mixed c P Q).shows k) :=
  (hF.node hG).or (hG.node hF) excludes.left

theorem Family.Bounds.deep (hF : F.Bounds ((Pattern.interior c).shows k))
    (hG : G.Bounds ((Pattern.boundary c).shows k)) : (Sums.deep c F G).Bounds ((Pattern.deep c).shows k) :=
  have excludes : (Pattern.interior c).Excludes (Pattern.boundary c) := Pattern.node_excludes_boundary
  (hF.node hF).or (hF.mixed hG excludes) (.or excludes.right excludes.left)

/-- From `D` to `P`. -/
theorem Family.Tabulates.bounds (hF : F.Tabulates s) (h : s.Bounds (P.shows k)) : F.Bounds (P.shows k) := by
  obtain ⟨tidy, keep, rfl⟩ := hF
  refine ⟨tidy, List.forall_mem_map.2 fun key kept x z => (Table.value_ofList_nth_le ..).trans ?_⟩
  refine (tablesOf_le _ (by decide) ..).trans (arcSum_le (P.measurableSet_shows ..) ?_ x z)
  rw [nth_map_idxOf kept]
  exact h.le _ _

/-- The tables of a leaf: those of the stable branches that accept its color, and the few that are computed. -/
theorem Family.Bounds.leaf (h : F.Bounds fun _ => Bisection.stable k) (hG : G.Tabulates (.opposed c F))
    (tidy : Family.IsTidy (F.accepting c ++ G) := by decide) :
    Family.Bounds (F.accepting c ++ G) ((Pattern.leaf c).shows k) := by
  refine ⟨tidy, List.forall_mem_append.2 ⟨fun a ha x z => ?_, (hG.bounds ⟨fun e m x y => ?_⟩).le⟩⟩
  · obtain ⟨inF, rfl, accepts⟩ := (List.mem_filter.1 ha).imp_right of_decide_eq_true
    rw [Pattern.shows, ite_eq_left accepts]
    exact (h.le a inF x z).trans (measureReal_mono fun t ht => ⟨ht, rfl⟩)
  · rw [Sums.opposed, Pattern.shows]
    split
    · exact measureReal_nonneg
    · exact (h.above h (fun _ => measurableSet_stable k) (fun _ => measurableSet_stable k) (fun _ _ => subset_rfl)
        fun _ _ => subset_rfl).le ..

/-! ## The edge -/

/-- From `D` for two patterns to the probability that they meet at an edge. -/
theorem Sums.Bounds.edge (h : s.Bounds (P.shows k)) (h' : s'.Bounds (Q.shows k)) {e : Bool} {ms ms' : List ℤ} {n : ℕ}
    (computed : n ≤ edgeBound e s ms s' ms') (distinct : ms.Nodup ∧ ms'.Nodup := by decide) :
    κ ^ 2 * (n / 10 ^ 6) ≤ patternProbability k P Q := by
  have scaled {N : ℕ} (h : n ≤ 10 ^ 6 * N / 2 ^ 80) : κ ^ 2 * (n / 10 ^ 6) ≤ κ ^ 2 * (N / 2 ^ 80) := by
    have : (n : ℝ) * 2 ^ 80 ≤ 10 ^ 6 * N := by exact_mod_cast (Nat.le_div_iff_mul_le (by decide)).1 h
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg κ)
  rw [edgeBound] at computed
  refine (scaled computed).trans ((edgeTotal_le _ (by decide) _ _ ?_).trans ?_)
  · refine List.forall_mem_flatMap.2 fun m _ => List.forall_mem_map.2 fun m' hm' => ?_
    rw [List.length_map]
    exact List.idxOf_lt_length_of_mem (by simpa using (List.mem_filter.1 hm').1)
  rw [sum_map_flatMap]
  refine (sum_le_of_exclusive (μ := gaussians Site) (key := id) (E := fun m => {Z | ∃ m', Z ∈ meet k P Q m m'})
    (fun m => (Measurable.exists fun m' => (measurableSet_meet k P Q m m').mem).setOf) (by simpa using distinct.1)
    (fun m _ n _ Z ⟨_, hm⟩ ⟨_, hn⟩ => (meet_unique hm hn).1) fun m hm => ?_).trans
    (measureReal_mono fun Z ⟨m, _, hZ⟩ => ⟨m, hZ⟩)
  rw [List.map_map]
  refine (sum_le_of_exclusive (μ := gaussians Site) (key := id) (measurableSet_meet k P Q m)
    (by simpa using distinct.2.filter _) (fun m _ n _ Z hm hn => (meet_unique hm hn).2) fun m' hm' => ?_).trans
    (measureReal_mono fun Z ⟨m', _, hZ⟩ => ⟨m', hZ⟩)
  rw [Function.comp_apply, nth_map_idxOf (by simpa), nth_map_idxOf (by simpa using (List.mem_filter.1 hm').1)]
  obtain rfl := of_decide_eq_true (List.mem_filter.1 hm').2
  exact edgeSum_le (P.measurableSet_shows ..) (Q.measurableSet_shows ..) (total_nonneg _) (h.le _ m) (h'.le _ m') root 0

end Bisection.Certificate
