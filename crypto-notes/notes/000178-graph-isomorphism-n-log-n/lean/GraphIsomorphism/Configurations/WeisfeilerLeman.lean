import GraphIsomorphism.Configurations.Definitions
import GraphIsomorphism.Configurations.Tuples

/-!
# The Weisfeiler–Leman refinement (Section 5.4)

Two colorings `R false` and `R true` of the tuples are refined together, so that their colors can be compared. A *node*
is a tuple with the name of one of them. The state is the equivalence relation "not yet told apart" on the nodes, and
the color of a node is its class once that relation has stopped shrinking.
-/

noncomputable section

namespace GraphIsomorphism.WeisfeilerLeman

open Equiv Finset

variable {V : Type}

/-- The entries of `u` at the given positions. -/
def select (positions : List ℕ) (u : List V) : List V := positions.filterMap fun i => u[i]?

theorem select_map {W : Type} (f : V → W) (positions : List ℕ) (u : List V) :
    select positions (u.map f) = (select positions u).map f := by
  simp only [select, List.map_filterMap, List.getElem?_map]

theorem select_subset (positions : List ℕ) (u : List V) : select positions u ⊆ u := fun _ h =>
  let ⟨_, _, e⟩ := List.mem_filterMap.1 h
  List.mem_of_getElem? e

theorem length_select_le (positions : List ℕ) (u : List V) : (select positions u).length ≤ positions.length :=
  List.length_filterMap_le ..

theorem exists_select {z u : List V} (sub : z ⊆ u) :
    ∃ positions, positions.length = z.length ∧ select positions u = z := by
  induction z with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a z ih =>
    obtain ⟨ha, hz⟩ := List.cons_subset.1 sub
    obtain ⟨positions, len, e⟩ := ih hz
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    exact ⟨i :: positions, congrArg (· + 1) len, (List.filterMap_cons_some hi).trans (congrArg _ e)⟩

/-- A condition on all selections of positions is a condition on all tuples of pairs of entries. There are fewer of
those when `w` exceeds the number of points. -/
theorem forall_select_iff {w : ℕ} {u v : List V} (len : u.length = v.length) (P : List V → List V → Prop) :
    (∀ positions : List ℕ, positions.length ≤ w → P (select positions u) (select positions v)) ↔
      ∀ z : List (V × V), z.length ≤ w → z ⊆ u.zip v → P (z.map Prod.fst) (z.map Prod.snd) := by
  have key (positions) : P ((select positions (u.zip v)).map Prod.fst) ((select positions (u.zip v)).map Prod.snd) ↔
      P (select positions u) (select positions v) := by
    rw [← select_map, ← select_map, List.map_fst_zip len.le, List.map_snd_zip len.ge]
  refine ⟨fun h z hz sub => ?_, fun h s hs => (key s).1 (h _ ((length_select_le ..).trans hs) (select_subset _ _))⟩
  obtain ⟨s, hs, rfl⟩ := exists_select sub
  exact (key s).2 (h s (hs.trans_le hz))

/-- A tuple, with the name of one of the two colorings. -/
abbrev Node (V : Type) : Type := Bool × List V

variable [Fintype V] [DecidableEq V] {L : Type} [DecidableEq L] (w : ℕ) (R : Bool → List V → L)

variable (V) in
/-- The nodes whose tuples have length at most `w`. -/
def nodes : Finset (Node V) := univ ×ˢ tuplesUpTo V w

/-- At first, nodes are told apart by their length, by repeated entries and by the given colors. -/
def start : Finset (Node V × Node V) :=
  {e ∈ nodes V w ×ˢ nodes V w |
    e.1.2.length = e.2.2.length ∧ #e.1.2.toFinset = #e.2.2.toFinset ∧ R e.1.1 e.1.2 = R e.2.1 e.2.2}

/-- The number of ways to extend `p` to the class of `r`. -/
def ways (E : Finset (Node V × Node V)) (p r : Node V) : ℕ := #{a | ((p.1, a :: p.2), r) ∈ E}

open Classical in
/-- One round of refinement. -/
def refine (E : Finset (Node V × Node V)) : Finset (Node V × Node V) :=
  {e ∈ E | e.1.2.length = e.2.2.length ∧ (∀ r ∈ nodes V w, ways E e.1 r = ways E e.2 r) ∧
    ∀ s : List ℕ, s.length ≤ w → ((e.1.1, select s e.1.2), (e.2.1, select s e.2.2)) ∈ E}

/-- The pairs of nodes that are never told apart. -/
def stable : Finset (Node V × Node V) := (refine w)^[#(start w R)] (start w R)

/-- The color of the tuple `u` in the refinement of `R side`. -/
def color (side : Bool) (u : List V) : Finset (Node V) := {q ∈ nodes V w | ((side, u), q) ∈ stable w R}

variable {w R} {E : Finset (Node V × Node V)} {p q r : Node V}

@[simp] theorem mem_nodes : p ∈ nodes V w ↔ p.2.length ≤ w := by
  simp only [nodes, mem_product, mem_univ, true_and, mem_tuplesUpTo]

theorem mem_start : (p, q) ∈ start w R ↔ (p.2.length ≤ w ∧ q.2.length ≤ w) ∧
    p.2.length = q.2.length ∧ #p.2.toFinset = #q.2.toFinset ∧ R p.1 p.2 = R q.1 q.2 := by
  simp only [start, mem_filter, mem_product, mem_nodes]

theorem mem_refine : (p, q) ∈ refine w E ↔ (p, q) ∈ E ∧ p.2.length = q.2.length ∧
    (∀ r ∈ nodes V w, ways E p r = ways E q r) ∧
    ∀ s : List ℕ, s.length ≤ w → ((p.1, select s p.2), (q.1, select s q.2)) ∈ E := by
  simp only [refine, mem_filter]

theorem refine_subset : refine w E ⊆ E := fun _ h => (mem_refine.1 h).1

variable (w R) in
/-- What holds in every round: the state is an equivalence relation that refines the first one, and that does not
separate a tuple from its image under an isomorphism. -/
structure Sound (E : Finset (Node V × Node V)) : Prop where
  subset : E ⊆ start w R
  symm {p q : Node V} : (p, q) ∈ E → (q, p) ∈ E
  trans {p q r : Node V} : (p, q) ∈ E → (q, r) ∈ E → (p, r) ∈ E
  canonical {i j} (σ : Perm V) : (∀ u : List V, R i u = R j (u.map σ)) → ∀ u, u.length ≤ w → ((i, u), (j, u.map σ)) ∈ E

theorem sound_start : Sound w R (start w R) where
  subset := Subset.rfl
  symm := by simp only [mem_start]; grind
  trans := by simp only [mem_start]; grind
  canonical σ iso u hu := mem_start.2 ⟨by simpa, by simp, card_equiv σ fun a => by simp, iso u⟩

theorem Sound.refine (h : Sound w R E) : Sound w R (refine w E) where
  subset := refine_subset.trans h.subset
  symm e :=
    let ⟨e, len, count, parts⟩ := mem_refine.1 e
    mem_refine.2 ⟨h.symm e, len.symm, fun r hr => (count r hr).symm, fun s hs => h.symm (parts s hs)⟩
  trans e e' :=
    let ⟨e, len, count, parts⟩ := mem_refine.1 e
    let ⟨e', len', count', parts'⟩ := mem_refine.1 e'
    mem_refine.2 ⟨h.trans e e', len.trans len', fun r hr => (count r hr).trans (count' r hr),
      fun s hs => h.trans (parts s hs) (parts' s hs)⟩
  canonical {i j} σ iso u hu := by
    refine mem_refine.2 ⟨h.canonical σ iso u hu, by simp, fun r _ => card_equiv σ fun a => ?_, fun s hs => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun e => h.trans (h.symm (h.canonical σ iso (a :: u) (mem_start.1 (h.subset e)).1.1)) e,
        fun e => h.trans (h.canonical σ iso (a :: u) (by simpa using (mem_start.1 (h.subset e)).1.1)) e⟩
    · simpa only [select_map] using h.canonical σ iso (select s u) ((length_select_le ..).trans hs)

theorem sound_iterate (n : ℕ) : Sound w R ((refine w)^[n] (start w R)) := by
  induction n with
  | zero => exact sound_start
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.refine

/-- Every round before the last removes a pair. -/
theorem refine_iterate {n : ℕ} (le : #E ≤ n) : refine w ((refine w)^[n] E) = (refine w)^[n] E := by
  induction n generalizing E with
  | zero => exact eq_of_subset_of_card_le refine_subset (le.trans (Nat.zero_le _))
  | succ n ih =>
    by_cases done : refine w E = E
    · rwa [Function.iterate_fixed done]
    · exact ih (Nat.le_of_lt_succ ((card_lt_card (lt_of_le_of_ne refine_subset done)).trans_le le))

theorem color_eq_iff {i j : Bool} {u v : List V} (hv : v.length ≤ w) :
    color w R i u = color w R j v ↔ ((i, u), (j, v)) ∈ stable w R := by
  have h : Sound w R (stable w R) := sound_iterate _
  refine ⟨fun e => ?_, fun e => filter_congr fun q _ => ⟨h.trans (h.symm e), h.trans e⟩⟩
  have self : (j, v) ∈ color w R j v :=
    mem_filter.2 ⟨mem_nodes.2 hv, by simpa using h.canonical (i := j) (j := j) 1 (by simp) v hv⟩
  exact (mem_filter.1 (e ▸ self : (j, v) ∈ color w R i u)).2

/-- An isomorphism of the given colorings is an isomorphism of the configurations. -/
theorem color_map {i j : Bool} {σ : Perm V} (iso : ∀ u : List V, R i u = R j (u.map σ)) {u : List V}
    (hu : u.length ≤ w) : color w R j (u.map σ) = color w R i u :=
  ((color_eq_iff (by simpa)).2 ((sound_iterate _).canonical σ iso u hu)).symm

/-- The new color determines the given one. -/
theorem eq_of_color_eq {i j : Bool} {u v : List V} (hv : v.length ≤ w) (e : color w R i u = color w R j v) :
    R i u = R j v :=
  (mem_start.1 ((sound_iterate _).subset ((color_eq_iff hv).1 e))).2.2.2

/-- The stable colors form a `w`-ary coherent configuration. -/
theorem isCoherent_color (two : 2 ≤ w) (i : Bool) : IsCoherent w (color w R i) := by
  have h : Sound w R (stable w R) := sound_iterate _
  have fixed {u v} (hv : v.length ≤ w) (e : color w R i u = color w R i v) :=
    mem_refine.1 (show ((i, u), (i, v)) ∈ refine w (stable w R) from (refine_iterate le_rfl).ge ((color_eq_iff hv).1 e))
  have parts {u v} (hv : v.length ≤ w) (e : color w R i u = color w R i v) :=
    (forall_select_iff (fixed hv e).2.1 fun x y => ((i, x), (i, y)) ∈ stable w R).1 (fixed hv e).2.2.2
  refine ⟨fun _ hv e => (fixed hv e).2.1, fun _ hv e p hp q hq => ?_,
    fun _ hv e z sub hz => (color_eq_iff (by simpa)).2 (parts hv e z hz sub), fun {u v} hu hv e c => ?_⟩
  · have : [p.1, q.1].toFinset.card = [p.2, q.2].toFinset.card :=
      (mem_start.1 (h.subset (parts hv e [p, q] two (by simp [hp, hq])))).2.2.1
    have one (a b : V) : a = b ↔ [a, b].toFinset.card = 1 := by by_cases h : a = b <;> simp [h]
    rw [one p.1, one p.2, this]
  · by_cases used : ∃ r, r.length ≤ w ∧ color w R i r = c
    · obtain ⟨r, hr, rfl⟩ := used
      have count (x) : {a | color w R i (a :: x) = color w R i r}.ncard = ways (stable w R) (i, x) (i, r) := by
        rw [ways, ← Set.ncard_coe_finset]
        congr 1
        ext a
        simp [color_eq_iff hr]
      rw [count, count, (fixed hv.le e).2.2.1 _ (mem_nodes.2 hr)]
    · exact congrArg _ (Set.ext fun a => ⟨fun h => absurd ⟨a :: u, hu, h⟩ used, fun h => absurd ⟨a :: v, hv, h⟩ used⟩)

end GraphIsomorphism.WeisfeilerLeman
