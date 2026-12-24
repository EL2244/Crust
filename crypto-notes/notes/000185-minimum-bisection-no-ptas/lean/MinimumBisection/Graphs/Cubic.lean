import MinimumBisection.Background.Numbering
import MinimumBisection.Statements
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Three-regular graphs

The paper cites a reduction of Berman and Karpinski. We prove one in the same spirit, which exactly doubles the size of every
small bisection, and so keeps the factor.

Each vertex becomes a *cloud* of `N` cycles of length `N`. Within a cloud, node `j` of cycle `i` is joined to node `i` of
cycle `j`. Node `i` of cycle `i` is a *port*, and its third edge goes to another port. Every edge of the old graph becomes two
edges between ports, and the ports that are left over are paired up within their cloud. It does not pay to split a cloud:
every cycle that strays from the side of its cloud costs an edge inside the cloud, and saves at most the edge at its port.
-/

noncomputable section

namespace MinimumBisection.Cubic

open Complexity Finset

open Classical in
/-- 1 if the step from `x` to `y` leaves `S`, and 0 otherwise. -/
def leaves {V : Type} (S : Finset V) (x y : V) : ℕ := if x ∈ S ∧ y ∉ S then 1 else 0

theorem cutSize_eq_sum_leaves {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) :
    G.cutSize S = ∑ x, ∑ y ∈ G.neighborFinset x, leaves S x y := by
  classical
  rw [G.cutSize_eq_sum, ← Fintype.sum_ite_mem S]
  refine sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_ite_mem Sᶜ, ← Fintype.sum_ite_mem (G.neighborFinset x)]
  by_cases hx : x ∈ S
  · exact (ite_eq_left hx).trans (sum_congr rfl fun y _ => by by_cases hy : y ∈ S <;> simp [leaves, hx, hy])
  · simp [leaves, hx]

/-! ## One cloud -/

/-- `next` runs through all of `I` in one cycle, of length at least three. -/
structure IsLongCycle {I : Type} [Fintype I] (next : Equiv.Perm I) : Prop where
  cycle : next.IsCycleOn (univ : Finset I)
  long : 3 ≤ Fintype.card I

/-- Such a cycle can be computed: number the elements, and add one. -/
theorem exists_cycle {A : Type} {e : A → Complexity.Tree} {I : A → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
    (listed : Listed e I) (three : ∀ a, 3 ≤ Fintype.card (I a)) :
    ∃ next : ∀ a, Equiv.Perm (I a), PTime e (fun a j => next a j) ∧ ∀ a, IsLongCycle (next a) := by
  have : ∀ a, NeZero (Fintype.card (I a)) := fun a => ⟨Nat.ne_zero_of_lt (three a)⟩
  have size := PTime.fintypeCard listed
  obtain ⟨φ, hφ⟩ := listed.exists_equiv (.zmod size) fun a => by simp
  have hφ' := hφ.equiv_symm (.zmod size)
  refine ⟨fun a => (φ a).symm.permCongrHom (.addRight 1), show PTime e fun a j => (φ a).symm (φ a j + 1) by ptime,
    fun a => ⟨⟨Equiv.bijOn _ (by simp), fun j _ j' _ => ⟨(φ a j' - φ a j).val, ?_⟩⟩, three a⟩⟩
  rw [← map_zpow]
  simp

section Cycle
variable {I : Type} [Fintype I] {next : Equiv.Perm I} (h : IsLongCycle next)
include h

theorem IsLongCycle.next_next_ne (j : I) : next (next j) ≠ j := fun back =>
  (Nat.le_of_dvd two_pos ((h.cycle.pow_apply_eq (mem_univ j)).1 back)).not_gt h.long

/-- A cycle that meets both a set and its complement has a step that leaves the set. -/
theorem IsLongCycle.exists_exit (p : I → Prop) {j j' : I} (hj : p j) (hj' : ¬p j') : ∃ l, p l ∧ ¬p (next l) := by
  obtain ⟨n, -, rfl⟩ := h.cycle.exists_pow_eq (mem_univ j) (mem_univ j')
  contrapose! hj'
  exact Set.MapsTo.perm_pow (s := {l | p l}) hj' n hj

open Classical in
/-- Every cloud has a side from which few cycles stray, no more than there are cut edges inside the cloud. A cycle that is
split has a cut edge of its own. If `a` cycles lie wholly on one side and `b` on the other, then `a b ≥ min a b` edges run
between them. -/
theorem IsLongCycle.exists_side {X : Type} (S : Finset X) (node : I → I → X) :
    ∃ side : Prop, #{i | ∃ j, ¬(node i j ∈ S ↔ side)} ≤
      ∑ i, ∑ j, leaves S (node i j) (node i (next j)) + ∑ i, ∑ j, leaves S (node i j) (node j i) := by
  let inside : Finset I := {i | ∀ j, node i j ∈ S}
  let outside : Finset I := {i | ∀ j, node i j ∉ S}
  let split : Finset I := {i | (∃ j, node i j ∈ S) ∧ ∃ j, node i j ∉ S}
  have along : #split ≤ ∑ i, ∑ j, leaves S (node i j) (node i (next j)) := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset (subset_univ split))
    obtain ⟨⟨j, hj⟩, j', hj'⟩ := (mem_filter.1 hi).2
    obtain ⟨l, exit⟩ := h.exists_exit (node i · ∈ S) hj hj'
    exact (ite_eq_left exit).ge.trans
      (single_le_sum (f := fun j => leaves S (node i j) (node i (next j))) (fun _ _ => Nat.zero_le _) (mem_univ l))
  have across : #inside * #outside ≤ ∑ i, ∑ j, leaves S (node i j) (node j i) := by
    rw [← card_product, card_eq_sum_ones, ← Fintype.sum_prod_type']
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset (subset_univ (inside ×ˢ outside)))
    exact (ite_eq_left ⟨(mem_filter.1 (mem_product.1 hp).1).2 _, (mem_filter.1 (mem_product.1 hp).2).2 _⟩).ge
  rcases le_total #inside #outside with le | le
  · have : #inside ≤ #inside * #outside := (Nat.le_mul_self _).trans (Nat.mul_le_mul_left _ le)
    refine ⟨False, (card_le_card fun i => ?_).trans ((card_union_le split inside).trans (by omega))⟩
    simp only [split, inside, mem_union, mem_filter, mem_univ, true_and]
    grind
  · have : #outside ≤ #inside * #outside := (Nat.le_mul_self _).trans (Nat.mul_le_mul_right _ le)
    refine ⟨True, (card_le_card fun i => ?_).trans ((card_union_le split outside).trans (by omega))⟩
    simp only [split, outside, mem_union, mem_filter, mem_univ, true_and]
    grind

end Cycle

/-! ## The graph -/

/-- The names of the cycles of a cloud: two for each vertex of the old graph, and `2 t` more to make the cloud large. -/
abbrev Index (V : Type) (t : ℕ) : Type := (V ⊕ Fin t) × Bool

/-- A node is given by its cloud, its cycle and its position on the cycle. -/
abbrev Node (V : Type) (t : ℕ) : Type := (V × Index V t) × Index V t

variable {V : Type} {t : ℕ} (G : SimpleGraph V) (next : Equiv.Perm (Index V t))

open Classical in
/-- The pairing of the ports. -/
def link : V × Index V t → V × Index V t
  | (v, .inl w, c) => if G.Adj v w then (w, .inl v, c) else (v, .inl w, !c)
  | (v, .inr l, c) => (v, .inr l, !c)

theorem link_involutive : Function.Involutive (link (t := t) G) := by
  rintro ⟨v, w | l, c⟩
  · by_cases h : G.Adj v w
    · simp [link, h, h.symm]
    · simp [link, h]
  · simp [link]

theorem link_ne : ∀ p : V × Index V t, link G p ≠ p := by
  rintro ⟨v, w | l, c⟩
  · by_cases h : G.Adj v w
    · simpa [link, h] using fun eq : w = v => absurd eq h.ne'
    · simp [link, h]
  · simp [link]

/-- The port of a cycle. -/
abbrev port (p : V × Index V t) : Node V t := (p, p.2)

open Classical in
/-- The neighbor of a node that is not on its cycle. -/
def partner (x : Node V t) : Node V t := if x.2 = x.1.2 then port (link G x.1) else ((x.1.1, x.2), x.1.2)

theorem partner_involutive : Function.Involutive (partner (t := t) G) := fun ⟨p, j⟩ => by
  rcases eq_or_ne j p.2 with rfl | ne
  · simp [partner, link_involutive G p]
  · simp [partner, ne, ne.symm]

theorem partner_ne (x : Node V t) (j : Index V t) : (x.1, j) ≠ partner G x := fun eq => by
  unfold partner at eq
  split_ifs at eq with h
  exacts [link_ne G x.1 (congrArg (·.1) eq).symm, h (congrArg (·.1.2) eq).symm]

/-- The three-regular graph. -/
def clouds : SimpleGraph (Node V t) := .fromRel fun x y => y = (x.1, next x.2) ∨ y = partner G x

instance : DecidableRel (clouds G next).Adj := Classical.decRel _

variable {G next} [Fintype V]

/-- Each old edge has become two links. -/
theorem sum_leaves_link (T : Finset V) : ∑ p : V × Index V t, leaves T p.1 (link G p).1 = 2 * G.cutSize T := by
  classical
  have stay (v : V) : leaves T v v = 0 := by simp [leaves]
  rw [cutSize_eq_sum_leaves, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_eq_zero (s := (univ : Finset (Fin t))) (by simp [link, stay]),
    add_zero, ← Fintype.sum_ite_mem (G.neighborFinset v), mul_sum]
  exact sum_congr rfl fun w _ => by by_cases h : G.Adj v w <;> simp [link, h, stay]

namespace IsLongCycle
variable (h : IsLongCycle next)
include h

theorem sum_neighbors (x : Node V t) (f : Node V t → ℕ) :
    ∑ y ∈ (clouds G next).neighborFinset x, f y = f (x.1, next x.2) + f (x.1, next.symm x.2) + f (partner G x) := by
  classical
  have moves (j) : next j ≠ j := fun eq => h.next_next_ne j (by rw [eq, eq])
  have neighbors : (clouds G next).neighborFinset x = {(x.1, next x.2), (x.1, next.symm x.2), partner G x} := by
    ext y
    have back : x = (y.1, next y.2) ↔ y = (x.1, next.symm x.2) := by constructor <;> rintro rfl <;> simp
    have paired : x = partner G y ↔ y = partner G x := by rw [eq_comm, (partner_involutive G).eq_iff]
    have loopless : ¬(x = (x.1, next x.2) ∨ x = partner G x) :=
      not_or.2 ⟨fun eq => moves _ (congrArg (·.2) eq).symm, partner_ne G x x.2⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp only [clouds, SimpleGraph.fromRel_adj, mem_insert, mem_singleton]
    rw [and_iff_right_of_imp (by rintro joined rfl; exact loopless (joined.elim id id)), back, paired]
    tauto
  have distinct : next x.2 ≠ next.symm x.2 := fun eq => h.next_next_ne x.2 (by rw [eq, next.apply_symm_apply])
  rw [neighbors, sum_insert (by simp [distinct, partner_ne]), sum_pair (partner_ne G x _), add_assoc]

theorem regular : (clouds G next).IsRegularOfDegree 3 := fun x => (card_eq_sum_ones _).trans (h.sum_neighbors x fun _ => 1)

/-- A cut that keeps the clouds whole has twice as many edges as the old cut. -/
theorem cutSize_whole (T : Finset V) : (clouds G next).cutSize ((T ×ˢ univ) ×ˢ univ) = 2 * G.cutSize T := by
  rw [cutSize_eq_sum_leaves, ← sum_leaves_link (t := t), Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single p.2 fun j ne => by rw [h.sum_neighbors]; simp [leaves, partner, ne], h.sum_neighbors,
    partner, ite_eq_left rfl]
  by_cases hp : p.1 ∈ T <;> by_cases hl : (link G p).1 ∈ T <;> simp [leaves, hp, hl]

/-- Any cut can be rounded to one that keeps the clouds whole, has no more edges, and differs on few cycles. -/
theorem exists_rounding (S : Finset (Node V t)) : ∃ (T : Finset V) (stray : Finset (V × Index V t)),
    (∀ p ∉ stray, ∀ j, (p, j) ∈ S ↔ p.1 ∈ T) ∧ #stray ≤ (clouds G next).cutSize S ∧
      2 * G.cutSize T ≤ (clouds G next).cutSize S := by
  classical
  choose side few using fun v => h.exists_side S fun i j => ((v, i), j)
  let T : Finset V := {v | side v}
  let stray : Finset (V × Index V t) := {p | ∃ j, ¬((p, j) ∈ S ↔ side p.1)}
  have follows (p) (hp : p ∉ stray) (j) : (p, j) ∈ S ↔ p.1 ∈ T := by
    rw [mem_filter, and_iff_right (mem_univ _)] at hp ⊢
    exact not_not.1 (not_exists.1 hp j)
  -- The edges inside the clouds pay for the stray cycles.
  have paid : #stray + ∑ p, leaves S (port p) (port (link G p)) ≤ (clouds G next).cutSize S := by
    have atPorts (p : V × Index V t) : ∑ j, leaves S (p, j) (partner G (p, j)) =
        ∑ j, leaves S (p, j) ((p.1, j), p.2) + leaves S (port p) (port (link G p)) := by
      rw [← Fintype.sum_ite_eq' p.2 fun _ => leaves S (port p) (port (link G p)), ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by by_cases hj : j = p.2 <;> simp [partner, hj, leaves]
    have inner : #stray ≤ ∑ p : V × Index V t, ∑ j, leaves S (p, j) (p, next j) +
        ∑ p : V × Index V t, ∑ j, leaves S (p, j) ((p.1, j), p.2) := by
      rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := V), ← sum_add_distrib]
      exact sum_le_sum fun v _ => le_trans (by rw [card_filter]; exact le_of_eq (by congr!)) (few v)
    rw [cutSize_eq_sum_leaves, Fintype.sum_prod_type (α₁ := V × Index V t)]
    simp only [h.sum_neighbors, sum_add_distrib, atPorts]
    omega
  -- A link that only the rounded cut cuts has a stray cycle at one of its ends.
  have blame (p : V × Index V t) : leaves T p.1 (link G p).1 ≤ leaves S (port p) (port (link G p)) +
      (if p ∈ stray ∧ p.1 ∈ T then 1 else 0) + if link G p ∈ stray ∧ (link G p).1 ∉ T then 1 else 0 := by
    have := fun hp => follows p hp p.2
    have := fun hp => follows (link G p) hp (link G p).2
    clear_value T stray
    clear paid few follows
    unfold leaves
    grind
  have once : (∑ p, if p ∈ stray ∧ p.1 ∈ T then 1 else 0) + (∑ p, if p ∈ stray ∧ p.1 ∉ T then 1 else 0) = #stray := by
    rw [← sum_add_distrib, card_eq_sum_ones, ← Fintype.sum_ite_mem stray]
    exact sum_congr rfl fun p _ => by by_cases hp : p.1 ∈ T <;> simp [hp]
  have total := sum_le_sum fun p (_ : p ∈ univ) => blame p
  rw [sum_leaves_link, sum_add_distrib, sum_add_distrib,
    (link_involutive G).bijective.sum_comp fun p => if p ∈ stray ∧ p.1 ∉ T then 1 else 0] at total
  exact ⟨T, stray, follows, by omega, by omega⟩

/-- A small bisection rounds to a bisection, because its stray cycles amount to less than half a cloud. -/
theorem exists_bisection {S : Finset (Node V t)} (half : 2 * #S = Fintype.card (Node V t))
    (small : 2 * (clouds G next).cutSize S < Fintype.card (Index V t)) :
    ∃ T : Finset V, 2 * #T = Fintype.card V ∧ 2 * G.cutSize T ≤ (clouds G next).cutSize S := by
  classical
  obtain ⟨T, stray, follows, few, cheap⟩ := h.exists_rounding (G := G) S
  have close {A B : Finset (Node V t)} (h : ∀ p ∉ stray, ∀ j, (p, j) ∈ A → (p, j) ∈ B) :
      #A ≤ #B + #(stray ×ˢ (univ : Finset (Index V t))) :=
    (card_le_card fun x hx => mem_union.2 <| or_iff_not_imp_right.2 fun hp => h x.1 (by simpa using hp) x.2 hx).trans
      (card_union_le ..)
  have above := close (A := S) (B := (T ×ˢ univ) ×ˢ univ) fun p hp j => by simp [follows p hp j]
  have below := close (A := (T ×ˢ univ) ×ˢ univ) (B := S) fun p hp j => by simp [follows p hp j]
  rw [Fintype.card_prod, Fintype.card_prod V] at half
  simp only [card_product, card_univ] at above below
  generalize Fintype.card (Index V t) = N at *
  have light : 2 * #stray * N < N * N := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have round {a b : ℕ} (h : a * (N * N) < (b + 1) * (N * N)) : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)
  exact ⟨T, le_antisymm (round (by linarith)) (round (by linarith)), cheap⟩

end IsLongCycle

end Cubic

open Complexity Cubic Finset

/-- A gap for Minimum Bisection is also a gap on three-regular graphs. -/
theorem BisectionGap.cubic {family : Graph → Prop} {ε : ℝ} (gap : BisectionGap family ε) (small : ε ≤ 1) :
    BisectionGap Graph.IsCubic ε := by
  obtain ⟨G, b, hG, hb, spec⟩ := gap
  have hG := hG.ptime
  have hb := hb.ptime
  have size (C) : Fintype.card (Index (Fin (G C).n) (4 * b C + 2)) = ((G C).n + (4 * b C + 2)) * 2 := by simp
  obtain ⟨next, hnext, cycle⟩ := exists_cycle (e := enc) (I := fun C => Index (Fin (G C).n) (4 * b C + 2)) (by ptime)
    fun C => by rw [size]; omega
  refine ⟨fun C => .of (clouds (G C).graph (next C)), fun C => 2 * b C, ?time, by polytime,
    fun C => ⟨Graph.isCubic_of (cycle C).regular, ?even, fun sat => ?complete, fun unsat S bisection => ?sound⟩⟩
  case time =>
    refine (ptime_of (by ptime) ?_).polyTime
    simp only [clouds, SimpleGraph.fromRel_adj]
    polytime
  case even =>
    rw [Graph.of_n, Fintype.card_prod, size]
    exact (even_two.mul_left _).mul_left _
  case complete =>
    obtain ⟨T, bisection, cheap⟩ := (spec C).2.2.1 sat
    obtain ⟨S, eq⟩ := Graph.Cut.vertices_surjective (G := clouds (G C).graph (next C)) ((T ×ˢ univ) ×ˢ univ)
    refine ⟨S, ?_, by rw [S.edges_eq, eq, (cycle C).cutSize_whole]; exact Nat.mul_le_mul_left 2 cheap⟩
    rw [isBisection_iff] at bisection ⊢
    rw [S.card_eq, eq, Graph.of_n, card_product, card_product, ← mul_assoc, ← mul_assoc, bisection]
    simp
  case sound =>
    rw [isBisection_iff, S.card_eq, Graph.of_n] at bisection
    push_cast
    by_cases few : S.edges ≤ 4 * b C
    · obtain ⟨T, half, cheap⟩ := (cycle C).exists_bisection (G := (G C).graph) bisection (by rw [← S.edges_eq, size]; omega)
      have cheap : (2 * Graph.Cut.edges T : ℝ) ≤ S.edges := mod_cast cheap.trans S.edges_eq.ge
      linarith [(spec C).2.2.2 unsat T (isBisection_iff.2 (half.trans (Fintype.card_fin _)))]
    · have many : (4 * b C : ℝ) < S.edges := mod_cast not_le.1 few
      linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (b C))]

end MinimumBisection
