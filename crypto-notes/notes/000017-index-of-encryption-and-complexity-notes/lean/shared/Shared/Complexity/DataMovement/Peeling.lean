import Mathlib

/-!
# Assigning a few edges of an expander to their endpoints

Some edges of a bipartite graph of degree `8K` are marked. We want to assign each of them to an endpoint, so that no vertex gets
more than `K`. In each round, every vertex that has at most `K` waiting edges takes them. The edges that still wait are then
spanned by the other vertices, and since a small set of vertices spans few edges, their number halves.
-/

noncomputable section
namespace Complexity
open Finset

/-- The number of marked places. -/
def marks {I : Type} [Fintype I] (m : I → Bool) : ℕ := #{i | m i}

/-- If `f` is one-to-one on the marked places and takes them to marked places, it gives an inequality between their numbers. -/
theorem marks_le_of_leftInverse {I J : Type} [Fintype I] [Fintype J] {m : I → Bool} {m' : J → Bool} (f : I → J) (g : J → I)
    (h : ∀ i, m i → m' (f i) ∧ g (f i) = i) : marks m ≤ marks m' :=
  card_le_card_of_injOn f (fun i hi => by simpa using (h i (by simpa using hi)).1) fun i hi j hj eq => by
    rw [← (h i (by simpa using hi)).2, eq, (h j (by simpa using hj)).2]

theorem marks_mono {I : Type} [Fintype I] {m m' : I → Bool} (h : ∀ i, m i → m' i) : marks m ≤ marks m' :=
  marks_le_of_leftInverse id id fun i hi => ⟨h i hi, rfl⟩

theorem marks_le_card {I : Type} [Fintype I] (m : I → Bool) : marks m ≤ Fintype.card I := card_le_univ _

theorem marks_eq_zero {I : Type} [Fintype I] {m : I → Bool} : marks m = 0 ↔ ∀ i, m i = false := by
  simp [marks, filter_eq_empty_iff]

theorem marks_eq_sum {I : Type} [Fintype I] (m : I → Bool) : marks m = ∑ i, if m i then 1 else 0 := card_filter _ _

namespace Peeling
variable {ι V : Type} [Fintype ι] (σ : Bool → ι → Equiv.Perm V) (K : ℕ)

/-- The graph has two copies of `V`, and the edges `ι × V`. This is the endpoint of an edge on the given side. -/
def endpoint (side : Bool) (x : ι × V) : V := σ side x.1 x.2

/-- Edge number `i` of a vertex. -/
def edge (side : Bool) (v : V) (i : ι) : ι × V := (i, (σ side i).symm v)

omit [Fintype ι] in
@[simp] theorem edge_endpoint (side : Bool) (x : ι × V) : edge σ side (endpoint σ side x) x.1 = x := by simp [edge, endpoint]

/-- The edges that are waiting, and for each vertex the edges that it has taken. -/
abbrev State (ι V : Type) : Type := (ι × V → Bool) × ((Bool × V) × ι → Bool)

/-- The number of waiting edges at a vertex. -/
def load (waiting : ι × V → Bool) (side : Bool) (v : V) : ℕ := marks fun i => waiting (edge σ side v i)

/-- Every vertex with at most `K` waiting edges takes them. -/
def round (s : State ι V) : State ι V :=
  (fun x => s.1 x && decide (∀ side, K < load σ s.1 side (endpoint σ side x)),
    fun z => s.2 z || decide (load σ s.1 z.1.1 z.1.2 ≤ K) && s.1 (edge σ z.1.1 z.1.2 z.2))

/-- The state after some rounds. -/
def after : ℕ → (ι × V → Bool) → State ι V
  | 0, marked => (marked, fun _ => false)
  | t + 1, marked => round σ K (after t marked)

variable (marked : ι × V → Bool)

theorem marked_of_waiting (t : ℕ) (x : ι × V) : (after σ K t marked).1 x → marked x := by
  induction t with
  | zero => exact id
  | succ t ih => exact fun h => ih (Bool.and_eq_true_iff.1 h).1

theorem waiting_or_taken (t : ℕ) {x : ι × V} (h : marked x) :
    (after σ K t marked).1 x ∨ ∃ side, (after σ K t marked).2 ((side, endpoint σ side x), x.1) := by
  induction t with
  | zero => exact .inl h
  | succ t ih =>
    rcases ih with waiting | ⟨side, taken⟩
    · by_cases light : ∃ side, load σ (after σ K t marked).1 side (endpoint σ side x) ≤ K
      · exact .inr (light.imp fun side light => by simp [after, round, waiting, light])
      · exact .inl (Bool.and_eq_true_iff.2 ⟨waiting, decide_eq_true fun side => not_le.1 fun h => light ⟨side, h⟩⟩)
    · exact .inr ⟨side, by simp [after, round, taken]⟩

/-- A vertex takes edges only once, because afterwards none of its edges is waiting. -/
theorem taken_le (t : ℕ) (side : Bool) (v : V) : (marks fun i => (after σ K t marked).2 ((side, v), i)) ≤ K ∧
    ((∀ i, (after σ K t marked).2 ((side, v), i) = false) ∨ ∀ i, (after σ K t marked).1 (edge σ side v i) = false) := by
  induction t with
  | zero => exact ⟨by simp [after, marks], .inl fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨le, fresh | finished⟩ := ih
    · by_cases light : load σ (after σ K t marked).1 side v ≤ K
      · refine ⟨le_trans (marks_mono fun i => by simp [after, round, fresh]) light, .inr fun i => ?_⟩
        refine Bool.and_eq_false_iff.2 (.inr (decide_eq_false fun heavy => not_le.2 (heavy side) ?_))
        simpa [edge, endpoint] using light
      · simp [after, round, fresh, light, marks]
    · simpa [after, round, finished] using le

variable [Fintype V]

theorem sum_load (waiting : ι × V → Bool) (side : Bool) : ∑ v, load σ waiting side v = marks waiting := by
  simp only [load, marks_eq_sum, edge, Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (σ side i).symm.sum_comp fun v => if waiting (i, v) then 1 else 0

theorem card_heavy_le (waiting : ι × V → Bool) (side : Bool) : K * #{v | K < load σ waiting side v} ≤ marks waiting :=
  calc K * #{v | K < load σ waiting side v} = ∑ v with K < load σ waiting side v, K := by simp [mul_comm]
    _ ≤ ∑ v with K < load σ waiting side v, load σ waiting side v := sum_le_sum fun v hv => (mem_filter.1 hv).2.le
    _ ≤ ∑ v, load σ waiting side v := sum_le_sum_of_subset (subset_univ _)
    _ = marks waiting := sum_load ..

variable [DecidableEq V]

/-- A small set of vertices spans at most `K / 4` edges for each of its members. -/
def Expands : Prop := ∀ S : Bool → Finset V, 64 * #(S false) ≤ Fintype.card V →
  4 * #{x : ι × V | ∀ side, endpoint σ side x ∈ S side} ≤ K * (#(S false) + #(S true))

variable {σ K marked}

theorem waiting_halves (expands : Expands σ K) (pos : 0 < K) {s : State ι V} (few : 64 * marks s.1 ≤ Fintype.card V) :
    2 * marks (round σ K s).1 ≤ marks s.1 := by
  let heavy (side : Bool) : Finset V := {v | K < load σ s.1 side v}
  have left : K * #(heavy false) ≤ marks s.1 := card_heavy_le ..
  have right : K * #(heavy true) ≤ marks s.1 := card_heavy_le ..
  have spanned : marks (round σ K s).1 ≤ #{x : ι × V | ∀ side, endpoint σ side x ∈ heavy side} :=
    card_le_card fun x => by simp +contextual [round, heavy]
  have := expands heavy (by have := Nat.le_mul_of_pos_left #(heavy false) pos; omega)
  rw [mul_add] at this
  omega

/-- **After logarithmically many rounds, every marked edge has been taken.** -/
theorem exists_taken (expands : Expands σ K) (pos : 0 < K) (few : 64 * marks marked ≤ Fintype.card V) {t : ℕ}
    (enough : marks marked < 2 ^ t) {x : ι × V} (h : marked x) :
    ∃ side, (after σ K t marked).2 ((side, endpoint σ side x), x.1) := by
  have decay (t : ℕ) : 2 ^ t * marks (after σ K t marked).1 ≤ marks marked := by
    induction t with
    | zero => simp [after]
    | succ t ih =>
      have few' := (Nat.mul_le_mul_left 64 (marks_mono (marked_of_waiting σ K marked t))).trans few
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (waiting_halves expands pos few')).trans ih
  have none : marks (after σ K t marked).1 = 0 :=
    Nat.lt_one_iff.1 (Nat.lt_of_mul_lt_mul_left (a := 2 ^ t) (by have := decay t; omega))
  exact (waiting_or_taken σ K marked t h).resolve_left (by simp [marks_eq_zero.1 none])

end Peeling
end Complexity
