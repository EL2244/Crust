import Tanner.Hypergraph
import Shared.Algebra.Graphs.Cycles

/-!
# Cycles are relations

In the hypergraph of a group, a cycle through `n` edges spells a reduced word of length `n` with the value `1`. So if
there is no such word up to length `m`, then the girth is large, and so is the group.
-/

namespace Tanner
open Hypergraph

variable {F G : Type} [Group G] {s m : ℕ} {u : Fin s → F → G}

/-- A word lists steps. The letter `(i, t)` stands for `uᵢ (t)`. -/
def wordValue (u : Fin s → F → G) (w : List (Fin s × F)) : G := (w.map fun x => u x.1 x.2).prod

@[simp] theorem wordValue_nil : wordValue u [] = 1 := rfl

@[simp] theorem wordValue_cons (x : Fin s × F) (w : List (Fin s × F)) :
    wordValue u (x :: w) = u x.1 x.2 * wordValue u w := List.prod_cons

@[simp] theorem wordValue_append (v w : List (Fin s × F)) : wordValue u (v ++ w) = wordValue u v * wordValue u w := by
  simp [wordValue]

variable [Field F]

/-- No step is trivial, and consecutive steps are in different parts. -/
def IsReduced (w : List (Fin s × F)) : Prop := (∀ x ∈ w, x.2 ≠ 0) ∧ (w.map Prod.fst).IsChain (· ≠ ·)

theorem IsReduced.tail {x : Fin s × F} {w : List (Fin s × F)} (h : IsReduced (x :: w)) : IsReduced w :=
  ⟨fun y hy => h.1 y (List.mem_cons_of_mem x hy), (List.isChain_cons.1 h.2).2⟩

theorem isReduced_ofFn {n : ℕ} {i : ℕ → Fin s} {t : Fin n → F} (hi : ∀ k, i k ≠ i (k + 1)) (ht : ∀ k, t k ≠ 0) :
    IsReduced (List.ofFn fun k : Fin n => (i k, t k)) := by
  refine ⟨fun x hx => ?_, List.isChain_iff_getElem.2 fun k _ => by simpa using hi k⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  exact ht k

/-- The steps satisfy no relation of length `m` or less. -/
def IsFreeUpTo (u : Fin s → F → G) (m : ℕ) : Prop := ∀ w, IsReduced w → w.length ≤ m → wordValue u w = 1 → w = []

def wordInverse (w : List (Fin s × F)) : List (Fin s × F) := (w.map fun x => (x.1, -x.2)).reverse

variable (hu : ∀ i t t', u i (t + t') = u i t * u i t')
include hu

theorem step_neg (i : Fin s) (t : F) : u i (-t) = (u i t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hu, neg_add_cancel]; simpa using hu i 0 0)

theorem wordValue_wordInverse (w : List (Fin s × F)) : wordValue u (wordInverse w) = (wordValue u w)⁻¹ := by
  unfold wordInverse
  induction w with
  | nil => simp
  | cons x w ih => simp [ih, step_neg hu]

/-- Two reduced words of length at most `m / 2` that visit the same parts have different values. -/
theorem IsFreeUpTo.eq_of_wordValue_eq (free : IsFreeUpTo u m) {v w : List (Fin s × F)} (hv : IsReduced v)
    (hw : IsReduced w) (parts : v.map Prod.fst = w.map Prod.fst) (short : 2 * v.length ≤ m)
    (value : wordValue u v = wordValue u w) : v = w := by
  induction v generalizing w with
  | nil => exact (List.map_eq_nil_iff.1 parts.symm).symm
  | cons x v ih =>
    obtain ⟨i, t⟩ := x
    obtain ⟨⟨j, t'⟩, w, rfl, rfl : j = i, rest⟩ := List.map_eq_cons_iff.1 parts.symm
    have length : w.length = v.length := by simpa using congrArg List.length rest
    simp only [wordValue_cons, List.length_cons] at value short
    by_cases same : t' = t
    · rw [same, ih hv.tail hw.tail rest.symm (by omega) (mul_left_cancel (same ▸ value))]
    -- Otherwise the quotient of the two words, with its middle letters merged, is a short relation.
    have := free (wordInverse w ++ (j, -t' + t) :: v) ⟨fun x hx => ?_, ?_⟩ (by simp [wordInverse]; omega)
      (by simp [wordValue_wordInverse hu, hu, step_neg hu, mul_assoc, value])
    · simp at this
    · simp only [wordInverse, List.mem_append, List.mem_reverse, List.mem_map, List.mem_cons] at hx
      obtain ⟨y, hy, rfl⟩ | rfl | hx := hx
      exacts [neg_ne_zero.2 (hw.tail.1 y hy), mt neg_add_eq_zero.1 same, hv.tail.1 x hx]
    · have reversed : (wordInverse w).map Prod.fst = (w.map Prod.fst).reverse := by
        simp [wordInverse, Function.comp_def]
      rw [List.map_append, reversed, List.isChain_append, List.isChain_reverse, List.getLast?_reverse]
      refine ⟨hw.tail.2.imp fun _ _ => Ne.symm, hv.2, fun a ha b hb => ?_⟩
      obtain rfl : j = b := by simpa using hb
      exact ((List.isChain_cons.1 hw.2).1 a ha).symm

/-- The words of length `m / 2` that alternate between two parts give `(q - 1) ^ (m / 2)` elements of the group. -/
theorem IsFreeUpTo.le_card [Fintype F] [Fintype G] (free : IsFreeUpTo u m) (hs : 2 ≤ s) :
    (Fintype.card F - 1) ^ (m / 2) ≤ Fintype.card G := by
  classical
  let part (k : ℕ) : Fin s := ⟨k % 2, by omega⟩
  let word (t : Fin (m / 2) → {t : F // t ≠ 0}) := List.ofFn fun k : Fin (m / 2) => (part k, (t k).1)
  have reduced (t) : IsReduced (word t) :=
    isReduced_ofFn (fun k => Fin.ne_of_val_ne (by simp only [part]; omega)) fun k => (t k).2
  have injective : Function.Injective fun t => wordValue u (word t) := fun t t' value => by
    have same := free.eq_of_wordValue_eq hu (reduced t) (reduced t') (by simp [word, Function.comp_def])
      (by simp only [word, List.length_ofFn]; omega) value
    exact funext fun k => Subtype.ext (congrArg Prod.snd (congrFun (List.ofFn_injective same) k))
  simpa using Fintype.card_le_of_injective _ injective

/-- Two steps in the incidence graph, from an edge to another one, are one step in the group. -/
theorem exists_step_of_adj {g : G} {y z : G ⊕ (ofAction u G).vertices}
    (first : (ofAction u G).incidenceGraph.Adj (.inl g) y) (second : (ofAction u G).incidenceGraph.Adj y z)
    (ne : z ≠ .inl g) :
    ∃ i t, t ≠ 0 ∧ y = .inr ⟨(ofAction u G).vertex i g, i, g, rfl⟩ ∧ z = .inl (g * u i t) := by
  have additive := isAdditive_ofAction (Ω := G) hu
  obtain ⟨_, ⟨_, i, ω, rfl⟩, ⟨⟩, rfl, a, rfl⟩ | ⟨_, _, -, ⟨⟩, -⟩ := first.2
  obtain ⟨_, _, ⟨⟩, -⟩ | ⟨_, _, rfl, ⟨⟩, b, rfl⟩ := second.2
  have step : (ofAction u G).line i ((ofAction u G).line i ω a) (b - a) = (ofAction u G).line i ω b := by
    rw [additive.add, add_sub_cancel]
  exact ⟨i, b - a, fun zero => ne (by rw [sub_eq_zero.1 zero]),
    congrArg _ (Subtype.ext (additive.vertex_line i ω a).symm), congrArg _ step.symm⟩

/-- A walk that starts at an edge and never turns back needs more than `2 m` steps to return. -/
theorem IsFreeUpTo.lt_of_closed_walk (free : IsFreeUpTo u m) {x : ℕ → G ⊕ (ofAction u G).vertices}
    (adj : ∀ n, (ofAction u G).incidenceGraph.Adj (x n) (x (n + 1))) (onward : ∀ n, x (n + 2) ≠ x n)
    (start : ∃ g, x 0 = .inl g) {k : ℕ} (pos : 0 < k) (closed : x k = x 0) : 2 * m < k := by
  have step {n : ℕ} {g : G} (h : x n = .inl g) := exists_step_of_adj hu (h ▸ adj n) (adj (n + 1)) (h ▸ onward n)
  have edges (n : ℕ) : ∃ g, x (2 * n) = .inl g := by
    induction n with
    | zero => exact start
    | succ n ih =>
      obtain ⟨_, _, -, -, next⟩ := step ih.choose_spec
      exact ⟨_, next⟩
  choose g edge using edges
  choose i t nonzero vertex next using fun n => step (edge n)
  have succ (n : ℕ) : g (n + 1) = g n * u (i n) (t n) := Sum.inl_injective ((edge (n + 1)).symm.trans (next n))
  have turns (n : ℕ) : i n ≠ i (n + 1) := fun same => onward (2 * n + 1) <| (vertex (n + 1)).trans <| by
    rw [vertex n, ← same, succ]
    exact congrArg _ (Subtype.ext ((isAdditive_ofAction hu).vertex_line (i n) (g n) (t n)))
  have value (n : ℕ) : g 0 * wordValue u (List.ofFn fun k : Fin n => (i k, t k)) = g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.ofFn_succ_last, succ, ← ih]; simp [mul_assoc]
  obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 2 * n ∨ k = 2 * n + 1 := ⟨k / 2, by omega⟩
  · by_contra short
    have back : g n = g 0 := Sum.inl_injective ((edge n).symm.trans (closed.trans (edge 0)))
    have empty := free _ (isReduced_ofFn turns fun k : Fin n => nonzero k) (by rw [List.length_ofFn]; omega)
      (by simpa [back] using value n)
    rw [List.ofFn_eq_nil_iff] at empty
    omega
  · cases (vertex n).symm.trans (closed.trans (edge 0))

theorem IsFreeUpTo.lt_egirth (free : IsFreeUpTo u m) : (2 * m : ℕ) < (ofAction u G).incidenceGraph.egirth := by
  refine (Nat.cast_lt.2 (Nat.lt_succ_self _)).trans_le (SimpleGraph.le_egirth.2 fun _ p cycle => Nat.cast_le.2 ?_)
  have long := cycle.three_le_length
  obtain ⟨v, adj⟩ := (SimpleGraph.exists_isCycle_iff long).1 ⟨_, p, cycle, rfl⟩
  obtain ⟨a, g, start⟩ : ∃ a g, v a = .inl g := by
    obtain ⟨g, _, h, -⟩ | ⟨g, _, h, -⟩ := (adj 0).2 <;> exact ⟨_, g, h⟩
  refine free.lt_of_closed_walk hu (x := fun n => v (a + n)) (fun n => by simpa [add_assoc] using adj (a + n))
    (fun n back => ?_) ⟨g, by simpa using start⟩ (by omega) (by simp)
  have two : ((2 : ℕ) : ZMod p.length) = 0 := by simpa using v.injective back
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff ..).1 two)
  omega

end Tanner
