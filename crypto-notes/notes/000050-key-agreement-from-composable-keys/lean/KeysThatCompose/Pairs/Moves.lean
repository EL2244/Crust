import KeysThatCompose.Background.EvenKeys
import KeysThatCompose.Pairs.Staircase

/-!
# The moves for permutations (Section 6.2)

One swap puts one more letter in its place, so `n - 1` swaps sort any permutation. One 3-cycle does the same for an even
permutation, and `n - 2` of them are enough, since an even permutation cannot move just two letters.
-/

noncomputable section
namespace KeysThatCompose.Pairs
open Complexity Cryptography Equiv Finset

/-- If some move always makes the offset shorter, then Bob can find one by trying them all. -/
theorem exists_descent {G : ℕ → Type} [∀ n, Coded (G n)] [∀ n, Group (G n)] {m : ℕ → ℕ} (moves : ∀ n, Finset (G n))
    (length : ∀ n, G n → ℕ) (conj_mem : ∀ n (g : G n), ∀ u ∈ moves n, g * u * g⁻¹ ∈ moves n)
    (bounded : ∀ n o, length n o ≤ m n + 1) (eq_one : ∀ n o, length n o = 0 → o = 1)
    (shorter : ∀ n o, ∃ u ∈ moves n, length n (u * o) ≤ length n o - 1) (hmoves : PTime enc moves)
    (hlength : PTime (ext enc G) fun p => length p.1 p.2 := by ptime) (hm : PTime enc m := by ptime)
    (group : PGroup enc G := by ptime) (draw : PUniform enc G := by ptime) :
    ∃ D : ∀ n, Descent (G n) (m n + 1), Descent.Efficient enc D := by
  obtain ⟨next, hnext, good⟩ := PDec.exists_ptime (e := Complexity.ext enc G)
    (p := fun p (u : {u // u ∈ moves p.1}) => length p.1 (u.1 * p.2) ≤ length p.1 p.2 - 1) (by ptime) (by ptime)
    fun p => Subtype.exists.2 (by simpa using shorter p.1 p.2)
  have after (n o j) : length n ((fun o => (next ⟨n, o⟩).1 * o)^[j] o) ≤ length n o - j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (good ⟨n, _⟩).trans (Nat.sub_le_sub_right ih 1)
  exact ⟨fun n => ⟨moves n, conj_mem n, fun o => next ⟨n, o⟩, fun o =>
    eq_one n _ (Nat.le_zero.1 ((after n o _).trans (Nat.sub_eq_zero_of_le (bounded n o)).le))⟩,
    group, draw, hm, hmoves, hnext⟩

variable {n : ℕ}

theorem card_support_le (g : Key n) : #g.support ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

/-! ## Swaps -/

/-- The identity and the swaps. -/
def swaps (n : ℕ) : Finset (Key n) := insert 1 (univ.image fun p : Fin n × Fin n => swap p.1 p.2)

theorem conj_mem_swaps (g u : Key n) (h : u ∈ swaps n) : g * u * g⁻¹ ∈ swaps n := by
  rcases mem_insert.1 h with rfl | h
  · simp [swaps]
  · obtain ⟨p, -, rfl⟩ := mem_image.1 h
    exact mem_insert_of_mem (mem_image.2 ⟨(g p.1, g p.2), mem_univ _, swap_apply_apply ..⟩)

theorem exists_swap_shorter (o : Key n) : ∃ u ∈ swaps n, #(u * o).support ≤ #o.support - 1 := by
  rcases o.support.eq_empty_or_nonempty with sorted | ⟨x, hx⟩
  · exact ⟨1, mem_insert_self .., by simp [sorted]⟩
  · exact ⟨swap x (o x), mem_insert_of_mem (mem_image_of_mem _ (mem_univ (x, o x))),
      Nat.le_sub_one_of_lt (Perm.card_support_swap_mul (Perm.mem_support.1 hx))⟩

/-- **`n - 1` swaps sort any permutation.** -/
theorem exists_descent_by_swaps : ∃ D : ∀ n, Descent (Key n) (n - 2 + 1), Descent.Efficient enc D := by
  refine exists_descent swaps (fun _ o => #o.support - 1) (fun _ => conj_mem_swaps) (fun n o => ?_)
    (fun n o short => ?_) (fun n o => ?_) (by unfold swaps; ptime)
  · have := card_support_le o
    omega
  · by_contra ne
    have := Perm.two_le_card_support_of_ne_one ne
    omega
  · exact (exists_swap_shorter o).imp fun u h => ⟨h.1, Nat.sub_le_sub_right h.2 1⟩

/-! ## 3-cycles -/

/-- The identity and the 3-cycles. -/
def cycles (n : ℕ) : Finset (EvenKey n) :=
  insert 1 (univ.image fun p : Fin n × Fin n × Fin n => evenCycle p.1 p.2.1 p.2.2)

theorem evenCycle_mem_cycles (x y z : Fin n) : evenCycle x y z ∈ cycles n :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ (x, y, z)))

theorem ptime_cycles {α : Type} {e : α → Complexity.Tree} {n : α → ℕ} (hn : PTime e n) :
    PTime e fun a => cycles (n a) := by
  unfold cycles
  ptime

theorem conj_mem_cycles (g u : EvenKey n) (h : u ∈ cycles n) : g * u * g⁻¹ ∈ cycles n := by
  rcases mem_insert.1 h with rfl | h
  · simp [cycles]
  · obtain ⟨p, -, rfl⟩ := mem_image.1 h
    rw [conj_evenCycle]
    exact evenCycle_mem_cycles ..

theorem three_le_card_support {o : EvenKey n} (ne : o ≠ 1) : 3 ≤ #o.1.support := by
  refine lt_of_le_of_ne (Perm.two_le_card_support_of_ne_one fun h => ne (Subtype.ext h)) fun two => ?_
  obtain ⟨x, y, distinct, eq⟩ := Perm.card_support_eq_two.1 two.symm
  have even := Perm.mem_alternatingGroup.1 o.2
  rw [eq, Perm.sign_swap distinct] at even
  exact absurd even (by decide)

theorem exists_cycle_shorter (o : EvenKey n) : ∃ u ∈ cycles n, #(u * o).1.support ≤ #o.1.support - 1 := by
  rcases eq_or_ne o 1 with rfl | ne
  · exact ⟨1, mem_insert_self .., by simp⟩
  have three := three_le_card_support ne
  -- The cycle takes `o x` back to `x`, with the help of a third letter `z` that is out of place anyway.
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #o.1.support by omega)
  obtain ⟨z, hz, third⟩ := exists_mem_notMem_of_card_lt_card (s := {x, o.1 x}) (card_le_two.trans_lt three)
  rw [mem_insert, mem_singleton, not_or] at third
  refine ⟨evenCycle z (o.1 x) x, evenCycle_mem_cycles .., ?_⟩
  rw [← card_erase_of_mem hx]
  rw [Perm.mem_support] at hx hz
  refine card_le_card fun y => ?_
  rw [Subgroup.coe_mul, coe_evenCycle third.2 hx, mem_erase, Perm.mem_support, Perm.mem_support, Perm.mul_apply,
    Perm.threeCycle_apply third.2 third.1 hx]
  have := o.1.injective.eq_iff (a := y) (b := x)
  grind

/-- **`n - 2` 3-cycles sort any even permutation.** -/
theorem exists_descent_by_cycles : ∃ D : ∀ n, Descent (EvenKey n) (n - 3 + 1), Descent.Efficient enc D := by
  refine exists_descent cycles (fun _ o => #o.1.support - 2) (fun _ => conj_mem_cycles) (fun n o => ?_)
    (fun n o short => ?_) (fun n o => ?_) (ptime_cycles .self)
  · have := card_support_le o.1
    omega
  · by_contra ne
    have := three_le_card_support ne
    omega
  · exact (exists_cycle_shorter o).imp fun u h => ⟨h.1, by omega⟩

end KeysThatCompose.Pairs
