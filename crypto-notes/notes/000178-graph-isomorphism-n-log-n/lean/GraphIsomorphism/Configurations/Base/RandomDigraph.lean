import Mathlib

/-!
# A random digraph that looks the same on any six points (Theorem 8.1)

The digraph `X z` depends on a uniformly random `z`. Means are written as sums over `z`. One estimate does most of the
work: whatever is known about three points, an edge to a fourth point is present with probability at most `ρ / (m - 3)`.
-/

namespace GraphIsomorphism

open Equiv Finset

variable {V Z : Type} [Fintype V] [Fintype Z]

/-- The quantity `F` depends only on the edges among the points of `S`. -/
def DependsOnEdges (S : List V) (F : (V → V → ℚ) → ℚ) : Prop := ∀ Y Y', (∀ a ∈ S, ∀ b ∈ S, Y a b = Y' a b) → F Y = F Y'

/-- The adjacency matrices `X z` are those of nearly `ρ`-regular digraphs of density at most one half, and their
restriction to six points has a distribution that does not depend on the points. -/
structure RandomDigraph (X : Z → V → V → ℚ) (ρ : ℚ) : Prop where
  zero_or_one : ∀ z a b, X z a b = 0 ∨ X z a b = 1
  loopless : ∀ z a, X z a a = 0
  out_le : ∀ z a, ∑ b, X z a b ≤ ρ
  in_le : ∀ z b, ∑ a, X z a b ≤ ρ
  many : ∀ z, Fintype.card V * ρ ≤ 2 * ∑ a, ∑ b, X z a b
  one_le : 1 ≤ ρ
  sparse : 2 * ρ + 6 ≤ Fintype.card V
  symmetric (π : Perm V) (S : List V) (F) : S.length ≤ 6 → DependsOnEdges S F →
    ∑ z, F (fun a b => X z (π a) (π b)) = ∑ z, F (X z)

namespace RandomDigraph

variable {X : Z → V → V → ℚ} {ρ : ℚ} {a a' b b' : V} (H : RandomDigraph X ρ)
include H

theorem nonneg (z : Z) (a b : V) : 0 ≤ X z a b := by obtain h | h := H.zero_or_one z a b <;> simp [h]

theorem le_one (z : Z) (a b : V) : X z a b ≤ 1 := by obtain h | h := H.zero_or_one z a b <;> simp [h]

theorem transpose : RandomDigraph (fun z a b => X z b a) ρ :=
  ⟨fun z a b => H.zero_or_one z b a, H.loopless, H.in_le, H.out_le, fun z => by rw [sum_comm]; exact H.many z, H.one_le,
    H.sparse, fun π S F len dep =>
      H.symmetric π S (fun Y => F fun a b => Y b a) len fun _ _ h => dep _ _ fun a ha b hb => h b hb a ha⟩

variable [DecidableEq V]

/-- All edges are equally likely. -/
theorem edge_eq (ne : a ≠ b) (ne' : a' ≠ b') : ∑ z, X z a' b' = ∑ z, X z a b := by
  obtain ⟨π, rfl, rfl⟩ := MulAction.is_two_pretransitive_iff.1 (Perm.isMultiplyPretransitive V 2) ne ne'
  exact H.symmetric π [a, b] (fun Y => Y a b) (by simp) fun _ _ h => h a (by simp) b (by simp)

theorem edge_le (ne : a ≠ b) (a' b' : V) : ∑ z, X z a' b' ≤ ∑ z, X z a b := by
  obtain rfl | ne' := eq_or_ne a' b'
  · exact sum_le_sum fun z _ => (H.loopless z a').trans_le (H.nonneg ..)
  · exact (H.edge_eq ne ne').le

/-- An edge has probability at least `ρ / 2m`. -/
theorem le_edge (ne : a ≠ b) : ρ * Fintype.card Z ≤ 2 * Fintype.card V * ∑ z, X z a b := by
  have lower := sum_le_sum (s := univ) fun z _ => H.many z
  have upper := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => H.edge_le ne x y
  rw [← mul_sum _ _ (2 : ℚ)] at lower
  simp only [sum_const, card_univ, nsmul_eq_mul] at lower upper
  simp only [sum_comm (t := (univ : Finset Z))] at upper
  exact le_of_mul_le_mul_left (a := (Fintype.card V : ℚ)) (by linarith) (by linarith [H.one_le, H.sparse])

/-- Whatever is known about three points, an edge from one of them to a fourth is not much likelier than usual. All the
other points are as likely to receive that edge, and at most `ρ` of them do. -/
theorem conditional (S : List V) (F) (a b : V) (pos : ∀ z, 0 ≤ F (X z)) (hb : b ∉ S) (ha : a ∈ S := by simp)
    (len : S.length ≤ 3 := by simp) (dep : DependsOnEdges S F := by intro _ _ h; simp [h]) :
    ∑ z, F (X z) * X z a b ≤ ρ / (Fintype.card V - 3) * ∑ z, F (X z) := by
  have same (c) (hc : c ∈ S.toFinsetᶜ) : ∑ z, F (X z) * X z a c = ∑ z, F (X z) * X z a b := by
    have fixed (x) (hx : x ∈ S) : swap b c x = x :=
      swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hb) (ne_of_mem_of_not_mem hx (by simpa using hc))
    refine .trans (sum_congr rfl fun z _ => ?_) (H.symmetric (swap b c) (b :: S) (fun Y => F Y * Y a b)
      (by rw [List.length_cons]; omega) fun _ _ h => ?_)
    · exact congrArg₂ _ (dep _ _ fun x hx y hy => by rw [fixed x hx, fixed y hy])
        (by simp only [fixed a ha, swap_apply_left])
    · exact congrArg₂ _ (dep _ _ fun x hx y hy => h x (.tail _ hx) y (.tail _ hy)) (h a (.tail _ ha) b (.head _))
  have room : (Fintype.card V : ℚ) ≤ #S.toFinsetᶜ + 3 := by
    have := S.toFinset_card_le
    exact_mod_cast (by rw [card_compl]; omega : Fintype.card V ≤ #S.toFinsetᶜ + 3)
  rw [div_mul_eq_mul_div, le_div_iff₀' (by linarith [H.one_le, H.sparse])]
  calc _ ≤ #S.toFinsetᶜ * ∑ z, F (X z) * X z a b :=
        mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun z _ => mul_nonneg (pos z) (H.nonneg ..))
    _ = ∑ c ∈ S.toFinsetᶜ, ∑ z, F (X z) * X z a c := by rw [sum_congr rfl same, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_univ_sum_of_nonneg fun _ => H.nonneg ..).trans (H.out_le z a)) (pos z)

/-- For some `z`, a small set grows by a quarter when its in-neighbors are added to it. This is one round of Step 2. -/
theorem exists_growth [Nonempty Z] {D : Finset V} (small : 8 * #D * ρ ≤ Fintype.card V) :
    ∃ z, 5 * #D ≤ 4 * #{a | a ∈ D ∨ ∑ b ∈ D, X z a b ≠ 0} ∧
      4 * #{a | a ∈ D ∨ ∑ b ∈ D, X z a b ≠ 0} ≤ Fintype.card V := by
  have one := H.one_le
  have sparse := H.sparse
  have le : (#D : ℚ) ≤ #D * ρ := le_mul_of_one_le_right (by positivity) one
  have pos : (0 : ℚ) ≤ #D := by positivity
  have total : (#D : ℚ) + #Dᶜ = Fintype.card V := by exact_mod_cast card_add_card_compl D
  -- Take a `z` with at least the average number of edges into `D` from outside.
  obtain ⟨z, -, edges⟩ : ∃ z ∈ univ, #Dᶜ * #D * ρ ≤ 2 * Fintype.card V * ∑ a ∈ Dᶜ, ∑ b ∈ D, X z a b := by
    refine exists_le_of_sum_le univ_nonempty ?_
    have := sum_le_sum (s := Dᶜ) fun a ha => sum_le_sum (s := D) fun b hb =>
      H.le_edge (ne_of_mem_of_not_mem hb (mem_compl.1 ha)).symm
    simp only [sum_const, card_univ, nsmul_eq_mul] at this ⊢
    simp only [← mul_sum, sum_comm (t := (univ : Finset Z))] at this ⊢
    linarith
  -- Each new point has between `1` and `ρ` of these edges, and there are at most `|D| ρ` of them.
  let new : Finset V := {a ∈ Dᶜ | ∑ b ∈ D, X z a b ≠ 0}
  rw [← sum_filter_ne_zero] at edges
  have upper : ∑ a ∈ new, ∑ b ∈ D, X z a b ≤ #new • ρ := sum_le_card_nsmul _ _ _ fun a _ =>
    (sum_le_univ_sum_of_nonneg fun _ => H.nonneg ..).trans (H.out_le z a)
  have lower : #new • (1 : ℚ) ≤ ∑ a ∈ new, ∑ b ∈ D, X z a b := card_nsmul_le_sum _ _ _ fun a ha =>
    let ⟨b, hb, ne⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 ha).2
    ((H.zero_or_one z a b).resolve_left ne).ge.trans (single_le_sum (fun _ _ => H.nonneg ..) hb)
  have few : ∑ a ∈ new, ∑ b ∈ D, X z a b ≤ #D • ρ := sum_comm.trans_le <| sum_le_card_nsmul _ _ _ fun b _ =>
    (sum_le_univ_sum_of_nonneg fun _ => H.nonneg ..).trans (H.in_le z b)
  rw [nsmul_eq_mul] at upper lower few
  have size : #{a | a ∈ D ∨ ∑ b ∈ D, X z a b ≠ 0} = #D + #new := by
    rw [← card_union_of_disjoint (disjoint_right.2 fun a ha => mem_compl.1 (mem_filter.1 ha).1)]
    exact congrArg card (Finset.ext fun a => by by_cases h : a ∈ D <;> simp [h])
  have many : (#D : ℚ) ≤ 4 * #new := le_of_mul_le_mul_left (a := Fintype.card V * ρ) (by
    linarith [mul_le_mul_of_nonneg_left upper (show (0 : ℚ) ≤ Fintype.card V by positivity),
      mul_le_mul_of_nonneg_right (show (Fintype.card V : ℚ) ≤ 2 * #Dᶜ by linarith) (pos.trans le)])
    (mul_pos (by linarith) (by linarith))
  refine ⟨z, ?_⟩
  rw [size]
  exact ⟨by exact_mod_cast (by linarith : (5 : ℚ) * #D ≤ 4 * (#D + #new)),
    by exact_mod_cast (by linarith : (4 : ℚ) * (#D + #new) ≤ Fintype.card V)⟩

end RandomDigraph

end GraphIsomorphism
