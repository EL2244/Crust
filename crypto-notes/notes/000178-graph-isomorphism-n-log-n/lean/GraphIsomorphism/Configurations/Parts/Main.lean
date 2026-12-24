import GraphIsomorphism.Configurations.Parts.Exceptional

/-!
# When no part has any structure of its own (Theorem 9.1)

The only way in which such parts can be related is by bijections between them. If three or more points depended on one
another, then after fixing three suitable points every further point would make three new points of one part
exceptional, and Lemma 9.3 allows only two. This takes the place of the random choice in the paper.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset

variable {V C : Type}

/-- The rows and the columns arrange the points into disjoint rectangular arrays. -/
structure IsArrays (row column : V → Finset V) : Prop where
  rows : IsClassMap row
  columns : IsClassMap column
  unique {a b} : b ∈ row a → b ∈ column a → b = a
  complete {a a' b} : a' ∈ row a → b ∈ column a → ∃ b' ∈ row b, b' ∈ column a'

namespace Featureless

variable [Fintype V] [DecidableEq V] [DecidableEq C] {χ : List V → C} {part : V → Finset V} {J m : ℕ} {u v : List V}
  {a a' b c : V} (H : Featureless χ part J m)
include H

/-- **Theorem 9.1(a).** The column of `a` consists of the points that are exceptional over `a`. -/
theorem isArrays : IsArrays part fun a => exceptional χ part [a] := by
  have := H.two_le
  have self (a : V) : a ∈ exceptional χ part [a] := H.of_mem (List.mem_singleton_self a)
  have le {a b} (h : b ∈ exceptional χ part [a]) : exceptional χ part [b] ⊆ exceptional χ part [a] :=
    fun c hc => H.trans h (H.mono hc)
  refine ⟨H.classes,
    fun a b => ⟨fun h => le_antisymm (le h) (le (H.exchange h (H.notMem_nil b))), fun h => h.le (self b)⟩,
    fun {a b} row column => ?_, fun {a a' b} row column => ?_⟩
  · exact card_le_one.1 (Nat.le_of_lt_succ (H.card_lt a [a])) b (mem_inter.2 ⟨row, column⟩) a
      (mem_inter.2 ⟨H.classes.self a, self a⟩)
  · obtain ⟨b', mem, e⟩ := H.extend_in_part (H.notMem_nil a) (H.notMem_nil a') row b
    exact ⟨b', mem, (H.exceptional_congr e).1 column⟩

/-- Suppose that `a` makes a point `c b` exceptional together with each `b` from an independent set `B`. If `a` is new
to a tuple `v` that contains `B`, then these points are distinct and new. -/
theorem card_add_le {B Δ : Finset V} {c : V → V} (hB : ∀ b ∈ B, b ∈ v) (hu : u ⊆ v) (new : a ∉ exceptional χ part v)
    (independent : ∀ b ∈ B, ∀ b' ∈ B, b' ∈ exceptional χ part (b :: u) → b' = b)
    (hc : ∀ b ∈ B, c b ∈ Δ ∧ c b ∈ exceptional χ part (a :: b :: u) ∧ c b ∉ exceptional χ part (a :: u) ∧
      c b ∉ exceptional χ part (b :: u)) (len : u.length + 3 ≤ J ∧ v.length < J) :
    #(Δ ∩ exceptional χ part v) + #B ≤ #(Δ ∩ exceptional χ part (a :: v)) := by
  have distinct : #(B.image c) = #B := card_image_of_injOn fun b' hb' b hb same => by
    refine independent b hb b' hb' (by_contra fun no => new ?_)
    have h₁ : b' ∈ exceptional χ part (c b' :: a :: u) := H.exchange (H.mono (hc b' hb').2.1) (hc b' hb').2.2.1
    rw [same] at h₁
    have h₂ : b' ∈ exceptional χ part (a :: b :: u) := H.trans (hc b hb).2.1 (H.mono h₁)
    exact H.mono (H.exchange h₂ no) (by simp [hB b hb, hB b' hb', hu])
  rw [← distinct, ← card_union_of_disjoint (disjoint_right.2 (forall_mem_image.2 fun b hb old => new ?_))]
  · exact card_le_card <| union_subset (inter_subset_inter_left fun x hx => H.mono hx) <| image_subset_iff.2 fun b hb =>
      mem_inter.2 ⟨(hc b hb).1, H.mono (hc b hb).2.1 (List.cons_subset_cons _ (List.cons_subset.2 ⟨hB b hb, hu⟩))⟩
  · exact H.trans (mem_inter.1 old).2 <|
      H.mono (H.exchange (hc b hb).2.1 (hc b hb).2.2.2) (List.cons_subset_cons _ (List.cons_subset.2 ⟨hB b hb, hu⟩))

/-- There is no minimal dependency among three or more points. -/
theorem no_dependency (shorter : ∀ x, ∀ y ∈ exceptional χ part (x :: u), y ∈ x :: u) (len : 3 * (u.length + 3) ≤ J)
    (hc : c ∈ exceptional χ part (a :: b :: u)) : c ∈ a :: b :: u := by
  by_contra fresh
  have hb : b ∉ exceptional χ part (a :: u) := fun h =>
    fresh (List.cons_subset_cons _ (List.subset_cons_self ..) (shorter a c (H.trans h (H.mono hc))))
  -- A dependency survives when one of its points is replaced by another from the same part.
  have replace {x x' y c} (hx : x ∉ exceptional χ part (y :: u)) (hx' : x' ∉ exceptional χ part (y :: u))
      (same : x' ∈ part x) (hc : c ∈ exceptional χ part (x :: y :: u)) (fresh : c ∉ x :: y :: u) :
      ∃ c' ∈ part c, c' ∈ exceptional χ part (x' :: y :: u) ∧ c' ∉ x' :: y :: u :=
    let ⟨c', mem, e⟩ := H.extend_in_part hx hx' same c
    ⟨c', mem, (H.exceptional_congr e).1 hc, mt (H.coherent.mem_iff e).2 fresh⟩
  -- Fix three points in place of `b`. Each further point in place of `a` then makes three new points exceptional.
  obtain ⟨B, hB, three⟩ := exists_subset_card_eq (H.three_le b (a :: u))
  have hB {x} (hx : x ∈ B) := mem_sdiff.1 (hB hx)
  have grow (n) (le : n ≤ 2 * (u.length + 3)) : ∃ v : List V, v.length = n + u.length + 3 ∧ (∀ x ∈ B, x ∈ v) ∧ u ⊆ v ∧
      3 * n ≤ #(part c ∩ exceptional χ part v) := by
    induction n with
    | zero => exact ⟨u ++ B.toList, by simp [three], by simp +contextual, by simp, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨v, hv, has, sub, many⟩ := ih (by omega)
      obtain ⟨a', same, new⟩ := H.exists_notMem a v
      have partner (x) (hx : x ∈ B) : ∃ c', c' ∈ part c ∧ c' ∈ exceptional χ part (a' :: x :: u) ∧
          c' ∉ exceptional χ part (a' :: u) ∧ c' ∉ exceptional χ part (x :: u) := by
        obtain ⟨c₁, mem₁, h₁, fresh₁⟩ :=
          replace hb (hB hx).2 (hB hx).1 (H.mono hc) (mt (List.Perm.swap ..).mem_iff.1 fresh)
        obtain ⟨c₂, mem₂, h₂, fresh₂⟩ := replace (y := x) (x := a)
          (fun h => fresh₁ (List.cons_subset_cons _ (List.subset_cons_self ..) (shorter x c₁ (H.trans h (H.mono h₁)))))
          (fun h => new (H.mono h (List.cons_subset.2 ⟨has x hx, sub⟩))) same (H.mono h₁)
          (mt (List.Perm.swap ..).mem_iff.1 fresh₁)
        exact ⟨c₂, (H.classes ..).1 mem₁ ▸ mem₂, h₂,
          fun h => fresh₂ (List.cons_subset_cons _ (List.subset_cons_self ..) (shorter _ _ h)),
          fun h => fresh₂ (List.mem_cons_of_mem _ (shorter _ _ h))⟩
      have : Nonempty V := ⟨a⟩
      choose! c' hc' using partner
      have more := H.card_add_le has sub new (fun x _ y hy h => (List.mem_cons.1 (shorter x y h)).resolve_right
        fun mem => (hB hy).2 (H.of_mem (List.mem_cons_of_mem _ mem))) hc' (by omega)
      exact ⟨a' :: v, by lengths, fun x hx => List.mem_cons_of_mem _ (has x hx),
        List.subset_cons_of_subset _ sub, by omega⟩
  -- This outgrows the two that Lemma 9.3 allows.
  obtain ⟨v, hv, _, _, many⟩ := grow _ le_rfl
  have := H.card_lt c v
  omega

variable (unmatched : ∀ a, ∀ b ∈ exceptional χ part [a], b = a)
include unmatched

/-- If no two parts are matched, then only the entries of a tuple are exceptional over it. -/
theorem mem_of_exceptional (len : 3 * (u.length + 1) ≤ J) (hc : c ∈ exceptional χ part u) : c ∈ u := by
  obtain _ | ⟨a, u⟩ := u
  · exact absurd hc (H.notMem_nil c)
  induction u generalizing a c with
  | nil => exact List.mem_singleton.2 (unmatched a c hc)
  | cons b u ih =>
    simp only [List.length_cons] at len
    exact H.no_dependency (fun x y hy => ih x (by lengths) hy) (by omega) hc

/-- An entry of a tuple may then be replaced by a new point of the same part. -/
theorem color_replace (u : List V) (a b : V) (len : 3 * u.length ≤ J) (same : part b = part a) (hb : b ∉ u) :
    χ (u.map (swap a b)) = χ u := by
  have := H.two_le
  have fixed (v : List V) (ha : a ∉ v) (hb : b ∉ v) : v.map (swap a b) = v :=
    (List.map_congr_left (g := id) fun x hx => swap_apply_of_ne_of_ne (by grind) (by grind)).trans v.map_id
  obtain ha | ha := (em (a ∈ u)).symm
  · rw [fixed u ha hb]
  obtain ⟨v, short, hv⟩ : ∃ v : List V, v.length < u.length ∧ ∀ x, x ∈ v ↔ x ∈ u ∧ x ≠ a :=
    ⟨u.filter (· ≠ a), List.length_filter_lt_length_iff_exists.2 ⟨a, ha, by simp⟩, by simp⟩
  have ha' : a ∉ v := by simp [hv]
  have hb' : b ∉ v := by simp [hv, hb]
  -- Neither point is exceptional over the other entries `v`, so both have the color of the majority.
  have e := H.alike (mt (H.mem_of_exceptional unmatched (by omega)) ha')
    (mt (H.mem_of_exceptional unmatched (by omega)) hb') ((H.classes ..).2 same)
  have e' : χ ((a :: v).map (swap a b) ++ []) = χ ((a :: v).map id ++ []) := by simpa [fixed v ha' hb'] using e.symm
  simpa using H.coherent.sub_map (t := u) e' fun x hx => by simpa [hv, hx] using em (x = a)

/-- **Theorem 9.1(b).** If no two parts are matched, then exchanging two points of a part preserves the colors. -/
theorem color_map_swap (len : 3 * u.length ≤ J) (same : b ∈ part a) : χ (u.map (swap a b)) = χ u := by
  have step := H.color_replace unmatched
  obtain rfl | ne := eq_or_ne u []
  · rfl
  have := List.length_pos_iff.2 ne
  -- The exchange is made in three moves, through a spare point.
  obtain ⟨z, hz, spare⟩ := H.exists_notMem a (a :: b :: u)
  have spare : z ≠ a ∧ z ≠ b ∧ z ∉ u := by simpa using fun h : z ∈ a :: b :: u => spare (H.of_mem h)
  rw [H.classes] at hz same
  obtain rfl | ne := eq_or_ne a b
  · simp
  rw [← step u a z len hz spare.2.2,
    ← step (u.map (swap a z)) b a (by lengths) same.symm (by simp only [List.mem_map, swap_apply_def]; grind),
    ← step ((u.map (swap a z)).map (swap b a)) z b (by lengths) (same.trans hz.symm)
      (by simp only [List.map_map, List.mem_map, Function.comp_apply, swap_apply_def]; grind),
    List.map_map, List.map_map]
  exact congrArg χ (List.map_congr_left fun x hx => by simp only [Function.comp_apply, swap_apply_def]; grind)

end Featureless

/-- The hypotheses of Theorem 9.1, with the constants of the paper, give the standing assumptions. -/
theorem exists_featureless [Fintype V] {χ : List V → C} {part : V → Finset V} {t : ℕ} (pos : 1 ≤ t)
    (coherent : IsCoherent (45 * t) χ) (classes : IsClassMap part) (sees : SeesParts χ part)
    (homogeneous : ∀ a, Homogeneous χ (40 * t) (part a)) (many : (10 * t) ^ 8 ≤ Fintype.card V)
    (large : ∀ a, Fintype.card V ^ 3 ≤ #(part a) ^ 4) : ∃ m, Featureless χ part (5 * t) m := by
  refine ⟨_, coherent.mono (by omega), classes, sees, fun a => (homogeneous a).mono (by omega), by omega, fun a => ?_,
    Nat.lt_succ_sqrt' _⟩
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
  have : t ^ 4 ≤ t ^ 8 := Nat.pow_le_pow_right pos (by decide)
  have : 0 < t ^ 4 := by positivity
  rw [mul_pow] at many
  refine Nat.sqrt_lt'.2 ((Nat.pow_lt_pow_iff_left (n := 2) (by decide)).1 ?_)
  calc (64 * (5 * t) ^ 2 * Fintype.card V) ^ 2 = 2560000 * t ^ 4 * Fintype.card V ^ 2 := by ring
    _ < Fintype.card V * Fintype.card V ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ (#(part a) ^ 2) ^ 2 := by linarith [large a]

end GraphIsomorphism
