import GraphIsomorphism.Configurations.Parts.Fisher

/-!
# Exceptional points (Section 9)

In a configuration whose parts have no structure of their own, a point is exceptional over a tuple if its color over
that tuple is in the minority in its part. There are few exceptional points, and they behave like the span of the tuple
in a vector space: the operation is monotone, transitive, and has the exchange property.

The paper counts each part as an additional point. Here a part is named by one of its points that is not exceptional,
which is harmless by the exchange property.
-/

noncomputable section

namespace GraphIsomorphism

open Finset

variable {V C : Type}

/-- `part a` is the class of `a` in a partition. -/
def IsClassMap (part : V → Finset V) : Prop := ∀ a b, b ∈ part a ↔ part b = part a

theorem IsClassMap.self {part : V → Finset V} (h : IsClassMap part) (a : V) : a ∈ part a := (h a a).2 rfl

/-- The color of a pair determines whether its entries lie in the same part. -/
def SeesParts (χ : List V → C) (part : V → Finset V) : Prop :=
  ∀ ⦃a b a' b'⦄, χ [b, a] = χ [b', a'] → (b ∈ part a ↔ b' ∈ part a')

variable [Fintype V]

/-- The standing assumptions of Section 9, for tuples of length up to `J` and parts of at least `m` points. -/
structure Featureless (χ : List V → C) (part : V → Finset V) (J m : ℕ) : Prop where
  coherent : IsCoherent (9 * J) χ
  classes : IsClassMap part
  sees : SeesParts χ part
  homogeneous : ∀ a, Homogeneous χ (8 * J) (part a)
  two_le : 2 ≤ J
  le_card : ∀ a, m ≤ #(part a)
  large : 64 * J ^ 2 * Fintype.card V < m ^ 2

variable [DecidableEq C] {χ : List V → C} {part : V → Finset V} {J m : ℕ} {u v : List V} {a a' b c : V}

/-- The points of the part of `a` that have the same color over `u`. -/
def peers (χ : List V → C) (part : V → Finset V) (u : List V) (a : V) : Finset V :=
  {b ∈ part a | χ (b :: u) = χ (a :: u)}

/-- The set `E(u)` of Definition 9.2. -/
def exceptional (χ : List V → C) (part : V → Finset V) (u : List V) : Finset V :=
  {a | 2 * #(peers χ part u a) ≤ #(part a)}

omit [Fintype V] in
theorem mem_peers : b ∈ peers χ part u a ↔ b ∈ part a ∧ χ (b :: u) = χ (a :: u) := mem_filter

theorem mem_exceptional : a ∈ exceptional χ part u ↔ 2 * #(peers χ part u a) ≤ #(part a) := by simp [exceptional]

namespace Featureless

variable (H : Featureless χ part J m)
include H

omit [DecidableEq C] in
theorem lt_card (a : V) : 64 * J ^ 2 < #(part a) :=
  Nat.lt_of_mul_lt_mul_right <| H.large.trans_le <|
    (sq m).trans_le (Nat.mul_le_mul (H.le_card a) ((H.le_card a).trans (card_le_univ _)))

/-- Being exceptional is determined by the color. -/
theorem exceptional_congr (e : χ (a :: u) = χ (a' :: v)) (len : u.length ≤ J ∧ v.length = u.length := by lengths) :
    a ∈ exceptional χ part u ↔ a' ∈ exceptional χ part v := by
  have := H.two_le
  have hχ := H.coherent
  rw [mem_exceptional, mem_exceptional, hχ.card_eq e (s := part a) (t := part a') fun b b' e' => H.sees (hχ.sub e'),
    hχ.card_eq e (s := peers χ part u a) (t := peers χ part v a') fun b b' e' => ?_]
  rw [mem_peers, mem_peers, e, show χ (b :: u) = χ (b' :: v) from hχ.sub e', H.sees (a' := a') (b' := b') (hχ.sub e')]

/-- A point stays exceptional when entries are added to the tuple. -/
theorem mono (h : a ∈ exceptional χ part u) (sub : u ⊆ v := by entries)
    (len : u.length ≤ J ∧ v.length ≤ J := by lengths) : a ∈ exceptional χ part v := by
  have := H.two_le
  refine mem_exceptional.2 (le_trans (Nat.mul_le_mul_left _ (card_le_card fun b hb => ?_)) (mem_exceptional.1 h))
  exact mem_peers.2 ⟨(mem_peers.1 hb).1, H.coherent.forget (mem_peers.1 hb).2 sub⟩

/-- The entries of a tuple are exceptional over it. -/
theorem of_mem (h : a ∈ u) (len : u.length ≤ J := by lengths) : a ∈ exceptional χ part u := by
  have := H.two_le
  have alone : peers χ part u a ⊆ {a} := fun b hb => mem_singleton.2 (H.coherent.eq_of_mem (mem_peers.1 hb).2.symm h)
  have one := (card_le_card alone).trans_eq (card_singleton a)
  exact mem_exceptional.2 (by have := H.lt_card a; nlinarith)

/-- No point is exceptional by itself. -/
theorem notMem_nil (a : V) : a ∉ exceptional χ part [] := by
  have := H.two_le
  have all : peers χ part [] a = part a := filter_true_of_mem fun b hb =>
    H.homogeneous a _ _ (by simp) (by simp) (by simpa) (by simpa using H.classes.self a) (by lengths) rfl
  have := H.lt_card a
  rw [mem_exceptional, all]
  omega

variable [DecidableEq V]

/-- Two majorities meet. -/
theorem alike (ha : a ∉ exceptional χ part u) (ha' : a' ∉ exceptional χ part u) (same : a' ∈ part a) :
    χ (a :: u) = χ (a' :: u) := by
  rw [H.classes] at same
  rw [mem_exceptional] at ha ha'
  obtain ⟨b, hb⟩ := inter_nonempty_of_card_lt_card_add_card (s := part a) (t := peers χ part u a)
    (u := peers χ part u a') (filter_subset ..) (same ▸ filter_subset ..) (by rw [same] at ha'; omega)
  rw [mem_inter, mem_peers, mem_peers] at hb
  exact hb.1.2.symm.trans hb.2.2

/-- If a part has `2j` exceptional points, then some definable set has at least `2j` of its points and at most half of
them. This is one large color class, or else a union of small ones. -/
theorem exists_colors (len : u.length ≤ J) (many : 2 * u.length ≤ #(part a ∩ exceptional χ part u)) :
    ∃ colors : Finset C, 2 * u.length ≤ #{b ∈ part a | χ (b :: u) ∈ colors} ∧
      2 * #{b ∈ part a | χ (b :: u) ∈ colors} ≤ #(part a) := by
  have big := H.lt_card a
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq many
  have hS {b} (hb : b ∈ S) := mem_inter.1 (sub hb)
  have same {b} (hb : b ∈ S) : part b = part a := (H.classes ..).1 (hS hb).1
  by_cases one : ∃ b ∈ S, 2 * u.length ≤ #(peers χ part u b)
  · obtain ⟨b, hb, le⟩ := one
    refine ⟨{χ (b :: u)}, ?_⟩
    simpa only [peers, same hb, mem_singleton] using And.intro le (mem_exceptional.1 (hS hb).2)
  · refine ⟨S.image fun b => χ (b :: u),
      size.ge.trans (card_le_card fun b hb => mem_filter.2 ⟨(hS hb).1, mem_image_of_mem _ hb⟩), ?_⟩
    have cover : {b ∈ part a | χ (b :: u) ∈ S.image fun b => χ (b :: u)} ⊆ S.biUnion (peers χ part u) := fun b hb =>
      let ⟨c, hc, e⟩ := mem_image.1 (mem_filter.1 hb).2
      mem_biUnion.2 ⟨c, hc, mem_peers.2 ⟨same hc ▸ (mem_filter.1 hb).1, e.symm⟩⟩
    have := (card_le_card cover).trans <| (card_biUnion_le_card_mul _ _ (2 * J) fun b hb =>
      by_contra fun _ => one ⟨b, hb, by omega⟩).trans (Nat.mul_le_mul_right _ (show #S ≤ 2 * J by omega))
    nlinarith

/-- **Lemma 9.3.** A part has fewer than `2j` points that are exceptional over `j` points. -/
theorem card_lt (a : V) (u : List V) (len : 0 < u.length ∧ u.length ≤ J := by lengths) :
    #(part a ∩ exceptional χ part u) < 2 * u.length := by
  by_contra! many
  obtain ⟨colors, inside, small⟩ := H.exists_colors len.2 many
  -- The part is too large for the Fisher inequality.
  have total := card_filter_add_card_filter_not (s := part a) fun b => χ (b :: u) ∈ colors
  let r := Nat.sqrt (Fintype.card V)
  refine absurd (Nat.lt_succ_sqrt' _) (not_lt.2 (fisher (q := r + 1) H.coherent ((H.homogeneous a).mono (by omega))
    (by omega) rfl len.1 (· ∈ colors) inside (by omega) (le_trans ?_ (H.le_card a))))
  have pos : 0 < r := Nat.sqrt_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  refine (Nat.mul_le_mul (show _ ≤ 4 * J by omega) (show _ ≤ 2 * r by omega)).trans
    ((Nat.pow_le_pow_iff_left (n := 2) (by decide)).1 ?_)
  calc (4 * J * (2 * r)) ^ 2 = 64 * J ^ 2 * r ^ 2 := by ring
    _ ≤ m ^ 2 := (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans H.large.le

theorem card_le (a : V) (u : List V) (len : u.length ≤ J := by lengths) : #(part a ∩ exceptional χ part u) ≤ 2 * J := by
  obtain rfl | ne := eq_or_ne u []
  · simp [eq_empty_of_forall_notMem H.notMem_nil]
  · have := H.card_lt a u ⟨List.length_pos_iff.2 ne, len⟩
    omega

/-- Every part has several points that are not exceptional. -/
theorem three_le (a : V) (u : List V) (len : u.length ≤ J := by lengths) : 3 ≤ #(part a \ exceptional χ part u) := by
  have := card_sdiff_add_card_inter (part a) (exceptional χ part u)
  nlinarith [H.card_le a u len, H.lt_card a, H.two_le]

theorem exists_notMem (a : V) (u : List V) (len : u.length ≤ J := by lengths) :
    ∃ b ∈ part a, b ∉ exceptional χ part u :=
  let ⟨b, hb⟩ := card_pos.1 (lt_of_lt_of_le (by decide) (H.three_le a u len))
  ⟨b, mem_sdiff.1 hb⟩

/-- At most the share `2J / m` of all points is exceptional. -/
theorem card_exceptional_le (len : u.length ≤ J) : m * #(exceptional χ part u) ≤ 2 * J * Fintype.card V := by
  have parts : m * #(univ.image part) ≤ Fintype.card V := mul_card_image_le_card _ _ <| forall_mem_image.2 fun a _ =>
    (H.le_card a).trans (card_le_card fun b hb => mem_filter.2 ⟨mem_univ b, (H.classes ..).1 hb⟩)
  have each : #(exceptional χ part u) ≤ 2 * J * #(univ.image part) :=
    (card_le_mul_card_image (f := part) _ _ <| forall_mem_image.2 fun a _ => (card_le_card fun b hb =>
      mem_inter.2 ⟨(H.classes ..).2 (mem_filter.1 hb).2, (mem_filter.1 hb).1⟩).trans (H.card_le a u len)).trans
      (Nat.mul_le_mul_left _ (card_le_card (image_subset_image (subset_univ _))))
  exact (Nat.mul_le_mul_left m each).trans ((mul_left_comm ..).trans_le (Nat.mul_le_mul_left _ parts))

/-- Fixing an exceptional point makes no further point exceptional. -/
theorem trans (hb : b ∈ exceptional χ part u) (hc : c ∈ exceptional χ part (b :: u))
    (len : u.length < J := by lengths) : c ∈ exceptional χ part u := by
  have hχ := H.coherent
  have cover : peers χ part u c ⊆ (exceptional χ part u).biUnion fun b => part c ∩ exceptional χ part (b :: u) := by
    intro c' hc'
    obtain ⟨mem, e⟩ := mem_peers.1 hc'
    obtain ⟨b', e'⟩ := hχ.extend e.symm b
    have eb : χ (b :: u) = χ (b' :: u) := hχ.sub e'
    have ec : χ (c :: b :: u) = χ (c' :: b' :: u) := hχ.sub e'
    exact mem_biUnion.2 ⟨b', (H.exceptional_congr eb).1 hb, mem_inter.2 ⟨mem, (H.exceptional_congr ec).1 hc⟩⟩
  have few := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun b _ => H.card_le c (b :: u))
  refine mem_exceptional.2 (le_trans (Nat.lt_of_mul_lt_mul_left (a := m) ?_).le (H.le_card c))
  linarith [Nat.mul_le_mul_left (2 * m) few, Nat.mul_le_mul_left (4 * J) (H.card_exceptional_le len.le), H.large,
    Nat.zero_le (J ^ 2 * Fintype.card V)]

/-- If fixing `b` makes `c` exceptional, then fixing `c` makes `b` exceptional. The proof counts the pairs that look
like `(b, c)` in two ways. -/
theorem exchange (hc : c ∈ exceptional χ part (b :: u)) (new : c ∉ exceptional χ part u)
    (len : u.length < J := by lengths) : b ∈ exceptional χ part (c :: u) := by
  have hχ := H.coherent
  by_contra hb
  have count : #(peers χ part u c) * #(peers χ part (c :: u) b) ≤ Fintype.card V * (2 * J) := by
    refine card_mul_le_card_mul (t := univ) (fun c' b' => χ (b' :: c' :: u) = χ (b :: c :: u))
      (fun c' hc' => ?_) fun b' _ => le_trans (card_le_card fun c' hc' => ?_) (H.card_le c (b' :: u))
    · exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq <|
        hχ.card_eq (mem_peers.1 hc').2.symm fun x y e => by simp only [mem_bipartiteAbove, mem_filter, mem_univ, e]
    · have e : χ (c' :: b' :: u) = χ (c :: b :: u) := hχ.sub (mem_filter.1 hc').2
      exact mem_inter.2 ⟨(mem_peers.1 (mem_filter.1 hc').1).1, (H.exceptional_congr e).2 hc⟩
  rw [mem_exceptional, not_le] at hb new
  have := Nat.mul_le_mul ((H.le_card c).trans new.le) ((H.le_card b).trans hb.le)
  linarith [H.large, Nat.mul_le_mul_right (Fintype.card V) (Nat.le_mul_self J), Nat.zero_le (J ^ 2 * Fintype.card V)]

/-- **Lemma 9.4.** Points of one part that are not exceptional are related in the same way to every part. -/
theorem extend_in_part (ha : a ∉ exceptional χ part u) (ha' : a' ∉ exceptional χ part u) (same : a' ∈ part a) (b : V)
    (len : u.length + 2 ≤ J := by lengths) : ∃ b' ∈ part b, χ (b :: a :: u) = χ (b' :: a' :: u) := by
  have hχ := H.coherent
  obtain ⟨z, hz, generic⟩ := H.exists_notMem b (a :: a' :: u)
  have e : χ (a :: z :: u) = χ (a' :: z :: u) :=
    H.alike (fun h => generic (H.mono (H.exchange h ha))) (fun h => generic (H.mono (H.exchange h ha'))) same
  obtain ⟨b', e'⟩ := hχ.extend e b
  have seen : b ∈ part z ↔ b' ∈ part z := H.sees (hχ.sub e')
  rw [(H.classes ..).1 hz] at seen
  exact ⟨b', seen.1 (H.classes.self b), hχ.sub e'⟩

end Featureless

end GraphIsomorphism
