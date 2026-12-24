import BraidConjugacy.Loops.Disjoint

/-!
# How often a loop takes a route

A loop with exponentially many letters is known to the algorithms by the number of times that it takes each short route.
These numbers play the part of the paper's normal coordinates. An itinerary is a word together with the sides by which
the loop leaves its two ends. We count the lifts of the loop, in either direction, that follow the itinerary from the
vertex `1`.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset

attribute [-simp] inv_mk mul_mk

variable {x y A B : F} {P Q : F → F → Prop} {l : Letter} {v : Word} {a b n : ℕ}

/-- The lifts of `x` that pass through the vertex `1`. -/
def through (x : F) : Finset (F × F) :=
  ((range (x.norm + 1)).biUnion fun t =>
    let A : F := (FreeGroup.mk (x.toWord.take t))⁻¹
    {(A, A * x), (A * x, A)}).filter fun p => dir p.1 ≠ dir p.2

theorem mem_through {p : F × F} : p ∈ through x ↔ IsLift x p.1 p.2 ∧ dir p.1 ≠ dir p.2 := by
  have start {A : F} (h : dir A ≠ dir (A * x)) : ∃ t, t < x.norm + 1 ∧ A = (FreeGroup.mk (x.toWord.take t))⁻¹ := by
    have pre : A⁻¹.toWord <+: x.toWord := between_one_iff.1 fun e => (h (by simpa using e)).elim
    exact ⟨_, Nat.lt_succ_of_le pre.length_le, by rw [← List.prefix_iff_eq_take.1 pre, mk_toWord, inv_inv]⟩
  obtain ⟨A, B⟩ := p
  simp only [through, mem_filter, mem_biUnion, mem_range, mem_insert, mem_singleton, Prod.mk.injEq]
  refine and_congr_left fun h => ⟨?_, ?_⟩
  · rintro ⟨t, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.inl rfl, .inr rfl]
  · rintro (rfl | rfl)
    · exact (start h).imp fun t e => ⟨e.1, .inl (by rw [← e.2]; exact ⟨rfl, rfl⟩)⟩
    · exact (start h.symm).imp fun t e => ⟨e.1, .inr (by rw [← e.2]; exact ⟨rfl, rfl⟩)⟩

theorem card_through_le (x : F) : #(through x) ≤ (x.norm + 1) * 2 :=
  (card_filter_le ..).trans <| (card_biUnion_le_card_mul _ _ 2 fun _ _ => card_le_two).trans (by simp)

theorem IsLift.mem_Fr (h : IsLift x A B) (ne : dir A ≠ dir B) (hx : x ∈ Fr 0 n) : A ∈ Fr 0 n := by
  have start {A : F} (h : dir A ≠ dir (A * x)) : A ∈ Fr 0 n := by
    simpa using Between.mem_Fr (m := A⁻¹) (fun e => (h (by simpa using e)).elim) hx
  rcases h with rfl | rfl
  exacts [start ne, mul_mem (start ne.symm) hx]

/-- The sides of a vertex that loops among `n` pegs use. -/
def sides (n : ℕ) : Finset ℕ := range (2 * n + 1)

theorem dir_mem_sides (h : x ∈ Fr 0 n) : dir x ∈ sides n := mem_range.2 (by have := dir_of_mem_Fr h; omega)

theorem headSide_drop_mem_sides (h : x ∈ Fr 0 n) (k : ℕ) : headSide (x.toWord.drop k) ∈ sides n := by
  rw [← (toWord_of_eq_append (List.take_append_drop k x.toWord).symm).2]
  exact dir_mem_sides (mul_mem (inv_mem (mem_Fr_of_prefix h (List.take_prefix ..))) h)

/-- The number of lifts of `x` whose two ends satisfy `P`. -/
def liftCount (x : F) (P : F → F → Prop) : ℕ := {p : F × F | IsLift x p.1 p.2 ∧ P p.1 p.2}.ncard

theorem liftCount_congr (e : F ≃ F) (lift : ∀ A B, IsLift y (e A) (e B) ↔ IsLift x A B)
    (h : ∀ A B, P A B ↔ Q (e A) (e B)) : liftCount x P = liftCount y Q :=
  Set.ncard_congr' ((e.prodCongr e).subtypeEquiv fun p => and_congr (lift p.1 p.2).symm (h p.1 p.2))

theorem liftCount_translate (g : F) (h : ∀ A B, P A B ↔ Q (g * A) (g * B)) : liftCount x P = liftCount x Q :=
  liftCount_congr (Equiv.mulLeft g) (fun _ _ => isLift_mul_left g) h

theorem liftCount_swap (h : ∀ A B, P A B ↔ Q B A) : liftCount x P = liftCount x Q :=
  Set.ncard_congr' ((Equiv.prodComm F F).subtypeEquiv fun p => and_congr Or.comm (h p.1 p.2))

theorem liftCount_eq_card {R : F × F → Prop} [DecidablePred R] (h : ∀ A B, P A B ↔ dir A ≠ dir B ∧ R (A, B)) :
    liftCount x P = #((through x).filter R) := by
  rw [← Set.ncard_coe_finset, liftCount]
  exact congrArg Set.ncard (Set.ext fun p => by simp [mem_through, h, and_assoc])

/-- The reduced word of `B` begins with `v` and then leaves by the side `b`. -/
def Follows (v : Word) (b : ℕ) (B : F) : Prop := ∃ q, B.toWord = v ++ q ∧ headSide q = b

@[simp] theorem follows_nil : Follows [] b B ↔ dir B = b := by simp [Follows, dir]

theorem follows_iff : Follows v b B ↔ v <+: B.toWord ∧ headSide (B.toWord.drop v.length) = b :=
  ⟨fun ⟨q, e, h⟩ => by simpa [e] using h, fun ⟨⟨q, e⟩, h⟩ => ⟨q, e.symm, by simpa [← e] using h⟩⟩

theorem follows_side : Follows v (side l) B ↔ v ++ [l] <+: B.toWord := by
  simp only [Follows, headSide_eq_side]
  exact ⟨fun ⟨_, e, q, h⟩ => ⟨q, by simp [e, h]⟩, fun ⟨q, e⟩ => ⟨_, by simp [← e], q, rfl⟩⟩

theorem follows_cons : Follows (l :: v) b B ↔ dir B = side l ∧ Follows v b ((FreeGroup.mk [l])⁻¹ * B) := by
  refine ⟨fun ⟨q, e, h⟩ => ⟨by simp [dir, e], q, (toWord_of_eq_append (u := [l]) e).2, h⟩, fun ⟨first, q, e, h⟩ => ?_⟩
  obtain ⟨y, hy, rfl⟩ := dir_eq_side.1 first
  exact ⟨q, by simpa [toWord_letter_mul hy] using e, h⟩

theorem dir_letter_inv_mul (l : Letter) (A : F) :
    dir ((FreeGroup.mk [l])⁻¹ * A) = side (opposite l) ↔ dir A ≠ side l := by
  rw [← mk_opposite, dir_letter_mul, opposite_opposite]

/-- The number of times that `x` or `x⁻¹` arrives by the side `a`, runs along `v` and leaves by the side `b`. -/
def frequency (x : F) (a : ℕ) (v : Word) (b : ℕ) : ℕ :=
  liftCount x fun A B => dir A ≠ dir B ∧ dir A = a ∧ Follows v b B

/-- The first letter of an itinerary can be regarded as the side of arrival for the rest. -/
theorem liftCount_follows_cons :
    (liftCount x fun A B => dir A ≠ dir B ∧ Follows (l :: v) b B) = frequency x (side (opposite l)) v b :=
  liftCount_translate (FreeGroup.mk [l])⁻¹ fun A B => by
    have := dir_letter_inv_mul l A
    have := dir_letter_inv_mul l B
    rw [follows_cons]
    grind

open Classical in
theorem frequency_eq_card : frequency x a v b = #{p ∈ through x | dir p.1 = a ∧ Follows v b p.2} :=
  liftCount_eq_card fun _ _ => Iff.rfl

theorem frequency_le : frequency x a v b ≤ (x.norm + 1) * 2 :=
  frequency_eq_card.trans_le ((card_le_card fun _ h => by simp_all).trans (card_through_le x))

theorem frequency_ne_zero :
    frequency x a v b ≠ 0 ↔ ∃ A B, IsLift x A B ∧ dir A ≠ dir B ∧ dir A = a ∧ Follows v b B := by
  simp only [frequency_eq_card, card_ne_zero, Finset.Nonempty, mem_filter, mem_through, Prod.exists, and_assoc]

/-- The itineraries that a loop takes are the subwords of its word and of the inverse word. -/
theorem frequency_ne_zero_iff_subword (ne : x ≠ 1) : frequency x a v b ≠ 0 ↔
    ∃ p q, (x.toWord = p ++ v ++ q ∨ x⁻¹.toWord = p ++ v ++ q) ∧ headSide (invRev p) = a ∧ headSide q = b := by
  rw [frequency_ne_zero]
  constructor
  · rintro ⟨A, B, lift, differ, rfl, q, hB, hq⟩
    have word := toWord_mul_of_dir (x := A⁻¹) (y := B) fun e => (differ (by simpa using e)).elim
    rw [hB, ← List.append_assoc] at word
    refine ⟨A⁻¹.toWord, q, ?_, by rw [← toWord_inv, inv_inv, dir], hq⟩
    rw [← word]
    exact lift.imp (fun e => by simp [← e]) fun e => by simp [← e]
  · rintro ⟨p, q, word, rfl, rfl⟩
    obtain ⟨y, hy, word⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y.toWord = p ++ (v ++ q) := by simpa using word
    obtain ⟨hp, hq⟩ := toWord_of_eq_append word
    have between := between_of_prefix ⟨_, word.symm⟩
    refine ⟨(FreeGroup.mk p)⁻¹, (FreeGroup.mk p)⁻¹ * y, hy.imp (by simp +contextual) (by simp +contextual), fun e => ?_,
      by rw [dir, toWord_inv, hp], q, hq, rfl⟩
    have one : y = 1 := (between (by simpa using e)).trans (between.symm (by simpa using e.symm)).symm
    rcases hy with rfl | rfl <;> exact ne (by simpa using one)

end BraidConjugacy
