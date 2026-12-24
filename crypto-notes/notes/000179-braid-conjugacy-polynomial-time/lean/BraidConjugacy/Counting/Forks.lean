import BraidConjugacy.Counting.Itinerary
import BraidConjugacy.Loops.Truncation

/-!
# A simple loop has few itineraries

Suppose that two threads of a simple loop arrive at a vertex by different sides and leave it together. However the two
threads are chosen, they stay together along an initial part of one and the same word, namely the way of the gap between
their two bundles. So each further letter adds only boundedly many itineraries.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset

variable {x y z : F} {l : Letter} {u v : Word} {a a' b m n : ℕ}

/-- The loops that begin with a given word form an interval. -/
theorem prefix_of_le_of_le (hx : v <+: x.toWord) (hz : v <+: z.toWord) (xy : x ≤ y) (yz : y ≤ z) : v <+: y.toWord := by
  rw [List.prefix_iff_eq_take] at hx hz ⊢
  have lower := monotone_take v.length xy
  have upper := monotone_take v.length yz
  simp only [hz.symm.trans hx] at upper
  rw [← toWord_mk_take y, upper.antisymm lower, toWord_mk_take, ← hx]

/-- Some thread of `x` arrives by the side `a` and goes on along `v`. -/
def Arrives (x : F) (a : ℕ) (v : Word) : Prop := ∃ A B, IsLift x A B ∧ dir A ≠ dir B ∧ dir A = a ∧ v <+: B.toWord

theorem arrives_of_frequency (h : frequency x a v b ≠ 0) : Arrives x a v :=
  let ⟨A, B, lift, ne, e, follows⟩ := frequency_ne_zero.1 h
  ⟨A, B, lift, ne, e, (follows_iff.1 follows).1⟩

/-- Of two words that can both be reached from each of two sides, one is a prefix of the other. -/
theorem Simple.prefix_or_prefix (hx : Simple x) (ne : a ≠ a') (hu : Arrives x a (l :: u)) (hu' : Arrives x a' (l :: u))
    (hv : Arrives x a (l :: v)) (hv' : Arrives x a' (l :: v)) : u <+: v ∨ v <+: u := by
  have first {w : Word} {B : F} (h : l :: w <+: B.toWord) : dir B = side l := by
    obtain ⟨q, e⟩ := h
    simp [dir, ← e]
  wlog order : Cyc (side l) a a' generalizing a a'
  · refine this ne.symm hu' hu hv' hv ?_
    obtain ⟨A, B, -, h, rfl, p⟩ := hu
    obtain ⟨A', B', -, h', rfl, p'⟩ := hu'
    rw [first p] at h
    rw [first p'] at h'
    simp only [cyc_def] at order ⊢
    omega
  -- The threads from one side all end before those from the other, and both words span the gap between them.
  have le {A B A' B' : F} {w w' : Word} (lift : IsLift x A B) (lift' : IsLift x A' B') (e : dir A = a)
      (e' : dir A' = a') (p : l :: w <+: B.toWord) (p' : l :: w' <+: B'.toWord) : B' ≤ B :=
    not_lt.1 fun lt => Apart.not_cross_lifts hx lift.symm lift'.symm
      (cross_of_dir ((first p).trans (first p').symm) lt (by rwa [first p, e, e']))
  obtain ⟨_, B, lB, -, eB, pB⟩ := hu
  obtain ⟨_, B', lB', -, eB', pB'⟩ := hu'
  obtain ⟨_, C, lC, -, eC, pC⟩ := hv
  obtain ⟨_, C', lC', -, eC', pC'⟩ := hv'
  simpa using List.prefix_or_prefix_of_prefix
    (prefix_of_le_of_le pB' pB (le_max_left B' C') (max_le (le lB lB' eB eB' pB pB') (le lB lC' eB eC' pB pC')))
    (prefix_of_le_of_le pC' pC (le_max_right B' C') (max_le (le lC lB' eC eB' pC pB') (le lC lC' eC eC' pC pC')))

/-- A side of arrival, a word and a side of departure. -/
abbrev Itinerary : Type := ℕ × Word × ℕ

/-- The itineraries of `m` letters that the loop takes. -/
def itineraries (x : F) (m : ℕ) : Finset Itinerary :=
  {p ∈ through x | m ≤ p.2.norm}.image fun p => (dir p.1, p.2.toWord.take m, headSide (p.2.toWord.drop m))

theorem mem_itineraries : (a, v, b) ∈ itineraries x m ↔ v.length = m ∧ frequency x a v b ≠ 0 := by
  simp only [itineraries, mem_image, mem_filter, mem_through, frequency_ne_zero, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨A, B, ⟨⟨lift, ne⟩, le⟩, rfl, rfl, rfl⟩
    exact ⟨List.length_take_of_le le, A, B, lift, ne, rfl, _, (List.take_append_drop ..).symm, rfl⟩
  · rintro ⟨rfl, A, B, lift, ne, rfl, q, e, rfl⟩
    exact ⟨A, B, ⟨⟨lift, ne⟩, by simp [FreeGroup.norm, e]⟩, by simp [e]⟩

theorem sides_of_frequency (hx : x ∈ Fr 0 n) (h : frequency x a v b ≠ 0) :
    a ∈ sides n ∧ b ∈ sides n ∧ ∀ l ∈ v, l.1 < n := by
  obtain ⟨A, B, lift, ne, rfl, follows⟩ := frequency_ne_zero.1 h
  obtain ⟨pre, rfl⟩ := follows_iff.1 follows
  have hB := lift.symm.mem_Fr ne.symm hx
  exact ⟨dir_mem_sides (lift.mem_Fr ne hx), headSide_drop_mem_sides hB _,
    fun l hl => (mem_Fr_iff.1 hB l (pre.subset hl)).2⟩

theorem frequency_tail_ne_zero (h : frequency x a (l :: v) b ≠ 0) : frequency x (side (opposite l)) v b ≠ 0 := by
  obtain ⟨A, B, lift, ne, -, follows⟩ := frequency_ne_zero.1 h
  obtain ⟨first, rest⟩ := follows_cons.1 follows
  have := dir_letter_inv_mul l A
  have := dir_letter_inv_mul l B
  exact frequency_ne_zero.2 ⟨_, _, (isLift_mul_left (FreeGroup.mk [l])⁻¹).2 lift, by omega, by omega, rest⟩

theorem card_itineraries_succ_le (hx : IsLoop n x) (m : ℕ) :
    #(itineraries x (m + 1)) ≤ #(itineraries x m) + (2 * n + 1) ^ 4 := by
  classical
  -- An itinerary is determined by its tail, unless another side leads to the same word.
  let Fork (e : Itinerary) : Prop := ∃ a', a' ≠ e.1 ∧ frequency x a' e.2.1 e.2.2 ≠ 0
  have shape {e : Itinerary} (h : e ∈ itineraries x (m + 1)) :
      ∃ a l v b, e = (a, l :: v, b) ∧ v.length = m ∧ frequency x a (l :: v) b ≠ 0 := by
    obtain ⟨a, _ | ⟨l, v⟩, b⟩ := e <;> rw [mem_itineraries] at h
    · simp at h
    · exact ⟨a, l, v, b, rfl, by simpa using h.1, h.2⟩
  rw [← card_filter_add_card_filter_not (s := itineraries x (m + 1)) Fork, add_comm]
  refine Nat.add_le_add
    (card_le_card_of_injOn (fun e => (side (opposite (e.2.1.headD (0, true))), e.2.1.tail, e.2.2)) ?_ ?_) ?_
  · intro e he
    obtain ⟨a, l, v, b, rfl, length, h⟩ := shape (mem_filter.1 he).1
    exact mem_itineraries.2 ⟨length, frequency_tail_ne_zero h⟩
  · intro e he f hf same
    obtain ⟨a, l, v, b, rfl, -, -⟩ := shape (mem_filter.1 he).1
    obtain ⟨a', l', v', b', rfl, -, h⟩ := shape (mem_filter.1 hf).1
    simp only [List.headD_cons, List.tail_cons, Prod.mk.injEq, side_inj] at same
    obtain ⟨letter, rfl, rfl⟩ := same
    obtain rfl : l = l' := by simpa using congrArg opposite letter
    rw [not_not.1 fun ne : a' ≠ a => (mem_filter.1 he).2 ⟨a', ne, h⟩]
  -- If another side does, then the two sides and the first letter determine the word.
  choose! other other_ne other_frequency using fun e (h : Fork e) => h
  refine (card_le_card_of_injOn (t := sides n ×ˢ sides n ×ˢ sides n ×ˢ sides n)
    (fun e => (e.1, other e, headSide e.2.1, e.2.2)) ?_ ?_).trans_eq
    (by simp only [card_product, sides, card_range]; ring)
  · intro e he
    have h' := sides_of_frequency hx.mem (other_frequency e (mem_filter.1 he).2)
    obtain ⟨a, ⟨i, s⟩, v, b, rfl, -, h⟩ := shape (mem_filter.1 he).1
    have lt : i < n := h'.2.2 (i, s) List.mem_cons_self
    exact mem_product.2 ⟨(sides_of_frequency hx.mem h).1, mem_product.2 ⟨h'.1, mem_product.2
      ⟨mem_range.2 (by cases s <;> simp only [headSide_cons, side_true, side_false] <;> omega), h'.2.1⟩⟩⟩
  · intro e he f hf same
    have ne := other_ne e (mem_filter.1 he).2
    have he' := other_frequency e (mem_filter.1 he).2
    have hf' := other_frequency f (mem_filter.1 hf).2
    obtain ⟨a, l, u, b, rfl, hu, h⟩ := shape (mem_filter.1 he).1
    obtain ⟨a', l', v, b', rfl, hv, h'⟩ := shape (mem_filter.1 hf).1
    simp only [headSide_cons, Prod.mk.injEq, side_inj] at same
    obtain ⟨rfl, e, rfl, rfl⟩ := same
    rcases hx.simple.prefix_or_prefix ne (arrives_of_frequency he') (arrives_of_frequency h)
      (e ▸ arrives_of_frequency hf') (arrives_of_frequency h') with p | p <;> rw [p.eq_of_length (by omega)]

/-- **A simple loop has linearly many itineraries of each length.** -/
theorem card_itineraries_le (hx : IsLoop n x) (m : ℕ) : #(itineraries x m) ≤ (2 * n + 1) ^ 2 + m * (2 * n + 1) ^ 4 := by
  induction m with
  | zero =>
    refine (card_le_card (t := sides n ×ˢ {[]} ×ˢ sides n) fun ⟨a, v, b⟩ h => ?_).trans (by simp [sides, sq])
    rw [mem_itineraries, List.length_eq_zero_iff] at h
    have := sides_of_frequency hx.mem h.2
    exact mem_product.2 ⟨this.1, mem_product.2 ⟨mem_singleton.2 h.1, this.2.1⟩⟩
  | succ m ih => have := card_itineraries_succ_le hx m; rw [add_mul]; omega

end BraidConjugacy
