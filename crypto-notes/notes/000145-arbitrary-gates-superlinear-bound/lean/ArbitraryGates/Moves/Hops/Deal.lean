import ArbitraryGates.Moves.Hops.Items

/-! # Dealing values evenly

The items with the same key form a *class*. We deal values to the items of each class in turn, like cards, so that every
value occurs about equally often in it. This takes one sort: the ranks of a class are consecutive numbers, and the value
of an item consists of the last digits of its rank.

The words of a cell are dealt their paths in this way, and later their seats on a link. -/

noncomputable section
namespace ArbitraryGates.Hops
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G b d w u : ℕ}

/-- Of `n` consecutive numbers, at most ⌈n / m⌉ have the same residue modulo `m`. -/
theorem card_same_residue {ι : Type} {s : Finset ι} {r : ι → ℕ} {m n low : ℕ} (pos : 0 < m) (distinct : Injective r)
    (between : ∀ i ∈ s, low ≤ r i ∧ r i < low + n) (congruent : ∀ i ∈ s, ∀ j ∈ s, r i % m = r j % m) :
    m * s.card < n + m := by
  obtain rfl | ⟨j, hj⟩ := s.eq_empty_or_nonempty
  · exact Nat.add_pos_right n pos
  have few : #s ≤ #{x ∈ Ico low (low + n) | x ≡ r j [MOD m]} :=
    card_le_card_of_injOn r (fun i hi => mem_filter.2 ⟨mem_Ico.2 (between i hi), congruent i hi j hj⟩) distinct.injOn
  have exactly := Nat.Ico_filter_modEq_card low (low + n) pos (r j)
  rw [Nat.cast_add, add_sub_right_comm, add_div] at exactly
  have bound : (#s : ℤ) ≤ ⌈(n / m : ℚ)⌉ := ((Nat.cast_le.2 few).trans exactly.le).trans <|
    max_le (sub_le_iff_le_add'.2 (Int.ceil_add_le _ _)) (by positivity)
  rw [Int.le_ceil_iff, lt_div_iff₀ (mod_cast pos), Int.cast_natCast] at bound
  qify
  linarith

/-- The ranks of a class are consecutive. -/
theorem ranks_consecutive (key : Word b → Word d) (k : Word d) : ∃ low, ∀ i, key i = k →
    low ≤ num (ranks key i) ∧ num (ranks key i) < low + (univ.filter fun j => key j = k).card := by
  refine ⟨(univ.filter fun j => num (key j) < num k).card, ?_⟩
  rintro i rfl
  rw [num_ranks]
  refine ⟨card_le_card fun j => by simp +contextual, (card_lt_card ⟨fun j => ?_, fun all => ?_⟩).trans_le
    (card_union_le _ _)⟩
  · simp only [mem_union, mem_filter, mem_univ, true_and, num_injective.eq_iff]
    exact Or.imp_right And.left
  · simpa using @all i

/-- Within a group, deal the values `Υ` so that each occurs at most ⌈n / |Υ|⌉ times in a class of `n` items. -/
theorem deal (S : Sorter O G b w u) (I κ Υ : Type) [Fintype I] [Strings κ] [Strings Υ] [Fintype Υ]
    (room : Fintype.card I ≤ 2 ^ b) (keys : len κ < b) (values : len Υ ≤ b) :
    Solves O G (fun _ => True) (fun (x : Items I κ) (value : I → Υ) => ∀ k t,
      Fintype.card Υ * count (fun i => ((x i).1, (x i).2, value i)) (· = (k, t)) < count x (· = k) + Fintype.card Υ)
      (1010 * (2 ^ b * u)) := by
  classical
  have ⟨_, _, _, _, _⟩ := S
  obtain ⟨place⟩ : Nonempty (I ↪ Word b) := Embedding.nonempty_of_card_le (by simpa using room)
  refine ((S.ranking le_rfl).start fun (x : Items I κ) p => recode (Word b) (padded place x p)).output
    (fun z i => recode Υ (bin (len Υ) (num (z.2 (place i))))) ?_
  rintro x _ rfl k t
  generalize keyed : (fun p => recode (Word b) (padded place x p)) = key
  have same (p) : key p = recode (Word b) (true, k) ↔ (padded place x p).1 ∧ (padded place x p).2 = k := by
    rw [← keyed, (recode_injective (by lengths; omega)).eq_iff, Prod.ext_iff]
  obtain ⟨low, between⟩ := ranks_consecutive key (recode (Word b) (true, k))
  simp only [same] at between
  rw [← count_padded (place := place) (x := x), count_eq_card, count_eq_card]
  norm_cast
  refine card_same_residue (low := low) Fintype.card_pos
    (num_injective.comp ((ranks_bijective key).1.comp place.injective)) (fun i hi => between _ ?_) fun i hi j hj => ?_
  · simp_all only [padded_apply, mem_filter, Prod.mk.injEq, and_self]
  · simp only [mem_filter, Prod.mk.injEq] at hi hj
    simpa only [num_bin_eq_mod, card_strings Υ, comp_apply] using
      congrArg num (recode_injective (len_word _).le (hi.2.2.2.trans hj.2.2.2.symm))

end ArbitraryGates.Hops
