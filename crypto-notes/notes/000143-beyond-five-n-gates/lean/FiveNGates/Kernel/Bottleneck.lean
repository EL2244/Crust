import FiveNGates.Drawing.Basic

/-!
# Either there is a bottleneck, or the inputs are thinly scattered (Lemma 6.3)

Inputs that crowd on one edge of the kernel form a small set of vertices with a hidden bit of its own. We collect such
sets greedily. If there are many, their union is one half of a good cut. If there are few, all the other inputs can be
snipped off. Where the paper appends a gate to spread out a crowd, we leave the inputs of the crowd in the kernel.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

variable {n : ℕ}

/-- A set of inputs that can be snipped off. They hang from different vertices, the *inner* vertices, and each inner
vertex has a wire to a vertex that is not inner. -/
structure Snipping (D : Drawing n) where
  inputs : Finset (Fin n)
  injective : ∀ x ∈ inputs, ∀ y ∈ inputs, D.head (.input x) = D.head (.input y) → x = y
  exists_exit : ∀ x ∈ inputs, ∃ w, D.tail w = D.head (.input x) ∧ ∀ y ∈ inputs, D.head (.input y) ≠ D.head w

namespace Drawing

variable (D : Drawing n)

theorem hiddenBits_add_le {Y Z : Set D.Vertex} (disjoint : ∀ v ∈ Y, v ∉ Z) :
    D.hiddenBits Z 1 + D.hiddenBits Y 1 ≤ D.hiddenBits (Z ∪ Y) 1 := by
  have inputs : ∑ x, (ind (.input x ∈ Z) + ind (.input x ∈ Y)) ≤ ∑ x, ind (.input x ∈ Z ∪ Y) :=
    sum_le_sum fun x _ => by by_cases h : .input x ∈ Y <;> simp [h, disjoint]
  have wires : ∑ w, ind (D.Leaves (Z ∪ Y) w) ≤ ∑ w, (ind (D.Leaves Z w) + ind (D.Leaves Y w)) :=
    sum_le_sum fun w _ => ind_le_add fun h => by simp only [Leaves, Set.mem_union] at h ⊢; tauto
  simp only [hiddenBits, Pi.one_apply, mul_one, sum_add_distrib] at inputs wires ⊢
  linarith

/-- A small set contains few inputs, and few wires enter it. -/
theorem inputs_add_wires_le (Z : Finset D.Vertex) : ∑ x, ind (.input x ∈ Z) + ∑ w, ind (D.head w ∈ Z) ≤ 2 * #Z := by
  rw [← sum_ind_mem, D.sum_head fun v => ind (v ∈ Z), D.sum_vertex, D.sum_vertex]
  simp only [Vertex.indegree, ← mul_sum]
  linarith [sum_ind_nonneg univ fun x => .input x ∈ Z, sum_ind_nonneg univ fun k => .fork k ∈ Z,
    sum_ind_nonneg univ fun z => .sink z ∈ Z]

theorem le_hiddenBits_compl (Z : Finset D.Vertex) : n - 2 * #Z ≤ D.hiddenBits {v | v ∉ Z} 1 := by
  have : ∑ w, ind (D.Leaves {v | v ∉ Z} w) ≤ ∑ w, ind (D.head w ∈ Z) :=
    sum_le_sum fun w _ => ind_mono fun h => not_not.1 h.2
  simp only [hiddenBits, Set.mem_ofPred_eq, ind_not, sum_sub_distrib, Pi.one_apply, mul_one, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith [D.inputs_add_wires_le Z]

/-- Some inputs, and the vertices that they hang from. -/
def around (J : Finset (Fin n)) : Finset D.Vertex := J.image .input ∪ J.image fun x => D.head (.input x)

/-- Only a gate is entered by two wires. -/
theorem exists_gate_of_head_eq {w w' : D.Wire} (ne : w ≠ w') (h : D.head w = D.head w') : ∃ g, D.head w = .gate g := by
  obtain ⟨_ | _ | _, rfl⟩ := D.feed.surjective w <;> obtain ⟨_ | _ | _, rfl⟩ := D.feed.surjective w' <;>
    simp_all [head, Port.vertex]

/-- A crowd: the inputs in `J` hang from gates, and a further input `x` reaches the rest of the circuit only through
these. -/
theorem one_le_hiddenBits_around {x : Fin n} {J : Finset (Fin n)} (new : x ∉ J)
    (gates : ∀ y ∈ J, ∃ g, D.head (.input y) = .gate g)
    (through : ∀ w, D.tail w = D.head (.input x) →
      ∃ y ∈ J, D.head (.input y) = D.tail w ∨ D.head (.input y) = D.head w) :
    1 ≤ D.hiddenBits (D.around (insert x J)) 1 := by
  have sent (w) (h : D.Leaves (D.around (insert x J)) w) : ∃ y ∈ J, D.head (.input y) = D.tail w := by
    simp only [Leaves, around, mem_coe, mem_union, mem_image, mem_insert] at h
    obtain ⟨⟨y, hy, eq⟩ | ⟨y, rfl | hy, eq⟩, outside⟩ := h
    · exact (outside (.inr ⟨y, hy, by rw [tail_eq_input.1 eq.symm]⟩)).elim
    · obtain ⟨y, hy, eq | eq⟩ := through w eq.symm
      exacts [⟨y, hy, eq⟩, (outside (.inr ⟨y, .inr hy, eq⟩)).elim]
    · exact ⟨y, hy, eq⟩
  have : Nonempty (Fin n) := ⟨x⟩
  choose! y mem eq using sent
  have wires : #{w | D.Leaves (D.around (insert x J)) w} ≤ #J := by
    refine card_le_card_of_injOn y (fun w hw => mem w (by simpa using hw)) fun w hw w' hw' same => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
    obtain ⟨g, hg⟩ := gates _ (mem w hw)
    rw [tail_eq_gate.1 ((eq w hw).symm.trans hg), tail_eq_gate.1 ((eq w' hw').symm.trans (same ▸ hg))]
  have inputs : #(insert x J) ≤ #{y | .input y ∈ D.around (insert x J)} :=
    card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ hy)⟩
  rw [card_insert_of_notMem new] at inputs
  simp only [hiddenBits, Pi.one_apply, mul_one, mem_coe]
  rw [sum_ind, sum_ind, le_sub_iff_add_le]
  exact_mod_cast (Nat.add_comm _ _).trans_le ((Nat.succ_le_succ wires).trans inputs)

/-- If no small set outside `Z` has a hidden bit, then all the inputs that do not touch `Z` can be snipped off. -/
theorem exists_snipping {Z : Finset D.Vertex}
    (none : ∀ Y : Finset D.Vertex, (∀ v ∈ Y, v ∉ Z) → #Y ≤ 6 → D.hiddenBits Y 1 < 1) :
    ∃ K : Snipping D, #K.inputsᶜ ≤ 2 * #Z := by
  let X : Finset (Fin n) := {x | .input x ∉ Z ∧ D.head (.input x) ∉ Z}
  have no_crowd {x J} (hx : x ∈ X) (hJ : J ⊆ X) (two : #J ≤ 2) : ¬1 ≤ D.hiddenBits (D.around (insert x J)) 1 := by
    refine not_le.2 (none _ (fun v hv => ?_) ?_)
    · have all := insert_subset hx hJ
      obtain h | h := mem_union.1 hv <;> obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      exacts [(mem_filter.1 (all hy)).2.1, (mem_filter.1 (all hy)).2.2]
    · have := card_insert_le x J
      exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  refine ⟨⟨X, fun x hx y hy eq => ?_, fun x hx => ?_⟩, ?_⟩
  · by_contra ne
    refine no_crowd hx (singleton_subset_iff.2 hy) (by simp) (D.one_le_hiddenBits_around (by simpa) ?_ ?_)
    · simpa using D.exists_gate_of_head_eq (by simpa using Ne.symm ne) eq.symm
    · exact fun w hw => ⟨y, mem_singleton_self y, .inl (hw.trans eq).symm⟩
  · by_contra! stuck
    have : Nonempty (Fin n) := ⟨x⟩
    choose! y mem eq using stuck
    refine no_crowd (J := ({w | D.tail w = D.head (.input x)} : Finset _).image y) hx
      (by simpa [image_subset_iff] using mem) (card_image_le.trans (D.card_tail_le _))
        (D.one_le_hiddenBits_around ?_ ?_ ?_)
    · simp only [mem_image, mem_filter, mem_univ, true_and]
      rintro ⟨w, hw, same⟩
      exact (D.place_lt w).ne (by rw [← eq w hw, same, hw])
    · simp only [mem_image, mem_filter, mem_univ, true_and]
      rintro _ ⟨w, hw, rfl⟩
      exact D.exists_gate_of_head_eq (fun h => D.head_ne_input _ (y w) (hw.symm.trans (congrArg D.tail h.symm)))
        (eq w hw)
    · exact fun w hw => ⟨y w, mem_image_of_mem _ (by simpa using hw), .inr (eq w hw)⟩
  · have : ∑ x, ind (x ∈ Xᶜ) ≤ ∑ x, (ind (.input x ∈ Z) + ind (D.head (.input x) ∈ Z)) :=
      sum_le_sum fun x _ => ind_le_add fun h => by simp [X] at h; tauto
    rw [sum_ind_mem, sum_add_distrib] at this
    have : (#Xᶜ : ℝ) ≤ 2 * #Z := by
      linarith [D.inputs_add_wires_le Z, D.sum_input_le fun w => ind_nonneg (D.head w ∈ Z)]
    exact_mod_cast this

/-- **Lemma 6.3.** Either a set of at most `6 s` vertices has `s` hidden bits, or all but `12 s` inputs can be snipped
off. -/
theorem bottleneck_or_snipping (s : ℕ) :
    (∃ Z : Finset D.Vertex, #Z ≤ 6 * s ∧ s ≤ D.hiddenBits Z 1) ∨ ∃ K : Snipping D, #K.inputsᶜ ≤ 12 * s := by
  induction s with
  | zero => exact .inl ⟨∅, by simp [hiddenBits, Leaves]⟩
  | succ s ih =>
    obtain ⟨Z, small, hidden⟩ | ⟨K, few⟩ := ih
    · by_cases more : ∃ Y : Finset D.Vertex, (∀ v ∈ Y, v ∉ Z) ∧ #Y ≤ 6 ∧ 1 ≤ D.hiddenBits Y 1
      · obtain ⟨Y, disjoint, six, one⟩ := more
        refine .inl ⟨Z ∪ Y, (card_union_le _ _).trans (by omega), ?_⟩
        rw [coe_union, Nat.cast_succ]
        exact (add_le_add hidden one).trans (D.hiddenBits_add_le disjoint)
      · obtain ⟨K, few⟩ := D.exists_snipping (Z := Z) (by simpa using more)
        exact .inr ⟨K, by omega⟩
    · exact .inr ⟨K, by omega⟩

end Drawing

end FiveNGates
