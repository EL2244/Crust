import Shared.Algebra.Groups.Alternating

/-!
# Products of Johnson graphs

Cameron groups act on tuples of subsets. These are the vertices of a graph, in which a move exchanges one element of one
subset. Lemma 11.5 recovers the subsets from the distances in this graph.
-/

noncomputable section

namespace GraphIsomorphism.Johnson

open Equiv Finset Pointwise

variable {r k : ℕ} {s t t' u : Fin r → Finset (Fin k)} {i i' : Fin r} {a b c a' b' c' : Fin k}

/-- `t` is obtained from `s` by replacing `a` with `b` in coordinate `i`. -/
structure Move (s t : Fin r → Finset (Fin k)) (i : Fin r) (a b : Fin k) : Prop where
  old : a ∈ s i
  new : b ∉ s i
  mem : ∀ l x, x ∈ t l ↔ x ∈ s l ∧ ¬(l = i ∧ x = a) ∨ l = i ∧ x = b

/-- The number of elements that have to be replaced on the way from `s` to `t`. -/
def distance (s t : Fin r → Finset (Fin k)) : ℕ := #{z : Fin r × Fin k | z.2 ∈ s z.1 ∧ z.2 ∉ t z.1}

theorem exists_move (old : a ∈ s i) (new : b ∉ s i) : ∃ t, Move s t i a b ∧ ∀ l, #(t l) = #(s l) := by
  refine ⟨fun l => if l = i then insert b ((s i).erase a) else s l, ⟨old, new, fun l x => ?_⟩, fun l => ?_⟩
  · by_cases h : l = i <;> simp [h]
    tauto
  · by_cases h : l = i
    · simp only [h, ite_true]
      rw [card_insert_of_notMem fun h => new (mem_of_mem_erase h), card_erase_add_one old]
    · simp [h]

theorem Move.unique (h : Move s t i a b) (h' : Move s t' i a b) : t = t' :=
  funext fun l => Finset.ext fun x => (h.mem l x).trans (h'.mem l x).symm

theorem Move.label_eq (h : Move s t i a b) (h' : Move s t i' a' b') : i = i' ∧ a = a' := by
  have := h.mem i a
  have := h'.mem i a
  have := h.old
  have := h.new
  grind

theorem Move.distance_eq (h : Move s t i a b) (u : Fin r → Finset (Fin k)) :
    distance t u + (if a ∈ u i then 0 else 1) = distance s u + (if b ∈ u i then 0 else 1) := by
  have add (s : Fin r → Finset (Fin k)) (x : Fin k) (n : ℕ) : distance s u + n =
      ∑ z : Fin r × Fin k, ((if z.2 ∈ s z.1 ∧ z.2 ∉ u z.1 then 1 else 0) + if z = (i, x) then n else 0) := by
    rw [sum_add_distrib, distance, card_filter, sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [add t a, add s b]
  refine sum_congr rfl fun ⟨l, x⟩ _ => ?_
  have := h.mem l x
  have := h.old
  have := h.new
  grind

theorem distance_le : distance s t ≤ r * k := (card_le_univ _).trans (by simp)

theorem distance_eq_zero (same : ∀ l, #(s l) = #(t l)) : distance s t = 0 ↔ s = t := by
  rw [distance, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h => funext fun l => eq_of_subset_of_card_le (fun x hx => ?_) (same l).ge, by rintro rfl; simp⟩
  exact not_not.1 fun no => h (mem_univ (l, x)) ⟨hx, no⟩

/-- From `s` there is a move towards every other tuple. -/
theorem exists_exchange (same : ∀ l, #(s l) = #(u l)) (ne : s ≠ u) :
    ∃ i a b, a ∈ s i ∧ b ∉ s i ∧ a ∉ u i ∧ b ∈ u i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  obtain ⟨a, ha⟩ := not_subset.1 fun h => hi (eq_of_subset_of_card_le h (same i).ge)
  obtain ⟨b, hb⟩ := not_subset.1 fun h => hi (eq_of_subset_of_card_le h (same i).le).symm
  exact ⟨i, a, b, ha.1, hb.2, ha.2, hb.1⟩

theorem exists_outside {S : Finset (Fin k)} (l : List (Fin k)) (h : #S + l.length < k) : ∃ x, x ∉ S ∧ x ∉ l := by
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := S ∪ l.toFinset) (t := univ)
    (((card_union_le ..).trans (Nat.add_le_add_left l.toFinset_card_le _)).trans_lt (by simpa using h))
  exact ⟨x, by simpa using hx⟩

/-- The alternating group is transitive on the small subsets with one marked point inside and two outside. -/
theorem exists_even {S S' : Finset (Fin k)} (same : #S' = #S) (room : #S' + 4 ≤ k) (ha : a ∈ S) (hb : b ∉ S)
    (hc : c ∉ S) (ne : b ≠ c) (ha' : a' ∈ S') (hb' : b' ∉ S') (hc' : c' ∉ S') (ne' : b' ≠ c') :
    ∃ σ ∈ alternatingGroup (Fin k), (∀ x, σ x ∈ S' ↔ x ∈ S) ∧ σ a = a' ∧ σ b = b' ∧ σ c = c' := by
  have keep {σ : Perm (Fin k)} (h : ∀ x, σ x ∈ S' ↔ x ∈ S) (y z : Fin k) (side : y ∈ S' ↔ z ∈ S') (x) :
      (swap y z * σ) x ∈ S' ↔ x ∈ S := by
    rw [← h, Perm.mul_apply, swap_apply_def]
    grind
  have send {σ : Perm (Fin k)} (h : ∀ x, σ x ∈ S' ↔ x ∈ S) (y z : Fin k) (side : y ∈ S ↔ z ∈ S') :
      ∃ τ : Perm (Fin k), (∀ x, τ x ∈ S' ↔ x ∈ S) ∧ τ y = z ∧ ∀ x w, σ x = w → x ≠ y → w ≠ z → τ x = w :=
    ⟨_, keep h (σ y) z ((h y).trans side), by simp, by
      rintro x _ rfl ne ne'
      exact swap_apply_of_ne_of_ne (σ.injective.ne ne) ne'⟩
  -- Take `S` to `S'`, and correct the images of the three points by transpositions.
  obtain ⟨σ₀, eq⟩ := Perm.exists_map_finset_eq S S' same.symm
  obtain ⟨σ₁, h₁, a₁, -⟩ := send (σ := σ₀) (fun x => eq ▸ mem_map' σ₀.toEmbedding) a a' (iff_of_true ha ha')
  obtain ⟨σ₂, h₂, b₂, rest₂⟩ := send h₁ b b' (iff_of_false hb hb')
  obtain ⟨σ, h, c₃, rest⟩ := send h₂ c c' (iff_of_false hc hc')
  have a₃ := rest a a' (rest₂ a a' a₁ (by grind) (by grind)) (by grind) (by grind)
  have b₃ := rest b b' b₂ ne ne'
  -- Two points are left over, so an even permutation does the same on `S`, `b` and `c`.
  obtain ⟨τ, even, agree⟩ := alternatingGroup.exists_eqOn σ (s := insert b (insert c S)) (by simp [hb, hc, ne]; omega)
  simp only [forall_mem_insert] at agree
  have onto : τ • S = S' := eq_of_subset_of_card_le
    (image_subset_iff.2 fun x hx => by rwa [Perm.smul_def, agree.2.2 x hx, h]) (by simp [same])
  exact ⟨τ, even, fun x => onto ▸ smul_mem_smul_finset_iff τ, (agree.2.2 a ha).trans a₃, agree.1.trans b₃,
    agree.2.1.trans c₃⟩

end GraphIsomorphism.Johnson
