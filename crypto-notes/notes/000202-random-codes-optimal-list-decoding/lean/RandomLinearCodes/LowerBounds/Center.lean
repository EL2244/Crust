import RandomLinearCodes.LowerBounds.Codes

/-!
# Building a word that is close to many codewords

By the pigeonhole principle, among many words there are `m` that are equal in `d` given positions. Share out some other
positions among them, `b` to each. The word that has their common symbols, and copies each of them on its share, agrees with
each in at least `d + b` positions.
-/

open Finset

namespace RandomLinearCodes

variable {A : Type} [DecidableEq A] {n m d b : ℕ} {J K : Finset (Fin n)}

/-- The number of positions of `J` in which two words agree. -/
def agreement (J : Finset (Fin n)) (x y : Fin n → A) : ℕ := #{i ∈ J | x i = y i}

theorem agreement_add_hammingDist (J : Finset (Fin n)) (x y : Fin n → A) :
    agreement J x y + agreement Jᶜ x y + hammingDist x y = n := by
  simpa only [agreement, card_filter, sum_add_sum_compl, Fintype.card_fin] using card_agree_add_hammingDist x y

theorem agreement_eq_card {x y : Fin n → A} (h : ∀ i ∈ J, x i = y i) : agreement J x y = #J := card_filter_eq_iff.2 h

theorem agreement_piecewise (hK : K ⊆ J) (x y c : Fin n → A) :
    agreement J (K.piecewise x y) c = agreement K x c + agreement (J \ K) y c := by
  simp only [agreement, card_filter]
  rw [← sum_sdiff hK, add_comm]
  congr 1 <;> exact sum_congr rfl fun i hi => by simp_all

/-- Share out the positions `J` among the words of `T`. -/
theorem exists_sharing (base : Fin n → A) (T : Finset (Fin n → A)) (room : #T * b ≤ #J) :
    ∃ y, (∀ i ∉ J, y i = base i) ∧ ∀ c ∈ T, b ≤ agreement J y c := by
  induction T using Finset.induction_on generalizing J with
  | empty => exact ⟨base, by simp⟩
  | insert c T hc ih =>
    rw [card_insert_of_notMem hc, Nat.succ_mul] at room
    obtain ⟨K, hK, size⟩ := J.exists_subset_card_eq (n := b) (by omega)
    obtain ⟨y, outside, others⟩ := ih (J := J \ K) (by rw [card_sdiff_of_subset hK]; omega)
    refine ⟨K.piecewise c y, by grind [piecewise], ?_⟩
    simp only [agreement_piecewise hK, forall_mem_insert]
    exact ⟨by rw [agreement_eq_card fun _ _ => rfl]; omega, fun c' hc' => le_add_left (others c' hc')⟩

variable [Fintype A]

/-- Among `m qᵈ` words there are `m` that agree with one word `y` in `d + b` positions of `J`. Outside `J`, we may prescribe `y`. -/
theorem exists_center (base : Fin n → A) {N : Finset (Fin n → A)} (room : d + m * b ≤ #J)
    (large : m * Fintype.card A ^ d ≤ #N) :
    ∃ y, (∀ i ∉ J, y i = base i) ∧ ∃ T ⊆ N, #T = m ∧ ∀ c ∈ T, d + b ≤ agreement J y c := by
  obtain ⟨K, hK, rfl⟩ := J.exists_subset_card_eq (n := d) (by omega)
  obtain ⟨u, -, many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := N) (f := K.restrict) (n := m)
    (fun _ _ => mem_univ _) ⟨K.restrict base, mem_univ _⟩ (by simpa [mul_comm] using large)
  obtain ⟨T, hT, rfl⟩ := exists_subset_card_eq many
  obtain ⟨y, outside, shares⟩ := exists_sharing base T (J := J \ K) (b := b) (by rw [card_sdiff_of_subset hK]; omega)
  refine ⟨K.piecewise (Function.updateFinset base K u) y, fun i hi => ?_, T, hT.trans (filter_subset _ _), rfl, fun c hc => ?_⟩
  · rw [piecewise_eq_of_notMem _ _ _ (notMem_mono hK hi), outside i (notMem_mono sdiff_subset hi)]
  · obtain ⟨-, rfl⟩ := mem_filter.1 (hT hc)
    rw [agreement_piecewise hK, agreement_eq_card fun i hi => by simp [Function.updateFinset, hi]]
    exact Nat.add_le_add_left (shares c hc) _

/-- Few codewords agree with a codeword `c₀` in `t` positions outside `J`. Otherwise, changing `c₀` inside `J` would give a word
that is close to `c₀` and to `L` of them. -/
theorem ShortLists.few_partners {C : Finset (Fin n → A)} {r L t : ℕ} (short : ShortLists C r L) {c₀ : Fin n → A} (h₀ : c₀ ∈ C)
    (hJ : #J ≤ r) (room : d + L * b ≤ #J) (close : n ≤ d + b + t + r) :
    #{c ∈ C.erase c₀ | t ≤ agreement Jᶜ c₀ c} < L * Fintype.card A ^ d := by
  by_contra! many
  obtain ⟨y, outside, T, hT, rfl, inside⟩ := exists_center c₀ room many
  have ball : insert c₀ T ⊆ {c ∈ C | hammingDist y c ≤ r} := by
    refine insert_subset (mem_filter.2 ⟨h₀, (hammingDist_le_card outside).trans hJ⟩) fun c hc => ?_
    obtain ⟨codeword, partner⟩ := mem_filter.1 (hT hc)
    have same : agreement Jᶜ y c = agreement Jᶜ c₀ c :=
      congrArg card (filter_congr fun i hi => by rw [outside i (mem_compl.1 hi)])
    exact mem_filter.2 ⟨mem_of_mem_erase codeword, by linarith [inside c hc, agreement_add_hammingDist J y c]⟩
  have new : c₀ ∉ T := fun h => by simpa using hT h
  simpa [new] using (card_le_card ball).trans (short y)

end RandomLinearCodes
