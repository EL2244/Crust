import PlainMinRank.Decomposition.Definitions

/-!
# Moving cuts

Moving a cut by one bit at most doubles the rank. So narrow noise can be sorted into a few terms, at cuts of our choice.
-/

noncomputable section
namespace PlainMinRank
open Complexity

variable {ι X H H' : Type} {index : X → ℕ} {n s r r' : ℕ} {E E' : X → Matrix H H' F2}

namespace FactorsAt

theorem zero : FactorsAt index s r (0 : X → Matrix H H' F2) := ⟨Fin r, inferInstance, 0, 0, by simp, by simp⟩

theorem mono (h : FactorsAt index s r E) (le : r ≤ r') : FactorsAt index s r' E :=
  let ⟨κ, _, L, R, card, h⟩ := h
  ⟨κ, _, L, R, card.trans le, h⟩

theorem add (h : FactorsAt index s r E) (h' : FactorsAt index s r' E') : FactorsAt index s (r + r') (E + E') := by
  obtain ⟨κ, _, L, R, card, h⟩ := h
  obtain ⟨κ', _, L', R', card', h'⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, fun a => (L a).fromCols (L' a), fun b => (R b).fromRows (R' b), by simp; omega,
    fun x => by rw [Matrix.fromCols_mul_fromRows, Pi.add_apply, h, h']⟩

theorem sum (I : Finset ι) {E : ι → X → Matrix H H' F2} (h : ∀ i ∈ I, FactorsAt index s r (E i)) :
    FactorsAt index s (I.card * r) (∑ i ∈ I, E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact zero
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- The cut can be moved up past a digit with `d` values, with one term for each value. -/
theorem up (h : FactorsAt index s r E) {d : ℕ} (pos : 0 < d) : FactorsAt index (s * d) (d * r) E := by
  obtain ⟨κ, _, L, R, card, h⟩ := h
  convert sum (index := index) (s := s * d) (r := r) (Finset.range d) fun t _ =>
    ⟨κ, _, fun a => if a / s = t then L (a % s) else 0, fun b => R (t + d * b), card, fun _ => rfl⟩ using 1
  · simp
  · funext x
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (index x / s % d) (Finset.mem_range.2 (Nat.mod_lt _ pos))]
    · simp [h, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
    · intro t _ ne
      simp [Nat.mod_mul_right_div_self, ne.symm]

/-- It can be moved down in the same way. -/
theorem down {d : ℕ} (h : FactorsAt index (s * d) r E) (pos : 0 < d) : FactorsAt index s (d * r) E := by
  obtain ⟨κ, _, L, R, card, h⟩ := h
  convert sum (index := index) (s := s) (r := r) (Finset.range d) fun t _ =>
    ⟨κ, _, fun a => L (a + s * t), fun b => if b % d = t then R (b / d) else 0, card, fun _ => rfl⟩ using 1
  · simp
  · funext x
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (index x / s % d) (Finset.mem_range.2 (Nat.mod_lt _ pos))]
    · simp [h, Nat.mod_mul, Nat.div_div_eq_div_mul]
    · intro t _ ne
      simp [ne.symm]

/-- Moving a cut by at most `reach` bits multiplies the rank by at most `2 ^ reach`. -/
theorem move {c c' reach : ℕ} (h : FactorsAt index (2 ^ c) r E) (above : c ≤ c' + reach) (below : c' ≤ c + reach) :
    FactorsAt index (2 ^ c') (2 ^ reach * r) E := by
  rcases le_total c c' with le | le <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  · rw [pow_add]
    exact (h.up (Nat.two_pow_pos d)).mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega)))
  · rw [pow_add] at h
    exact (h.down (Nat.two_pow_pos d)).mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega)))

/-- The inner dimension can be padded to exactly `r`. -/
theorem exists_factors (h : FactorsAt index s r E) :
    ∃ (L : ℕ → Matrix H (Fin r) F2) (R : ℕ → Matrix (Fin r) H' F2), ∀ x, E x = L (index x % s) * R (index x / s) := by
  obtain ⟨κ, _, L, R, card, h⟩ := h
  let e : Fin r ≃ κ ⊕ Fin (r - Fintype.card κ) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun a => .of fun i k => Sum.elim (L a i) 0 (e k), fun b => .of fun k j => Sum.elim (R b · j) 0 (e k), fun x => ?_⟩
  ext i j
  simp only [h, Matrix.mul_apply, Matrix.of_apply]
  rw [Equiv.sum_comp e fun k => Sum.elim (L _ i) 0 k * Sum.elim (R _ · j) 0 k]
  simp [Fintype.sum_sum_type]

/-- At a cut between two groups of modes, each factor depends on one group. -/
theorem split (h : FactorsAt index s r E) (low high : X → ℕ) (digits : ∀ x, index x = low x + s * high x) (lt : ∀ x, low x < s) :
    ∃ (L : ℕ → Matrix H (Fin r) F2) (R : ℕ → Matrix (Fin r) H' F2), ∀ x, E x = L (low x) * R (high x) := by
  obtain ⟨L, R, h⟩ := h.exists_factors
  refine ⟨L, R, fun x => ?_⟩
  rw [h, digits, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (lt x)), Nat.mod_eq_of_lt (lt x),
    Nat.div_eq_of_lt (lt x), zero_add]

end FactorsAt

theorem zero_mem_narrow : (0 : X → Matrix H H' F2) ∈ narrow index n r := ⟨fun _ => 0, fun _ => .zero, by simp⟩

theorem narrow_mono (le : r ≤ r') (h : E ∈ narrow index n r) : E ∈ narrow index n r' :=
  h.imp fun _ h => ⟨fun c => (h.1 c).mono le, h.2⟩

theorem add_mem_narrow (h : E ∈ narrow index n r) (h' : E' ∈ narrow index n r') : E + E' ∈ narrow index n (r + r') := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨F', hF', rfl⟩ := h'
  exact ⟨fun c => F c + F' c, fun c => (hF c).add (hF' c), Finset.sum_add_distrib.symm⟩

/-- A cut beyond the last bit is the same as the last cut. -/
theorem FactorsAt.mem_narrow {c : ℕ} (h : FactorsAt index (2 ^ c) r E) (lt : ∀ x, index x < 2 ^ n) : E ∈ narrow index n r := by
  have clamped : FactorsAt index (2 ^ min c n) r E := by
    rcases le_total c n with le | le
    · rwa [min_eq_left le]
    have lt' (x) : index x < 2 ^ c := (lt x).trans_le (Nat.pow_le_pow_right two_pos le)
    simpa only [FactorsAt, min_eq_right le, Nat.mod_eq_of_lt (lt _), Nat.mod_eq_of_lt (lt' _), Nat.div_eq_of_lt (lt _),
      Nat.div_eq_of_lt (lt' _)] using h
  refine ⟨fun c' => if c' = min c n then E else 0, fun c' => ?_, ?_⟩
  · dsimp only
    split_ifs with e
    exacts [e ▸ clamped, .zero]
  · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

/-- **Sorting the cuts.** If every cut is within reach of one of the chosen places, the noise is a sum of one term for each. -/
theorem sort_narrow [Fintype ι] (h : E ∈ narrow index n r) (place reach : ι → ℕ)
    (covers : ∀ c ≤ n, ∃ i, c ≤ place i + reach i ∧ place i ≤ c + reach i) :
    ∃ F : ι → X → Matrix H H' F2, E = ∑ i, F i ∧ ∀ i, FactorsAt index (2 ^ place i) (2 ^ reach i * ((n + 1) * r)) (F i) := by
  classical
  obtain ⟨F, hF, rfl⟩ := h
  choose near above below using fun c => covers (min c n) (min_le_right _ _)
  refine ⟨fun i => ∑ c ∈ Finset.range (n + 1), if near c = i then F c else 0, by rw [Finset.sum_comm]; simp, fun i => ?_⟩
  refine (FactorsAt.sum (r := 2 ^ reach i * r) _ fun c hc => ?_).mono (by rw [Finset.card_range, mul_left_comm])
  split_ifs with e
  · subst e
    have := Finset.mem_range.1 hc
    exact (hF c).move (by have := above c; omega) (by have := below c; omega)
  · exact .zero

end PlainMinRank
