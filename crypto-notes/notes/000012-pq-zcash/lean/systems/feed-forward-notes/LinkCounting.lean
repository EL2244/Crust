import Mathlib
open Finset Polynomial
namespace LaneOpening
variable {K L I : Type*} [Field K] [Field L] [Fintype I] [DecidableEq I] {w : ℕ}

/-- stream of leaf k (0 if its seed is not in the database) -/
def str (s : I → Option (Fin w → K)) (k : I) : Fin w → K := (s k).getD 0

/-- Challenge d passes: every other leaf has a preimage and the key at d equals V + pt(d) E. Oracle data in K, wires V, E in L. -/
def Pass (φ : K →+* L) (pt : I → K) (s : I → Option (Fin w → K)) (Cc : Fin w → K) (V E : Fin w → L) (d : I) : Prop :=
  (∀ k, k ≠ d → (s k).isSome) ∧
  ∀ i, φ (∑ k ∈ univ.erase d, (pt d - pt k) * str s k i + pt d * Cc i) = V i + φ (pt d) * E i

def Full (s : I → Option (Fin w → K)) : Prop := ∀ k, (s k).isSome

theorem q_eq (pt : I → K) (g : I → K) (c : K) (d : I) :
    ∑ k ∈ univ.erase d, (pt d - pt k) * g k + pt d * c = -∑ k, pt k * g k + pt d * (∑ k, g k + c) := by
  rw [sum_erase _ (by simp)]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]; ring

/-- two passing challenges: the lane is full, the stream sum plus Cc equals E, and V is the true key -/
theorem lane_two (φ : K →+* L) (pt : I → K) (hpt : Function.Injective pt) (s : I → Option (Fin w → K))
    (Cc : Fin w → K) (V E : Fin w → L) (d d' : I) (hd : d ≠ d')
    (h : Pass φ pt s Cc V E d) (h' : Pass φ pt s Cc V E d') :
    Full s ∧ (∀ i, φ (∑ k, str s k i + Cc i) = E i) ∧ ∀ i, φ (-∑ k, pt k * str s k i) = V i := by
  have hne : φ (pt d) - φ (pt d') ≠ 0 := sub_ne_zero.mpr fun e => hd (hpt (φ.injective e))
  have key : ∀ i, φ (∑ k, str s k i + Cc i) = E i ∧ φ (-∑ k, pt k * str s k i) = V i := by
    intro i
    have a := h.2 i
    have b := h'.2 i
    rw [q_eq pt (fun k => str s k i), map_add, map_mul] at a b
    have e : φ (∑ k, str s k i + Cc i) = E i := by
      apply mul_left_cancel₀ hne
      linear_combination a - b
    refine ⟨e, ?_⟩
    rw [e] at a
    linear_combination a
  refine ⟨fun k => ?_, fun i => (key i).1, fun i => (key i).2⟩
  by_cases e : k = d
  · exact h'.1 k (e ▸ hd)
  · exact h.1 k e

/-- completeness: an honest full lane passes every challenge -/
theorem lane_complete (φ : K →+* L) (pt : I → K) (s : I → Option (Fin w → K)) (Cc : Fin w → K) (hs : Full s) (d : I) :
    Pass φ pt s Cc (fun i => φ (-∑ k, pt k * str s k i)) (fun i => φ (∑ k, str s k i + Cc i)) d :=
  ⟨fun k _ => hs k, fun i => by rw [q_eq pt (fun k => str s k i), map_add, map_mul]⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem few_count [Nonempty I] (P : J → Finset I) (m : ℕ) (h : (univ.filter fun j => 2 ≤ (P j).card).card < m) :
    (Fintype.piFinset P).card ≤ Fintype.card I ^ (m - 1) := by
  rw [Fintype.card_piFinset]
  calc ∏ j, (P j).card ≤ ∏ j, (if 2 ≤ (P j).card then Fintype.card I else 1) := by
        apply prod_le_prod'
        intro j _
        split_ifs with c
        · exact card_le_univ _
        · omega
    _ = Fintype.card I ^ (univ.filter fun j => 2 ≤ (P j).card).card := by
        rw [← prod_filter, prod_const]
    _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos (by omega)

open Classical in
/-- candidates: K-polynomials interpolated from the corrected words of m full lanes (depends on s, C only) -/
noncomputable def Cands (x : J × Fin w → K) (m : ℕ) (s : J → I → Option (Fin w → K)) (Cc : J → Fin w → K) : Finset K[X] :=
  (powersetCard m (univ.filter fun j => Full (s j))).image fun S =>
    Lagrange.interpolate (S ×ˢ univ) x fun p => ∑ k, str (s p.1) k p.2 + Cc p.1 p.2

omit [DecidableEq I] in
theorem cands_card (x : J × Fin w → K) (m : ℕ) (s : J → I → Option (Fin w → K)) (Cc : J → Fin w → K) :
    (Cands x m s Cc).card ≤ (Fintype.card J).choose m := by
  classical
  unfold Cands
  refine card_image_le.trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose m (card_le_univ _)

open Classical in
/-- Lane dichotomy with RS-packed content. a is any L-polynomial of degree < m w, V any L-wires. -/
theorem dichotomy [Nonempty I] (φ : K →+* L) (pt : I → K) (hpt : Function.Injective pt)
    (x : J × Fin w → K) (hx : Function.Injective x) (m : ℕ)
    (s : J → I → Option (Fin w → K)) (Cc : J → Fin w → K) (V : J → Fin w → L)
    (a : L[X]) (ha : a.degree < (m * w : ℕ)) :
    (univ.filter fun D : J → I => ∀ j, Pass φ pt (s j) (Cc j) (V j) (fun i => a.eval (φ (x (j, i)))) (D j)).card
      ≤ Fintype.card I ^ (m - 1) ∨ ∃ c ∈ Cands x m s Cc, a = c.map φ := by
  let P : J → Finset I := fun j => univ.filter (Pass φ pt (s j) (Cc j) (V j) fun i => a.eval (φ (x (j, i))))
  by_cases h : (univ.filter fun j => 2 ≤ (P j).card).card < m
  · left
    refine le_trans (card_le_card ?_) (few_count P m h)
    intro D hD
    exact Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hD).2 j⟩
  · right
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (not_lt.mp h)
    have hl : ∀ j ∈ S, Full (s j) ∧ ∀ i, φ (∑ k, str (s j) k i + Cc j i) = a.eval (φ (x (j, i))) := by
      intro j hj
      obtain ⟨d, hd, d', hd', hn⟩ := one_lt_card.mp (mem_filter.mp (hS hj)).2
      have := lane_two φ pt hpt _ _ _ _ d d' hn (mem_filter.mp hd).2 (mem_filter.mp hd').2
      exact ⟨this.1, this.2.1⟩
    refine ⟨_, mem_image.mpr ⟨S, mem_powersetCard.mpr ⟨fun j hj => mem_filter.mpr ⟨mem_univ _, (hl j hj).1⟩, hc⟩, rfl⟩, ?_⟩
    have hcard : (S ×ˢ (univ : Finset (Fin w))).card = m * w := by simp [hc]
    apply eq_of_degrees_lt_of_eval_index_eq (S ×ˢ univ) (v := fun p => φ (x p))
      (φ.injective.comp hx).injOn
    · rw [hcard]; exact ha
    · rw [degree_map]; exact Lagrange.degree_interpolate_lt _ hx.injOn
    · intro p hp
      rw [eval_map, eval₂_hom, Lagrange.eval_interpolate_at_node _ hx.injOn hp]
      exact ((hl p.1 (mem_product.mp hp).1).2 p.2).symm

section Link
variable {M : Type*} [Fintype M] [Fintype L] [DecidableEq L]

/-- Link polynomial: distinct exponents in [1,D], any constant, one nonzero error: at most D challenges pass. -/
theorem link_count (e : M → ℕ) (he : Function.Injective e) (h1 : ∀ i, 1 ≤ e i) (D : ℕ) (hD : ∀ i, e i ≤ D)
    (c : L) (err : M → L) (h : c ≠ 0 ∨ ∃ i, err i ≠ 0) :
    (univ.filter fun z : L => c + ∑ i, err i * z ^ e i = 0).card ≤ D := by
  let p : L[X] := C c + ∑ i, monomial (e i) (err i)
  have hdeg : p.natDegree ≤ D := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (hD i)
  have hp : p ≠ 0 := by
    intro h0
    rcases h with h | ⟨i, hi⟩
    · have := congrArg (fun q => coeff q 0) h0
      simp only [p, coeff_add, coeff_C_zero, finsetSum_coeff, coeff_zero] at this
      rw [sum_eq_zero, add_zero] at this
      · exact h this
      · intro j _; have := h1 j; rw [coeff_monomial, if_neg (by omega)]
    · have := congrArg (fun q => coeff q (e i)) h0
      simp only [p, coeff_add, finsetSum_coeff, coeff_zero] at this
      rw [coeff_C, if_neg (by have := h1 i; omega), zero_add, sum_eq_single i] at this
      · exact hi (by simpa using this)
      · intro j _ hj; rw [coeff_monomial, if_neg fun h => hj (he h)]
      · intro h; exact absurd (mem_univ i) h
  refine le_trans (card_le_degree_of_subset_roots ?_) hdeg
  intro z hz
  have hz' : c + ∑ i, err i * z ^ e i = 0 := by simpa using hz
  rw [mem_roots hp, IsRoot, ← hz']
  simp [p, eval_finsetSum]

/-- The verifier's value q_j less what the wires V and μ predict for it. -/
noncomputable def err (pt : I → L) (x : J × Fin 1 → L) (s : J → I → Option (Fin 1 → L)) (Cc V : J → Fin 1 → L)
    (μ : L[X]) (Δ : J → I) (j : J) : L :=
  ∑ y ∈ univ.erase (Δ j), (pt (Δ j) - pt y) * str (s j) y 0 + pt (Δ j) * Cc j 0
    - (V j 0 + pt (Δ j) * μ.eval (x (j, 0)))

open Classical in
/-- Edge 3 of Theorem 5. A slot has inputs ι, with defects k ι, and d ι is v_x - net for the first input and 0 for the others. If the slot is false, then among the pairs (Δ, ϑ) with Δ in the allowed set A, at most |I|^(m-1) |L| + |A| (τ + 1) make all the differences vanish with all seeds off Δ known. -/
theorem edge_three {N : Type*} [Nonempty I] (τ m : ℕ) (pt : I → L) (hpt : pt.Injective) (x : Fin τ × Fin 1 → L)
    (hx : x.Injective) (s : N → Fin τ → I → Option (Fin 1 → L)) (Cc V : N → Fin τ → Fin 1 → L) (μ : N → L[X])
    (hμ : ∀ ι, (μ ι).degree < m) (k d : N → L) (A : Finset (Fin τ → I))
    (false : ∃ ι, k ι ≠ 0 ∨ d ι ≠ 0 ∨ μ ι ∉ Cands x m (s ι) (Cc ι)) :
    ((A ×ˢ (univ : Finset L)).filter fun u => ∀ ι, (∀ j y, y ≠ u.1 j → (s ι j y).isSome) ∧
      k ι + ∑ j, err pt x (s ι) (Cc ι) (V ι) (μ ι) u.1 j * u.2 ^ (j.1 + 1) + d ι * u.2 ^ (τ + 1) = 0).card
      ≤ Fintype.card I ^ (m - 1) * Fintype.card L + A.card * (τ + 1) := by
  obtain ⟨ι, hι⟩ := false
  let G : (Fin τ → I) → Prop := fun Δ => (∀ j, Pass (RingHom.id L) pt (s ι j) (Cc ι j) (V ι j)
    (fun i => (μ ι).eval (RingHom.id L (x (j, i)))) (Δ j)) ∧ k ι = 0 ∧ d ι = 0
  have hG : (A.filter G).card ≤ Fintype.card I ^ (m - 1) := by
    rcases dichotomy (RingHom.id L) pt hpt x hx m (s ι) (Cc ι) (V ι) (μ ι) (by simpa using hμ ι) with h | ⟨c, hc, h⟩
    · refine le_trans (card_le_card fun D hD => ?_) h
      simp only [mem_filter, mem_univ, true_and] at hD ⊢
      exact hD.2.1
    · rw [Polynomial.map_id] at h
      rw [filter_eq_empty_iff.mpr fun D _ hD => by simp [hD.2.1, hD.2.2, h, hc] at hι]; simp
  rw [card_filter, sum_product]
  calc _ ≤ ∑ Δ ∈ A, ((if G Δ then Fintype.card L else 0) + (τ + 1)) := by
        refine sum_le_sum fun Δ _ => ?_
        rw [← card_filter]
        split_ifs with g
        · exact (card_le_univ _).trans (Nat.le_add_right _ _)
        by_cases hs : ∀ j y, y ≠ Δ j → (s ι j y).isSome
        swap
        · rw [filter_eq_empty_iff.mpr fun z _ h => hs (h ι).1]; simp
        have := link_count (M := Option (Fin τ)) (fun o => o.elim (τ + 1) (·.1 + 1))
          (by rintro (_ | a) (_ | b) h <;> simp at h ⊢ <;> omega) (by rintro (_ | a) <;> simp) (τ + 1)
          (by rintro (_ | a) <;> simp) (k ι) (fun o => o.elim (d ι) (err pt x (s ι) (Cc ι) (V ι) (μ ι) Δ)) (by
            by_contra hn
            simp only [not_or, not_exists, not_not] at hn
            refine g ⟨fun j => ⟨hs j, fun i => ?_⟩, hn.1, hn.2 none⟩
            obtain rfl : i = 0 := Subsingleton.elim _ _
            exact sub_eq_zero.mp (hn.2 (some j)))
        rw [zero_add]
        refine le_trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, ?_⟩) this
        rw [Fintype.sum_option, ← ((mem_filter.mp hz).2 ι).2]
        simp only [Option.elim]; ring
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hG) _
end Link
end LaneOpening
#print axioms LaneOpening.lane_two
#print axioms LaneOpening.lane_complete
#print axioms LaneOpening.few_count
#print axioms LaneOpening.cands_card
#print axioms LaneOpening.dichotomy
#print axioms LaneOpening.link_count
#print axioms LaneOpening.edge_three
