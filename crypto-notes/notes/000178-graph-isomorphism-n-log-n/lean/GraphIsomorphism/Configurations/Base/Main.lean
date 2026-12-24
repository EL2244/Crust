import GraphIsomorphism.Configurations.Base.Digraphs
import GraphIsomorphism.Configurations.Base.Separation

/-!
# When all 6-tuples look alike (Theorem 8.1)

If only longer tuples show an asymmetry, then `O(log m)` points determine all the others. First a definable set is grown
to a suitable size. A random 5-tuple then separates any two points with constant probability.
-/

noncomputable section

namespace GraphIsomorphism

open Finset

/-- If each of fewer than `2 ^ r` targets is hit by one `z` in `K`, then `K r` well-chosen `z` hit them all. -/
theorem exists_hitting_list {ι Z : Type} [Fintype Z] [Nonempty Z] {K r : ℕ} (pos : 0 < K) (hits : ι → Finset Z)
    (P : Finset ι) (often : ∀ i ∈ P, Fintype.card Z ≤ K * #(hits i)) (few : #P < 2 ^ r) :
    ∃ l : List Z, l.length = K * r ∧ ∀ i ∈ P, ∃ z ∈ l, z ∈ hits i := by
  classical
  have double : 2 * K ^ K ≤ (K + 1) ^ K := by
    simpa [two_mul, mul_pow_sub_one pos.ne'] using pow_add_mul_le_add_pow (b := 1) K.zero_le (Nat.zero_le _) K
  replace few : #P * K ^ (K * r) < (K + 1) ^ (K * r) := by
    rw [pow_mul, pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right few (by positivity)).trans_le
      ((mul_pow ..).ge.trans (Nat.pow_le_pow_left double r))
  -- Each greedy choice leaves at most the share `K / (K + 1)` of the targets.
  generalize K * r = n at few
  induction n generalizing P with
  | zero => exact ⟨[], rfl, by simp [show P = ∅ by simpa using few]⟩
  | succ n ih =>
    obtain ⟨z, -, good⟩ : ∃ z ∈ univ, #P ≤ K * #{i ∈ P | z ∈ hits i} := exists_le_of_sum_le univ_nonempty <| by
      simp only [card_filter, ← mul_sum]
      rw [sum_comm, mul_sum]
      simpa [mul_comm] using sum_le_sum often
    have split := card_filter_add_card_filter_not (s := P) fun i => z ∈ hits i
    have fewer : (K + 1) * #{i ∈ P | z ∉ hits i} ≤ K * #P := by nlinarith
    rw [pow_succ, pow_succ] at few
    obtain ⟨l, len, rest⟩ := ih {i ∈ P | z ∉ hits i} (fun i hi => often i (mem_filter.1 hi).1) <|
      Nat.lt_of_mul_lt_mul_left (a := K + 1) (by linarith [Nat.mul_le_mul_right (K ^ n) fewer])
    refine ⟨z :: l, by lengths, fun i hi => (em (z ∈ hits i)).elim (⟨z, .head _, ·⟩) fun miss => ?_⟩
    exact (rest i (mem_filter.2 ⟨hi, miss⟩)).imp fun _ h => ⟨.tail _ h.1, h.2⟩

variable {V C : Type} [Fintype V] {w h : ℕ} {χ : List V → C}

/-- Over a base, all points have different colors. -/
def IsBase (χ : List V → C) (u : List V) : Prop := Function.Injective fun a => χ (a :: u)

/-- **Step 2.** A set that is definable over `O(log m)` points is small, and receives `Ω(m)` edges. -/
theorem exists_definable [DecidableEq V] [DecidableEq C] [Nonempty {z // z ∈ fives V}] {c : C} {ρ : ℚ} {r : ℕ}
    (hχ : IsCoherent w χ) (H : RandomDigraph (fun z : {z // z ∈ fives V} => digraph χ c z) ρ)
    (many : 20000 ≤ Fintype.card V) (digits : Fintype.card V < 2 ^ r) (arity : 5002 + 20 * r ≤ w) :
    ∃ u D, u.length ≤ 5000 + 20 * r ∧ Definable χ u D ∧
      5000 ≤ #D ∧ 4 * #D ≤ Fintype.card V ∧ Fintype.card V ≤ 8 * #D * ρ := by
  by_contra! never
  -- Otherwise the set would keep growing by a quarter.
  have grow (n) (le : n ≤ 4 * r) : ∃ u D, u.length = 5000 + 5 * n ∧ Definable χ u D ∧
      5000 ≤ #D ∧ 4 * #D ≤ Fintype.card V ∧ 5 ^ n ≤ 4 ^ n * #D := by
    induction n with
    | zero =>
      obtain ⟨D, -, size⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 5000) (by rw [card_univ]; omega)
      have len := D.length_toList
      exact ⟨D.toList, D, by omega, fun a b e => by simpa using hχ.mem_iff e, by omega, by omega, by omega⟩
    | succ n ih =>
      obtain ⟨u, D, len, hD, lower, upper, big⟩ := ih (by omega)
      obtain ⟨z, more, few⟩ := H.exists_growth (never u D (by omega) hD lower upper).le
      have five := (mem_fives.1 z.2).1
      refine ⟨z.1 ++ u, _, by lengths, fun a b e => ?_, by omega, few, ?_⟩
      · simp only [mem_filter, mem_univ, hD a b (hχ.forget e), hD.sum_digraph hχ c e (by omega)]
      · rw [pow_succ, pow_succ]
        linarith [Nat.mul_le_mul_left (4 ^ n) more]
  obtain ⟨_, D, _, _, _, upper, big⟩ := grow _ le_rfl
  rw [pow_mul, pow_mul] at big
  have := Nat.le_of_mul_le_mul_left
    ((mul_pow ..).ge.trans ((Nat.pow_le_pow_left (show 4 ^ 4 * 2 ≤ 5 ^ 4 by decide) r).trans big)) (by positivity)
  omega

/-- The constant `c₀` of Theorem 8.1. -/
def baseConstant : ℕ := 100000000

/-- **Theorem 8.1** for `h = 6`. -/
theorem exists_base_of_six (hχ : IsCoherent w χ) (alike : Homogeneous χ 6 univ) (differ : ¬Homogeneous χ 7 univ) {r : ℕ}
    (pos : 0 < r) (digits : Fintype.card V < 2 ^ r) (arity : baseConstant * r ≤ w) :
    ∃ u, u.length < baseConstant * r ∧ IsBase χ u := by
  classical
  unfold baseConstant at *
  obtain few | many := lt_or_ge (Fintype.card V) 20000
  · have len : (univ : Finset V).toList.length = Fintype.card V := length_toList _
    exact ⟨univ.toList, by omega, fun a b e => (hχ.eq_of_mem e (by simp)).symm⟩
  obtain ⟨⟨z, hz⟩, c, ρ, H⟩ := exists_randomDigraph (hχ.mono (by omega)) alike differ (by omega)
  have : Nonempty {z // z ∈ fives V} := ⟨z, hz⟩
  obtain ⟨u, D, len, hD, lower, upper, reach⟩ := exists_definable hχ H many digits (by omega)
  -- Step 5: one 5-tuple in `10 ^ 6` separates a given pair, so a few of them separate all pairs.
  obtain ⟨l, count, hit⟩ := exists_hitting_list (K := 10 ^ 6) (r := r + r) (by decide) _
    ({p | p.1 ≠ p.2} : Finset (V × V)) (fun p hp => H.separation (mem_filter.1 hp).2 lower upper reach)
    ((card_le_univ _).trans_lt (by rw [Fintype.card_prod, pow_add]; exact Nat.mul_lt_mul'' digits digits))
  have total : (l.flatMap fun z => z.1).length = 5 * l.length := by
    simp [-List.flatMap_subtype, -List.map_subtype, fun z : fives V => (mem_fives.1 z.2).1, mul_comm]
  refine ⟨(l.flatMap fun z => z.1) ++ u, by lengths, fun a b e => by_contra fun ne => ?_⟩
  obtain ⟨z, hz, separates⟩ := hit (a, b) (mem_filter.2 ⟨mem_univ _, ne⟩)
  have five := (mem_fives.1 z.2).1
  have e' : χ (a :: (z.1 ++ u)) = χ (b :: (z.1 ++ u)) := hχ.forget e <| List.append_subset.2
    ⟨fun _ h => List.mem_append_left _ (List.mem_flatMap.2 ⟨z, hz, h⟩), List.subset_append_right ..⟩
  exact (mem_filter.1 separates).2
    ⟨hD.sum_digraph hχ c e' (by omega), Definable.sum_digraph (fun _ _ _ => by simp) hχ c e' (by omega)⟩

/-- After `h - 6` points have been individualized, the tuples of the other points differ first at length 7. -/
theorem exists_individualized [DecidableEq V] (hχ : IsCoherent w χ) (six : 6 ≤ h) (lt : h < w)
    (alike : Homogeneous χ h univ) (differ : ¬Homogeneous χ (h + 1) univ) : ∃ u : List V, u.length + 6 = h ∧
      Homogeneous (fun z : List {a // a ∉ u} => χ (z.map Subtype.val ++ u)) 6 univ ∧
      ¬Homogeneous (fun z : List {a // a ∉ u} => χ (z.map Subtype.val ++ u)) 7 univ := by
  obtain ⟨x, nodup, len⟩ := alike.exists_nodup differ
  obtain ⟨y, u, nodup, hy, hu⟩ : ∃ y u : List V, (y ++ u).Nodup ∧ y.length = 6 ∧ u.length + 6 = h :=
    ⟨x.tail.take 6, x.tail.drop 6, by rw [List.take_append_drop]; exact nodup.sublist x.tail_sublist,
      by rw [List.length_take, List.length_tail]; omega, by rw [List.length_drop, List.length_tail]; omega⟩
  have lift (z : List {a // a ∉ u}) : (z.map Subtype.val ++ u).Nodup ↔ z.Nodup := by
    rw [List.nodup_append, List.nodup_map_iff Subtype.val_injective]
    exact and_iff_left ⟨(List.nodup_append.1 nodup).2.1, List.forall_mem_map.2 fun a _ b hb e => a.2 (e ▸ hb)⟩
  have onto (v : List V) (nodup : (v ++ u).Nodup) :
      ∃ z : List {a // a ∉ u}, z.Nodup ∧ z.length = v.length ∧ z.map Subtype.val = v :=
    have e := List.attachWith_map_subtype_val (p := (· ∉ u)) (l := v) fun a ha hu =>
      (List.nodup_append.1 nodup).2.2 a ha a hu rfl
    ⟨_, (lift _).1 (e.symm ▸ nodup), List.length_attachWith, e⟩
  refine ⟨u, hu, fun z z' nz nz' _ _ _ _ => ?_, fun same => ?_⟩
  · exact alike _ _ ((lift z).2 nz) ((lift z').2 nz') (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (by lengths) (by lengths)
  · obtain ⟨a, b, ha, hb, ne⟩ := alike.exists_ne hχ differ lt nodup (by lengths)
    obtain ⟨z, nz, hz, e⟩ := onto (a :: y) (List.nodup_cons.2 ⟨ha, nodup⟩)
    obtain ⟨z', nz', hz', e'⟩ := onto (b :: y) (List.nodup_cons.2 ⟨hb, nodup⟩)
    rw [List.length_cons] at hz hz'
    have := same z z' nz nz' (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (by omega) (by omega)
    exact ne (by simpa only [e, e', List.cons_append] using this)

/-- **Theorem 8.1.** If the tuples of a configuration on fewer than `2 ^ r` points differ first at a length `h + 1 ≥ 7`,
then it has a base of length `h + O(r)`. -/
theorem exists_base (hχ : IsCoherent w χ) (six : 6 ≤ h) (alike : Homogeneous χ h univ)
    (differ : ¬Homogeneous χ (h + 1) univ) {r : ℕ} (pos : 0 < r) (digits : Fintype.card V < 2 ^ r)
    (arity : h + baseConstant * r ≤ w) : ∃ u, u.length < h + baseConstant * r ∧ IsBase χ u := by
  classical
  have room : 0 < baseConstant * r := Nat.mul_pos (by decide) pos
  obtain ⟨u, hu, alike', differ'⟩ := exists_individualized hχ six (by omega) alike differ
  obtain ⟨z, short, base⟩ := exists_base_of_six (w := baseConstant * r) (IsCoherent.individualize (hχ.mono (by omega)))
    alike' differ' pos ((Fintype.card_subtype_le _).trans_lt digits) le_rfl
  refine ⟨z.map Subtype.val ++ u, by lengths, fun a b e => ?_⟩
  by_cases ha : a ∈ u
  · exact (hχ.eq_of_mem e (List.mem_append_right _ ha)).symm
  by_cases hb : b ∈ u
  · exact hχ.eq_of_mem e.symm (List.mem_append_right _ hb)
  exact congrArg Subtype.val (@base ⟨a, ha⟩ ⟨b, hb⟩ e)

end GraphIsomorphism
