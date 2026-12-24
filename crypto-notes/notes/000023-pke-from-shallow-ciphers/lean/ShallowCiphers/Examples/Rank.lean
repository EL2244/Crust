import ShallowCiphers.Background.Basic

/-! # Tests of the notion of rank

Two examples from Section 2. Every table has rank at most 2^(μ/T), which is the bound that Theorem 2.2 has to beat. The test
x = y has full rank for two groups, where it is the identity matrix, and rank 1 for three. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Function

variable {μ n T Λ : ℕ}

/-! ## What is true of all tables -/

theorem exists_small_group {group : Fin T → Finset (Fin μ)} (pos : 0 < T)
    (disjoint : Pairwise (Disjoint on group)) : ∃ i, (group i).card ≤ μ / T := by
  obtain ⟨i, -, smallest⟩ := Finset.exists_min_image Finset.univ (fun i => (group i).card) ⟨⟨0, pos⟩, Finset.mem_univ _⟩
  have total := (Finset.card_nsmul_le_sum _ _ _ smallest).trans
    ((Finset.card_biUnion (disjoint.set_pairwise _)).ge.trans (Finset.card_le_univ _))
  exact ⟨i, (Nat.le_div_iff_mul_le pos).2 (by simpa [mul_comm] using total)⟩

/-- There is one product for each value a of the smallest group. One factor is f with that group set to a, and another tests
whether the group has the value a. -/
theorem every_table_has_rank (two : 2 ≤ T) (f : Table μ) : IsSumOfProducts T (μ / T) f := by
  intro group disjoint
  obtain ⟨small, card⟩ := exists_small_group (by omega) disjoint
  obtain ⟨other, ne⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [Fintype.card_fin]) small
  obtain ⟨place⟩ : Nonempty (group small ↪ Fin (μ / T)) := Function.Embedding.nonempty_of_card_le (by simpa using card)
  have number : Fin (2 ^ (μ / T)) ≃ Str (μ / T) := Fintype.equivOfCardEq (by simp)
  let value (x : Str μ) : Str (μ / T) := Function.extend place (fun v => x v.1) 0
  let set (x : Str μ) (a : Str (μ / T)) : Str μ := fun v => if member : v ∈ group small then a (place ⟨v, member⟩) else x v
  have restored (x) : set x (value x) = x := funext fun v => by simp [set, value, place.injective.extend_apply]
  refine ⟨fun j i x => (if i = small then f (set x (number j)) else 1) *
    if i = other then (if value x = number j then 1 else 0) else 1, fun j i x y agree => ?_, fun x => ?_⟩
  · have same_set (here : i = small) : set x = set y := funext₂ fun a v => by
      by_cases member : v ∈ group small
      · simp only [set, dite_eq_left member]
      · simp only [set, dite_eq_right member, agree v (here ▸ member)]
    have same_value (here : i = other) : value x = value y :=
      congrArg (Function.extend place · 0) <| funext fun v =>
        agree v.1 (here ▸ Finset.disjoint_left.1 (disjoint ne.symm) v.2)
    exact congrArg₂ (· * ·) (ite_congr rfl (fun here => by rw [same_set here]) fun _ => rfl)
      (ite_congr rfl (fun here => by rw [same_value here]) fun _ => rfl)
  · simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [number.sum_comp fun a => f (set x a) * if value x = a then 1 else 0]
    simp [restored]

/-! ## The effect of a third group -/

/-- The test x = y, as a table on the 2n bits of x and y. -/
def equality (n : ℕ) : Table (n + n) :=
  fun z => if ∀ i : Fin n, z (Fin.castAdd n i) = z (Fin.natAdd n i) then 1 else 0

/-- The identity matrix is not a sum of fewer products than it has rows. -/
theorem card_le_of_identity {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {a b : J → X → F2}
    (identity : ∀ x y, ∑ j, a j x * b j y = if x = y then 1 else 0) : Fintype.card X ≤ Fintype.card J := by
  have product : (Matrix.of a).transpose * Matrix.of b = 1 := Matrix.ext identity
  rw [← Matrix.rank_one (R := F2), ← product]
  exact (Matrix.rank_mul_le_right ..).trans (Matrix.rank_le_card_height _)

theorem equality_has_full_rank (low : IsSumOfProducts 2 Λ (equality n)) : n ≤ Λ := by
  obtain ⟨h, ignores, sum⟩ := low (fun i => Finset.univ.filter fun v => (v.val < n ↔ i = 1)) fun i i' ne =>
    Finset.disjoint_filter.2 fun v _ here there => ne (by omega)
  have left (j) (x y : Str n) : h j 0 (Fin.append x y) = h j 0 (Fin.append x 0) :=
    ignores j 0 (Fin.addCases (fun i _ => by simp only [Fin.append_left]) fun i outside => absurd (by simp) outside)
  have right (j) (x y : Str n) : h j 1 (Fin.append x y) = h j 1 (Fin.append (0 : Str n) y) :=
    ignores j 1 (Fin.addCases (fun i outside => absurd (by simp) outside) fun i _ => by simp only [Fin.append_right])
  have rows := card_le_of_identity (a := fun j (x : Str n) => h j 0 (Fin.append x 0))
    (b := fun j (y : Str n) => h j 1 (Fin.append (0 : Str n) y)) fun x y => by
      have entry := sum (Fin.append x y)
      simp only [equality, Fin.append_left, Fin.append_right, ← funext_iff, Fin.prod_univ_two, left _ x y,
        right _ x y] at entry
      convert entry.symm
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (by simpa using rows)

/-- The test is a product of comparisons of two bits, and each of them misses one of the three groups. -/
theorem equality_has_rank_one (n : ℕ) : IsSumOfProducts 3 0 (equality n) := by
  intro group disjoint
  have missed (a b : Fin (n + n)) : ∃ g, a ∉ group g ∧ b ∉ group g := by
    have apart (v : Fin (n + n)) :
        ¬(v ∈ group 0 ∧ v ∈ group 1) ∧ ¬(v ∈ group 0 ∧ v ∈ group 2) ∧ ¬(v ∈ group 1 ∧ v ∈ group 2) := by
      refine ⟨?_, ?_, ?_⟩ <;> exact fun both => Finset.disjoint_left.1 (disjoint (by decide)) both.1 both.2
    by_contra! met
    have := met 0; have := met 1; have := met 2; have := apart a; have := apart b
    tauto
  choose miss left right using fun i : Fin n => missed (Fin.castAdd n i) (Fin.natAdd n i)
  refine ⟨fun _ g z => if ∀ i, miss i = g → z (Fin.castAdd n i) = z (Fin.natAdd n i) then 1 else 0,
    fun _ g z z' agree => if_congr (forall₂_congr fun i here => ?_) rfl rfl, fun z => ?_⟩
  · rw [agree _ (here ▸ left i), agree _ (here ▸ right i)]
  · dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul]
    refine F2.prod_eq_ite _ _ ⟨fun all _ _ => ite_eq_left fun i _ => all i, fun all i => by_contra fun differ => ?_⟩
    exact zero_ne_one ((ite_eq_right fun same => differ (same i rfl)).symm.trans (all (miss i) (Finset.mem_univ _)))

end ShallowCiphers
