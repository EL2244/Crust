import Shared.LinearAlgebra.Binomial

/-!
# Codes with small agreements (Lemmas 11.3 to 11.6)

The helpers and the transfer system both come from a code that is chosen greedily, as for the Gilbert–Varshamov bound.
Its words agree with each other in few positions, so by the count behind the Johnson bound only a few of them can have
much in common with any one set.
-/

noncomputable section

namespace SumsOfProducts.Views

open Finset

variable {S J : Type} [Fintype S] [Fintype J]

/-- Few words agree with a given word in `a` positions. -/
theorem card_agreeing_le [DecidableEq J] {q : ℕ} (y : J → Fin q) (a : ℕ) :
    #{x : J → Fin q | a ≤ #{j | x j = y j}} * q ^ a ≤ (Fintype.card J).choose a * q ^ Fintype.card J := by
  let agreeOn (T : Finset J) := Fintype.piFinset fun j => if j ∈ T then {y j} else (univ : Finset (Fin q))
  have count (T : Finset J) : #(agreeOn T) * q ^ #T = q ^ Fintype.card J := by
    rw [Fintype.card_piFinset, ← prod_mul_prod_compl T, prod_eq_one fun j hj => by simp [hj], one_mul,
      prod_congr rfl (g := fun _ => q) fun j hj => by simp [mem_compl.1 hj], prod_const, ← pow_add, card_compl,
      Nat.sub_add_cancel (card_le_univ T)]
  have cover : ({x | a ≤ #{j | x j = y j}} : Finset (J → Fin q)) ⊆ (powersetCard a univ).biUnion agreeOn := by
    intro x hx
    obtain ⟨T, agree, size⟩ := exists_subset_card_eq (mem_filter.1 hx).2
    refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ T, size⟩, Fintype.mem_piFinset.2 fun j => ?_⟩
    split_ifs with hj
    exacts [mem_singleton.2 (mem_filter.1 (agree hj)).2, mem_univ _]
  calc _ ≤ (∑ T ∈ powersetCard a univ, #(agreeOn T)) * q ^ a :=
        Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ T ∈ powersetCard a (univ : Finset J), q ^ Fintype.card J := by
        rw [sum_mul]
        exact sum_congr rfl fun T hT => by rw [← count T, (mem_powersetCard.1 hT).2]
    _ = _ := by simp [card_powersetCard]

/-- Lemma 11.3. Words that agree pairwise in fewer than `a` positions can be chosen one after the other. -/
theorem exists_greedy_code {q a : ℕ} (hq : 0 < q) (room : Fintype.card S * (Fintype.card J).choose a ≤ q ^ a) :
    ∃ c : S → J → Fin q, Pairwise fun s s' => #{j | c s j = c s' j} < a := by
  classical
  suffices ∀ T : Finset S, ∃ c : S → J → Fin q, ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → #{j | c s j = c s' j} < a by
    simpa [Pairwise] using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ _ => ⟨0, hq⟩, by simp⟩
  | insert new T fresh ih =>
    obtain ⟨c, far⟩ := ih
    let excluded := T.biUnion fun s => {x : J → Fin q | a ≤ #{j | x j = c s j}}
    have few : #excluded * q ^ a ≤ #T * ((Fintype.card J).choose a * q ^ Fintype.card J) := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul]
      exact sum_le_card_nsmul _ _ _ fun s _ => card_agreeing_le (c s) a
    have fraction : #T * (Fintype.card J).choose a < q ^ a := by
      obtain zero | pos := Nat.eq_zero_or_pos ((Fintype.card J).choose a)
      · rw [zero, mul_zero]; positivity
      · exact (Nat.mul_lt_mul_of_pos_right (card_lt_univ_of_notMem fresh) pos).trans_le room
    have lt : #excluded < #(univ : Finset (J → Fin q)) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      refine Nat.lt_of_mul_lt_mul_right (few.trans_lt ?_)
      rw [← mul_assoc, mul_comm _ (q ^ a)]
      exact Nat.mul_lt_mul_of_pos_right fraction (by positivity)
    obtain ⟨x, -, free⟩ := exists_mem_notMem_of_card_lt_card lt
    have far' : ∀ s ∈ T, #{j | x j = c s j} < a := fun s hs =>
      not_le.1 fun h => free (mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨mem_univ _, h⟩⟩)
    have old : ∀ s ∈ T, Function.update c new x s = c s := fun s hs =>
      Function.update_of_ne (fun e => fresh (by rwa [← e])) _ _
    refine ⟨Function.update c new x, fun s hs s' hs' ne => ?_⟩
    obtain e | hs := mem_insert.1 hs <;> obtain e' | hs' := mem_insert.1 hs'
    · exact absurd (e.trans e'.symm) ne
    · rw [e, Function.update_self, old s' hs']; exact far' s' hs'
    · rw [e', Function.update_self, old s hs]; simpa only [eq_comm] using far' s hs
    · rw [old s hs, old s' hs']; exact far s hs s' hs' ne

/-- Lemma 11.4, in the form in which it is used. Sets of at most `n` elements lie in `Z` and meet pairwise in at most
`τ n / g`. If `Z` is small enough, at most `g` of them have more than `n / b` elements. -/
theorem few_large_sets {α : Type} [DecidableEq α] {Z : Finset α} {A : S → Finset α} {n g τ b : ℕ}
    (inside : ∀ s, A s ⊆ Z) (size : ∀ s, #(A s) ≤ n) (meet : Pairwise fun s s' => g * #(A s ∩ A s') ≤ τ * n)
    (small : (τ + 1) * b ^ 2 * #Z ≤ g * n) : {s | n < b * #(A s)}.ncard ≤ g := by
  classical
  obtain ⟨K, hK⟩ := (Set.toFinite {s | n < b * #(A s)}).exists_finset_coe
  have large : ∀ s ∈ K, n < b * #(A s) := fun s hs => hK.le hs
  rw [← hK, Set.ncard_coe_finset]
  obtain rfl | ⟨s₀, hs₀⟩ := K.eq_empty_or_nonempty
  · simp
  have n_pos : 0 < n := Nat.pos_of_ne_zero fun e => by
    have := (large s₀ hs₀).trans_le (Nat.mul_le_mul_left b (size s₀))
    simp [e] at this
  have K_pos : 0 < #K := card_pos.2 ⟨s₀, hs₀⟩
  have count (B : Finset α) (h : B ⊆ Z) : #B = ∑ y ∈ Z, if y ∈ B then 1 else 0 := by
    rw [← card_filter]
    exact congrArg card (Finset.ext fun y => by simpa using @h y)
  have cauchy : (∑ s ∈ K, #(A s)) ^ 2 ≤ #Z * ∑ s ∈ K, ∑ s' ∈ K, #(A s ∩ A s') := by
    have first : ∑ s ∈ K, #(A s) = ∑ y ∈ Z, ∑ s ∈ K, if y ∈ A s then 1 else 0 :=
      (sum_congr rfl fun s _ => count _ (inside s)).trans sum_comm
    have second : ∑ s ∈ K, ∑ s' ∈ K, #(A s ∩ A s') = ∑ y ∈ Z, (∑ s ∈ K, if y ∈ A s then 1 else 0) ^ 2 := by
      simp only [sq, sum_mul_sum]
      refine (sum_congr rfl fun s _ => (sum_congr rfl fun s' _ => ?_).trans sum_comm).trans sum_comm
      refine (count _ (inter_subset_left.trans (inside s))).trans (sum_congr rfl fun y _ => ?_)
      by_cases h : y ∈ A s <;> simp [h]
    rw [first, second]
    exact sq_sum_le_card_mul_sum_sq
  have lower : #K * n ≤ b * ∑ s ∈ K, #(A s) := by
    rw [mul_sum]
    exact card_nsmul_le_sum _ _ _ fun s hs => (large s hs).le
  have upper : g * ∑ s ∈ K, ∑ s' ∈ K, #(A s ∩ A s') ≤ #K * (g * n + #K * (τ * n)) := by
    rw [mul_sum]
    refine sum_le_card_nsmul _ _ _ fun s hs => ?_
    rw [mul_sum, ← add_sum_erase _ _ hs, inter_self]
    exact Nat.add_le_add (Nat.mul_le_mul_left g (size s)) <|
      (sum_le_card_nsmul _ _ _ fun s' hs' => meet (ne_of_mem_erase hs').symm).trans
        (Nat.mul_le_mul_right _ card_erase_le)
  generalize ∑ s ∈ K, ∑ s' ∈ K, #(A s ∩ A s') = pairs at cauchy upper
  generalize ∑ s ∈ K, #(A s) = total at cauchy lower
  have key := calc
    #K * n ^ 2 * (#K + τ * #K) = (τ + 1) * (#K * n) ^ 2 := by ring
    _ ≤ (τ + 1) * (b * total) ^ 2 := by gcongr
    _ = (τ + 1) * b ^ 2 * total ^ 2 := by ring
    _ ≤ (τ + 1) * b ^ 2 * #Z * pairs := (Nat.mul_le_mul_left _ cauchy).trans_eq (mul_assoc _ _ _).symm
    _ ≤ n * (g * pairs) := (Nat.mul_le_mul_right _ small).trans_eq (by ring)
    _ ≤ #K * n ^ 2 * (g + τ * #K) := (Nat.mul_le_mul_left _ upper).trans_eq (by ring)
  exact Nat.le_of_add_le_add_right (Nat.le_of_mul_le_mul_left key (by positivity))

/-- Every word `η`, which may have blanks, agrees with all but `Δ` words of the code in at most the fraction `1 / ν` of
the positions. -/
def IsListDecodable {q : ℕ} (ν Δ : ℕ) (c : S → J → Fin q) : Prop :=
  ∀ η : J → Option (Fin q), {s | Fintype.card J < ν * #{j | η j = some (c s j)}}.ncard ≤ Δ

/-- Lemma 11.5. There are list-decodable codes of constant rate over a constant alphabet. -/
theorem exists_listDecodable {ν : ℕ} (hν : 0 < ν) : ∃ Δ q, 0 < q ∧ ∀ (S J : Type) [Fintype S] [Fintype J],
    Fintype.card S ≤ 2 ^ Fintype.card J → ∃ c : S → J → Fin q, IsListDecodable ν Δ c := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 2 * ν ^ 2 := ⟨_, rfl⟩
  have Δ_pos : 0 < Δ := by rw [hΔ]; positivity
  refine ⟨Δ, 4 ^ Δ, by positivity, fun S J _ _ few => ?_⟩
  classical
  obtain ⟨c, far⟩ := exists_greedy_code (S := S) (J := J) (q := 4 ^ Δ) (a := Fintype.card J / Δ + 1) (by positivity) <|
    calc _ ≤ 2 ^ Fintype.card J * 2 ^ Fintype.card J := Nat.mul_le_mul few (Nat.choose_le_two_pow _ _)
      _ ≤ _ := by
        rw [← mul_pow, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.lt_mul_div_succ _ Δ_pos).le
  refine ⟨c, fun η => few_large_sets (Z := univ) (τ := 1) (fun _ => subset_univ _) (fun _ => card_le_univ _)
    (fun s s' ne => ?_) (by rw [hΔ, card_univ])⟩
  rw [one_mul]
  refine (Nat.mul_le_mul_left Δ ((card_le_card fun j hj => ?_).trans (Nat.le_of_lt_succ (far ne)))).trans
    (Nat.mul_div_le _ _)
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hj ⊢
  exact Option.some.inj (hj.1.symm.trans hj.2)

theorem two_pow_mul_choose_le {n g a : ℕ} (ha : 0 < a) (h : 8 * n ≤ g * a) : 2 ^ a * n.choose a ≤ g ^ a := by
  have ratio : 2 * (Real.exp 1 * n / a) ≤ g := by
    have h' : (8 * n : ℝ) ≤ g * a := by exact_mod_cast h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_one_lt_three, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have := calc (2 ^ a * n.choose a : ℝ) ≤ 2 ^ a * (Real.exp 1 * n / a) ^ a := by
                  gcongr; exact Nat.choose_le_exp_mul_div_pow n a
    _ ≤ g ^ a := by rw [← mul_pow]; gcongr
  exact_mod_cast this

/-- Lemma 11.6. Each of `t` helpers can be given `l'` of the `l` axes in such a way that a small set of axes contains
more than `l' / b` of a helper's axes for at most `g` helpers. -/
theorem exists_spread_axes {g b l l' t : ℕ} (hg : 0 < g) (lower : g * l' ≤ l) (upper : l ≤ 2 * g * l')
    (ht : t ^ g ≤ 2 ^ l') : ∃ axes : Fin t → Fin l' ↪ Fin l,
      ∀ Z : Finset (Fin l), 18 * b ^ 2 * #Z ≤ l → {k | l' < b * #{i | axes k i ∈ Z}}.ncard ≤ g := by
  have long : 8 * l' < g * (8 * l' / g + 1) := Nat.lt_mul_div_succ _ hg
  have few : t ≤ 2 ^ (8 * l' / g + 1) := (Nat.pow_le_pow_iff_left hg.ne').1 <| ht.trans <| by
    rw [← pow_mul']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨c, far⟩ := exists_greedy_code (S := Fin t) (J := Fin l') (a := 8 * l' / g + 1) hg <| by
    simp only [Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ few).trans (two_pow_mul_choose_le (Nat.succ_pos _) long.le)
  obtain ⟨ι⟩ : Nonempty (Fin g × Fin l' ↪ Fin l) := Function.Embedding.nonempty_of_card_le (by simpa using lower)
  let axes (k : Fin t) : Fin l' ↪ Fin l := ⟨fun i => ι (c k i, i), fun _ _ e => congrArg Prod.snd (ι.injective e)⟩
  refine ⟨axes, fun Z small => ?_⟩
  let A (k : Fin t) := ({i | axes k i ∈ Z} : Finset (Fin l')).map (axes k)
  have meet (k k') : A k ∩ A k' ⊆ ({i | c k i = c k' i} : Finset (Fin l')).map (axes k) := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 (mem_inter.1 hx).1
    obtain ⟨i', -, e⟩ := mem_map.1 (mem_inter.1 hx).2
    obtain ⟨same, rfl⟩ := Prod.mk.inj (ι.injective e)
    exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, same.symm⟩)
  have inside (k) : A k ⊆ Z := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    exact (mem_filter.1 hi).2
  have := few_large_sets (n := l') (g := g) (τ := 8) (b := b) inside
    (fun k => (card_map _).trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _)))
    (fun k k' ne => (Nat.mul_le_mul_left g ((card_le_card (meet k k')).trans
      ((card_map _).trans_le (Nat.le_of_lt_succ (far ne))))).trans (Nat.mul_div_le _ _))
    (by nlinarith)
  simpa only [A, card_map] using this

end SumsOfProducts.Views
