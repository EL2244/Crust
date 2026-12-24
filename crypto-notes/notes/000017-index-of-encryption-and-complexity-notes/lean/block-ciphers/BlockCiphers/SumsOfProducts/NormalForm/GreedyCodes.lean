import Foundations.Extra.Counting
import Foundations.Math.Binomial
import Foundations.Extra

/-! A greedy choice gives a code in which any two words agree in few positions (`exists_greedyCode`). With a bound
of Johnson type, this yields a list-decodable code with constant alphabet and list size (`exists_listCode`), and
exponentially many lists of positions, few of which meet any given sparse set often (`exists_teams`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

/-- At most a fraction `C(n, a) / |V| ^ a` of all words agree with `v` in `a` or more places. -/
theorem card_agree_mul_le {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (a : ℕ) (v : ι → V) :
    #{w : ι → V | a ≤ #{i | v i = w i}} * Fintype.card V ^ a ≤
      (Fintype.card ι).choose a * Fintype.card V ^ Fintype.card ι := by
  let box (T : Finset ι) : Finset (ι → V) := Fintype.piFinset fun i => if i ∈ T then {v i} else univ
  have hsub : ({w : ι → V | a ≤ #{i | v i = w i}} : Finset _) ⊆ (powersetCard a univ).biUnion box := by
    intro w hw
    obtain ⟨T, hT, hTa⟩ := exists_subset_card_eq (mem_filter.1 hw).2
    refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hTa⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    split_ifs with hi
    · exact mem_singleton.2 (mem_filter.1 (hT hi)).2.symm
    · exact mem_univ _
  have hbox : ∀ T ∈ powersetCard a (univ : Finset ι),
      #(box T) * Fintype.card V ^ a = Fintype.card V ^ Fintype.card ι := by
    intro T hT
    have hc : #(box T) = Fintype.card V ^ #Tᶜ := by
      rw [Fintype.card_piFinset, ← prod_mul_prod_compl T, prod_eq_one (fun i hi => by simp [hi]), one_mul,
        prod_eq_pow_card (b := Fintype.card V) fun i hi => by simp [mem_compl.1 hi]]
    rw [hc, ← pow_add, ← (mem_powersetCard.1 hT).2, card_compl_add_card]
  calc _ ≤ (∑ T ∈ powersetCard a univ, #(box T)) * Fintype.card V ^ a :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = _ := by rw [sum_mul, sum_congr rfl hbox, sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- A greedily chosen code in which two words with distinct indices agree in fewer than `a` places. -/
theorem exists_greedyCode (S ι V : Type) [Fintype S] [Fintype ι] [Fintype V] [Nonempty V] [DecidableEq V] (a : ℕ)
    (h : Fintype.card S * (Fintype.card ι).choose a ≤ Fintype.card V ^ a) :
    ∃ c : S → ι → V, ∀ s s', s ≠ s' → #{i | c s i = c s' i} < a := by
  classical
  suffices H : ∀ T : Finset S, ∃ c : S → ι → V, ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → #{i | c s i = c s' i} < a by
    obtain ⟨c, hc⟩ := H univ
    exact ⟨c, fun s s' => hc s (mem_univ _) s' (mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ _ => Classical.arbitrary V, by simp⟩
  | insert t T ht ih =>
    obtain ⟨c, hc⟩ := ih
    let ball (s : S) : Finset (ι → V) := {w | a ≤ #{i | c s i = w i}}
    have hV : 0 < Fintype.card V := Fintype.card_pos
    have hT : #T * (Fintype.card ι).choose a < Fintype.card V ^ a := by
      rcases Nat.eq_zero_or_pos ((Fintype.card ι).choose a) with h0 | h0
      · simpa [h0] using pow_pos hV a
      · exact (Nat.mul_lt_mul_of_pos_right (card_lt_univ_of_notMem ht) h0).trans_le h
    have hlt : #(T.biUnion ball) < #(univ : Finset (ι → V)) := by
      refine Nat.lt_of_mul_lt_mul_right (a := Fintype.card V ^ a) ?_
      calc _ ≤ (∑ s ∈ T, #(ball s)) * Fintype.card V ^ a := Nat.mul_le_mul_right _ card_biUnion_le
        _ ≤ #T * ((Fintype.card ι).choose a * Fintype.card V ^ Fintype.card ι) := by
          rw [sum_mul]
          exact sum_le_card_nsmul _ _ _ fun s _ => card_agree_mul_le a (c s)
        _ < Fintype.card V ^ a * Fintype.card V ^ Fintype.card ι := by
          rw [← mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hT (pow_pos hV _)
        _ = _ := by rw [card_univ, Fintype.card_fun, mul_comm]
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hw' : ∀ s ∈ T, #{i | c s i = w i} < a := fun s hs =>
      not_le.1 fun hle => hw (mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨mem_univ _, hle⟩⟩)
    have hne : ∀ s ∈ T, s ≠ t := fun s hs e => ht (e ▸ hs)
    refine ⟨Function.update c t w, fun s hs s' hs' hss => ?_⟩
    rcases mem_insert.1 hs with rfl | hsT <;> rcases mem_insert.1 hs' with rfl | hsT'
    · exact absurd rfl hss
    · simpa [hne s' hsT', eq_comm] using hw' s' hsT'
    · simpa [hne s hsT] using hw' s hsT
    · simpa [hne s hsT, hne s' hsT'] using hc s hsT s' hsT' hss

/-- Cauchy–Schwarz applied to subsets of `Z` with at most `l` elements each, any two sharing at most `t`. -/
theorem sq_sum_card_le {κ α : Type} [DecidableEq α] {T : Finset κ} {Z : Finset α} {A : κ → Finset α} {l t : ℕ}
    (hZ : ∀ k ∈ T, A k ⊆ Z) (hl : ∀ k ∈ T, #(A k) ≤ l) (ht : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → #(A k ∩ A k') ≤ t) :
    (∑ k ∈ T, #(A k)) ^ 2 ≤ #Z * (#T * (l + #T * t)) := by
  classical
  have hcard : ∀ B ⊆ Z, #B = ∑ z ∈ Z, if z ∈ B then 1 else 0 := fun B hB => by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 hB, Nat.cast_id]
  have hrow : ∀ k ∈ T, ∑ k' ∈ T, #(A k ∩ A k') ≤ l + #T * t := fun k hk => by
    rw [← add_sum_erase _ _ hk, inter_self]
    refine Nat.add_le_add (hl k hk) ((sum_le_card_nsmul _ _ t fun k' hk' => ?_).trans ?_)
    · exact ht k hk k' (mem_of_mem_erase hk') (ne_of_mem_erase hk').symm
    · exact Nat.mul_le_mul_right _ card_erase_le
  calc _ = (∑ z ∈ Z, ∑ k ∈ T, if z ∈ A k then 1 else 0) ^ 2 := by
        rw [sum_comm, sum_congr rfl fun k hk => hcard _ (hZ k hk)]
    _ ≤ #Z * ∑ z ∈ Z, (∑ k ∈ T, if z ∈ A k then 1 else 0) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = #Z * ∑ k ∈ T, ∑ k' ∈ T, #(A k ∩ A k') := by
        congr 1
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k hk => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k' _ => ?_
        rw [hcard _ (inter_subset_left.trans (hZ k hk))]
        refine sum_congr rfl fun z _ => ?_
        by_cases h : z ∈ A k <;> simp [h]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hrow)

/-- A bound of Johnson type: if `k` such subsets all have more than `r / b` elements, then
`k * r ^ 2 < b ^ 2 * |Z| * (l + k * t)`. -/
theorem card_mul_sq_lt {κ α : Type} [DecidableEq α] {T : Finset κ} {Z : Finset α} {A : κ → Finset α} {l t r b : ℕ}
    (hT : T.Nonempty) (hZ : ∀ k ∈ T, A k ⊆ Z) (hl : ∀ k ∈ T, #(A k) ≤ l)
    (ht : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → #(A k ∩ A k') ≤ t) (hr : ∀ k ∈ T, r < b * #(A k)) :
    #T * r ^ 2 < b ^ 2 * #Z * (l + #T * t) := by
  have h1 : #T * r < b * ∑ k ∈ T, #(A k) := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hT hr
  refine Nat.lt_of_mul_lt_mul_left (a := #T) ?_
  calc _ = (#T * r) ^ 2 := by ring
    _ < (b * ∑ k ∈ T, #(A k)) ^ 2 := Nat.pow_lt_pow_left h1 two_ne_zero
    _ ≤ b ^ 2 * (#Z * (#T * (l + #T * t))) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (sq_sum_card_le hZ hl ht)
    _ = _ := by ring

/-- A code of `2 ^ |ι|` words in which, for every word, at most `L` code words agree with it on more than a
fraction `1 / n` of the places. -/
theorem exists_listCode {n : ℕ} (hn : 0 < n) : ∃ q L : ℕ, 0 < q ∧
    ∀ (S ι : Type) [Fintype S] [Fintype ι], Fintype.card S ≤ 2 ^ Fintype.card ι →
      ∃ c : S → ι → Fin q, ∀ ω : ι → Option (Fin q),
        #{s | Fintype.card ι < n * #{i | ω i = some (c s i)}} ≤ L := by
  classical
  set m := 2 * n ^ 2 with hm
  have hm0 : 0 < m := by positivity
  refine ⟨4 ^ m, m, by positivity, fun S ι _ _ hS => ?_⟩
  set ρ := Fintype.card ι with hρ
  have : Nonempty (Fin (4 ^ m)) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨c, hc⟩ := exists_greedyCode S ι (Fin (4 ^ m)) (ρ / m + 1) <| by
    rw [Fintype.card_fin, ← pow_mul]
    calc _ ≤ 2 ^ ρ * 2 ^ ρ := Nat.mul_le_mul hS (Nat.choose_le_two_pow _ _)
      _ = 4 ^ ρ := (mul_pow 2 2 ρ).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.lt_mul_div_succ ρ hm0).le
  refine ⟨c, fun ω => ?_⟩
  set T : Finset S := {s | ρ < n * #{i | ω i = some (c s i)}}
  by_contra! hT
  have key := card_mul_sq_lt (T := T) (Z := univ) (A := fun s => {i | ω i = some (c s i)}) (l := ρ) (t := ρ / m)
    (r := ρ) (b := n) (card_pos.1 (hm0.trans hT)) (fun _ _ => subset_univ _) (fun _ _ => card_le_univ _)
    (fun s _ s' _ hss => ?_) fun s hs => (mem_filter.1 hs).2
  · rw [card_univ, ← hρ] at key
    have h1 : n ^ 2 * (ρ / m) * 2 ≤ ρ := by
      calc _ = m * (ρ / m) := by rw [hm]; ring
        _ ≤ ρ := Nat.mul_div_le _ _
    have h2 := Nat.mul_le_mul_left (#T * ρ) h1
    have h3 := Nat.mul_le_mul_left (ρ ^ 2) hT.le
    rw [hm] at h3
    nlinarith
  · refine Nat.le_of_lt_succ (lt_of_le_of_lt (card_le_card fun i hi => ?_) (hc s s' hss))
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
    exact Option.some.inj (hi.1.symm.trans hi.2)

/-- A code of size `2 ^ (l / g)` in `[g] ^ l` in which any two words agree in at most `8 l / g` places. -/
theorem exists_teamCode {g l K : ℕ} (hg : 0 < g) (hK : K ^ g ≤ 2 ^ l) :
    ∃ c : Fin K → Fin l → Fin g, ∀ k k', k ≠ k' → #{i | c k i = c k' i} ≤ 8 * l / g := by
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  set a := 8 * l / g + 1 with ha
  have hla : 8 * l ≤ g * a := (Nat.lt_mul_div_succ _ hg).le
  have hKa : K ≤ 2 ^ a := by
    refine (Nat.pow_le_pow_iff_left hg.ne').1 (hK.trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by rw [mul_comm]; omega)
  obtain ⟨c, hc⟩ := exists_greedyCode (Fin K) (Fin l) (Fin g) a <| by
    simp only [Fintype.card_fin]
    refine Nat.le_of_mul_le_mul_right (c := a ^ a) ?_ (by positivity)
    calc _ ≤ 2 ^ a * (4 * l) ^ a := by
          rw [mul_assoc]
          exact Nat.mul_le_mul hKa (choose_mul_pow_self_le l a)
      _ = (8 * l) ^ a := by rw [← mul_pow, ← mul_assoc]; norm_num
      _ ≤ _ := by
          rw [← mul_pow]
          exact Nat.pow_le_pow_left hla _
  exact ⟨c, fun k k' h => Nat.le_of_lt_succ (hc k k' h)⟩

/-- There are exponentially many lists of `l` places such that any set of density `1 / b ^ 2` occupies at
most a fraction `3 / b` of each list, with at most `g` exceptions. -/
theorem exists_teams {g l K : ℕ} (hg : 0 < g) (hK : K ^ g ≤ 2 ^ l) (L : Type) [Fintype L] [DecidableEq L]
    (hL : g * l ≤ Fintype.card L) : ∃ I : Fin K → (Fin l ↪ L), ∀ (b : ℕ) (Z : Finset L), b ^ 2 * #Z ≤ g * l →
      #{k | 3 * l < b * #{i | I k i ∈ Z}} ≤ g := by
  obtain ⟨c, hc⟩ := exists_teamCode hg hK
  obtain ⟨e⟩ : Nonempty (Fin l × Fin g ↪ L) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hL)
  let I (k : Fin K) : Fin l ↪ L := ⟨fun i => e (i, c k i), fun i j h => congrArg Prod.fst (e.injective h)⟩
  refine ⟨I, fun b Z hZ => ?_⟩
  set T : Finset (Fin K) := {k | 3 * l < b * #{i | I k i ∈ Z}}
  by_contra! hT
  have key := card_mul_sq_lt (T := T) (Z := Z) (A := fun k => ({i | I k i ∈ Z} : Finset _).map (I k)) (l := l)
    (t := 8 * l / g) (r := 3 * l) (b := b) (card_pos.1 (hg.trans hT)) (fun k _ z hz => ?_)
    (fun k _ => by simpa using card_le_univ ({i | I k i ∈ Z} : Finset _)) (fun k _ k' _ hkk => ?_)
    fun k hk => by simpa only [card_map] using (mem_filter.1 hk).2
  · have h1 := Nat.mul_le_mul_right (l + #T * (8 * l / g)) hZ
    have h2 := Nat.mul_le_mul_left (#T * l) (Nat.mul_div_le (8 * l) g)
    have h3 := Nat.mul_le_mul_left (l ^ 2) hT.le
    nlinarith
  · obtain ⟨i, hi, rfl⟩ := mem_map.1 hz
    exact (mem_filter.1 hi).2
  · refine le_trans ?_ (hc k k' hkk)
    rw [← card_map (I k)]
    refine card_le_card fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := mem_map.1 (mem_inter.1 hz).1
    obtain ⟨j, -, hj⟩ := mem_map.1 (mem_inter.1 hz).2
    obtain ⟨rfl, hji⟩ := Prod.ext_iff.1 (e.injective hj)
    exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hji.symm⟩)

end Pke.NormalForm
