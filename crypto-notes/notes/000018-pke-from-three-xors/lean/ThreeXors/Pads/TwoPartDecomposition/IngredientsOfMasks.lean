import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices

/-! # Random codes, decoding and a greedy choice

Three ingredients of the proof of Lemma 17.10: random linear forms make a good code (`exists_forms`), a decoder cancels
all terms with few errors (`decoder_identity`, Lemma 17.8), and sample sets receive disjoint pieces of a monomial
(`greedy`). -/

noncomputable section
namespace Pke.LookupMatrices
open Finset Pke.NormalForm Classical

/-- At most half of all linear forms vanish at a nonzero vector. -/
theorem half_zero {P : Type} [Fintype P] {v : P → F2} (hv : v ≠ 0) :
    2 * #(univ.filter fun c : P → F2 => ∑ p, c p * v p = 0) ≤ Fintype.card (P → F2) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have v1 : v j = 1 := (F2.eq_zero_or_one (v j)).resolve_left hj
  have h : #(univ.filter fun c : P → F2 => ∑ p, c p * v p = 0) ≤
      #(univ.filter fun c : P → F2 => ¬∑ p, c p * v p = 0) := by
    refine card_le_card_of_injOn (fun c => c + fun p => if p = j then 1 else 0)
      (fun c hc => ?_) fun c _ c' _ e => add_right_cancel e
    have h0 : ∑ p, c p * v p = 0 := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : ∑ p, (c + fun p => if p = j then (1 : F2) else 0) p * v p = 1 := by
      simp only [Pi.add_apply, add_mul, sum_add_distrib, h0, zero_add]
      rw [sum_eq_single j (fun p _ hp => by rw [ite_eq_right hp, zero_mul]) (fun h => absurd (mem_univ j) h), ite_eq_left rfl,
        one_mul, v1]
    rw [this]; exact one_ne_zero
  have := card_filter_add_card_filter_not (s := (univ : Finset (P → F2))) fun c => ∑ p, c p * v p = 0
  rw [card_univ] at this
  omega

/-- The union bound for a random code. Think of `Z k x c` as saying that the form `c`, put at the position `k`, vanishes
at the word `x`. If each word in `W` has many positions `G x` at which at most half of the forms vanish, then one choice
of forms gives every such word more than `s` nonzero positions. -/
theorem exists_forms (Bl : FewSmallSubsets) {κ Ω X : Type} [Fintype κ] [Fintype Ω] [Nonempty Ω] [Fintype X]
    (Z : κ → X → Ω → Prop) (G : X → Finset κ) (W : X → Prop) {n s : ℕ} (hX : Fintype.card X ≤ 2 ^ n)
    (hs : Fintype.card κ ≤ 2 ^ 5 * s) (half : ∀ x, W x → ∀ k ∈ G x, 2 * #(univ.filter (Z k x)) ≤ Fintype.card Ω)
    (big : ∀ x, W x → n + 8 * s < #(G x)) :
    ∃ c : κ → Ω, ∀ x, W x → s < #(univ.filter fun k => ¬Z k x (c k)) := by
  -- box x E contains the choices of forms for which x is nonzero only inside E. It is small if E is.
  let box (x : X) (E : Finset κ) : Finset (κ → Ω) :=
    Fintype.piFinset fun k => if k ∈ G x \ E then univ.filter (Z k x) else univ
  let sm : Finset (Finset κ) := univ.filter fun E => #E ≤ s
  have tot : Fintype.card (κ → Ω) = ∏ _k : κ, Fintype.card Ω := by rw [Fintype.card_fun, prod_const, card_univ]
  have pos : 0 < Fintype.card (κ → Ω) := Fintype.card_pos
  have hbox (x) (hx : W x) (E) (hE : E ∈ sm) : #(box x E) * 2 ^ (n + 7 * s + 1) ≤ Fintype.card (κ → Ω) := by
    have c1 : n + 7 * s + 1 ≤ #(G x \ E) := by
      have a := le_card_sdiff E (G x)
      have b := (mem_filter.1 hE).2
      have := big x hx
      omega
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos c1)).trans ?_
    have e : 2 ^ #(G x \ E) = ∏ k : κ, if k ∈ G x \ E then 2 else 1 := by
      rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]
    rw [e, Fintype.card_piFinset, ← prod_mul_distrib, tot]
    refine Finset.prod_le_prod fun k _ => ?_
    by_cases hk : k ∈ G x \ E
    · rw [ite_eq_left hk, ite_eq_left hk, mul_comm]; exact half x hx k (mem_sdiff.1 hk).1
    · rw [ite_eq_right hk, ite_eq_right hk, mul_one, card_univ]
  -- There are few words and few small sets E, so the boxes do not cover everything.
  have hsm : #sm ≤ 2 ^ (s * (5 + 2)) := by convert Bl κ 5 s hs
  let bad : Finset (κ → Ω) := (univ.filter W).biUnion fun x => sm.biUnion (box x)
  have lt : #bad < #(univ : Finset (κ → Ω)) := by
    rw [card_univ]
    have a : #bad * 2 ^ (n + 7 * s + 1) ≤ 2 ^ n * (2 ^ (s * (5 + 2)) * Fintype.card (κ → Ω)) := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul]
      refine (sum_le_card_nsmul _ _ (2 ^ (s * (5 + 2)) * Fintype.card (κ → Ω)) fun x hx => ?_).trans
        (Nat.mul_le_mul_right _ ((card_le_univ _).trans hX))
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul]
      exact (sum_le_card_nsmul _ _ _ fun E hE => hbox x (mem_filter.1 hx).2 E hE).trans (Nat.mul_le_mul_right _ hsm)
    have e : 2 ^ (n + 7 * s + 1) = 2 * (2 ^ n * 2 ^ (s * (5 + 2))) := by rw [← pow_add, ← pow_succ', mul_comm s]
    rw [e, ← mul_assoc (2 ^ n), ← mul_assoc, mul_comm _ (Fintype.card (κ → Ω))] at a
    have := Nat.le_of_mul_le_mul_right a (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    omega
  -- Take a choice outside all the boxes.
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨c, fun x hx => not_le.1 fun le => hc (mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩,
    mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, le⟩, Fintype.mem_piFinset.2 fun k => ?_⟩⟩)⟩
  by_cases hk : k ∈ G x \ univ.filter fun k => ¬Z k x (c k)
  · rw [ite_eq_left hk]
    refine mem_filter.2 ⟨mem_univ _, by_contra fun no => (mem_sdiff.1 hk).2 (mem_filter.2 ⟨mem_univ _, no⟩)⟩
  · rw [ite_eq_right hk]; exact mem_univ _

/-- Lemma 17.8. Let the decoder `Φ` have the value `f` within distance `e` of the codeword `y`. From the values
`α i * y i + w i`, with errors `w`, one can then compute `f * ∏ i, α i` up to terms that contain more than `e`
errors. -/
theorem decoder_identity {κ : Type} [Fintype κ] {e : ℕ} (Φ : (κ → F2) → F2) (y : κ → F2) (f : F2)
    (hΦ : ∀ z, #(univ.filter fun i => y i ≠ z i) ≤ e → Φ z = f) : ∃ ψ : Finset κ → F2, ∀ α w : κ → F2,
      ∑ z, Φ z * ∏ i, (α i * y i + w i + α i * (z i + 1)) =
        (∏ i, α i) * f + ∑ T ∈ univ.filter fun T : Finset κ => e < #T, ψ T * (∏ i ∈ T, w i) * ∏ i ∈ Tᶜ, α i := by
  -- The coefficient ψ T sums Φ over the 2 ^ #T words that agree with y outside T. For small T all these values are f,
  -- so they cancel unless T is empty.
  let ψ (T : Finset κ) : F2 := ∑ z, Φ z * ∏ i ∈ Tᶜ, if y i = z i then 1 else 0
  have hψ (T : Finset κ) (hT : #T ≤ e) : ψ T = if T = ∅ then f else 0 := by
    have h1 : ψ T = f * ∑ z : κ → F2, ∏ i, if i ∈ T then 1 else if y i = z i then 1 else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have hp : (∏ i, if i ∈ T then 1 else if y i = z i then 1 else 0 : F2) = ∏ i ∈ Tᶜ, if y i = z i then 1 else 0 := by
        rw [prod_ite, prod_const_one, one_mul]
        exact prod_congr (by ext; simp) fun _ _ => rfl
      rw [hp, prod_boole]
      split_ifs with hz
      · rw [hΦ z ((card_le_card fun i hi => ?_).trans hT)]
        by_contra hi'
        exact (mem_filter.1 hi).2 (hz i (mem_compl.2 hi'))
      · rw [mul_zero, mul_zero]
    rw [h1, ← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ => univ) fun i a => if i ∈ T then (1 : F2) else if y i = a then 1 else 0]
    split_ifs with h0
    · simp [h0]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 h0
      rw [prod_eq_zero (mem_univ i), mul_zero]
      simp only [hi, ite_true]
      decide
  refine ⟨ψ, fun α w => ?_⟩
  -- Multiply out, with T as the set of the factors that contribute their error.
  have hbit (a y v z : F2) : a * y + v + a * (z + 1) = v + a * if y = z then 1 else 0 := by
    revert a y v z
    decide
  have hexp : ∑ z, Φ z * ∏ i, (α i * y i + w i + α i * (z i + 1)) =
      ∑ T : Finset κ, ψ T * (∏ i ∈ T, w i) * ∏ i ∈ Tᶜ, α i := by
    simp only [hbit, Fintype.prod_add, ψ, mul_sum, sum_mul, prod_mul_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => sum_congr rfl fun z _ => by ring
  refine hexp.trans ?_
  rw [← sum_filter_add_sum_filter_not univ fun T => #T ≤ e]
  congr 1
  · rw [sum_eq_single_of_mem ∅ (by simp) fun T hT h0 => by simp [hψ T (mem_filter.1 hT).2, h0]]
    simp [hψ ∅ (Nat.zero_le e), mul_comm]
  · simp only [not_le]

/-- Each sample set `im i` in turn takes `q` new points of `S` if it can. Those that succeed form `A`, and each of the
others has fewer than `q` of the points that are never taken. -/
theorem greedy {N J : Type} (im : N → Finset J) (S : Finset J) (q : ℕ) (F : Finset N) :
    ∃ (A : Finset N) (U : N → Finset J), A ⊆ F ∧ (∀ i ∈ A, U i ⊆ im i ∩ S ∧ #(U i) = q) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)) ∧ ∀ i ∈ F, i ∉ A → #(im i ∩ (S \ A.biUnion U)) < q := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, fun _ => ∅, Subset.refl _, by simp, by simp, by simp⟩
  | insert j F hj ih =>
    obtain ⟨A, U, sub, hU, dis, rest⟩ := ih
    by_cases h : #(im j ∩ (S \ A.biUnion U)) < q
    -- The sample set j has too few free points, and takes none.
    · refine ⟨A, U, sub.trans (subset_insert _ _), hU, dis, fun i hi hA => ?_⟩
      rcases mem_insert.1 hi with rfl | hi
      exacts [h, rest i hi hA]
    -- Otherwise it takes q of them, which only leaves fewer for the others.
    · obtain ⟨Y, hY, cY⟩ := exists_subset_card_eq (not_lt.1 h)
      have ne {i} (hi : i ∈ A) : i ≠ j := fun e => hj (e ▸ sub hi)
      have up {i} (hi : i ∈ A) : Function.update U j Y i = U i := Function.update_of_ne (ne hi) _ _
      have dj {i} (hi : i ∈ A) : Disjoint Y (U i) := disjoint_left.2 fun x hx hx' =>
        (mem_sdiff.1 (mem_inter.1 (hY hx)).2).2 (mem_biUnion.2 ⟨i, hi, hx'⟩)
      refine ⟨insert j A, Function.update U j Y, insert_subset_insert _ sub, fun i hi => ?_, fun i hi i' hi' n => ?_,
        fun i hi hA => ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]
          exact ⟨fun x hx => mem_inter.2 ⟨(mem_inter.1 (hY hx)).1, (mem_sdiff.1 (mem_inter.1 (hY hx)).2).1⟩, cY⟩
        · rw [up hi]; exact hU i hi
      · rcases mem_insert.1 hi with rfl | ha <;> rcases mem_insert.1 hi' with rfl | hb
        · exact absurd rfl n
        · rw [Function.update_self, up hb]; exact dj hb
        · rw [Function.update_self, up ha]; exact (dj ha).symm
        · rw [up ha, up hb]; exact dis i ha i' hb n
      · have iF : i ∈ F := (mem_insert.1 hi).resolve_left fun e => hA (e ▸ mem_insert_self _ _)
        refine lt_of_le_of_lt (card_le_card fun x hx => ?_) (rest i iF fun h => hA (mem_insert_of_mem h))
        obtain ⟨a, b⟩ := mem_inter.1 hx
        refine mem_inter.2 ⟨a, mem_sdiff.2 ⟨(mem_sdiff.1 b).1, fun m => (mem_sdiff.1 b).2 ?_⟩⟩
        obtain ⟨i', hi', m⟩ := mem_biUnion.1 m
        exact mem_biUnion.2 ⟨i', mem_insert_of_mem hi', by rw [up hi']; exact m⟩

end Pke.LookupMatrices
