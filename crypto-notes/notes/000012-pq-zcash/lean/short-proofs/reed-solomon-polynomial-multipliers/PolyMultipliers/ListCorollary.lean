import PolyMultipliers.CompilerLastRound
/-! Two coins in one draw and several provers. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels

lemma Pr_union {α τ : Type} [Fintype α] (Ts : Finset τ) (Ev : τ → α → Prop) {ε : ℝ}
    (h : ∀ t ∈ Ts, Pr (Ev t) ≤ ε) : Pr (fun a => ∃ t ∈ Ts, Ev t a) ≤ #Ts * ε := by
  have := Pr_count Ts Ev (Bad := fun a => ∃ t ∈ Ts, Ev t a) one_pos
    fun a ⟨t, h1, h2⟩ => card_pos.2 ⟨t, mem_filter.2 ⟨h1, h2⟩⟩
  rw [Nat.cast_one, div_one] at this
  exact this.trans ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

lemma Pr_fst {α β : Type} [Fintype α] [Fintype β] (E : α → Prop) :
    Pr (fun p : α × β => E p.1) ≤ Pr E := by
  simpa using Pr_prod_le (E := fun p : α × β => E p.1) (Bad := E) zero_le_one le_rfl
    (fun _ _ => Pr_le_one _) fun _ h => (Pr_false fun _ => h).le

/-- Johnson's count for sets of size `a` that meet pairwise in at most `j` points -/
lemma johnson {ι α : Type} [DecidableEq α] (G : Finset α) (Ls : Finset ι) (S : ι → Finset α)
    {a j : ℕ} (h0 : Ls.Nonempty) (hG : ∀ i, S i ⊆ G) (ha : ∀ i ∈ Ls, #(S i) = a)
    (hj : ∀ i ∈ Ls, ∀ i' ∈ Ls, i ≠ i' → #(S i ∩ S i') ≤ j) :
    (#Ls : ℤ) * (a ^ 2 - #G * j) ≤ #G * (a - j) := by
  let d : α → ℤ := fun x => ∑ i ∈ Ls, if x ∈ S i then 1 else 0
  have h1 : ∑ x ∈ G, d x = #Ls * a := by
    rw [sum_comm, sum_congr rfl (g := fun _ => (a : ℤ)) fun i hi => by
      simp [inter_eq_right.2 (hG i), ha i hi]]; simp
  have h2 : ∑ x ∈ G, d x ^ 2 ≤ #Ls * (a + (#Ls - 1) * j) := by
    simp only [d, sq, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    have e : ∀ i', ∑ x ∈ G, ((if x ∈ S i then 1 else 0) * if x ∈ S i' then 1 else 0 : ℤ) =
        #(S i ∩ S i') := fun i' => by
      simp only [ite_zero_mul_ite_zero, mul_one, ← mem_inter]
      simp [- mem_inter, inter_eq_right.2 (inter_subset_left.trans (hG i))]
    rw [sum_comm]
    simp only [e]
    rw [← add_sum_erase _ _ hi, inter_self, ha i hi]
    gcongr
    refine (sum_le_card_nsmul _ _ (j : ℤ) fun i' h => ?_).trans_eq ?_
    · exact_mod_cast hj i hi i' (mem_of_mem_erase h) (ne_of_mem_erase h).symm
    · rw [nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (card_pos.2 h0), Nat.cast_one]
  have h3 := sq_sum_le_card_mul_sum_sq (s := G) (f := d)
  rw [h1] at h3
  have hL : (0 : ℤ) < #Ls := by exact_mod_cast card_pos.2 h0
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine le_of_mul_le_mul_left ?_ hL
  nlinarith

variable {B K L W M R Ch Q St Wit : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s : ℕ}
  {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
  {N k r As Θ : ℕ} {pts : Q → Set Dom}

/-- more than `ℓ` members give `ℓ + 1` sets of size `A*` that meet in fewer than `k + 2r` points -/
lemma list_sets {U : R → Dom → B} {ℓ : ℕ} (h : ¬ (fracList k r As U).encard ≤ ℓ) :
    ∃ (Ls : Finset (R → RatFunc B)) (S : (R → RatFunc B) → Finset Dom), #Ls = ℓ + 1 ∧
      (∀ φ ∈ Ls, #(S φ) = As) ∧ ∀ φ ∈ Ls, ∀ φ' ∈ Ls, φ ≠ φ' → #(S φ ∩ S φ') < k + 2 * r := by
  obtain ⟨T, hT, hc⟩ := Set.exists_subset_encard_eq (k := (ℓ + 1 : ℕ))
    (Order.add_one_le_of_lt (not_le.1 h))
  have hf := Set.finite_of_encard_eq_coe hc
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_inj] at hc
  have : ∀ φ ∈ T, ∃ S : Finset Dom, #S = As ∧ ∃ D P, Frac k r S U D P ∧
      φ = fun i => rat (P i) / rat D := fun φ hφ => by
    obtain ⟨S, D, P, h1, h2, h3⟩ := hT hφ
    obtain ⟨S', h4, h5⟩ := exists_subset_card_eq h1
    exact ⟨S', h5, D, P, h2.subset h4, h3⟩
  choose! S hS using this
  refine ⟨hf.toFinset, S, hc,
    fun φ hφ => (hS φ (hf.mem_toFinset.1 hφ)).1, fun φ hφ φ' hφ' hne => not_le.1 fun hle => hne ?_⟩
  obtain ⟨-, D, P, h1, h2⟩ := hS φ (hf.mem_toFinset.1 hφ)
  obtain ⟨-, D', P', h1', h2'⟩ := hS φ' (hf.mem_toFinset.1 hφ')
  exact h2.trans ((funext ((h1.subset inter_subset_left).fracs_eq
    (h1'.subset inter_subset_right) hle)).trans h2'.symm)

theorem list_through (U : R → Dom → B) {ℓ ℓ' j : ℕ} (hj : j ≤ k + 2 * r - 1)
    (h : (#Dom - j : ℤ) * (As - (k + 2 * r - 1 : ℕ)) <
      (ℓ' + 1) * ((As - j) ^ 2 - (#Dom - j) * ((k + 2 * r - 1 : ℕ) - j)))
    (h' : (#Dom).choose j * ℓ' < (ℓ + 1) * As.choose j) : (fracList k r As U).encard ≤ ℓ := by
  by_contra hc
  obtain ⟨Ls, S, h1, h2, h3⟩ := list_sets hc
  have := card_mul_le_card_mul (s := Ls) (t := powersetCard j (univ : Finset Dom))
    (fun φ J => J ⊆ S φ) (m := As.choose j) (n := ℓ') (fun φ hφ => by
      rw [← h2 φ hφ, ← card_powersetCard]
      exact card_le_card fun J hJ => (mem_bipartiteAbove _).2
        ⟨powersetCard_mono (subset_univ _) hJ, (mem_powersetCard.1 hJ).1⟩) fun J hJ => by
    by_contra hl
    obtain ⟨Ls', a, b⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 hl))
    have hJ := (mem_powersetCard.1 hJ).2
    have m := fun φ hφ => (mem_bipartiteBelow _).1 (a (show φ ∈ Ls' from hφ))
    obtain ⟨φ₀, h0⟩ : Ls'.Nonempty := card_pos.1 (by omega)
    have hA : j ≤ As := hJ ▸ h2 _ (m _ h0).1 ▸ card_le_card (m _ h0).2
    have hn : j ≤ #Dom := hJ ▸ (card_le_univ J).trans_eq (Fintype.card_coe _)
    have := johnson (univ \ J) Ls' (fun φ => S φ \ J) (a := As - j) (j := k + 2 * r - 1 - j) ⟨_, h0⟩
      (fun _ => sdiff_subset_sdiff (subset_univ _) Subset.rfl)
      (fun φ hφ => by rw [card_sdiff_of_subset (m φ hφ).2, h2 φ (m φ hφ).1, hJ])
      fun φ hφ φ' hφ' hne => by
        have := h3 φ (m φ hφ).1 φ' (m φ' hφ').1 hne
        rw [show S φ \ J ∩ (S φ' \ J) = (S φ ∩ S φ') \ J by ext; simp; tauto,
          card_sdiff_of_subset (subset_inter (m φ hφ).2 (m φ' hφ').2)]
        omega
    rw [b, card_univ_sdiff, Fintype.card_coe, hJ, Nat.cast_sub hA, Nat.cast_sub hn, Nat.cast_sub hj,
      sub_sub_sub_cancel_right] at this
    exact absurd h (not_lt.2 (by exact_mod_cast this))
  rw [h1, card_powersetCard, card_univ, Fintype.card_coe] at this
  omega

theorem list_johnson (U : R → Dom → B) {ℓ : ℕ}
    (h : (#Dom : ℤ) * (As - (k + 2 * r - 1 : ℕ)) < (ℓ + 1) * (As ^ 2 - #Dom * (k + 2 * r - 1 : ℕ))) :
    (fracList k r As U).encard ≤ ℓ :=
  list_through U (ℓ' := ℓ) (Nat.zero_le _) (by simpa using h) (by simp)

theorem list_packing (U : R → Dom → B) {ℓ : ℕ}
    (h : (#Dom).choose (k + 2 * r) < (ℓ + 1) * As.choose (k + 2 * r)) :
    (fracList k r As U).encard ≤ ℓ := by
  by_contra hc
  obtain ⟨Ls, S, h1, h2, h3⟩ := list_sets hc
  have := card_le_card (s := Ls.biUnion fun φ => powersetCard (k + 2 * r) (S φ))
    (t := powersetCard (k + 2 * r) univ) (biUnion_subset.2 fun _ _ => powersetCard_mono (subset_univ _))
  rw [card_biUnion, sum_congr rfl (g := fun _ => As.choose (k + 2 * r)) fun φ hφ => by
    rw [card_powersetCard, h2 φ hφ], sum_const, h1, card_powersetCard, card_univ,
    Fintype.card_coe, smul_eq_mul] at this
  · omega
  · refine fun φ hφ φ' hφ' hne => disjoint_left.2 fun T a b => ?_
    have := card_le_card (subset_inter (mem_powersetCard.1 a).1 (mem_powersetCard.1 b).1)
    have := h3 φ hφ φ' hφ' hne
    have := (mem_powersetCard.1 a).2
    omega

theorem list_knowledge {Co : Type} [Fintype Co] {ε₂ : ℝ≥0} {next : Co → Proto (Final (W × M) L)}
    {ω : (W × M → RatFunc B) → Option Wit} {Rel : Wit → Prop} {ℓ : ℕ} (A : Solver k r Dom W M)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : SoundForFractions k r Θ ω Rel (.coin ε₂ Co next))
    (hℓ : ∀ U : W × M → Dom → B, (fracList k r As U).encard ≤ ℓ)
    (hΘ : As - 1 ≤ Θ) (hq : LastRound pts Θ εq) :
    (compile Off (ε₁ + ℓ * ε₂) (fun c : Ch × Co => z c.1) N (fun c (_ : Unit) => next c.2) εq pts
      fun U S => ω (A.fracs U S)).Knowledge fun _ => Rel := by
  intro U
  have hl := hℓ fun i => U.2 i.1 i.2
  have hf := Set.finite_of_encard_le_coe hl
  have hc : #hf.toFinset ≤ ℓ := by
    rw [hf.encard_eq_coe_toFinset_card] at hl; exact_mod_cast hl
  have : ∀ φ ∈ hf.toFinset, ∃ bad : Co → Prop, Pr bad ≤ ε₂ ∧ ∀ c, ¬ bad c →
      (¬ ∃ w ∈ ω φ, Rel w) → (next c).RBR fun o =>
        ¬ o.ok ∨ ∃ E ∈ o.eqs, wt k r E ≤ Θ ∧ atFracs E φ ≠ 0 := fun φ hφ => by
    by_cases hw : ∃ w ∈ ω φ, Rel w
    · exact ⟨fun _ => False, (Pr_false fun _ => id).trans_le ε₂.2, fun _ _ h => (h hw).elim⟩
    · obtain ⟨bad, b1, b2⟩ := hπ φ (fracList_isFr (hf.mem_toFinset.1 hφ)) hw
      exact ⟨bad, b1, fun c hc _ => b2 c hc⟩
  choose! bad b1 b2 using this
  refine ⟨fun c => ¬ ForAllResponses N As U.1.1 U.2 (z c.1) (CommonDenom k r U.2) ∨
    ∃ φ ∈ hf.toFinset, bad φ c.2, (Pr_or_le _ _).trans ?_, fun c hc => ?_⟩
  · push_cast
    refine add_le_add ((Pr_fst fun χ => ¬ ForAllResponses N As U.1.1 U.2 (z χ)
      (CommonDenom k r U.2)).trans (h1 _ U.1.2 U.2)) (Pr_prod_le' (by positivity) fun _ => ?_)
    exact (Pr_union _ bad b1).trans (by gcongr)
  · rw [not_or, not_not] at hc
    exact respond_fracs A hΘ hq hc.1 fun _ φ hφ =>
      b2 φ (hf.mem_toFinset.2 hφ) _ fun h => hc.2 ⟨φ, hf.mem_toFinset.2 hφ, h⟩

/-! ### several provers -/
lemma few_subspaces {E V ι : Type} [Field E] [AddCommGroup V] [Module E V] (p : ι → Submodule E V)
    (J : Finset ι) : ∀ (n : ℕ) (N : Submodule E V) [FiniteDimensional E N], finrank E N ≤ n →
      N ⊓ J.inf p = ⊥ → ∃ J' ⊆ J, #J' ≤ n ∧ N ⊓ J'.inf p = ⊥ := by
  intro n
  induction n with
  | zero => exact fun N _ h _ => ⟨∅, empty_subset _, le_rfl, by
      rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h), bot_inf_eq]⟩
  | succ n ih =>
    intro N _ h hb
    by_cases hc : ∀ c ∈ J, N ≤ p c
    · exact ⟨∅, empty_subset _, by simp, by
        rw [← inf_eq_left.2 (Finset.le_inf hc), hb, bot_inf_eq]⟩
    push Not at hc
    obtain ⟨c, hc, hN⟩ := hc
    have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 hN)
    obtain ⟨J', h1, h2, h3⟩ := ih (N ⊓ p c) (by omega)
      (le_bot_iff.1 (hb ▸ inf_le_inf_right _ inf_le_left))
    exact ⟨insert c J', insert_subset hc h1, (card_insert_le _ _).trans (by omega), by
      rwa [inf_insert, ← inf_assoc]⟩

lemma few_provers {U : W → M → Dom → B} {S : Finset Dom} {J : Finset M}
    (h : ¬ CommonDenom k r (fun i (c : J) => U i c) S) :
    ∃ J' ⊆ J, #J' ∈ Icc 1 (r + 1) ∧ ¬ CommonDenom k r (fun i (c : J') => U i c) S := by
  let p : M → Submodule B B[X] := fun c =>
    { carrier := {D | ∀ i, ∃ P : B[X], P.degree < (k + r : ℕ) ∧ ∀ x ∈ S, ev D x * U i c x = ev P x}
      zero_mem' := fun _ => ⟨0, by simp, by simp⟩
      add_mem' := fun ha hb i => by
        obtain ⟨P, h1, h2⟩ := ha i
        obtain ⟨P', h1', h2'⟩ := hb i
        exact ⟨P + P', deg_add_lt h1 h1', fun x hx => by simp [add_mul, h2 x hx, h2' x hx]⟩
      smul_mem' := fun a _ ha i => by
        obtain ⟨P, h1, h2⟩ := ha i
        exact ⟨a • P, (degree_smul_le _ _).trans_lt h1, fun x hx => by simp [mul_assoc, h2 x hx]⟩ }
  have := Module.Finite.of_basis (degreeLT.basis B (r + 1))
  obtain ⟨J', h1, h2, h3⟩ := few_subspaces p J (r + 1) (degreeLT B (r + 1))
    (by rw [finrank_eq_card_basis (degreeLT.basis B (r + 1)), Fintype.card_fin])
    ((Submodule.eq_bot_iff _).2 fun D ⟨a, b⟩ => by_contra fun hD => h ⟨D, fun i => by
      choose P hP using fun c : J => (Submodule.mem_finsetInf.1 b) c c.2 i
      exact ⟨P, hD, Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hD).2 (mem_degreeLT.1 a)),
        fun c => (hP c).1, fun c => (hP c).2⟩⟩)
  obtain ⟨i₀⟩ : Nonempty W := by
    by_contra hW
    exact h ⟨1, fun i => (hW ⟨i⟩).elim⟩
  have h4 : ¬ CommonDenom k r (fun i (c : J') => U i c) S := fun ⟨D, hD⟩ => by
    choose P hP using hD
    exact (hP i₀).ne ((Submodule.eq_bot_iff _).1 h3 D ⟨mem_degreeLT.2 ((deg_lt_iff _ _).2
      (Or.inr (Nat.lt_succ_iff.2 (hP i₀).degD))), Submodule.mem_finsetInf.2 fun c hc i =>
        ⟨P i ⟨c, hc⟩, (hP i).degP _, (hP i).eq ⟨c, hc⟩⟩⟩)
  refine ⟨J', h1, mem_Icc.2 ⟨card_pos.2 (nonempty_iff_ne_empty.2 ?_), h2⟩, h4⟩
  rintro rfl
  exact h4 ⟨1, fun i => ⟨0, one_ne_zero, by simp, fun c => isEmptyElim c, fun c => isEmptyElim c⟩⟩

theorem first_round_subsets {ε : ℝ}
    (h1 : ∀ J : Finset M, FirstRound (M := J) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε)
    (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) :
    Pr (fun χ => ∃ J : Finset M, ¬ ForAllResponses N As (fun a (c : J) => U₀ a c)
      (fun i (c : J) => U i c) (z χ) (CommonDenom k r fun i (c : J) => U i c)) ≤
      (∑ j ∈ Icc 1 (r + 1), (Fintype.card M).choose j : ℕ) * ε := by
  have hε : 0 ≤ ε := (Pr_nonneg _).trans (h1 ∅ 0 trivial 0)
  refine (Pr_mono fun χ hJ => ?_).trans
    ((Pr_union ((Icc 1 (r + 1)).biUnion fun j => powersetCard j univ) _ fun J _ =>
      h1 J (fun a c => U₀ a c) trivial fun i c => U i c).trans ?_)
  · by_contra hc
    obtain ⟨J, hJ⟩ := hJ
    refine hJ fun g hg S hS hA => by_contra fun hn => ?_
    obtain ⟨J', a, b, c⟩ := few_provers hn
    refine hc ⟨J', mem_biUnion.2 ⟨_, b, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩, fun h => c
      (h (fun t u => g t ⟨u, a u.2⟩) (fun _ _ => hg _ _) S (fun x hx => ?_) hA)⟩
    have := hS hx
    simp only [agree, mem_filter, mem_univ, true_and] at this ⊢
    exact fun t u => this t ⟨u, a u.2⟩
  · gcongr
    exact card_biUnion_le.trans (by simp)

theorem subset_knowledge {ε : ℝ≥0} {π : ∀ J : Finset M, St → Proto (Final (W × J) L)}
    {ω : ∀ J : Finset M, (W × J → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : ∀ J : Finset M, Solver k r Dom W J)
    (h1 : ∀ J : Finset M, FirstRound (M := J) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε)
    (hπ : ∀ J st, SoundForFractions k r Θ (ω J) (Rel st) (π J st)) (hΘ : As - 1 ≤ Θ)
    (hq : LastRound pts Θ εq) :
    (compileSubset ((∑ j ∈ Icc 1 (r + 1), (Fintype.card M).choose j : ℕ) * ε) z N π εq pts
      fun J U S => ω J ((A J).fracs U S)).Knowledge Rel :=
  fun U => ⟨_, (first_round_subsets h1 U.1 U.2).trans_eq (by simp), fun χ hχ J =>
    respond_fracs (A J) hΘ hq (not_not.1 fun h => hχ ⟨J, h⟩)
      fun st φ hφ => hπ J st φ (fracList_isFr hφ)⟩
end PolyMultLevels
