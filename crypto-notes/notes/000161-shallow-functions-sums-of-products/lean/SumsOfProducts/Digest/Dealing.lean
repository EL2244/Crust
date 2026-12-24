import SumsOfProducts.Digest.Players

/-!
# Adding the messages, for polynomials (Lemma 8.2)

Each of many disjoint teams has a polynomial. One short list corrects them all into polynomials that their teams see.

For parities with each bit on one forehead, the list would be the sum of what the teams are missing. A monomial may be
missed by several teams, so it is entered with a weight that is 1 for its own team and 0 for the others that miss it.
The weight is a polynomial of low degree in the bits of a team's number, and the list has one entry for each monomial in
those bits.
-/

noncomputable section

namespace SumsOfProducts.PlayerSystem

open Submodule

variable {Ω P I ι : Type} [Fintype I] {Δ b d u : ℕ}

/-- A polynomial of degree `n` in the bits tells one string from `n` others. -/
theorem exists_separating_poly {bit : Fin b → I → 𝔽₂} (distinct : ∀ a a', a' ≠ a → ∃ i, bit i a' ≠ bit i a)
    {n : ℕ} (a : I) {M : Set I} (few : M.ncard ≤ n) :
    ∃ θ ∈ polys n (Set.range bit), θ a = 1 ∧ ∀ a' ∈ M, a' ≠ a → θ a' = 0 := by
  have := Fintype.ofFinite (M \ {a} : Set I)
  choose place differs using fun a' : (M \ {a} : Set I) => distinct a a'.1 a'.2.2
  have test : ∀ x y : 𝔽₂, x + (y + 1) * 1 = if x = y then 1 else 0 := by decide
  refine ⟨∏ a', (bit (place a') + (bit (place a') a + 1) • 1), prod_mem_polys ?_ fun a' _ => ?_, ?_,
    fun a' mem ne => ?_⟩
  · rw [Finset.card_univ, Set.fintypeCard_eq_ncard]
    exact few.trans' (Set.ncard_le_ncard fun _ h => h.1)
  · exact add_mem (subset_affine ⟨_, rfl⟩) (smul_mem _ _ one_mem_affine)
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_one fun a' _ => (test _ _).trans (ite_eq_left rfl)
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨a', mem, ne⟩) ((test _ _).trans (ite_eq_right (differs ⟨a', mem, ne⟩)))

/-- On a set of `2 ^ b` elements, the combinations of `(b + 1) ^ n` weights tell any element from any `n` others. -/
theorem exists_weights (bits : Fintype.card I ≤ 2 ^ b) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (weight : J → I → 𝔽₂), Fintype.card J ≤ (b + 1) ^ n ∧
      ∀ a (M : Set I), M.ncard ≤ n → ∃ θ ∈ span 𝔽₂ (Set.range weight), θ a = 1 ∧ ∀ a' ∈ M, a' ≠ a → θ a' = 0 := by
  obtain ⟨code⟩ : Nonempty (I ↪ (Fin b → 𝔽₂)) := Function.Embedding.nonempty_of_card_le (by simpa using bits)
  let bit (i : Fin b) (a : I) := code a i
  have list : IsList b Set.univ (Set.range bit) := .range (by simp) fun _ => trivial
  have := Fintype.ofFinite (insert 1 (Set.range bit) : Set _)
  refine ⟨Fin n → (insert 1 (Set.range bit) : Set _), inferInstance, fun x => ∏ i, (x i).1, ?_, fun a M few => ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact Nat.pow_le_pow_left ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ list.length_le)) n
  · obtain ⟨θ, low, separates⟩ :=
      exists_separating_poly (bit := bit) (fun a a' ne => Function.ne_iff.1 (code.injective.ne ne)) a few
    exact ⟨θ, sumsOf_subset_submodule subset_span (polys_subset_sumsOf list low), separates⟩

variable [Finite P] {S : PlayerSystem Ω P Δ} {team : I → Set P}

omit [Fintype I] in
/-- Few teams have a member who misses a given monomial. -/
theorem ncard_teams_missing_le (disjoint : DisjointTeams team) {T : Finset S.vars} (degree : T.card ≤ d) :
    {a | (team a ∩ S.missing T).Nonempty}.ncard ≤ d * Δ := by
  refine (ncard_missing_le degree).trans' ?_
  choose who spec using fun a : {a | (team a ∩ S.missing T).Nonempty} => a.2
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun a => ⟨who a, (spec a).2⟩) fun a a' same => Subtype.ext ?_
  exact disjoint.eq (Set.not_disjoint_iff.2 ⟨who a, (spec a).1, Subtype.mk.inj same ▸ (spec a').1⟩)

/-- **Lemma 8.2.** Each `Z a` differs from a polynomial that its whole team sees by a function of one list. -/
theorem deal (disjoint : DisjointTeams team) (bits : Fintype.card I ≤ 2 ^ b) (Z : I → Ω → 𝔽₂)
    (degree : ∀ a, Z a ∈ polys d S.vars) :
    ∃ Ψ, IsList ((b + 1) ^ (d * Δ)) (polys d S.vars) Ψ ∧ ∀ a, ∃ z ∈ S.seen (team a) 0 d, z + Z a ∈ 𝒟 Ψ := by
  classical
  obtain ⟨J, _, weight, few, separate⟩ := exists_weights bits (d * Δ)
  -- The families for which there is a list form a space.
  let dealt : Submodule 𝔽₂ (I → Ω → 𝔽₂) :=
    { carrier := {Z | ∃ entry : J → Ω → 𝔽₂, (∀ j, entry j ∈ polys d S.vars) ∧
        ∀ a, ∑ j, weight j a • entry j + Z a ∈ S.seen (team a) 0 d}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := fun ⟨e, low, seen⟩ ⟨e', low', seen'⟩ => ⟨e + e', fun j => add_mem (low j) (low' j), fun a => by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
        rw [add_add_add_comm]
        exact add_mem (seen a) (seen' a)⟩
      smul_mem' := fun c _ ⟨e, low, seen⟩ => ⟨c • e, fun j => smul_mem _ c (low j), fun a => by
        simpa only [smul_add, Finset.smul_sum, Pi.smul_apply, smul_smul, mul_comm c] using smul_mem _ c (seen a)⟩ }
  -- So it is enough to deal one monomial of one team.
  suffices single : ∀ a, polys d S.vars ≤ dealt.comap (LinearMap.single 𝔽₂ (fun _ => Ω → 𝔽₂) a) by
    obtain ⟨entry, low, seen⟩ : Z ∈ dealt := Finset.univ_sum_single Z ▸ sum_mem fun a _ => single a (degree a)
    refine ⟨Set.range entry, .range few low, fun a => ⟨_, seen a, ?_⟩⟩
    rw [add_assoc, ZModModule.add_self, add_zero]
    exact sum_mem fun j _ => smul_mem _ _ (subset_determined ⟨j, rfl⟩)
  refine fun a => polys_vars_le fun T degree => ?_
  obtain ⟨θ, spanned, own, others⟩ := separate a _ (ncard_teams_missing_le disjoint degree)
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun 𝔽₂).1 spanned
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at own others
  refine ⟨fun j => c j • ∏ z ∈ T, z.1, fun j => smul_mem _ _ (prod_mem_polys degree fun z _ => subset_affine z.2),
    fun a' => ?_⟩
  simp only [smul_smul, ← Finset.sum_smul, mul_comm (weight _ a'), LinearMap.coe_single]
  obtain rfl | ne := eq_or_ne a' a
  · rw [own, one_smul, Pi.single_eq_same, ZModModule.add_self]
    exact zero_mem _
  rw [Pi.single_eq_of_ne ne, add_zero]
  obtain nobody | somebody := (team a' ∩ S.missing T).eq_empty_or_nonempty
  · exact smul_mem _ _ (monomial_mem_seen degree (by rw [nobody, Set.ncard_empty]))
  · rw [others a' somebody ne, zero_smul]
    exact zero_mem _

/-- Lemma 8.2 for lists, entry by entry. -/
theorem deal_lists [Fintype ι] (disjoint : DisjointTeams team) (bits : Fintype.card I ≤ 2 ^ b)
    (short : (b + 1) ^ (d * Δ) ≤ u) (Z : I → ι → Ω → 𝔽₂) (degree : ∀ a i, Z a i ∈ polys d S.vars) :
    ∃ (Ψ : Set (Ω → 𝔽₂)) (z : I → ι → Ω → 𝔽₂), IsList (Fintype.card ι * u) (polys d S.vars) Ψ ∧
      (∀ a i, z a i ∈ S.seen (team a) 0 d) ∧ ∀ a i, z a i + Z a i ∈ 𝒟 Ψ := by
  choose Ψ list z seen known using fun i => deal disjoint bits (Z · i) (degree · i)
  exact ⟨⋃ i, Ψ i, fun a i => z i a, .iUnion fun i => (list i).mono short le_rfl, fun a i => seen i a,
    fun a i => determined_mono (Set.subset_iUnion Ψ i) (known i a)⟩

end SumsOfProducts.PlayerSystem
