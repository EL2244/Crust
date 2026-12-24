import BlockCiphers.SumsOfProducts.BilinearMasks.VectorsSharedByPlayers

/-! `Missed` is the span of the polynomials of bounded degree that few players miss. Passing to disjoint subsets of
players halves the number who miss a term, up to corrections (`Missed.exists_halving`). Such polynomials, assigned
to disjoint teams, are linear combinations of one common list, up to parts that the teams see
(`Separating.exists_dealing`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {Ω K J ι : Type}

/-- The span of the monomials of degree at most `d` missed only by players in some set `T`, where `T` has at
most `d Δ` members and at most `D` of them lie in `B`. -/
def Missed (U : K → Submodule F2 (Ω → F2)) (V : Submodule F2 (Ω → F2)) (Δ d : ℕ) (B : Set K) (D : ℕ) :
    Submodule F2 (Ω → F2) :=
  ⨆ (T : Set K) (_ : T.ncard ≤ d * Δ) (_ : (T ∩ B).ncard ≤ D), Poly d (V ⊓ ⨅ v ∉ T, U v)

variable [Finite K] {U : K → Submodule F2 (Ω → F2)} {V : Submodule F2 (Ω → F2)} {Δ d d' D D' : ℕ} {B B' : Set K}

omit [Finite K] in
theorem Missed.mem_of_poly {T : Set K} {f : Ω → F2} (hT : T.ncard ≤ d * Δ) (hB : (T ∩ B).ncard ≤ D)
    (hf : f ∈ Poly d (V ⊓ ⨅ v ∉ T, U v)) : f ∈ Missed U V Δ d B D :=
  Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem hT (Submodule.mem_iSup_of_mem hB hf))

omit [Finite K] in
theorem Missed.le_of_forall {W : Submodule F2 (Ω → F2)}
    (h : ∀ T : Set K, T.ncard ≤ d * Δ → (T ∩ B).ncard ≤ D → Poly d (V ⊓ ⨅ v ∉ T, U v) ≤ W) :
    Missed U V Δ d B D ≤ W :=
  iSup_le fun T => iSup_le fun hT => iSup_le fun hB => h T hT hB

omit [Finite K] in
/-- Every member of `Missed` decomposes as a sum of parts `p T`, indexed by the sets `T` of missing players. -/
theorem Missed.exists_parts {f : Ω → F2} (hf : f ∈ Missed U V Δ d B D) :
    ∃ (s : Finset (Set K)) (p : Set K → Ω → F2),
      (∀ T ∈ s, T.ncard ≤ d * Δ ∧ (T ∩ B).ncard ≤ D ∧ p T ∈ Poly d (V ⊓ ⨅ v ∉ T, U v)) ∧ f = ∑ T ∈ s, p T := by
  obtain ⟨p, hp, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hf
  refine ⟨p.support, p, fun T hT => ?_, rfl⟩
  have hT' := Finsupp.mem_support_iff.1 hT
  have h := hp T
  by_cases h₁ : T.ncard ≤ d * Δ
  · by_cases h₂ : (T ∩ B).ncard ≤ D
    · exact ⟨h₁, h₂, by simpa only [iSup_pos h₁, iSup_pos h₂] using h⟩
    · simp [h₂, hT'] at h
  · simp [h₁, hT'] at h

theorem Missed.mono (hd : d ≤ d') (hB : B' ⊆ B) (hD : D ≤ D') : Missed U V Δ d B D ≤ Missed U V Δ d' B' D' :=
  Missed.le_of_forall fun T hT hTB _ hf => Missed.mem_of_poly (hT.trans (Nat.mul_le_mul_right Δ hd))
    ((Set.ncard_le_ncard (Set.inter_subset_inter_right T hB)).trans (hTB.trans hD)) (Poly.mono hd le_rfl hf)

/-- `Missed` written as a sum indexed by the small sets of missing players. -/
theorem missed_eq_iSup {c : K → Prop} [DecidablePred c] :
    Missed U V Δ d {v | c v} D = ⨆ (T : {T : Finset K // T.card ≤ d * Δ}) (_ : (T.1.filter c).card ≤ D),
      Poly d (V ⊓ ⨅ v ∉ T.1, U v) := by
  have card (T : Finset K) : ((T : Set K) ∩ {v | c v}).ncard = (T.filter c).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  refine le_antisymm (Missed.le_of_forall fun T hT hB => ?_) (iSup₂_le fun T hB f hf => ?_)
  · lift T to Finset K using T.toFinite
    exact le_iSup₂_of_le ⟨T, by simpa using hT⟩ ((card T).ge.trans hB) le_rfl
  · refine Missed.mem_of_poly (T := (T.1 : Set K)) ?_ ((card T.1).trans_le hB) hf
    rw [Set.ncard_coe_finset]
    exact T.2

omit [Finite K] in
theorem Missed.le_poly : Missed U V Δ d B D ≤ Poly d V :=
  Missed.le_of_forall fun _ _ _ => Poly.mono le_rfl inf_le_left

omit [Finite K] in
theorem Missed.le_empty : Missed U V Δ d B D ≤ Missed U V Δ d ∅ 0 :=
  Missed.le_of_forall fun _ hT _ _ hf => Missed.mem_of_poly hT (by simp) hf

theorem Missed.le_poly_player {v : K} (hv : v ∈ B) : Missed U V Δ d B 0 ≤ Poly d (U v) := by
  refine Missed.le_of_forall fun T _ hTB => Poly.mono le_rfl (inf_le_right.trans (iInf₂_le v fun hT => ?_))
  rw [Nat.le_zero, Set.ncard_eq_zero] at hTB
  exact hTB.subset ⟨hT, hv⟩

theorem Missed.le_self (B' : Set K) : Missed U V Δ d B D ≤ Missed U V Δ d B' (d * Δ) :=
  Missed.le_of_forall fun T hT _ _ hf => Missed.mem_of_poly hT ((Set.ncard_inter_le_ncard_left T B').trans hT) hf

omit [Finite K] in
theorem Missed.mul_mem {f g : Ω → F2} (hf : f ∈ Missed U V Δ d ∅ 0) (hg : g ∈ Missed U V Δ d' ∅ 0) :
    f * g ∈ Missed U V Δ (d + d') ∅ 0 := by
  obtain ⟨s, p, hp, rfl⟩ := Missed.exists_parts hf
  obtain ⟨s', p', hp', rfl⟩ := Missed.exists_parts hg
  rw [Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun T hT => Submodule.sum_mem _ fun T' hT' => ?_
  refine Missed.mem_of_poly (T := T ∪ T') ((Set.ncard_union_le T T').trans ?_) (by simp) (Poly.mul_mem
    (Poly.mono le_rfl (inf_le_inf_left V (biInf_mono fun v hv h => hv (.inl h))) (hp T hT).2.2)
    (Poly.mono le_rfl (inf_le_inf_left V (biInf_mono fun v hv h => hv (.inr h))) (hp' T' hT').2.2))
  rw [add_mul]
  exact add_le_add (hp T hT).1 (hp' T' hT').1

omit [Finite K] in
theorem Shared.le_missed (hU : ∀ v, U v ≤ V) (hΔ : Δ < Nat.card K) : Shared Δ U ≤ Missed U V Δ 1 ∅ 0 := by
  refine Submodule.span_le.2 fun g hg => ?_
  obtain ⟨v, hv⟩ := exists_notMem_of_ncard_lt (lt_of_le_of_lt hg hΔ)
  refine Missed.mem_of_poly (T := {v | g ∉ U v}) (by rwa [one_mul]) (by simp) (Poly.le_poly le_rfl _ ?_)
  simpa using hU v (not_not.1 hv)

/-- Given disjoint subsets of `B`, at most one of them contains more than half of the allowed number of players
missing a monomial. -/
theorem Missed.exists_halving [Fintype ι] (C : ι → Set K) (hC : Pairwise fun k k' => Disjoint (C k) (C k'))
    (hCB : ∀ k, C k ⊆ B) {f : Ω → F2} (hf : f ∈ Missed U V Δ d B D) :
    ∃ z : ι → Ω → F2, (∀ k, z k ∈ Missed U V Δ d ∅ 0) ∧
      (∀ k k', k ≠ k' → z k' ∈ Missed U V Δ d (C k) (D / 2)) ∧
      ∀ k, f + ∑ k', z k' ∈ Missed U V Δ d (C k) (D / 2) := by
  classical
  obtain ⟨s, p, hp, rfl⟩ := Missed.exists_parts hf
  have huniq (T) (hT : T ∈ s) {k k' : ι} (hk : D / 2 < (T ∩ C k).ncard) (hk' : D / 2 < (T ∩ C k').ncard) :
      k = k' := by
    by_contra hne
    have h₁ := Set.ncard_union_eq (s := T ∩ C k) (t := T ∩ C k')
      ((hC hne).mono Set.inter_subset_right Set.inter_subset_right)
    have h₂ : (T ∩ C k ∪ T ∩ C k').ncard ≤ (T ∩ B).ncard := Set.ncard_le_ncard
      (Set.union_subset (Set.inter_subset_inter_right T (hCB k)) (Set.inter_subset_inter_right T (hCB k')))
    have h₃ := (hp T hT).2.1
    omega
  refine ⟨fun k => ∑ T ∈ s, if D / 2 < (T ∩ C k).ncard then p T else 0, fun k => ?_, fun k k' hne => ?_, fun k => ?_⟩
  · refine Submodule.sum_mem _ fun T hT => ?_
    split_ifs
    · exact Missed.mem_of_poly (hp T hT).1 (by simp) (hp T hT).2.2
    · exact Submodule.zero_mem _
  · refine Submodule.sum_mem _ fun T hT => ?_
    split_ifs with h
    · exact Missed.mem_of_poly (hp T hT).1 (not_lt.1 fun h' => hne (huniq T hT h' h)) (hp T hT).2.2
    · exact Submodule.zero_mem _
  · rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun T hT => ?_
    by_cases h : ∃ k', D / 2 < (T ∩ C k').ncard
    · obtain ⟨k', hk'⟩ := h
      rw [Finset.sum_eq_single k' (fun k'' _ hne => ite_eq_right fun h => hne (huniq T hT h hk')) (by simp),
        ite_eq_left hk']
      exact ZModModule.add_self (p T) ▸ Submodule.zero_mem _
    · rw [Finset.sum_eq_zero fun k' _ => ite_eq_right fun h' => h ⟨k', h'⟩, add_zero]
      exact Missed.mem_of_poly (hp T hT).1 (not_lt.1 fun h' => h ⟨k, h'⟩) (hp T hT).2.2

/-- For any team and any at most `a` other teams, some linear combination of the columns of `c` is 1 at the team
and 0 at the others. -/
def Separating {X : Type} [Fintype X] (a : ℕ) (c : J → X → F2) : Prop :=
  ∀ (j : J) (S : Finset J), S.card ≤ a → j ∉ S →
    ∃ χ : X → F2, ∑ x, c j x * χ x = 1 ∧ ∀ j' ∈ S, ∑ x, c j' x * χ x = 0

theorem Separating.mono {X : Type} [Fintype X] {a a' : ℕ} {c : J → X → F2} (h : Separating a c) (ha : a' ≤ a) :
    Separating a' c := fun j S hS => h j S (hS.trans ha)

/-- The products of `a` literals in the bits of the number of a team. -/
def literals {b : ℕ} (a : ℕ) (e : J → Fin b → F2) (j : J) (x : Fin a → Fin (b + 1)) : F2 :=
  ∏ i, (Fin.cons 1 (e j) : Fin (b + 1) → F2) (x i)

/-- One team is separated from any `a` others by the products of at most `a` literals in the bits of the team
number. -/
theorem separating_literals {b : ℕ} (a : ℕ) {e : J → Fin b → F2} (he : Function.Injective e) :
    Separating a (literals a e) := by
  classical
  -- `lit j` consists of `1` followed by the bits of `j`; a single literal separates `j` from `j'`
  let lit (j : J) : Fin (b + 1) → F2 := Fin.cons 1 (e j)
  have hlit (j j' : J) : ∃ y : Fin (b + 1) → F2, ∑ o, lit j o * y o = 1 ∧ (j' ≠ j → ∑ o, lit j' o * y o = 0) := by
    by_cases h : j' = j
    · exact ⟨Fin.cons 1 0, by simp [lit, Fin.sum_univ_succ], fun h' => absurd h h'⟩
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 (he.ne h)
      have h₁ : ∀ x : F2, x + 1 + x = 1 := by decide
      have h₂ : ∀ x y : F2, y ≠ x → x + 1 + y = 0 := by decide
      refine ⟨Fin.cons (e j p + 1) (Pi.single p 1), ?_, fun _ => ?_⟩
      · simpa [lit, Fin.sum_univ_succ, Pi.single_apply] using h₁ _
      · simpa [lit, Fin.sum_univ_succ, Pi.single_apply] using h₂ _ _ hp
  choose y hy hy' using hlit
  intro j S hS hj
  obtain ⟨f⟩ : Nonempty (S ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let r : Fin a → J := Function.extend f Subtype.val fun _ => j
  have hsum (j' : J) : ∑ x : Fin a → Fin (b + 1), literals a e j' x * ∏ i, y j (r i) (x i) =
      ∏ i, ∑ o, lit j' o * y j (r i) o := by
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib, literals, lit]
  refine ⟨fun x => ∏ i, y j (r i) (x i), ?_, fun j' hj' => ?_⟩
  · rw [hsum]
    exact Finset.prod_eq_one fun i _ => hy j _
  · rw [hsum]
    refine Finset.prod_eq_zero (Finset.mem_univ (f ⟨j', hj'⟩)) ?_
    have hr : r (f ⟨j', hj'⟩) = j' := f.injective.extend_apply _ _ _
    rw [hr]
    exact hy' j j' fun h => hj (h ▸ hj')

/-- The number of pairwise disjoint teams that a set of players meets is at most the size of the set. -/
theorem ncard_teams_le (team : J → Set K) (hteam : Pairwise fun j j' => Disjoint (team j) (team j')) [Finite J]
    (T : Set K) : {j | (T ∩ team j).Nonempty}.ncard ≤ T.ncard := by
  have hsub : {j | (T ∩ team j).Nonempty} ⊆ ⋃ v ∈ T, {j | v ∈ team j} := by
    rintro j ⟨v, hv, hj⟩
    simpa using ⟨v, hv, hj⟩
  refine (Set.ncard_le_ncard hsub).trans ((ncard_biUnion_le_mul T.toFinite fun v _ => ?_).trans_eq (mul_one _))
  refine (Set.ncard_le_one (Set.toFinite _)).2 fun j hj j' hj' => ?_
  by_contra hne
  exact Set.disjoint_left.1 (hteam hne) hj hj'

/-- Dealing: there is one common word such that each `Z j` is its combination `c j`, up to a part seen by
team `j`. -/
theorem Separating.exists_dealing [Finite J] {X : Type} [Fintype X] {c : J → X → F2} (hc : Separating (d * Δ) c)
    (team : J → Set K) (hteam : Pairwise fun j j' => Disjoint (team j) (team j'))
    (Z : J → Ω → F2) (hZ : ∀ j, Z j ∈ Missed U V Δ d ∅ 0) :
    ∃ ψ : X → Ω → F2, (∀ x, ψ x ∈ Missed U V Δ d ∅ 0) ∧
      ∀ j, Z j + ∑ x, c j x • ψ x ∈ Missed U V Δ d (team j) 0 := by
  classical
  have := Fintype.ofFinite J
  choose s p hp hsum using fun j => Missed.exists_parts (hZ j)
  -- `χ j T` gives `1` at `j` and `0` at each other team meeting `T`
  have hχ (j : J) (T : Set K) : ∃ χ : X → F2, T ∈ s j →
      ∑ x, c j x * χ x = 1 ∧ ∀ j' ≠ j, (T ∩ team j').Nonempty → ∑ x, c j' x * χ x = 0 := by
    by_cases hT : T ∈ s j
    · obtain ⟨χ, h₁, h₂⟩ := hc j (({j' | (T ∩ team j').Nonempty} : Finset J).erase j) (by
        refine (Finset.card_erase_le).trans (le_trans ?_ ((ncard_teams_le team hteam T).trans (hp j T hT).1))
        rw [← Set.ncard_coe_finset]
        simp) (Finset.notMem_erase _ _)
      exact ⟨χ, fun _ => ⟨h₁, fun j' hne h => h₂ j' (by simp [hne, h])⟩⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose χ hχ using hχ
  let ψ (x) : Ω → F2 := ∑ j, ∑ T ∈ s j, χ j T x • p j T
  refine ⟨ψ, fun x => ?_, fun j => ?_⟩
  · exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _
      (Missed.mem_of_poly (hp j T hT).1 (by simp) (hp j T hT).2.2)
  · have h₁ : Z j = ∑ j', ∑ T ∈ s j', (if j' = j then (1 : F2) else 0) • p j' T := by
      rw [Finset.sum_eq_single j (by simp +contextual) (by simp), hsum j]
      simp
    have h₂ : ∑ x, c j x • ψ x = ∑ j', ∑ T ∈ s j', (∑ x, c j x * χ j' T x) • p j' T := by
      simp only [ψ, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j' _ => Finset.sum_comm
    rw [h₁, h₂, ← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun j' _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun T hT => ?_
    rw [← add_smul]
    by_cases hj : j' = j
    · subst hj
      rw [ite_eq_left rfl, (hχ j' T hT).1, ZModModule.add_self, zero_smul]
      exact Submodule.zero_mem _
    · by_cases hmeet : (T ∩ team j).Nonempty
      · rw [ite_eq_right hj, (hχ j' T hT).2 j (Ne.symm hj) hmeet, add_zero, zero_smul]
        exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Missed.mem_of_poly (hp j' T hT).1 ?_ (hp j' T hT).2.2)
        simp [Set.not_nonempty_iff_eq_empty.1 hmeet]

end Pke.NormalForm
