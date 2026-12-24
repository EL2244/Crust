import NoAdvice.Pads.Tilings
import ThreeXors.Pads.TwoPartDecomposition.MapsForLongStrings

/-! # The bilinear map on long strings

Three XORs states that a suitable bilinear map exists. Here is the same argument for the map that an algorithm computes:
a map of constant size, applied to any tiles that meet the dense sets. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Pke.Halving Pke.Halving.Long Pke.NormalForm Pke.LookupMatrices Finset

open Classical in
/-- A masking map of constant size, applied to tiles that spread, is a masking map on long strings. -/
theorem fMask_onTiles {l γ W M N : ℕ} {P P' L₀ I J L : Type} [Fintype P] [Fintype P'] [Fintype L₀] [Fintype I]
    [Fintype J] [Fintype L] {B₀ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L₀ → F2)} (mask : IsMask γ B₀) (hγ : 1 ≤ γ)
    (hl : 320 ≤ l) (hg : 320 * l * γ ≤ 2 ^ l) (hP' : 4 ^ l ≤ Fintype.card P') (hW : 320 ≤ W)
    (hM : Fintype.card P * W ≤ M) (hM' : Fintype.card P' * W ≤ M) (hI : Fintype.card I ≤ Fintype.card P * W)
    (hN : 128 * l * W = N) {oI : Fin N → P → Option I} {oJ : Fin N → P' → Option J} (spI : Spreads l W oI)
    (spJ : Spreads l W oJ) (f : Fin N × L₀ ↪ L) :
    FMask (320 * γ) l M (320 * l * (M / 2 ^ l + 1)) (onTiles B₀ oI oJ (inv f)) := by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have m4 : 4 ^ l = 2 ^ l * 2 ^ l := mul_pow 2 2 l
  have rl : (M / 2 ^ l + 1) * (l + 2) + 1 ≤ 320 * l * (M / 2 ^ l + 1) := by
    have : (M / 2 ^ l + 1) * (l + 3) ≤ (M / 2 ^ l + 1) * (320 * l) := Nat.mul_le_mul_left _ (by omega)
    have e : (M / 2 ^ l + 1) * (l + 3) = (M / 2 ^ l + 1) * (l + 2) + (M / 2 ^ l + 1) := Nat.mul_succ _ _
    rw [mul_comm _ (M / 2 ^ l + 1)]
    exact le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) (e.ge.trans this)
  have low (s : ℕ) (hs : M ≤ 2 ^ l * s) : 2 * (128 * l * W) * γ ≤ s := by
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ (hM'.trans hs)) (Nat.two_pow_pos l)
    calc _ = 2 ^ l * (256 * (l * γ)) * W := by ring
      _ ≤ 2 ^ l * 2 ^ l * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans (by rw [mul_assoc]; omega) hg))
      _ ≤ _ := Nat.mul_le_mul_right _ (m4.ge.trans hP')
  have WN : 32 * W ≤ 128 * l * W := Nat.mul_le_mul_right _ (by omega)
  rw [hN] at low WN
  clear hN
  have θ : M ≤ 2 ^ l * (M / 2 ^ l + 1) := (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)).le
  obtain ⟨H, hH⟩ := checkSt I l (M / 2 ^ l + 1) ((hI.trans hM).trans θ)
  intro T S T0 hT hS
  -- Greedily, the tiles in A take disjoint shares U of the set S. These are all but an eighth of the tiles.
  obtain ⟨a, ha⟩ : ∃ a, a = #S / (2 * N * γ) := ⟨_, rfl⟩
  obtain ⟨n1, n3⟩ := nums (Nat.mul_pos (by omega) hγ) ha (low _ hS)
  obtain ⟨A, U, -, hU, dis, rest⟩ := greedy (fun i => imO (oJ i)) S (a * γ) univ
  have AN : #A ≤ N := (card_le_univ A).trans_eq (Fintype.card_fin N)
  have cU : #(A.biUnion U) = #A * (a * γ) := by
    rw [card_biUnion dis, sum_congr rfl fun i hi => (hU i hi).2, sum_const, smul_eq_mul]
  have US : A.biUnion U ⊆ S := biUnion_subset.2 fun i hi => (hU i hi).1.trans inter_subset_right
  have cZ := card_sdiff_add_card_eq_card US
  have used : #A * (a * γ) ≤ N * (a * γ) := Nat.mul_le_mul_right _ AN
  have big : 8 * #Aᶜ ≤ N := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩))
      (spJ (S \ A.biUnion U)
      ((hM'.trans hS).trans (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))))
    have r := Nat.mul_lt_mul_of_pos_right (rest i (mem_univ _) (mem_compl.1 hi)) (show 0 < 32 * W by omega)
    have : a * γ * (32 * W) ≤ N * (a * γ) := by rw [mul_comm N]; exact Nat.mul_le_mul_left _ WN
    exact lt_of_lt_of_le r (this.trans (by omega))
  have cA := card_add_card_compl A
  rw [Fintype.card_fin] at cA
  have μ : Fintype.card (A × Fin a) = #A * a := by simp
  have m7 : 7 * (N * a) ≤ 8 * (#A * a) := by rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have sμ : #S ≤ 5 * (γ * (#A * a)) := by
    have := Nat.mul_le_mul_left γ m7
    rw [mul_left_comm, mul_left_comm γ 8] at this
    omega
  have Tμ : 64 * #T ≤ #A * a := by
    refine Nat.le_of_mul_le_mul_left (c := γ) ?_ hγ
    rw [mul_assoc] at hT
    rw [mul_left_comm]; omega
  -- The monomial of each share is a product of a factors of degree γ.
  choose Q₀ cQ mQ using fun i : A => lift (oJ i) (U i) ((hU i i.2).1.trans inter_subset_left)
  choose Q R₀ hQ hR mon using fun i : A =>
    exists_monom_eq_prod (Fin a) (s := γ) (S := Q₀ i) (by rw [cQ, (hU i i.2).2, Fintype.card_fin])
  have R0 (i) : R₀ i = ∅ := card_eq_zero.1 (by have := hR i; rw [cQ, (hU i i.2).2, Fintype.card_fin] at this; omega)
  -- We choose a linear form for each factor, so that no heavy string on T is missed by too many of them.
  let em (x : T → F2) (i : I) : F2 := if h : i ∈ T then x ⟨i, h⟩ else 0
  obtain ⟨c, hc⟩ := exists_forms ballSt (κ := A × Fin a) (Ω := P → F2) (X := T → F2)
    (fun k x c => ∑ p, c p * pull (oI k.1) (em x) p = 0) (fun x => univ.filter fun k => pull (oI k.1) (em x) ≠ 0)
    (fun x => H (em x) = 0 ∧ em x ≠ 0) (n := #T) (s := #A * a / 32 + 1) (by simp) (by rw [μ]; omega)
    (fun x _ k hk => by convert half_zero (mem_filter.1 hk).2) fun x hx => by
      have heavy : M / 2 ^ l + 1 < #(univ.filter fun i => em x i ≠ 0) :=
        not_le.1 fun le => hx.2 (hH _ hx.1 (by convert le))
      have few := spI (univ.filter fun i => em x i ≠ 0) (hM.trans (θ.trans (Nat.mul_le_mul (pw l.le_succ) heavy.le)))
      have sub : (univ.filter fun k : A × Fin a => ¬pull (oI k.1) (em x) ≠ 0) ⊆
          (univ.filter fun i : A => pull (oI i) (em x) = 0) ×ˢ univ :=
        fun k hk => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, not_not.1 (mem_filter.1 hk).2⟩, mem_univ _⟩
      have c1 := card_le_card sub
      rw [card_product, card_univ, Fintype.card_fin] at c1
      have c2 : 8 * #(univ.filter fun i : A => pull (oI i) (em x) = 0) ≤ N := by
        refine le_trans (Nat.mul_le_mul_left _
          (card_le_card_of_injOn Subtype.val (fun i hi => ?_) fun _ _ _ _ q => Subtype.ext q)) few
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have z : imO (oI i) ∩ (univ.filter fun i => em x i ≠ 0) = ∅ := eq_empty_of_forall_notMem fun j hj => by
          obtain ⟨p, hp⟩ : ∃ p, oI i p = some j := by simpa [imO] using (mem_inter.1 hj).1
          have := congrFun (mem_filter.1 hi).2 p
          rw [pull_apply, hp] at this
          exact (mem_filter.1 (mem_inter.1 hj).2).2 this
        rw [z, card_empty, zero_mul]
        exact lt_of_le_of_lt (Nat.zero_le _) heavy
      have c3 := Nat.mul_le_mul_right a c2
      have c4 := card_filter_add_card_filter_not (s := (univ : Finset (A × Fin a))) fun k => pull (oI k.1) (em x) ≠ 0
      rw [card_univ, μ] at c4
      rw [mul_assoc] at c3
      omega
  -- With these forms the outputs of the tiles are decoded.
  obtain ⟨V, V0, hV⟩ := decode (e := #A * a / 64) (s := #S) mask hγ oI oJ (onTiles B₀ oI oJ (inv f))
    (fun i l => f (i, l)) (fun t u i l => by
      show (inv f (f (i, l))).elim 0 _ = _
      rw [(inv_iff f.injective).2 rfl]; rfl) T S H (fun k : A × Fin a => k.1) (fun k => Q k.1 k.2) (fun k => hQ k.1 k.2)
    (monom (S \ A.biUnion U)) (degLE_monom le_rfl) (fun u => by
      have e1 : monom S u = monom (A.biUnion U) u * monom (S \ A.biUnion U) u := by
        unfold monom; rw [mul_comm, prod_sdiff US]
      have e2 : monom (A.biUnion U) u = ∏ i : A, monom (U i) u := by
        unfold monom; rw [prod_biUnion dis]; exact (prod_coe_sort A fun i => ∏ j ∈ U i, u j).symm
      rw [e1, e2, Fintype.prod_prod_type]
      congr 1
      exact prod_congr rfl fun i _ => by rw [← mQ, mon, R0]; simp [monom])
    (by rw [μ, mul_assoc]; omega) c fun t h0 hne => by
      have e : em (fun i => t i) = res T t := funext fun i => by
        rw [res_apply]; by_cases h : i ∈ T
        · simp only [em, dite_eq_left h, ite_eq_left h]
        · simp only [em, dite_eq_right h, ite_eq_right h]
      have := hc (fun i => t i) (e ▸ ⟨h0, hne⟩)
      simp only [e] at this
      exact lt_of_le_of_lt (by omega) this
  refine ⟨V, fun E hE => V0 E (by omega),
    fun t w => (hV t w).mono (le_shrink (k := #A * a / 64 + 1) (Nat.mul_pos (by omega) hγ) ?_ ?_)⟩
  · have : #A * a ≤ #A * a * γ := Nat.le_mul_of_pos_right _ hγ
    rw [mul_assoc] at this; omega
  · have a1 : γ * (#A * a) ≤ γ * (64 * (#A * a / 64 + 1)) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_left_comm γ 64] at a1
    rw [mul_assoc]; omega

open Unif in
/-- The masking map on long strings is computed from tilings. -/
theorem HasTilings.exists_mask {α : Type} {e : α → Unif.Tree} {p l γ : ℕ} {top W M : α → ℕ} (h : HasTilings e p l top)
    {P P' L₀ : Type} [Fintype P] [Fintype P'] [Fintype L₀] {B₀ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L₀ → F2)}
    (mask : IsMask γ B₀) (sizes : 1 ≤ γ ∧ 320 ≤ l ∧ 320 * l * γ ≤ 2 ^ l)
    (hP : 4 ^ l ≤ Fintype.card P ∧ Fintype.card P ≤ p) (hP' : 4 ^ l ≤ Fintype.card P' ∧ Fintype.card P' ≤ p)
    {I J L : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
    [∀ a, Coded (L a)] [∀ a, Fintype (L a)] (hI : Listed e I) (hJ : Listed e J) (hL : Listed e L) (hW : PTime e W)
    (range : ∀ a, 320 ≤ W a ∧ W a ≤ top a ∧ p * W a ≤ M a) (room : ∀ a, Fintype.card (I a) ≤ Fintype.card P * W a ∧
      Fintype.card (J a) ≤ Fintype.card P' * W a ∧ 128 * l * W a * Fintype.card L₀ ≤ Fintype.card (L a)) :
    ∃ B : ∀ a, (I a → F2) →ₗ[F2] (J a → F2) →ₗ[F2] (L a → F2),
      PTime (ext (ext e fun a => I a → F2) fun q => J q.1 → F2) (fun q => B q.1.1 q.1.2 q.2) ∧
      ∀ a, FMask (320 * γ) l (M a) (320 * l * (M a / 2 ^ l + 1)) (B a) := by
  have : Coded P := .comap _ (Fintype.equivFin P).injective
  have : Coded P' := .comap _ (Fintype.equivFin P').injective
  have : Coded L₀ := .comap _ (Fintype.equivFin L₀).injective
  have wide (a) : 8 ≤ W a ∧ W a ≤ top a := by have := range a; omega
  obtain ⟨oI, hoI, spI⟩ := h.exists_tiles P (by omega) hP.1 hP.2 hI hW wide fun a => (room a).1
  obtain ⟨oJ, hoJ, spJ⟩ := h.exists_tiles P' (by omega) hP'.1 hP'.2 hJ hW wide fun a => (room a).2.1
  obtain ⟨f, hf⟩ :=
    Listed.exists_embedding (ι := fun a => Fin (128 * l * W a) × L₀) (by ptime) hL fun a => by simpa using (room a).2.2
  have := ptime_inv hf hL
  refine ⟨fun a => onTiles B₀ (oI a) (oJ a) (inv (f a)), ?_, fun a =>
    fMask_onTiles mask sizes.1 sizes.2.1 sizes.2.2 hP'.1 (range a).1 ((Nat.mul_le_mul_right _ hP.2).trans (range a).2.2)
      ((Nat.mul_le_mul_right _ hP'.2).trans (range a).2.2) (room a).1 rfl (spI a) (spJ a) (f a)⟩
  suffices ∀ B : (P → F2) → (P' → F2) → L₀ → F2,
    PTime (ext (ext e fun a => I a → F2) fun q => J q.1 → F2) fun q x => (inv (f q.1.1) x).elim 0 fun y =>
      B (fun i => (oI q.1.1 y.1 i).elim 0 q.1.2) (fun j => (oJ q.1.1 y.1 j).elim 0 q.2) y.2 from this fun t u => B₀ t u
  intro B
  ptime

end NoAdvice
