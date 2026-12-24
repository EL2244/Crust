import ThreeXors.Pads.TwoPartDecomposition.DecodingFromTiles
import ThreeXors.Pads.TwoPartDecomposition.LiftingLinearForms
import ThreeXors.Pads.TwoPartDecomposition.ParityCheckMatrices

/-! # Exposing maps for long strings

A form of Lemma 17.10 (`longSt`). One short exposing map, applied to the sample sets of Lemma 17.9, lowers the degree of
long monomials in long strings by a constant fraction. -/

noncomputable section
namespace Pke.Halving
open Finset Pke.NormalForm Pke.LookupMatrices Pke.Halving.Long Classical

/-- Most sample sets receive their share of the monomial in `u`, in disjoint pieces of degree `γ`. A nonzero string that
passes the parity check is dense, so it meets most sample sets, and random linear forms on them give a good code. Then
`decode` applies. -/
theorem longSt (Ti : Halving.SampleSetsExist) : LongExposingMaps := by
  refine ⟨320, by omega, fun l γ W M P P' L₀ _ _ _ B₀ mask hγ hl hg hP hP' hW hM hM' I J L _ _ _ hI hJ hL => ?_⟩
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The map applies B₀ to N = 128 l W pairs of sample sets.
  obtain ⟨oI, spI⟩ := exists_sample_sets Ti P I (l := l) (W := W) (by omega) hP (by omega) hI
  obtain ⟨oJ, spJ⟩ := exists_sample_sets Ti P' J (l := l) (W := W) (by omega) hP' (by omega) hJ
  have m4 : 4 ^ l = 2 ^ l * 2 ^ l := mul_pow 2 2 l
  have check_short : (M / 2 ^ l + 1) * (l + 2) + 1 ≤ 320 * l * (M / 2 ^ l + 1) := by
    have : (M / 2 ^ l + 1) * (l + 3) ≤ (M / 2 ^ l + 1) * (320 * l) := Nat.mul_le_mul_left _ (by omega)
    have e : (M / 2 ^ l + 1) * (l + 3) = (M / 2 ^ l + 1) * (l + 2) + (M / 2 ^ l + 1) := Nat.mul_succ _ _
    rw [mul_comm _ (M / 2 ^ l + 1)]
    exact le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) (e.ge.trans this)
  have low (s : ℕ) (hs : M ≤ 2 ^ l * s) : 2 * (128 * l * W) * γ ≤ s := by
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ (hM'.trans hs)) (Nat.two_pow_pos l)
    calc _ = 2 ^ l * (256 * (l * γ)) * W := by ring
      _ ≤ 2 ^ l * 2 ^ l * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans (by rw [mul_assoc]; omega) hg))
      _ ≤ _ := Nat.mul_le_mul_right _ (m4.ge.trans hP')
  have many_sets : 32 * W ≤ 128 * l * W := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨f⟩ : Nonempty (Fin (128 * l * W) × L₀ ↪ L) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hL)
  generalize 128 * l * W = N at *
  -- A nonzero string that passes the parity check H is dense.
  have θ : M ≤ 2 ^ l * (M / 2 ^ l + 1) := (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)).le
  obtain ⟨H, hH⟩ := checkSt I l (M / 2 ^ l + 1) ((hI.trans hM).trans θ)
  refine ⟨onTiles B₀ oI oJ (inv f), fun T S T0 hT hS => ?_⟩
  -- Each sample set tries to take a γ new points of S. At least half of S is never taken, so by Lemma 17.9 the set A of
  -- those that succeed misses at most an eighth of them.
  obtain ⟨a, ha⟩ : ∃ a, a = #S / (2 * N * γ) := ⟨_, rfl⟩
  obtain ⟨at_most_half, at_least_quarter⟩ := nums (Nat.mul_pos (by omega) hγ) ha (low _ hS)
  obtain ⟨A, U, -, hU, dis, rest⟩ := greedy (fun i => imO (oJ i)) S (a * γ) univ
  have AN : #A ≤ N := (card_le_univ A).trans_eq (Fintype.card_fin N)
  have cU : #(A.biUnion U) = #A * (a * γ) := by
    rw [card_biUnion dis, sum_congr rfl fun i hi => (hU i hi).2, sum_const, smul_eq_mul]
  have US : A.biUnion U ⊆ S := biUnion_subset.2 fun i hi => (hU i hi).1.trans inter_subset_right
  have cZ := card_sdiff_add_card_eq_card US
  have used : #A * (a * γ) ≤ N * (a * γ) := Nat.mul_le_mul_right _ AN
  have few_fail : 8 * #Aᶜ ≤ N := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩))
      (spJ (S \ A.biUnion U)
        ((hM'.trans hS).trans (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))))
    have r := Nat.mul_lt_mul_of_pos_right (rest i (mem_univ _) (mem_compl.1 hi)) (show 0 < 32 * W by omega)
    have : a * γ * (32 * W) ≤ N * (a * γ) := by rw [mul_comm N]; exact Nat.mul_le_mul_left _ many_sets
    exact lt_of_lt_of_le r (this.trans (by omega))
  have cA := card_add_card_compl A
  rw [Fintype.card_fin] at cA
  -- So the #A * a pieces cover a fifth of S, and there are many more of them than points in T.
  have μ : Fintype.card (A × Fin a) = #A * a := by simp
  have m7 : 7 * (N * a) ≤ 8 * (#A * a) := by rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have covers_fifth : #S ≤ 5 * (γ * (#A * a)) := by
    have := Nat.mul_le_mul_left γ m7
    rw [mul_left_comm, mul_left_comm γ 8] at this
    omega
  have many_pieces : 64 * #T ≤ #A * a := by
    refine Nat.le_of_mul_le_mul_left (c := γ) ?_ hγ
    rw [mul_assoc] at hT
    rw [mul_left_comm]; omega
  -- Cut the share of each sample set into its pieces Q.
  choose Q₀ cQ mQ using fun i : A => lift (oJ i) (U i) ((hU i i.2).1.trans inter_subset_left)
  choose Q R₀ hQ hR mon using fun i : A => exists_monom_eq_prod (Fin a) (s := γ) (S := Q₀ i)
    (by rw [cQ, (hU i i.2).2, Fintype.card_fin])
  have R0 (i) : R₀ i = ∅ := card_eq_zero.1 (by have := hR i; rw [cQ, (hU i i.2).2, Fintype.card_fin] at this; omega)
  -- Choose a linear form for each piece. A dense string on T meets all but an eighth of the sample sets, so it gets a
  -- heavy codeword.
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
        refine le_trans
          (Nat.mul_le_mul_left _ (card_le_card_of_injOn Subtype.val (fun i hi => ?_) fun _ _ _ _ q => Subtype.ext q))
          few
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
  -- Decode up to #A * a / 64 errors.
  obtain ⟨V, V0, hV⟩ :=
    decode (e := #A * a / 64) (s := #S) mask hγ oI oJ (onTiles B₀ oI oJ (inv f)) (fun i l => f (i, l))
    (fun t u i l => by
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
  -- The degree that is lost is at least a fraction 1 / (320 γ) of #S.
  refine ⟨V, fun E hE => V0 E (by omega),
    fun t w => (hV t w).mono (le_shrink (k := #A * a / 64 + 1) (Nat.mul_pos (by omega) hγ) ?_ ?_)⟩
  · have : #A * a ≤ #A * a * γ := Nat.le_mul_of_pos_right _ hγ
    rw [mul_assoc] at this; omega
  · have a1 : γ * (#A * a) ≤ γ * (64 * (#A * a / 64 + 1)) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_left_comm γ 64] at a1
    rw [mul_assoc]; omega

end Pke.Halving
