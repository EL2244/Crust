import EquivalenceEncryption.Rigidity.Modules.SpecialVectors
import EquivalenceEncryption.Rigidity.SmallMatrices.AddingARow

/-! # A conjugacy class has few matrices with entries in a given set (Lemma 10.4)

The matrix is built one row and column at a time. Raising an entry of the Weyr characteristic from `a` to `a + 1` costs `a` of the
free entries of the new row, and one more if it is the entry of a chosen eigenspace. These savings add up. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {n s : ℕ} {S : Finset F} {σ : F → F} {π : F[X]}

/-! ## Points of a subspace -/

/-- Some `dim W` coordinates determine a point of `W`. -/
theorem exists_determining_coordinates (W : Submodule F (Fin n → F)) :
    ∃ I : Finset (Fin n), #I ≤ finrank F W ∧ ∀ v ∈ W, (∀ j ∈ I, v j = 0) → v = 0 := by
  induction h : finrank F W using Nat.strong_induction_on generalizing W with
  | _ w ih =>
  by_cases zero : ∀ j, W ≤ LinearMap.ker (LinearMap.proj j)
  · exact ⟨∅, Nat.zero_le _, fun v hv _ => funext fun j => zero j hv⟩
  obtain ⟨j, hj⟩ := not_forall.1 zero
  have smaller := (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 hj)).trans_eq h
  obtain ⟨I, card, determines⟩ := ih _ smaller _ rfl
  exact ⟨insert j I, (card_insert_le j I).trans (card.trans_lt smaller), fun v hv all =>
    determines v ⟨hv, all j (mem_insert_self j I)⟩ fun i hi => all i (mem_insert_of_mem hi)⟩

/-- So a subspace of dimension `w` has at most `s ^ w` points with all coordinates in `S`. -/
theorem card_le_pow_finrank (hS : #S ≤ s) (pos : 0 < s) (W : Submodule F (Fin n → F)) (T : Finset (Fin n → F))
    (hT : ∀ v ∈ T, v ∈ W ∧ ∀ j, v j ∈ S) : #T ≤ s ^ finrank F W := by
  obtain ⟨I, card, determines⟩ := exists_determining_coordinates W
  calc #T ≤ #(Fintype.piFinset fun _ : I => S) :=
        card_le_card_of_injOn (fun v j => v j) (fun v hv => Fintype.mem_piFinset.2 fun j => (hT v hv).2 j) fun u hu v hv same =>
          sub_eq_zero.1 (determines _ (W.sub_mem (hT u hu).1 (hT v hv).1) fun j hj => sub_eq_zero.2 (congrFun same ⟨j, hj⟩))
    _ = #S ^ #I := by simp
    _ ≤ s ^ finrank F W := (Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right pos card)

/-! ## One step -/

/-- The set `𝓜(S, σ)`: the entries on and below the diagonal lie in `S`, and `σ` turns them into those above it. -/
structure Mirrored (S : Finset F) (σ : F → F) (N : Matrix (Fin n) (Fin n) F) : Prop where
  mem : ∀ i j, j ≤ i → N i j ∈ S
  mirror : ∀ i j, j < i → N j i = σ (N i j)

omit [Field F] in
theorem Mirrored.corner {N : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (h : Mirrored S σ N) : Mirrored S σ (corner N) :=
  ⟨fun _ _ le => h.mem _ _ le, fun _ _ lt => h.mirror _ _ lt⟩

/-- The corner and the last row determine all but the last diagonal entry. -/
theorem Mirrored.agree {N N' : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (h : Mirrored S σ N) (h' : Mirrored S σ N')
    (corners : Rigidity.corner N = Rigidity.corner N') (rows : lastRow N = lastRow N') (i j : Fin (n + 1))
    (off : i ≠ Fin.last n ∨ j ≠ Fin.last n) : N i j = N' i j := by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp at off
  · exact congrFun rows _
  · rw [h.mirror _ _ (Fin.castSucc_lt_last _), h'.mirror _ _ (Fin.castSucc_lt_last _)]
    exact congrArg σ (congrFun rows _)
  · exact congrFun₂ corners _ _

/-- The number of entries that are fixed by raising the entry of `μ` at `ν` from `a` to `a + 1`. -/
def stepSaving (π : F[X]) (ν : Index F) (a : ℕ) : ℕ := a + if ν = (π, 0, 0) then 1 else 0

/-- The number that are fixed by raising it from 0 to `a`. -/
def saving (π : F[X]) (ν : Index F) (a : ℕ) : ℕ := ∑ b ∈ range a, stepSaving π ν b

theorem two_mul_saving (π : F[X]) (ν : Index F) (a : ℕ) :
    2 * saving π ν a + a = a * a + 2 * if ν = (π, 0, 0) then a else 0 := by
  induction a with
  | zero => simp [saving]
  | succ a ih =>
    rw [saving, sum_range_succ, ← saving, stepSaving]
    split_ifs at ih ⊢ <;> linarith

/-- **Steps 3 and 4.** The number of ways to extend `M` so that the entries at `J` rise. -/
theorem card_extensions_le (hS : #S ≤ s) (pos : 0 < s) (hπ : MonicIrreducible π) (M : Matrix (Fin n) (Fin n) F)
    (J : Finset (Index F)) (T : Finset (Matrix (Fin (n + 1)) (Fin (n + 1)) F)) (mirrored : ∀ N ∈ T, Mirrored S σ N)
    (extend : ∀ N ∈ T, corner N = M) (rises : ∀ N ∈ T, ∀ ν ∈ J, weyrOf (corner N) ν < weyrOf N ν) :
    #T * s ^ ∑ ν ∈ J, stepSaving π ν (weyrOf M ν) ≤ s ^ (n + 1) := by
  obtain ⟨W, codimension, contains⟩ := exists_subspace_of_disjoint M.vecMulLinear J
  have rows : #(T.image lastRow) ≤ s ^ finrank F W := by
    refine card_le_pow_finrank hS pos W _ (forall_mem_image.2 fun N hN => ⟨?_, fun j => (mirrored N hN).mem _ _ (Fin.le_last _)⟩)
    exact contains _ (disjoint_right.2 fun ν hν => extend N hN ▸ (of_weyrOf_rises N (rises N hN ν hν)).2.1)
  have diagonals (v : Fin n → F) : #{N ∈ T | lastRow N = v} ≤ s ^ if (π, 0, 0) ∈ J then 0 else 1 := by
    have agree {N N'} (hN : N ∈ T ∧ lastRow N = v) (hN' : N' ∈ T ∧ lastRow N' = v) :=
      (mirrored N hN.1).agree (mirrored N' hN'.1) ((extend N hN.1).trans (extend N' hN'.1).symm) (hN.2.trans hN'.2.symm)
    split_ifs with grows
    · refine card_le_one.2 fun N hN N' hN' => ?_
      rw [mem_filter] at hN hN'
      exact eq_of_eigenspace_grows hπ (agree hN hN') (rises N hN.1 _ grows) (rises N' hN'.1 _ grows)
    · refine (card_le_card_of_injOn (t := S) (fun N => N (Fin.last n) (Fin.last n))
        (fun N hN => (mirrored N (mem_filter.1 hN).1).mem _ _ le_rfl) fun N hN N' hN' same => ?_).trans (by rwa [pow_one])
      ext i j
      by_cases h : i = Fin.last n ∧ j = Fin.last n
      exacts [by rw [h.1, h.2]; exact same, agree (mem_filter.1 hN) (mem_filter.1 hN') i j (not_and_or.1 h)]
  have count := (card_le_mul_card_image T _ fun v _ => diagonals v).trans (Nat.mul_le_mul_left _ rows)
  refine (Nat.mul_le_mul_right _ count).trans ?_
  rw [← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right pos ?_
  rw [finrank_fin_fun] at codimension
  simp only [stepSaving, weyrOf, sum_add_distrib, sum_ite_eq']
  split_ifs <;> omega

/-! ## All steps -/

/-- The count of the matrices whose Weyr characteristic is at least `μ` on `Z`. The binomial coefficients count the choices of the
steps at which each entry rises, and `C(n + 1, 2)` is the number of free entries. -/
theorem card_weyrOf_ge_le (hS : #S ≤ s) (pos : 0 < s) (hπ : MonicIrreducible π) (Z : Finset (Index F)) (μ : Index F → ℕ)
    (T : Finset (Matrix (Fin n) (Fin n) F)) (mirrored : ∀ N ∈ T, Mirrored S σ N) (large : ∀ N ∈ T, ∀ ν ∈ Z, μ ν ≤ weyrOf N ν) :
    #T * s ^ ∑ ν ∈ Z, saving π ν (μ ν) ≤ (∏ ν ∈ Z, n.choose (μ ν)) * s ^ (n + 1).choose 2 := by
  induction n generalizing μ with
  | zero =>
    obtain rfl | ⟨N, hN⟩ := T.eq_empty_or_nonempty
    · simp
    have zero (ν) (hν : ν ∈ Z) : μ ν = 0 := by
      linarith [large N hN ν hν, weyr_add_minRank_le N.vecMulLinear ν, finrank_fin_fun F (n := 0)]
    rw [sum_eq_zero fun ν hν => by rw [zero ν hν]; rfl, prod_eq_one fun ν hν => by rw [zero ν hν]; rfl]
    simpa using card_le_one.2 fun (N : Matrix (Fin 0) (Fin 0) F) (_ : N ∈ T) N' _ => Matrix.ext fun i => i.elim0
  | succ n ih =>
    -- Sort the matrices by the set `J` of the entries that reach `μ` only at the last step, and expand by Pascal's rule.
    let late (N : Matrix (Fin (n + 1)) (Fin (n + 1)) F) := {ν ∈ Z | weyrOf (corner N) ν < μ ν}
    have pascal (a : ℕ) : (n + 1).choose a = (if a = 0 then 0 else n.choose (a - 1)) + n.choose a := by
      cases a <;> simp [Nat.choose_succ_succ]
    rw [card_eq_sum_card_fiberwise (f := late) (t := Z.powerset) fun N _ => mem_powerset.2 (filter_subset _ _),
      prod_congr rfl fun ν _ => pascal (μ ν), prod_add, sum_mul, sum_mul]
    refine sum_le_sum fun J hJ => ?_
    rw [mem_powerset] at hJ
    generalize hU : {N ∈ T | late N = J} = U
    have mem {N} (h : N ∈ U) : N ∈ T ∧ late N = J := mem_filter.1 (hU ▸ h)
    obtain rfl | ⟨N₀, hN₀⟩ := U.eq_empty_or_nonempty
    · simp
    have rises {N} (hN : N ∈ U) {ν} (hν : ν ∈ J) : weyrOf (corner N) ν < weyrOf N ν ∧ μ ν = weyrOf (corner N) ν + 1 := by
      have below := (mem_filter.1 ((mem hN).2 ▸ hν : ν ∈ late N)).2
      have above := large N (mem hN).1 ν (hJ hν)
      have := (of_weyrOf_rises N (below.trans_le above)).1
      omega
    have corners := ih (fun ν => if ν ∈ J then μ ν - 1 else μ ν) (U.image corner)
      (forall_mem_image.2 fun N hN => (mirrored N (mem hN).1).corner) <| forall_mem_image.2 fun N hN ν hν => by
        split_ifs with h
        · rw [(rises hN h).2, Nat.add_sub_cancel]
        · exact not_lt.1 fun lt => h ((mem hN).2 ▸ mem_filter.2 ⟨hν, lt⟩)
    have extensions : #U * s ^ ∑ ν ∈ J, stepSaving π ν (μ ν - 1) ≤ #(U.image corner) * s ^ (n + 1) := by
      rw [card_eq_sum_card_image corner U, sum_mul]
      refine sum_le_card_nsmul _ _ _ (forall_mem_image.2 fun N hN => ?_)
      rw [sum_congr (s₁ := J) rfl fun ν hν => by rw [(rises hN hν).2, Nat.add_sub_cancel]]
      exact card_extensions_le hS pos hπ _ J _ (fun N' h => mirrored N' (mem (mem_filter.1 h).1).1)
        (fun N' h => (mem_filter.1 h).2) fun N' h ν hν => (rises (mem_filter.1 h).1 hν).1
    have savings : ∑ ν ∈ Z, saving π ν (μ ν) =
        ∑ ν ∈ J, stepSaving π ν (μ ν - 1) + ∑ ν ∈ Z, saving π ν (if ν ∈ J then μ ν - 1 else μ ν) := by
      conv_rhs => lhs; rw [← inter_eq_right.2 hJ, ← sum_ite_mem]
      refine (sum_congr rfl fun ν _ => ?_).trans sum_add_distrib
      split_ifs with h
      · rw [(rises hN₀ h).2, Nat.add_sub_cancel, saving, sum_range_succ, add_comm, saving]
      · rw [zero_add]
    have choices : (∏ ν ∈ J, if μ ν = 0 then 0 else n.choose (μ ν - 1)) * ∏ ν ∈ Z \ J, n.choose (μ ν) =
        ∏ ν ∈ Z, n.choose (if ν ∈ J then μ ν - 1 else μ ν) := by
      rw [← prod_sdiff hJ, mul_comm]
      exact congrArg₂ _ (prod_congr rfl fun ν h => by rw [ite_eq_right (mem_sdiff.1 h).2])
        (prod_congr rfl fun ν h => by rw [ite_eq_left h, ite_eq_right (by have := rises hN₀ h; omega)])
    rw [savings, choices, pow_add, ← mul_assoc, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
    refine (Nat.mul_le_mul_right _ extensions).trans ?_
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ corners).trans_eq (by ring)

/-- **Lemma 10.4.** A conjugacy class contains at most `n ^ (2 r) s ^ (Δ / 2 + r)` elements of `𝓜(S, σ)`. -/
theorem card_class_le (hS : #S ≤ s) (pos : 0 < s) (μ : Index F →₀ ℕ) (T : Finset (Matrix (Fin n) (Fin n) F))
    (hT : ∀ N ∈ T, Mirrored S σ N ∧ weyrOf N = μ) : #T ≤ n ^ (2 * minRank μ) * (s : ℝ) ^ (Δ μ / 2 + minRank μ : ℝ) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.2 pos
  obtain rfl | ⟨N, hN⟩ := T.eq_empty_or_nonempty
  · rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨A, rfl⟩ : ∃ A : (Fin n → F) →ₗ[F] Fin n → F, weyr A = μ := ⟨_, (hT N hN).2⟩
  obtain ⟨π, hπ, largest⟩ := exists_largest_eigenspace A
  obtain ⟨Z, mem, all⟩ : ∃ Z, (π, 0, 0) ∈ Z ∧ (weyr A).support ⊆ Z := ⟨_, mem_insert_self _ _, subset_insert _ _⟩
  have total := sum_weyr all
  have complement := Δ_add_homDim A
  rw [finrank_fin_fun] at largest total complement
  have choices : ∏ ν ∈ Z, n.choose (weyr A ν) ≤ n ^ (2 * minRank (weyr A)) := by
    have others : ∑ ν ∈ Z.erase (π, 0, 0), weyr A ν = minRank (weyr A) := by linarith [add_sum_erase Z (weyr A) mem]
    rw [← mul_prod_erase _ _ mem, Nat.choose_symm_of_eq_add largest.symm, two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.choose_le_pow _ _)
      ((prod_le_prod fun ν _ => Nat.choose_le_pow _ _).trans (by rw [prod_pow_eq_pow_sum, others]))
  have exponent : 2 * (n + 1).choose 2 = Δ (weyr A) + 2 * minRank (weyr A) + 2 * ∑ ν ∈ Z, saving π ν (weyr A ν) := by
    have savings := sum_congr (s₁ := Z) rfl fun ν _ => two_mul_saving π ν (weyr A ν)
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left mem, ← homDim_eq_sum all] at savings
    have entries : (n + 1) * n = (n + 1).choose 2 * 2 := by simpa using Nat.add_one_mul_choose_eq n 1
    linarith
  have count := (card_weyrOf_ge_le hS pos hπ Z (weyr A) T (fun N hN => (hT N hN).1) fun N hN ν _ => by rw [(hT N hN).2]).trans
    (Nat.mul_le_mul_right _ choices)
  generalize ∑ ν ∈ Z, saving π ν (weyr A ν) = saved at exponent count
  have free : (Δ (weyr A) / 2 + minRank (weyr A) : ℝ) = (n + 1).choose 2 - saved := by
    rify at exponent
    linarith
  rw [free, Real.rpow_sub hs, Real.rpow_natCast, Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast count

end EquivalenceEncryption.Rigidity
