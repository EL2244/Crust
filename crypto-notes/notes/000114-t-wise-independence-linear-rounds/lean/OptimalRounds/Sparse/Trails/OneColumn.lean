import OptimalRounds.Sparse.Trails.MarkovCipher
import OptimalRounds.Sparse.Trails.SBox

/-!
# Differences and masks in one column

On one column, a round applies the S-box to each word and then an MDS matrix. A difference or a mask that passes through
this map has either no active words or more than `a`, counting both sides, and no active one passes with certainty.

The claim on masks needs no transposed matrices. Any `a` of the `2 a` input and output words determine the others, so
they are jointly uniform, and a mask on them has correlation zero.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence

variable {a b : ℕ}

/-- The map has branch number `a + 1`. -/
def HasBranchNumber (ρ : State (Fin a) b → State (Fin a) b) : Prop :=
  ∀ y δ, δ ≠ 0 → a < hammingNorm δ + hammingNorm (ρ y + ρ (y + δ))

/-- The differential branch number gives the linear one. -/
theorem HasBranchNumber.correlation_eq_zero {ρ : State (Fin a) b → State (Fin a) b} (branch : HasBranchNumber ρ)
    {α β : State (Fin a) b} (active : 0 < hammingNorm α + hammingNorm β) (light : hammingNorm α + hammingNorm β ≤ a) :
    correlation ρ α β = 0 := by
  have weight_both (x y : State (Fin a) b) : hammingNorm (Sum.elim x y) = hammingNorm x + hammingNorm y := by
    simp only [hammingNorm, card_filter, Fintype.sum_sum_type]
    rfl
  rw [← weight_both] at active light
  -- Choose `a` of the `2 a` words, the active ones among them.
  obtain ⟨T, covers, size⟩ := exists_superset_card_eq light (by simp)
  let chosen (y : State (Fin a) b) : State T b := fun i => Sum.elim y (ρ y) i
  have determines : Injective chosen := fun y y' same => by
    by_contra differ
    have many := branch y (y + y') (state_add_eq_zero.not.2 differ)
    rw [← add_assoc, ZModModule.add_self, zero_add, ← weight_both] at many
    refine many.not_ge ((card_le_card (t := Tᶜ) fun i hi => mem_compl.2 fun inside => ?_).trans ?_)
    · have agree : Sum.elim y (ρ y) i = Sum.elim y' (ρ y') i := congrFun same ⟨i, inside⟩
      refine (mem_filter.1 hi).2 ?_
      obtain j | j := i <;> simp only [Sum.elim_inl, Sum.elim_inr] at agree <;> simp [agree, ZModModule.add_self]
    · simp [card_compl, size]
  have uniform : law chosen = unif (State T b) :=
    law_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨determines, by simp [size]⟩)
  have on_chosen (y) : character α y * character β (ρ y) = character (fun i : T => Sum.elim α β i) (chosen y) := by
    rw [character, character, character, ← bitSign_add, sum_coe_sort T fun i => Sum.elim α β i ⬝ᵥ Sum.elim y (ρ y) i,
      sum_subset (subset_univ T), Fintype.sum_sum_type]
    · rfl
    · intro i _ outside
      rw [of_not_not fun nonzero => outside (covers (mem_filter.2 ⟨mem_univ i, nonzero⟩)), zero_dotProduct]
  obtain ⟨i, hi⟩ := card_pos.1 active
  simp only [correlation, on_chosen]
  rw [ex_unif_comp uniform, ex_character, ite_eq_right fun zero => (mem_filter.1 hi).2 (congrFun zero ⟨i, covers hi⟩)]

variable {S : Perm (Word b)} {M : State (Fin a) b ≃+ State (Fin a) b}

/-- The S-boxes and the matrix of one column. -/
def columnMap (S : Perm (Word b)) (M : State (Fin a) b ≃+ State (Fin a) b) (y : State (Fin a) b) : State (Fin a) b :=
  M fun j => S (y j)

theorem lt_hammingNorm_add_of_mds (mds : IsMDS M) {v : State (Fin a) b} (nonzero : v ≠ 0) :
    a < hammingNorm v + hammingNorm (M v) := by
  contrapose! nonzero
  have total : #{i | M v i = 0} + hammingNorm (M v) = a := by
    simpa [hammingNorm] using card_filter_add_card_filter_not (s := univ) fun i => M v i = 0
  obtain ⟨rows, zero, size⟩ := exists_subset_card_eq (by omega : hammingNorm v ≤ #{i | M v i = 0})
  exact mds rows {j | v j ≠ 0} size v (by simp) fun i hi => (mem_filter.1 (zero hi)).2

theorem hasBranchNumber_columnMap (mds : IsMDS M) : HasBranchNumber (columnMap S M) := fun y δ nonzero => by
  -- The S-boxes keep the set of active words.
  have same : hammingNorm ((fun j => S (y j)) + fun j => S ((y + δ) j)) = hammingNorm δ := by
    refine congrArg card (filter_congr fun j _ => not_congr ?_)
    rw [Pi.add_apply, ← left_eq_add (a := y j) (b := δ j), ← ZModModule.add_self (S ((y + δ) j)), add_left_inj]
    exact S.injective.eq_iff
  rw [columnMap, columnMap, ← map_add, ← same]
  exact lt_hammingNorm_add_of_mds mds (by rwa [Ne, ← hammingNorm_eq_zero, same, hammingNorm_eq_zero])

/-- An event that fails for one value of a column has at most this probability. -/
def passBound (a b : ℕ) : ℝ := 1 - 1 / Fintype.card (State (Fin a) b)

theorem passBound_lt_one : passBound a b < 1 := sub_lt_self _ (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos))

theorem passBound_pos (ha : a ≠ 0) (hb : b ≠ 0) : 0 < passBound a b := by
  have : 1 < Fintype.card (State (Fin a) b) := by simpa using Nat.one_lt_pow ha (Nat.one_lt_two_pow hb)
  rw [passBound, sub_pos, one_div]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)

theorem pr_le_passBound {E : State (Fin a) b → Prop} (fails : ¬∀ y, E y) : (unif _).pr E ≤ passBound a b := by
  obtain ⟨y, hy⟩ := not_forall.1 fails
  have := (unif (State (Fin a) b)).mass_le_pr (E := fun y => ¬E y) hy
  rwa [mass_unif, Law.pr_not, le_sub_comm] at this

/-- What the chains with wide trails need of the transition probabilities `q` of one column. -/
structure ColumnStep (q : State (Fin a) b → State (Fin a) b → ℝ) : Prop where
  nonneg : ∀ v v', 0 ≤ q v v'
  le_one : ∀ v v', q v v' ≤ 1
  uncertain : ∀ v v', v ≠ 0 → q v v' ≤ passBound a b
  branch : ∀ v v', q v v' ≠ 0 → hammingNorm v + hammingNorm v' = 0 ∨ a < hammingNorm v + hammingNorm v'

variable (hb : 2 ≤ b) (generation : Generation S) (mds : IsMDS M)
include hb generation mds

theorem columnStep_difference : ColumnStep fun δ δ' => differenceMatrix (columnMap S M) δ δ' where
  nonneg _ _ := Law.pr_nonneg _ _
  le_one _ _ := Law.pr_le_one _ _
  uncertain δ δ' nonzero := pr_le_passBound fun certain => nonzero <| funext fun j => by
    refine no_linear_structure hb generation (d' := M.symm δ' j) fun w => ?_
    have := certain fun _ => w
    rw [columnMap, columnMap, ← map_add, ← M.eq_symm_apply, state_add_eq_iff] at this
    exact congrFun this j
  branch δ δ' possible := by
    obtain ⟨y, rfl⟩ := Law.exists_of_pr_pos _ ((Law.pr_nonneg _ _).lt_of_ne' possible)
    by_cases zero : δ = 0
    · simp [zero, ZModModule.add_self]
    · exact .inr (hasBranchNumber_columnMap mds y δ zero)

theorem columnStep_potential : ColumnStep fun α β => potentialMatrix (columnMap S M) α β where
  nonneg _ _ := sq_nonneg _
  le_one := correlation_sq_le_one _
  uncertain α β nonzero := by
    let parity (y : State (Fin a) b) : ZMod 2 := ∑ j, α j ⬝ᵥ y j + ∑ j, β j ⬝ᵥ columnMap S M y j
    -- If the parity were constant, then varying one word would give an affine component of the S-box.
    have varies (e : ZMod 2) : ¬∀ y, parity y = e := fun constant => nonzero <| funext fun j => by
      let mask : State (Fin a) b →+ ZMod 2 := .mk' (fun z => ∑ l, β l ⬝ᵥ M z l) (by simp [sum_add_distrib])
      let others : State (Fin a) b := update (fun _ => S 0) j 0
      refine no_affine_component hb generation (mask.comp (AddMonoidHom.single (fun _ => Word b) j))
        (e := e - mask others) fun w => ?_
      have boxes : (fun l => S ((Pi.single j w : State (Fin a) b) l)) = Pi.single j (S w) + others :=
        funext fun l => by by_cases same : l = j <;> simp [others, same]
      have : _ + mask _ = e := constant (Pi.single j w)
      rw [boxes, map_add, sum_eq_single j (fun l _ ne => by simp [ne]) (by simp), Pi.single_eq_same,
        ← add_assoc] at this
      exact eq_sub_of_add_eq this
    have odd := pr_le_passBound (varies 1)
    have even := pr_le_passBound (E := fun y => ¬parity y = 1) fun h =>
      varies 0 fun y => (by decide : ∀ z : ZMod 2, ¬z = 1 → z = 0) _ (h y)
    have mean : correlation (columnMap S M) α β = 1 - 2 * (unif _).pr (parity · = 1) := by
      simp only [← Law.ex_bitSign, parity, bitSign_add]
      rfl
    rw [Law.pr_not] at even
    rw [potentialMatrix_apply, mean]
    nlinarith [passBound_lt_one (a := a) (b := b)]
  branch α β possible := by
    contrapose! possible
    rw [potentialMatrix_apply, (hasBranchNumber_columnMap mds).correlation_eq_zero (by omega) possible.2]
    norm_num

end OptimalRounds.Sparse
