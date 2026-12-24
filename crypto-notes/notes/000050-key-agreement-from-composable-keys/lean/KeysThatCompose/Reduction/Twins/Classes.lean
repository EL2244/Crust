import KeysThatCompose.Background.RandomPermutations
import KeysThatCompose.Marks

/-!
# The twin classes of a block

Two letters are *twins* for a block if some 3-cycle through both leaves the block unchanged. This is an equivalence
relation, and the block is unchanged by every even permutation of one class. The *defect* of the block is the set of
letters whose class holds at most half of the alphabet. So either the defect is everything, and then a mark changes most
encryptions of the block, or it is a minority, and then it is all that an even key has to get right.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Equiv.Perm Finset

variable {n : ℕ} {X : Type} [MulAction (Key n) X] {u : X} {x y : Fin n}

/-! ## Twins -/

/-- The letters are equal, or some 3-cycle through both leaves the block unchanged. -/
def AreTwins (u : X) (x y : Fin n) : Prop := x = y ∨ ∃ z, x ≠ z ∧ y ≠ z ∧ threeCycle x y z • u = u

theorem areTwins_eq_linked (u : X) : AreTwins u = ThreeCycleLinked (MulAction.stabilizer (Key n) u) := by
  ext x y
  by_cases same : x = y
  · exact iff_of_true (.inl same) (.inl same)
  refine ⟨fun twins => ?_, fun linked => .inr (linked.exists_threeCycle_mem same)⟩
  obtain ⟨z, hx, hy, fixes⟩ := twins.resolve_left same
  refine .inr ⟨_, fixes, isThreeCycle_threeCycle same hx hy, ?_⟩
  simp only [← mem_support, support_threeCycle same hx hy, mem_insert, true_or, or_true, and_self]

theorem equivalence_areTwins (u : X) : Equivalence (AreTwins (n := n) u) :=
  areTwins_eq_linked (n := n) u ▸ equivalence_threeCycleLinked _

/-- A key carries the twins of a plaintext to the twins of its ciphertext. -/
theorem areTwins_smul (g : Key n) : AreTwins (g • u) (g x) (g y) ↔ AreTwins u x y := by
  rw [AreTwins, g.surjective.exists]
  simp only [AreTwins, ne_eq, g.injective.eq_iff, ← conj_threeCycle, mul_smul, inv_smul_smul, smul_left_cancel_iff]

/-- An even permutation of one twin class leaves the block unchanged. -/
theorem smul_eq_of_moves_twins {h : Key n} (even : sign h = 1) (within : ∀ y, h y ≠ y → AreTwins u x y) :
    h • u = u := by
  classical
  have keepsClass (y : Fin n) : AreTwins u x (h y) ↔ AreTwins u x y := by
    by_cases fixed : h y = y
    · rw [fixed]
    · exact iff_of_true (within _ (h.injective.ne fixed)) (within y fixed)
  have linked (a b : {y // AreTwins u x y}) : ThreeCycleLinked (MulAction.stabilizer (Key n) u) a.1 b.1 :=
    areTwins_eq_linked (n := n) u ▸ (equivalence_areTwins u).trans ((equivalence_areTwins u).symm a.2) b.2
  have generated : alternatingGroup {y // AreTwins u x y} ≤ (MulAction.stabilizer (Key n) u).comap ofSubtype := by
    refine alternatingGroup_le_of_threeCycle_mem fun a b c hab hac hbc => ?_
    rw [Subgroup.mem_comap, threeCycle, map_mul, ofSubtype_swap_eq, ofSubtype_swap_eq]
    exact (linked a b).threeCycle_mem (linked a c) (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hac)
      (Subtype.val_injective.ne hbc)
  rw [← ofSubtype_subtypePerm keepsClass within]
  exact generated (mem_alternatingGroup.2 ((sign_subtypePerm h keepsClass within).trans even))

/-! ## The defect -/

variable (n) in
open Classical in
/-- The letters whose twins make up at most half of the alphabet. -/
def defect (u : X) : Finset (Fin n) := {x | 2 * #{y | AreTwins u x y} ≤ n}

theorem mem_defect_smul (g : Key n) : g x ∈ defect n (g • u) ↔ x ∈ defect n u := by
  classical
  have same : #{y | AreTwins u x y} = #{y | AreTwins (g • u) (g x) y} := card_equiv g fun y => by simp [areTwins_smul]
  simp only [defect, mem_filter, mem_univ, same]

/-- The letters outside the defect form a single twin class. -/
theorem notMem_defect_iff (hx : x ∉ defect n u) : y ∉ defect n u ↔ AreTwins u x y := by
  classical
  have twins := equivalence_areTwins (n := n) u
  simp only [defect, mem_filter, mem_univ, true_and, not_le] at hx ⊢
  refine ⟨fun hy => ?_, fun hxy => hx.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun z hz => ?_))⟩
  · obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ {z | AreTwins u x z})
      (subset_univ {z | AreTwins u y z}) (by rw [card_univ, Fintype.card_fin]; omega)
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hz
    exact twins.trans hz.1 (twins.symm hz.2)
  · exact mem_filter.2 ⟨mem_univ z, twins.trans (twins.symm hxy) (mem_filter.1 hz).2⟩

/-- Unless the defect is everything, it is at most half of the alphabet. -/
theorem two_mul_card_defect_le (hx : x ∉ defect n u) : 2 * #(defect n u) ≤ n := by
  classical
  have rest : (defect n u)ᶜ = ({y | AreTwins u x y} : Finset _) := Finset.ext fun y => by simp [notMem_defect_iff hx]
  have total := card_add_card_compl (defect n u)
  rw [rest, Fintype.card_fin] at total
  have majority : n < 2 * #{y | AreTwins u x y} := by simpa [defect] using hx
  omega

/-- An even key that fixes the letters of the defect leaves the block unchanged. -/
theorem smul_eq_of_fixes_defect {h : Key n} (even : sign h = 1) (fixes : ∀ x ∈ defect n u, h x = x) : h • u = u := by
  by_cases moves : ∃ x, h x ≠ x
  · obtain ⟨x, hx⟩ := moves
    exact smul_eq_of_moves_twins even fun y hy => (notMem_defect_iff (mt (fixes x) hx)).1 (mt (fixes y) hy)
  · rw [show h = 1 from Equiv.ext (by simpa using moves), one_smul]

/-! ## Blocks of large defect are changed by marks -/

/-- A mark leaves an encryption of `u` unchanged only if the key has brought three twins to the first three letters. If
no class is a majority, that happens about a quarter of the time at most. -/
theorem pr_unchanged_le (large : 60 ≤ n) (high : ¬2 * #(defect n u) ≤ n) :
    ((unif (Key n)).pr fun π => cycle n • π⁻¹ • u = π⁻¹ • u) ≤ 3 / 10 := by
  classical
  have three : 3 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨Fin.castLE three 0⟩
  have sixty : (60 : ℝ) ≤ n := by exact_mod_cast large
  have minority (x : Fin n) : (unif (Fin n)).pr (AreTwins u x) ≤ 1 / 2 := by
    have mem : x ∈ defect n u := not_not.1 (mt two_mul_card_defect_le high)
    have half : 2 * #{y | AreTwins u x y} ≤ n := by simpa [defect] using mem
    rw [pr_unif, Fintype.card_fin, div_le_iff₀ (by linarith)]
    linarith [show (2 * #{y | AreTwins u x y} : ℝ) ≤ n by exact_mod_cast half]
  refine le_trans (Law.pr_mono _ fun π unchanged i => ?_)
    ((pr_images_related_le (Fin.castLE_injective three) _ minority).trans ?_)
  · rw [← smul_inv_smul π u, areTwins_smul, areTwins_eq_linked]
    rw [cycle, dite_eq_left (show 2 < n from three)] at unchanged
    refine .inr ⟨_, unchanged, isThreeCycle_threeCycle (by simp) (by simp) (by simp), ?_⟩
    rw [← mem_support, ← mem_support, support_threeCycle (by simp) (by simp) (by simp)]
    fin_cases i <;> simp [Fin.ext_iff]
  · have : (3 : ℝ) / n ≤ 1 / 20 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [Fintype.card_fin, show Nat.choose (2 + 1) 2 = 3 from rfl, Nat.cast_ofNat]
    linarith

theorem pr_large_defect_le {μ : Law X} (invariant : Invariant (Key n) μ) (large : 60 ≤ n) :
    (μ.pr fun u => ¬2 * #(defect n u) ≤ n) ≤ 10 / 7 * μ.pr fun u => cycle n • u ≠ u := by
  rw [pr_eq_perturbed (fun π : Key n => invariant π⁻¹) (unif (Key n)) fun u => cycle n • u ≠ u, ← Law.ex_const_mul]
  refine μ.pr_le_ex (fun u => mul_nonneg (by norm_num) (Law.pr_nonneg ..)) fun u high => ?_
  rw [Law.pr_not]
  linarith [pr_unchanged_le large high]

end KeysThatCompose.Reduction
