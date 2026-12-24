import ThreeXors.Pads.Splitting.SplittingEqualityIndicator
import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Circuit.Boolean

/-! # Expanding a product over copies

Equation (18.1), in the proof of Lemma 18.19. A product of tables is expanded over g copies of the coordinates in a set
G, and each copy is compared with the point only on its own part of G (`expand`). The product then equals a term with
pairwise distinct copies, plus a short sum of products of two tables, each blind to the other's parts
(`prod_eq_expand`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Node

open Finset Function

/-- If two functions depend on complementary sets of positions, the sum of their product over all tuples factors
into two sums. -/
theorem sum_mul_sum_of_dependsOn {ι N R : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [Zero N] [Semiring R]
    {U : Finset ι} [DecidablePred fun b : ι → N => ∀ u ∉ U, b u = 0] [DecidablePred fun b : ι → N => ∀ u ∉ Uᶜ, b u = 0]
    {A B : (ι → N) → R} (hA : DependsOn A U) (hB : DependsOn B (Uᶜ : Finset ι)) :
    (∑ b with ∀ u ∉ U, b u = 0, A b) * ∑ b with ∀ u ∉ Uᶜ, b u = 0, B b = ∑ b, A b * B b := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun p => U.piecewise p.1 p.2) (fun b => (U.piecewise b 0, U.piecewise 0 b))
    (fun _ _ => mem_univ _) (fun b _ => ?_) (fun p hp => ?_) (fun b _ => ?_) fun p _ => ?_
  · simp +contextual [piecewise]
  · simp only [mem_product, mem_filter, mem_univ, true_and, mem_compl, not_not] at hp
    ext u <;> by_cases hu : u ∈ U <;> simp [hu, hp.1 u, hp.2 u]
  · ext u
    by_cases hu : u ∈ U <;> simp [hu]
  · congr 1
    · exact hA fun u hu => (U.piecewise_eq_of_mem _ _ hu).symm
    · exact hB fun u hu => (U.piecewise_eq_of_notMem _ _ (mem_compl.1 hu)).symm

variable {X L : Type} [DecidableEq X] [Fintype L] {g : ℕ} (G : Finset X) (part : X → Fin g) (colour : L → Fin g)

/-- The paper's χ. It is 1 if, for every `u ∈ U`, the point agrees with the copy `b u` on the part `u` of `G`. -/
def check (U : Finset (Fin g)) (b : Fin g → G → F2) : Table X :=
  fun x => if ∀ c : G, part c ∈ U → x c = b (part c) c then 1 else 0

/-- The paper's 𝒳(U, γ). It sums over the copies `b u`, `u ∈ U`, that agree with the point on their parts, with the
weight `γ b`. A term is the product of the factors that belong to these copies, where the factor `l` reads the copy
`colour l` in place of the coordinates in `G`. -/
def expand (U : Finset (Fin g)) (γ : (Fin g → G → F2) → F2) (φ : L → Table X) : Table X :=
  fun x => ∑ b with ∀ u ∉ U, b u = 0,
    γ b * check G part U b x * ∏ l with colour l ∈ U, φ l (updateFinset x G (b (colour l)))

variable {G part colour} {U : Finset (Fin g)} {γ γ' : (Fin g → G → F2) → F2} {φ : L → Table X}

omit [DecidableEq X] in
/-- The comparison reads only the parts of `G` that are in `U`. -/
theorem check_mem_Bl (b : Fin g → G → F2) {W : Finset X} (hW : ∀ c ∈ W, c ∈ G → part c ∉ U) :
    check G part U b ∈ Bl W := fun _ _ h =>
  if_congr (forall_congr' fun c => forall_congr' fun hc => by rw [h c fun hcW => hW c hcW c.2 hc]) rfl rfl

omit [DecidableEq X] in
/-- The comparison reads only the copies in `U`. -/
theorem check_dependsOn (x : X → F2) : DependsOn (check G part U · x) U := fun _ _ h =>
  if_congr (forall_congr' fun c => forall_congr' fun hc => by rw [h _ hc]) rfl rfl

omit [DecidableEq X] in
theorem check_mul_check_compl (b : Fin g → G → F2) (x : X → F2) :
    check G part U b x * check G part Uᶜ b x = check G part univ b x := by
  simp only [check, ite_zero_mul_ite_zero, one_mul, mem_compl, mem_univ, true_imp_iff, ← forall_and, ← or_imp, em]

/-- If neither the indicator nor the factors with a copy substituted depend on a set, then neither does the
expansion. -/
private theorem expand_mem_Bl_of {W : Finset X} (hW : ∀ c ∈ W, c ∈ G → part c ∉ U)
    (hφ : ∀ l y, (fun x => φ l (updateFinset x G y)) ∈ Bl W) : expand G part colour U γ φ ∈ Bl W := fun x x' h =>
  sum_congr rfl fun b _ => by
    rw [check_mem_Bl b hW x x' h, prod_congr rfl fun l _ => hφ l _ x x' h]

/-- The expansion is blind to the parts that are not in `U`. This is what makes the cross terms leftovers when products
are merged. -/
theorem expand_mem_Bl_part {W : Finset X} (hG : W ⊆ G) (hW : ∀ c ∈ W, part c ∉ U) :
    expand G part colour U γ φ ∈ Bl W :=
  expand_mem_Bl_of (fun c hc _ => hW c hc) fun l _ _ _ h => congrArg (φ l) <| funext fun c =>
    dite_congr rfl (fun _ => rfl) fun hc => h c fun hcW => hc (hG hcW)

/-- Outside `G`, the expansion is blind to whatever all the factors are blind to. -/
theorem expand_mem_Bl {W : Finset X} (hG : Disjoint W G) (hφ : ∀ l, φ l ∈ Bl W) :
    expand G part colour U γ φ ∈ Bl W :=
  expand_mem_Bl_of (fun _ hc hcG => absurd hcG (disjoint_left.1 hG hc)) fun l _ _ _ h => hφ l _ _ fun c hc =>
    dite_congr rfl (fun _ => rfl) fun _ => h c hc

/-- Each term of the expansion depends only on the copies indexed by `U`. -/
private theorem term_dependsOn (hγ : DependsOn γ U) (x : X → F2) : DependsOn (fun b =>
    γ b * check G part U b x * ∏ l with colour l ∈ U, φ l (updateFinset x G (b (colour l)))) U := fun _ _ h =>
  congrArg₂ _ (congrArg₂ _ (hγ h) (check_dependsOn x h))
    (prod_congr rfl fun l hl => by rw [h _ (mem_filter.1 hl).2])

/-- Expansions over complementary sets of copies multiply to an expansion over all the copies. -/
theorem expand_mul_expand (hγ : DependsOn γ U) (hγ' : DependsOn γ' (Uᶜ : Finset (Fin g))) :
    expand G part colour U γ φ * expand G part colour Uᶜ γ' φ = expand G part colour univ (γ * γ') φ := by
  funext x
  rw [Pi.mul_apply, expand, expand, sum_mul_sum_of_dependsOn (term_dependsOn hγ x) (term_dependsOn hγ' x)]
  refine sum_congr (by simp) fun b _ => ?_
  rw [mul_mul_mul_comm, mul_mul_mul_comm (γ b), check_mul_check_compl, Pi.mul_apply]
  simp only [mem_compl, prod_filter_mul_prod_filter_not, mem_univ, filter_true]

/-- If all the copies are required to be equal, then they equal the point on `G`, and the expansion is the original
product. -/
theorem expand_univ_eq [NeZero g] :
    expand G part colour univ (fun b => if ∀ u v, b u = b v then 1 else 0) φ = ∏ l, φ l := by
  funext x
  refine (sum_eq_single (fun _ => G.restrict x) (fun b _ hb => ?_) (by simp)).trans (by simp [check])
  suffices ¬((∀ u v, b u = b v) ∧ ∀ c : G, part c ∈ univ → x c = b (part c) c) by
    rw [check, ite_zero_mul_ite_zero, ite_eq_right this, zero_mul]
  exact fun h => hb (funext₂ fun u c => (congrFun (h.1 u (part c)) c).trans (h.2 c (mem_univ _)).symm)

/-- The expansion is additive in the weight. -/
theorem expand_add_sum {J : Type} [Fintype J] (γ : (Fin g → G → F2) → F2) (η : J → (Fin g → G → F2) → F2) :
    expand G part colour U (γ + ∑ j, η j) φ = expand G part colour U γ φ + ∑ j, expand G part colour U (η j) φ := by
  funext x
  simp only [expand, Pi.add_apply, Finset.sum_apply, add_mul, sum_mul, sum_add_distrib]
  rw [sum_comm]

/-- Equation (18.1), obtained by substituting Lemma 18.18 for the indicator of equal copies. -/
theorem prod_eq_expand [NeZero g] (E : EqSplit g (G → F2)) :
    ∏ l, φ l = expand G part colour univ E.δ φ +
      ∑ j, expand G part colour (E.S j) (E.α j) φ * expand G part colour (E.S j)ᶜ (E.β j) φ := by
  simp only [fun j => expand_mul_expand (part := part) (colour := colour) (φ := φ) (E.α_dep j) (E.β_dep j)]
  rw [← expand_add_sum, ← expand_univ_eq (G := G) (part := part) (colour := colour)]
  congr 1
  funext b
  simpa using E.eq b

/-- The circuit for an entry of the expansion computes one product for each tuple of copies. -/
theorem hasCirc_expand {Key : Type} [Bits Key] {φ : Key → L → Table X} {s : ℕ}
    (h : ∀ l x, HasCirc (fun y => φ y l x) s) (x : X → F2) :
    HasCirc (fun y => expand G part colour U γ (φ y) x) (2 ^ (g * #G) * (Fintype.card L * (s + 1) + 1)) := by
  refine (HasCirc.sum (s := Fintype.card L * (s + 1)) _ fun b _ => ?_).mono (Nat.mul_le_mul ?_ (by simp))
  · exact ((IsProj.id.const_mul _).comp_circ (HasCirc.prod _ fun l _ => h l _)).mono
      (Nat.mul_le_mul_right _ (card_le_univ _))
  · exact (card_le_univ _).trans_eq (by simp [← pow_mul, mul_comm])

omit [DecidableEq X] in
/-- Merging (Section 4.1): a product of two sums differs from the sum of the matching products only by the cross
terms. -/
theorem sum_mul_sum_add_diag_mem {I : Type} [Fintype I] {M : Submodule F2 (Table X)} {p q : I → Table X}
    (h : ∀ i i', i ≠ i' → p i * q i' ∈ M) : (∑ i, p i) * (∑ i, q i) + ∑ i, p i * q i ∈ M := by
  classical
  rw [sum_mul_sum, ← sum_add_distrib]
  refine M.sum_mem fun i _ => ?_
  rw [← add_sum_erase _ _ (mem_univ i), add_add_cancel_middle]
  exact M.sum_mem fun j hj => h i j (ne_of_mem_erase hj).symm

end Pke.Keys.Node
