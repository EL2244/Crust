import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Link soundness: counting core. No hashing. -/
open Finset Polynomial
namespace MultiPointLeafLink

/-- Counting list bound, abstract: agreement sets of size >= a inside N leaves, any two sharing
fewer than k leaves: L * C(a,k) <= C(N,k). -/
theorem list_bound {ι Λ : Type*} [DecidableEq Λ] (U : Finset Λ) (Lst : Finset ι)
    (A : ι → Finset Λ) (a k : ℕ) (hU : ∀ g ∈ Lst, A g ⊆ U) (ha : ∀ g ∈ Lst, a ≤ (A g).card)
    (hk : ∀ g ∈ Lst, ∀ g' ∈ Lst, g ≠ g' → (A g ∩ A g').card < k) :
    Lst.card * a.choose k ≤ U.card.choose k := by
  have hd : (Lst : Set ι).PairwiseDisjoint (fun g => powersetCard k (A g)) := by
    intro g hg g' hg' hne
    rw [Function.onFun, disjoint_left]
    intro s h1 h2
    rw [mem_powersetCard] at h1 h2
    have := card_le_card (subset_inter h1.1 h2.1)
    have := hk g hg g' hg' hne
    omega
  calc Lst.card * a.choose k ≤ ∑ g ∈ Lst, (powersetCard k (A g)).card := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun g hg => ?_
        rw [card_powersetCard]
        exact Nat.choose_le_choose k (ha g hg)
    _ = (Lst.biUnion fun g => powersetCard k (A g)).card := (card_biUnion hd).symm
    _ ≤ (powersetCard k U).card := card_le_card (biUnion_subset.mpr fun g hg =>
        powersetCard_mono (hU g hg))
    _ = _ := card_powersetCard _ _

variable {F Λ : Type*} [Field F] [Fintype Λ]

/-- leaves hold disjoint sets of >= s points -/
structure Layout (pts : Λ → Finset F) (s : ℕ) : Prop where
  size : ∀ x, s ≤ (pts x).card
  disj : ∀ x y, x ≠ y → Disjoint (pts x) (pts y)

open Classical in
/-- distinct points, s to a leaf, give a layout -/
theorem layout_of_injective {s : ℕ} {ξ : Λ × Fin s → F} (h : Function.Injective ξ) :
    Layout (fun x => univ.image fun i => ξ (x, i)) s :=
  ⟨fun x => by rw [card_image_of_injective _ fun i j e => (Prod.ext_iff.1 (h e)).2]; simp,
    fun x y ne => disjoint_left.2 fun z hx hy => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      obtain ⟨j, -, e⟩ := mem_image.1 hy
      exact ne (Prod.ext_iff.1 (h e)).1.symm⟩

open Classical in
/-- leaves of the partial word W on which g agrees at every point (whole leaves checked) -/
noncomputable def agree (pts : Λ → Finset F) (W : Λ → F → Option F) (g : F[X]) : Finset Λ :=
  univ.filter fun x => ∀ z ∈ pts x, W x z = some (g.eval z)

open Classical in
/-- any k leaves determine a polynomial of degree < n, when n <= k s -/
theorem inter_lt {pts : Λ → Finset F} {s n k : ℕ} (hL : Layout pts s) (hn : n ≤ k * s)
    (W : Λ → F → Option F) {g g' : F[X]} (hg : g.degree < n) (hg' : g'.degree < n)
    (hne : g ≠ g') : (agree pts W g ∩ agree pts W g').card < k := by
  by_contra hc
  push Not at hc
  set I := agree pts W g ∩ agree pts W g'
  have hcard : n ≤ (I.biUnion pts).card := by
    rw [card_biUnion (fun x _ y _ h => hL.disj x y h)]
    have := card_nsmul_le_sum I (fun x => (pts x).card) s (fun x _ => hL.size x)
    rw [smul_eq_mul] at this
    exact hn.trans ((Nat.mul_le_mul_right _ hc).trans this)
  have h0 : g - g' ≠ 0 := sub_ne_zero.mpr hne
  have hd : (g - g').natDegree < n :=
    (natDegree_lt_iff_degree_lt h0).mpr ((degree_sub_le _ _).trans_lt (max_lt hg hg'))
  have : (I.biUnion pts).card ≤ (g - g').natDegree := by
    apply card_le_degree_of_subset_roots
    intro z hz
    obtain ⟨x, hx, hz⟩ := mem_biUnion.mp hz
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    have e1 := (mem_filter.mp h1).2 z hz
    have e2 := (mem_filter.mp h2).2 z hz
    rw [e1, Option.some.injEq] at e2
    rw [mem_roots h0, IsRoot, eval_sub, e2, sub_self]
  omega

/-- List bound for polynomials and an arbitrary partial word. -/
theorem poly_list_bound {pts : Λ → Finset F} {s n k : ℕ} (hL : Layout pts s) (hn : n ≤ k * s)
    (W : Λ → F → Option F) (a : ℕ) (Lst : Finset F[X])
    (h : ∀ g ∈ Lst, g.degree < n ∧ a ≤ (agree pts W g).card) :
    Lst.card * a.choose k ≤ (Fintype.card Λ).choose k := by
  classical
  have := list_bound univ Lst (agree pts W) a k (fun _ _ => subset_univ _) (fun g hg => (h g hg).2)
    (fun g hg g' hg' hne => by convert inter_lt hL hn W (h g hg).1 (h g' hg').1 hne)
  simpa using this

/-- Exact (honest) root: g != f agrees on fewer than k leaves (s = 1: fewer than n points). -/
theorem exact_root {pts : Λ → Finset F} {s n k : ℕ} (hL : Layout pts s) (hn : n ≤ k * s)
    {f g : F[X]} (hf : f.degree < n) (hg : g.degree < n) (hne : g ≠ f) :
    (agree pts (fun _ z => some (f.eval z)) g).card < k := by
  classical
  have := inter_lt hL hn (fun _ z => some (f.eval z)) hg hf hne
  refine lt_of_le_of_lt (card_le_card ?_) this
  intro x hx
  simp only [mem_inter]
  exact ⟨hx, by simp [agree]⟩

/-- without the degree bound some g != f of degree <= max(deg f, #points) agrees on
every leaf. -/
theorem degree_needed (pts : Λ → Finset F) (f : F[X]) :
    ∃ g, g ≠ f ∧ g.natDegree ≤ max f.natDegree (∑ x, (pts x).card) ∧
      agree pts (fun _ z => some (f.eval z)) g = univ := by
  classical
  let D := univ.biUnion pts
  let Z : F[X] := ∏ z ∈ D, (X - C z)
  have hZ : Z.Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  refine ⟨f + Z, by simpa using hZ.ne_zero, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le_max le_rfl ?_)
    rw [natDegree_prod_of_monic _ _ fun z _ => monic_X_sub_C z]
    simpa using card_biUnion_le
  · ext x
    simp only [agree, mem_filter, mem_univ, true_and, iff_true]
    intro z hz
    have : Z.eval z = 0 := by
      rw [eval_prod]
      exact prod_eq_zero (mem_biUnion.mpr ⟨x, mem_univ _, hz⟩) (by simp)
    rw [eval_add, this, add_zero]

section FixedVals
variable [Fintype F]
open Classical in
/-- u pins: g != f of degree <= d meet at no more than d^u of the |F|^u pin vectors. -/
theorem pin_count (u d : ℕ) {f g : F[X]} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hne : g ≠ f) :
    (univ.filter fun z : Fin u → F => ∀ i, g.eval (z i) = f.eval (z i)).card ≤ d ^ u := by
  have h0 : g - f ≠ 0 := sub_ne_zero.mpr hne
  have : (univ.filter fun z : Fin u → F => ∀ i, g.eval (z i) = f.eval (z i)) ⊆
      Fintype.piFinset fun _ => (g - f).roots.toFinset := by
    intro z hz
    rw [Fintype.mem_piFinset]
    intro i
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_sub, (mem_filter.mp hz).2 i, sub_self]
  refine (card_le_card this).trans ?_
  rw [Fintype.card_piFinset_const]
  refine Nat.pow_le_pow_left ?_ _
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le hg hf)))

/-- pin vector z is bad: for some candidate f in Lam, a close g != f meets all of f's pins -/
def BadPin (pts : Λ → Finset F) (W : Λ → F → Option F) (n a : ℕ) (Lam : Finset F[X]) {u : ℕ}
    (z : Fin u → F) : Prop :=
  ∃ g : F[X], (g.degree < n ∧ a ≤ (agree pts W g).card) ∧
    ∃ f ∈ Lam, g ≠ f ∧ ∀ i, g.eval (z i) = f.eval (z i)

open Classical in
/-- Bad-pin term: #bad pins * C(a,k) <= |Lam| * C(N,k) * d^u, d >= all degrees. -/
theorem card_badPin {pts : Λ → Finset F} {s n k : ℕ} (hL : Layout pts s) (hn : n ≤ k * s)
    (W : Λ → F → Option F) (a u d : ℕ) (Lam : Finset F[X]) (hd : n ≤ d + 1)
    (hLam : ∀ f ∈ Lam, f.natDegree ≤ d) :
    (univ.filter fun z : Fin u → F => BadPin pts W n a Lam z).card * a.choose k ≤
      Lam.card * (Fintype.card Λ).choose k * d ^ u := by
  set Bad := univ.filter fun z : Fin u → F => BadPin pts W n a Lam z
  have hex : ∀ z : Fin u → F, ∃ g : F[X], z ∈ Bad → (g.degree < n ∧ a ≤ (agree pts W g).card) ∧
      ∃ f ∈ Lam, g ≠ f ∧ ∀ i, g.eval (z i) = f.eval (z i) := by
    intro z
    by_cases h : z ∈ Bad
    · obtain ⟨g, hg⟩ := (mem_filter.mp h).2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hex
  let Lst := Bad.image c
  have hLst : ∀ g ∈ Lst, g.degree < n ∧ a ≤ (agree pts W g).card := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hg
    exact (hc z hz).1
  have h1 := poly_list_bound hL hn W a Lst hLst
  let P := (Lam ×ˢ Lst).filter fun p => p.2 ≠ p.1
  have h2 : Bad ⊆ P.biUnion fun p =>
      univ.filter fun z : Fin u → F => ∀ i, p.2.eval (z i) = p.1.eval (z i) := by
    intro z hz
    obtain ⟨_, f, hf, hne, he⟩ := hc z hz
    exact mem_biUnion.mpr ⟨(f, c z), mem_filter.mpr
      ⟨mem_product.mpr ⟨hf, mem_image_of_mem _ hz⟩, hne⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have h3 : Bad.card ≤ P.card * d ^ u := by
    refine (card_le_card h2).trans (card_biUnion_le_card_mul _ _ _ fun p hp => ?_)
    obtain ⟨hp, hne⟩ := mem_filter.mp hp
    obtain ⟨hf, hg⟩ := mem_product.mp hp
    refine pin_count u d (hLam _ hf) ?_ hne
    by_cases h0 : p.2 = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).mpr (hLst _ hg).1
      omega
  have h4 : P.card ≤ Lam.card * Lst.card := by
    rw [← card_product]; exact card_filter_le _ _
  calc Bad.card * a.choose k ≤ Lam.card * Lst.card * d ^ u * a.choose k :=
        Nat.mul_le_mul_right _ (h3.trans (Nat.mul_le_mul_right _ h4))
    _ = Lam.card * (Lst.card * a.choose k) * d ^ u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
end FixedVals

/-- AM-GM over strata: sum a_i <= t alpha gives prod a_i <= alpha^t. -/
theorem amgm {τ : Type*} (s : Finset τ) (a : τ → ℝ) (α : ℝ) (hα : 0 < α) (ha : ∀ i ∈ s, 0 ≤ a i)
    (h : ∑ i ∈ s, a i ≤ s.card * α) : ∏ i ∈ s, a i ≤ α ^ s.card := by
  have h1 : ∏ i ∈ s, a i ≤ ∏ i ∈ s, (α * Real.exp (a i / α - 1)) := by
    refine prod_le_prod₀ ha fun i _ => ?_
    have := Real.add_one_le_exp (a i / α - 1)
    rw [sub_add_cancel, div_le_iff₀ hα] at this
    linarith
  rw [prod_mul_distrib, prod_const, ← Real.exp_sum] at h1
  refine h1.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.exp_le_one_iff, sum_sub_distrib, ← sum_div]
  simp only [sum_const, nsmul_eq_mul, mul_one, sub_nonpos]
  rwa [div_le_iff₀ hα]

/-- Query term, equal strata: t strata of m leaves, one uniform leaf from
each; if |A| <= alpha t m, at most (alpha m)^t of the m^t draws lie in A. -/
theorem strata (t m : ℕ) (A : Finset (Fin t × Fin m)) (α : ℝ) (hα : 0 < α) (hm : 0 < m)
    (hA : (A.card : ℝ) ≤ α * (t * m)) :
    ((univ.filter fun x : Fin t → Fin m => ∀ i, (i, x i) ∈ A).card : ℝ) ≤ α ^ t * m ^ t := by
  have e1 : (univ.filter fun x : Fin t → Fin m => ∀ i, (i, x i) ∈ A) =
      Fintype.piFinset fun i => univ.filter fun y => (i, y) ∈ A := by
    ext x; simp
  have e2 : A.card = ∑ i : Fin t, (univ.filter fun y : Fin m => (i, y) ∈ A).card := by
    simp only [card_filter]
    rw [← Fintype.sum_prod_type' (f := fun i y => if (i, y) ∈ A then 1 else 0)]
    simp
  rw [e1, Fintype.card_piFinset, Nat.cast_prod, ← mul_pow]
  have := amgm univ (fun i : Fin t => ((univ.filter fun y : Fin m => (i, y) ∈ A).card : ℝ))
    (α * m) (by positivity) (fun _ _ => by positivity) (by
      rw [← Nat.cast_sum, ← e2]; simp only [card_univ, Fintype.card_fin]; linarith)
  simpa using this

/-- equal strata are needed: strata of 1 and 3 leaves, one agreement in each (alpha = 1/2) pass
with 1/3 > alpha^2. -/
theorem unequal_strata : ((1 + 1 : ℝ) / (1 + 3)) ^ 2 < (1 / 1) * (1 / 3) := by norm_num

/-- Link soundness assembled for one attempt: pins not bad, g pinned before the positions, g != f of
degree < n meeting f's pins, a - 1 <= alpha N (e.g. a = ceil(alpha N)): at most alpha^t of the draws
accept. -/
theorem link_sound {t m : ℕ} (hm : 0 < m) (pts : Fin t × Fin m → Finset F)
    (W : Fin t × Fin m → F → Option F) (n a : ℕ) (Lam : Finset F[X]) {u : ℕ} (z : Fin u → F)
    (hz : ¬ BadPin pts W n a Lam z) (α : ℝ) (hα : 0 < α) (haα : (a : ℝ) - 1 ≤ α * (t * m))
    {f g : F[X]} (hf : f ∈ Lam) (hg : g.degree < n) (hne : g ≠ f)
    (hp : ∀ i, g.eval (z i) = f.eval (z i)) :
    ((univ.filter fun x : Fin t → Fin m => ∀ i, (i, x i) ∈ agree pts W g).card : ℝ) ≤
      α ^ t * m ^ t := by
  refine strata t m _ α hα hm ?_
  have : (agree pts W g).card + 1 ≤ a := by
    by_contra h
    exact hz ⟨g, ⟨hg, by omega⟩, f, hf, hne, hp⟩
  have : ((agree pts W g).card : ℝ) + 1 ≤ a := by exact_mod_cast this
  linarith

#print axioms list_bound
#print axioms inter_lt
#print axioms poly_list_bound
#print axioms exact_root
#print axioms degree_needed
#print axioms pin_count
#print axioms card_badPin
#print axioms amgm
#print axioms strata
#print axioms unequal_strata
#print axioms link_sound
end MultiPointLeafLink
