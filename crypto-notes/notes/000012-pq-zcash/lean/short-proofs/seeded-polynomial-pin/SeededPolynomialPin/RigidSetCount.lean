import SeededPolynomialPin.PinExtensions
/-! Sharper counting step: S holds at least C(|S|-ρ, K) rigid A-sets
(deletion-contraction), compared with C(|S|,K)/C(A,K). -/
namespace SeededPinCounts
open Polynomial Finset

open Classical in
lemma count_rigid {ι : Type*} {K ρ : ℕ} (Rg : Finset ι → Prop)
    (up : ∀ T T', T ⊆ T' → Rg T → Rg T')
    (ext : ∀ S, Rg S → K + ρ ≤ #S → ∀ R ⊆ S, #R = K → ∃ T, R ⊆ T ∧ T ⊆ S ∧ #T = K + ρ ∧ Rg T) :
    ∀ (j m : ℕ) (S R : Finset ι), Rg S → #S = K + ρ + j → R ⊆ S → #R + m = K →
      (j + m).choose m ≤ #{T ∈ powersetCard (K + ρ) S | R ⊆ T ∧ Rg T} := by
  intro j
  induction j with
  | zero =>
    intro m S R hS hc hR _
    rw [zero_add, Nat.choose_self]
    exact card_pos.2 ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨Subset.rfl, hc⟩, hR, hS⟩⟩
  | succ j ihj =>
    intro m
    induction m with
    | zero =>
      intro S R hS hc hR hK
      obtain ⟨T, t1, t2, t3, t4⟩ := ext S hS (by omega) R hR hK
      rw [Nat.choose_zero_right]
      exact card_pos.2 ⟨T, mem_filter.2 ⟨mem_powersetCard.2 ⟨t2, t3⟩, t1, t4⟩⟩
    | succ m ihm =>
      intro S R hS hc hR hK
      obtain ⟨R', r1, r2, r3⟩ := exists_subsuperset_card_eq (n := K) hR (by omega) (by omega)
      obtain ⟨T, t1, t2, t3, t4⟩ := ext S hS (by omega) R' r2 r3
      obtain ⟨e, he, heT⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := S) (by omega)
      have heR : e ∉ R := fun h => heT (t1 (r1 h))
      have hT : T ⊆ S.erase e := subset_erase.2 ⟨t2, heT⟩
      have h1 := ihj (m + 1) (S.erase e) R (up _ _ hT t4) (by rw [card_erase_of_mem he]; omega)
        (r1.trans (t1.trans hT)) hK
      have h2 := ihm S (insert e R) hS hc (insert_subset he hR)
        (by rw [card_insert_of_notMem heR]; omega)
      rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by omega, Nat.choose_succ_succ']
      rw [show j + (m + 1) = j + 1 + m by omega] at h1
      refine (add_le_add h2 h1).trans ?_
      rw [← card_union_of_disjoint]
      · refine card_le_card fun U hU => ?_
        simp only [mem_union, mem_filter, mem_powersetCard] at hU ⊢
        rcases hU with ⟨a, b, c⟩ | ⟨⟨a, a'⟩, b, c⟩
        · exact ⟨a, (subset_insert _ _).trans b, c⟩
        · exact ⟨⟨a.trans (erase_subset _ _), a'⟩, b, c⟩
      · rw [disjoint_left]
        intro U h h'
        simp only [mem_filter, mem_powersetCard] at h h'
        exact notMem_erase e S (h'.1.1 (h.2.1 (mem_insert_self _ _)))

variable {B B2 ι Yt At : Type*} [Field B] [Field B2] [Algebra B B2] [Fintype ι] [Fintype Yt]
  [Fintype At] {w : ℕ}
open Classical in
theorem pin_comb_sharp (E : Type*) [Field E] [Algebra B E] [Algebra B2 E]
    [IsScalarTower B B2 E] {pt : ι → B} (hpt : Function.Injective pt) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As)
    {iy : Yt → B2} (hy : Function.Injective iy) {ia : At → B2} (hia : Function.Injective ia) :
    #{s : Fin (r + 1) → Yt × At | BadC E pt U U0 k r As (sd iy ia s)} * (As - (r + 1)).choose (k + r) ≤
      (Fintype.card At + (w - 1) * Fintype.card Yt) ^ (r + 1) * (Fintype.card ι).choose (k + 2 * r + 1) := by
  let φ : B2 →+* E := algebraMap B2 E
  let pE : ι → E := fun x => algebraMap B E (pt x)
  let UE : Fin w → ι → E := fun i x => algebraMap B E (U i x)
  have hφ : ∀ b : B, φ (algebraMap B B2 b) = algebraMap B E b :=
    fun b => (IsScalarTower.algebraMap_apply B B2 E b).symm
  have hpE : Function.Injective pE := (algebraMap B E).injective.comp hpt
  let Rig : Finset (Finset ι) := {T ∈ powersetCard (k + 2 * r + 1) (univ : Finset ι) |
    ∃ a : Fin w → E, (RS pE (k + r) T).comap (mulV pE (r + 1) fun x => ∑ i, a i * UE i x) = ⊥}
  let v : Fin (r + 1) → Fin w → ι → E := fun j i x => pE x ^ (j : ℕ) * UE i x
  let Pass : (Fin (r + 1) → Yt × At) → Finset ι → Prop := fun s T =>
    (fun x => φ (U0 x)) + ∑ j, φ (iy (s j).1) • momG (fun a => φ (ia a)) (v j) (s j).2 ∈ RS pE (k + r) T
  have step1 : ∀ T ∈ Rig, #{s | Pass s T} ≤ (Fintype.card At + (w - 1) * Fintype.card Yt) ^ (r + 1) := by
    intro T hT
    obtain ⟨a, ha⟩ := (mem_filter.1 hT).2
    refine le_of_eq_of_le (by congr) (seed_countG (φ := fun y => φ (iy y)) (φ.injective.comp hy)
      (ψ := fun a => φ (ia a)) (φ.injective.comp hia) (r + 1) v (fun _ => a) (RS pE (k + r) T)
      (fun x => φ (U0 x)) fun d hd => ?_)
    rw [← Submodule.mem_bot E, ← ha, Submodule.mem_comap]
    convert hd using 1
    funext x
    simp only [mulV, Fintype.linearCombination_apply, v, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have step2 : ∀ s, BadC E pt U U0 k r As (sd iy ia s) →
      (As - (r + 1)).choose (k + r) ≤ #{T ∈ Rig | Pass s T} := by
    rintro s ⟨g, hg, hA, a, ha⟩
    set S := agree pt U U0 (sd iy ia s) g with hSdef
    have hS := nosol ha
    have hpass : Pass s S := by
      refine ⟨g.map φ, by rwa [degree_map], fun x hx => ?_⟩
      have hx' : g.eval (algebraMap B B2 (pt x)) = Uz pt U U0 (sd iy ia s) x := by
        simpa [hSdef, agree] using hx
      simp only [pE]
      rw [← hφ, eval_map, eval₂_hom, hx']
      simp only [Uz, zpoly, momG, sd, v, pE, UE, map_add, map_sum, map_mul, map_pow, hφ, eval_finsetSum,
        eval_mul, eval_C, eval_pow, eval_X, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, sum_mul]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have := count_rigid (K := k + r) (ρ := r + 1)
      (fun T => (RS pE (k + r) T).comap (mulV pE (r + 1) fun x => ∑ i, a i * UE i x) = ⊥)
      (fun T T' h h' => le_bot_iff.1 (h' ▸ Submodule.comap_mono (RS_anti pE _ h)))
      (fun S hS hc R hR hK => extend hpE _ hS hc hR hK) (#S - (k + r + (r + 1))) (k + r) S ∅ hS
      (by omega) (empty_subset _) (by simp)
    refine (Nat.choose_le_choose _ (by omega)).trans (this.trans (card_le_card fun T hT => ?_))
    obtain ⟨t1, -, t3⟩ := mem_filter.1 hT
    obtain ⟨t2, t4⟩ := mem_powersetCard.1 t1
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by omega⟩, a, t3⟩,
      RS_anti _ _ t2 hpass⟩
  calc _ = ∑ s ∈ {s | BadC E pt U U0 k r As (sd iy ia s)}, (As - (r + 1)).choose (k + r) := by simp
    _ ≤ ∑ s ∈ {s | BadC E pt U U0 k r As (sd iy ia s)}, #{T ∈ Rig | Pass s T} :=
        sum_le_sum fun s hs => step2 s (mem_filter.1 hs).2
    _ ≤ ∑ s, #{T ∈ Rig | Pass s T} :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = (∑ T ∈ Rig, #{s | Pass s T}) := by
        exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow Pass
    _ ≤ _ := by
        refine (sum_le_card_nsmul _ _ _ step1).trans ?_
        rw [smul_eq_mul, mul_comm]
        refine Nat.mul_le_mul_left _ ((card_filter_le _ _).trans ?_)
        rw [card_powersetCard, card_univ]

open Classical in
/-- The seeded polynomial pin with eps1 = (1/|Y| + (w-1)/|A|)^ρ C(n,A) / C(A*-ρ, k+r) -/
theorem pin_sharp {pt : ι → B} (hpt : Function.Injective pt) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As) (h2 : k + 3 * r ≤ As)
    {iy : Yt → B2} (hy : Function.Injective iy) {ia : At → B2} (hia : Function.Injective ia) :
    #{s : Fin (r + 1) → Yt × At | Bad pt U U0 k r As (sd iy ia s)} * (As - (r + 1)).choose (k + r) ≤
      (Fintype.card At + (w - 1) * Fintype.card Yt) ^ (r + 1)
        * (Fintype.card ι).choose (k + 2 * r + 1) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun s hs => ?_))
    (pin_comb_sharp (AlgebraicClosure B2) hpt U U0 k r As h1 hy hia)
  obtain ⟨g, hg, hA, hno⟩ := (mem_filter.1 hs).2
  refine mem_filter.2 ⟨mem_univ _, g, hg, hA, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨D, hD⟩ := three_points ((algebraMap B _).injective.comp hpt) (h2.trans hA) _ hc
  exact hno (descend hD)

#print axioms pin_comb_sharp
#print axioms pin_sharp
end SeededPinCounts
