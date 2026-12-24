import SeededPolynomialPin.SeededPolynomialPin
/-! Extensions of the seeded polynomial pin: seeds from subsets with the factor (1/|Y| + (w-1)/|A|)^ρ,
and the per-combination statement at agreement k+2r+1 (no three-point lemma). -/
namespace SeededPinCounts
open Polynomial Finset
section
variable {Yt At E M : Type*} [Fintype Yt] [Fintype At] [Field E] [AddCommGroup M] [Module E M] {w : ℕ}
/-- the row at the moment-curve point a -/
def momG (ψ : At → E) (v : Fin w → M) (a : At) : M := ∑ i : Fin w, ψ a ^ (i : ℕ) • v i

open Classical in
/-- the moment curve meets a subspace missing some combination in ≤ w-1 points -/
lemma momG_bad {ψ : At → E} (hψ : Function.Injective ψ) (v : Fin w → M) (H : Submodule E M) (c : Fin w → E)
    (hc : ∑ i, c i • v i ∉ H) : #{a : At | momG ψ v a ∈ H} + 1 ≤ w := by
  obtain ⟨f, hf, hH⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hker : ∀ x ∈ H, f x = 0 := fun x hx => by
    have : f x ∈ H.map f := Submodule.mem_map_of_mem hx
    rwa [hH, Submodule.mem_bot] at this
  obtain ⟨i0, hi0⟩ : ∃ i, f (v i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (by simp [map_sum, h])
  let p : E[X] := ∑ i : Fin w, C (f (v i)) * X ^ (i : ℕ)
  have hp : p ≠ 0 := by
    intro h
    have : p.coeff i0 = f (v i0) := by
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i0] <;> simp +contextual [Fin.val_inj, eq_comm]
    rw [h] at this; exact hi0 (by simpa using this.symm)
  have hdeg : p.natDegree < w := by
    rw [natDegree_lt_iff_degree_lt hp]; exact degree_sum_fin_lt _
  have : #{a : At | momG ψ v a ∈ H} ≤ #p.roots.toFinset := by
    refine card_le_card_of_injOn ψ ?_ hψ.injOn
    intro a ha
    have ha : momG ψ v a ∈ H := by simpa using ha
    have := hker _ ha
    simp only [momG, map_sum, map_smul, smul_eq_mul] at this
    simp only [Multiset.coe_toFinset, Set.mem_ofPred_eq, mem_roots hp, IsRoot, p,
      eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X]
    rw [← this]; exact sum_congr rfl fun i _ => mul_comm _ _
  have h2 := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
  omega

open Classical in
/-- If some specialisation of the ρ rows (over the big field E) is independent modulo N, at most
(|A|+(w-1)|Y|)^ρ of the (|Y| |A|)^ρ seeds (y_j, a_j) put ∑ y_j ∑ a_j^i v_{j,i} + b in N. -/
theorem seed_countG {φ : Yt → E} (hφ : Function.Injective φ) {ψ : At → E}
    (hψ : Function.Injective ψ) (ρ : ℕ) : ∀ (v : Fin ρ → Fin w → M) (c : Fin ρ → Fin w → E)
    (N : Submodule E M) (b : M),
    (∀ d : Fin ρ → E, ∑ j, d j • ∑ i, c j i • v j i ∈ N → d = 0) →
    #{s : Fin ρ → Yt × At | b + ∑ j, φ (s j).1 • momG ψ (v j) (s j).2 ∈ N}
      ≤ (Fintype.card At + (w - 1) * Fintype.card Yt) ^ ρ := by
  induction ρ with
  | zero => intro v c N b _; exact (card_filter_le _ _).trans (by simp)
  | succ n ih =>
    intro v c N b hind
    set u : Fin (n+1) → M := fun j => ∑ i, c j i • v j i with hu
    let H : Submodule E M := N ⊔ Submodule.span E (Set.range fun j : Fin n => u j.succ)
    have hH : ∀ x ∈ H, ∃ d : Fin n → E, x - ∑ j, d j • u j.succ ∈ N := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hz
      exact ⟨d, by simpa using hy⟩
    have hu0 : u 0 ∉ H := by
      intro h
      obtain ⟨d, hd⟩ := hH _ h
      have := hind (Fin.cons 1 fun j => - d j) (by
        rw [Fin.sum_univ_succ]; simpa [sub_eq_add_neg, hu] using hd)
      simpa using congrFun this 0
    have htail : ∀ d : Fin n → E, ∑ j, d j • u j.succ ∈ N → d = 0 := by
      intro d hd
      have := hind (Fin.cons 0 d) (by rw [Fin.sum_univ_succ]; simpa [hu] using hd)
      funext j; simpa using congrFun this j.succ
    have hbad := momG_bad hψ (v 0) H (c 0) hu0
    set B := (Fintype.card At + (w - 1) * Fintype.card Yt) ^ n
    let G : At → Finset (Fin (n+1) → Yt × At) := fun a =>
      {s | (b + ∑ j, φ (s j).1 • momG ψ (v j) (s j).2 ∈ N) ∧ (s 0).2 = a}
    have hG1 : ∀ a, #(G a) ≤ Fintype.card Yt * B := by
      intro a
      refine (card_le_mul_card_image (f := fun s => (s 0).1) (G a) B ?_).trans ?_
      · intro y _
        refine le_trans ?_ (ih (fun j => v j.succ) (fun j => c j.succ) N
          (b + φ y • momG ψ (v 0) a) htail)
        refine card_le_card_of_injOn (fun s => Fin.tail s) ?_ ?_
        · intro s hs
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
          obtain ⟨⟨h1, rfl⟩, rfl⟩ := hs
          rw [Fin.sum_univ_succ, ← add_assoc] at h1; exact h1
        · intro s hs t ht hst
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
          funext j
          refine Fin.cases ?_ (fun j => congrFun hst j) j
          exact Prod.ext (hs.2.trans ht.2.symm) (hs.1.2.trans ht.1.2.symm)
      · rw [mul_comm]; exact Nat.mul_le_mul_right _ (card_le_univ _)
    have hG2 : ∀ a, momG ψ (v 0) a ∉ H → #(G a) ≤ B := by
      intro a ha
      refine le_trans ?_ (ih (fun j => v j.succ) (fun j => c j.succ)
        (N ⊔ Submodule.span E {momG ψ (v 0) a}) b ?_)
      · refine card_le_card_of_injOn (fun s => Fin.tail s) ?_ ?_
        · intro s hs
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
          obtain ⟨h1, rfl⟩ := hs
          rw [Fin.sum_univ_succ] at h1
          refine Submodule.mem_sup.2 ⟨_, h1, -(φ (s 0).1 • momG ψ (v 0) (s 0).2),
            neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)), ?_⟩
          simp only [Fin.tail]; abel
        · intro s hs t ht hst
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
          obtain ⟨h1, e1⟩ := hs
          obtain ⟨h2, e2⟩ := ht
          have hst' : ∀ j : Fin n, s j.succ = t j.succ := fun j => congrFun hst j
          rw [Fin.sum_univ_succ] at h1 h2
          simp only [hst', e1] at h1
          simp only [e2] at h2
          have h3 := N.sub_mem h1 h2
          have h4 : (φ (s 0).1 - φ (t 0).1) • momG ψ (v 0) a ∈ N := by
            convert h3 using 1; rw [sub_smul]; abel
          have h5 : φ (s 0).1 - φ (t 0).1 = 0 := by
            by_contra hne
            exact ha (Submodule.mem_sup_left ((N.smul_mem_iff hne).1 h4))
          funext j
          refine Fin.cases ?_ hst' j
          exact Prod.ext (hφ (sub_eq_zero.1 h5)) (e1.trans e2.symm)
      · intro d hd
        obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hd
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
        by_cases ht : t = 0
        · apply htail; subst ht
          have : y = ∑ j, d j • u j.succ := by simpa [hu] using e
          rwa [← this]
        · exfalso
          apply ha
          rw [← H.smul_mem_iff ht, eq_sub_of_add_eq' e]
          refine H.sub_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left hy)
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    calc _ = ∑ a : At, #(G a) := by
            rw [card_eq_sum_card_fiberwise (f := fun s => (s 0).2) (t := univ) (by simp)]
            exact sum_congr rfl fun a _ => by rw [filter_filter]
      _ ≤ ∑ a : At, (B + if momG ψ (v 0) a ∈ H then Fintype.card Yt * B else 0) := by
            refine sum_le_sum fun a _ => ?_
            split_ifs with h
            · exact (hG1 a).trans (Nat.le_add_left _ _)
            · exact hG2 a h
      _ = Fintype.card At * B + #{a : At | momG ψ (v 0) a ∈ H} * (Fintype.card Yt * B) := by
            rw [sum_add_distrib, ← sum_filter]; simp
      _ ≤ Fintype.card At * B + (w - 1) * (Fintype.card Yt * B) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = _ := by rw [pow_succ]; ring
end
variable {B B2 ι Yt At : Type*} [Field B] [Field B2] [Algebra B B2] [Fintype ι] [Fintype Yt]
  [Fintype At] {w ρ : ℕ}

def sd (iy : Yt → B2) (ia : At → B2) (s : Fin ρ → Yt × At) : Fin ρ → B2 × B2 :=
  fun j => (iy (s j).1, ia (s j).2)

/-- some g has agreement ≥ A* while some E-combination of the rows has no weight-r solution -/
def BadC (E : Type*) [Field E] [Algebra B E] (pt : ι → B) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (s : Fin (r + 1) → B2 × B2) : Prop :=
  ∃ g : B2[X], g.degree < (k + r : ℕ) ∧ As ≤ #(agree pt U U0 s g) ∧ ∃ a : Fin w → E,
    ¬ ∃ D P, Sol (fun x => algebraMap B E (pt x)) k r (agree pt U U0 s g)
      (fun x => ∑ i, a i * algebraMap B E (U i x)) D P

open Classical in
/-- threshold k+2r+1 only, E any extension of B2, seeds y in Y, a in A -/
theorem pin_comb (E : Type*) [Field E] [Algebra B E] [Algebra B2 E]
    [IsScalarTower B B2 E] {pt : ι → B} (hpt : Function.Injective pt) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As)
    {iy : Yt → B2} (hy : Function.Injective iy) {ia : At → B2} (hia : Function.Injective ia) :
    #{s : Fin (r + 1) → Yt × At | BadC E pt U U0 k r As (sd iy ia s)} * As.choose (k + r) ≤
      (Fintype.card At + (w - 1) * Fintype.card Yt) ^ (r + 1) * (Fintype.card ι).choose (k + 2 * r + 1)
        * (k + 2 * r + 1).choose (r + 1) := by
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
      As.choose (k + r) ≤ #{T ∈ Rig | Pass s T} * (k + 2 * r + 1).choose (r + 1) := by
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
    have := card_mul_le_card_mul (fun R T : Finset ι => R ⊆ T) (s := powersetCard (k + r) S)
      (t := {T ∈ Rig | Pass s T}) (m := 1) (n := (k + 2 * r + 1).choose (r + 1)) (by
        intro R hR
        obtain ⟨hR1, hR2⟩ := mem_powersetCard.1 hR
        obtain ⟨T, t1, t2, t3, t4⟩ := extend hpE _ hS (by omega) hR1 hR2
        refine card_pos.2 ⟨T, (mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨mem_filter.2
          ⟨mem_powersetCard.2 ⟨subset_univ _, by omega⟩, a, t4⟩, RS_anti _ _ t2 hpass⟩, t1⟩⟩) (by
        intro T hT
        have hc := (mem_powersetCard.1 (mem_filter.1 (mem_filter.1 hT).1).1).2
        refine (card_le_card (t := powersetCard (k + r) T) fun R hR => ?_).trans ?_
        · obtain ⟨r1, r2⟩ := (mem_bipartiteBelow _).1 hR
          exact mem_powersetCard.2 ⟨r2, (mem_powersetCard.1 r1).2⟩
        · rw [card_powersetCard, hc]
          exact (Nat.choose_symm_of_eq_add (by omega)).le)
    rw [mul_one, card_powersetCard] at this
    exact (Nat.choose_le_choose _ hA).trans this
  calc _ = ∑ s ∈ {s | BadC E pt U U0 k r As (sd iy ia s)}, As.choose (k + r) := by simp
    _ ≤ ∑ s ∈ {s | BadC E pt U U0 k r As (sd iy ia s)}, #{T ∈ Rig | Pass s T} * (k + 2 * r + 1).choose (r + 1) :=
        sum_le_sum fun s hs => step2 s (mem_filter.1 hs).2
    _ ≤ ∑ s, #{T ∈ Rig | Pass s T} * (k + 2 * r + 1).choose (r + 1) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = (∑ T ∈ Rig, #{s | Pass s T}) * (k + 2 * r + 1).choose (r + 1) := by
        rw [← sum_mul]; congr 1
        exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow Pass
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ((sum_le_card_nsmul _ _ _ step1).trans ?_)
        rw [smul_eq_mul, mul_comm]
        refine Nat.mul_le_mul_left _ ((card_filter_le _ _).trans ?_)
        rw [card_powersetCard, card_univ]

open Classical in
/-- The seeded polynomial pin with seeds from subsets (B2 need not be finite) -/
theorem pin_sub {pt : ι → B} (hpt : Function.Injective pt) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As) (h2 : k + 3 * r ≤ As)
    {iy : Yt → B2} (hy : Function.Injective iy) {ia : At → B2} (hia : Function.Injective ia) :
    #{s : Fin (r + 1) → Yt × At | Bad pt U U0 k r As (sd iy ia s)} * As.choose (k + r) ≤
      (Fintype.card At + (w - 1) * Fintype.card Yt) ^ (r + 1)
        * (Fintype.card ι).choose (k + 2 * r + 1) * (k + 2 * r + 1).choose (r + 1) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun s hs => ?_))
    (pin_comb (AlgebraicClosure B2) hpt U U0 k r As h1 hy hia)
  obtain ⟨g, hg, hA, hno⟩ := (mem_filter.1 hs).2
  refine mem_filter.2 ⟨mem_univ _, g, hg, hA, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨D, hD⟩ := three_points ((algebraMap B _).injective.comp hpt) (h2.trans hA) _ hc
  exact hno (descend hD)

#print axioms seed_countG
#print axioms pin_comb
#print axioms pin_sub
end SeededPinCounts
