import SeededPolynomialPin.ThreePointLemma
import SeededPolynomialPin.MomentSeedCount
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
/-! The seeded polynomial pin. -/
namespace SeededPinCounts
open Polynomial Finset

section Ext
variable {E ι : Type*} [Field E]

/-- words that agree on T with a polynomial of degree < K -/
def RS (pt : ι → E) (K : ℕ) (T : Finset ι) : Submodule E (ι → E) where
  carrier := {f | ∃ P : E[X], P.degree < (K : ℕ) ∧ ∀ x ∈ T, f x = P.eval (pt x)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨P, hP, hf⟩ ⟨Q, hQ, hg⟩
    exact ⟨P + Q, deg_add_lt hP hQ, fun x hx => by simp [hf x hx, hg x hx]⟩
  smul_mem' := by
    rintro c f ⟨P, hP, hf⟩
    exact ⟨C c * P, deg_mul_lt (d := 0) (by simp) hP le_rfl, fun x hx => by simp [hf x hx]⟩

lemma RS_anti (pt : ι → E) (K : ℕ) {T T' : Finset ι} (h : T ⊆ T') : RS pt K T' ≤ RS pt K T :=
  fun _ ⟨P, hP, hf⟩ => ⟨P, hP, fun x hx => hf x (h hx)⟩

lemma extend_aux {pt : ι → E} (hpt : Function.Injective pt) {K ρ : ℕ} {S : Finset ι}
    (Lv : (Fin ρ → E) →ₗ[E] (ι → E)) (hS : (RS pt K S).comap Lv = ⊥) (m : ℕ) :
    ∀ T ⊆ S, K ≤ #T → Module.finrank E ((RS pt K T).comap Lv) ≤ m →
      ∃ T', T ⊆ T' ∧ T' ⊆ S ∧ #T' ≤ #T + m ∧ (RS pt K T').comap Lv = ⊥ := by
  classical
  induction m with
  | zero =>
    intro T hT _ h
    exact ⟨T, Subset.rfl, hT, le_rfl, Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)⟩
  | succ m ih =>
    intro T hT hK h
    by_cases h0 : (RS pt K T).comap Lv = ⊥
    · exact ⟨T, Subset.rfl, hT, by omega, h0⟩
    obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨P, hP, hf⟩ := id hd
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ S, Lv d x ≠ P.eval (pt x) := by
      by_contra hc
      push Not at hc
      have : d ∈ (RS pt K S).comap Lv := ⟨P, hP, hc⟩
      rw [hS] at this; exact hd0 this
    have hlt : (RS pt K (insert x T)).comap Lv < (RS pt K T).comap Lv := by
      refine lt_of_le_of_ne (Submodule.comap_mono (RS_anti pt K (subset_insert _ _))) fun e => ?_
      rw [← e] at hd
      obtain ⟨Q, hQ, hg⟩ := hd
      have : P = Q := by
        rw [← sub_eq_zero]
        refine eq_zero_of_degree_lt_of_eval_index_eq_zero T hpt.injOn
          (lt_of_lt_of_le (deg_sub_lt hP hQ) (by exact_mod_cast hK)) fun y hy => ?_
        rw [eval_sub, ← hf y hy, ← hg y (mem_insert_of_mem hy), sub_self]
      exact hne (this ▸ hg x (mem_insert_self _ _))
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨T', h1, h2, h3, h4⟩ := ih (insert x T) (insert_subset hx hT)
      (hK.trans (card_le_card (subset_insert _ _))) (by omega)
    have := card_insert_le x T
    exact ⟨T', (subset_insert _ _).trans h1, h2, by omega, h4⟩

/-- every K-subset of S extends to a rigid (K+ρ)-subset -/
lemma extend {pt : ι → E} (hpt : Function.Injective pt) {K ρ : ℕ} {S : Finset ι}
    (Lv : (Fin ρ → E) →ₗ[E] (ι → E)) (hS : (RS pt K S).comap Lv = ⊥) (hc : K + ρ ≤ #S)
    {R : Finset ι} (hR : R ⊆ S) (hK : #R = K) :
    ∃ T, R ⊆ T ∧ T ⊆ S ∧ #T = K + ρ ∧ (RS pt K T).comap Lv = ⊥ := by
  obtain ⟨T', h1, h2, h3, h4⟩ := extend_aux hpt Lv hS ρ R hR hK.ge
    ((Submodule.finrank_le _).trans (by simp))
  obtain ⟨T, h5, h6, h7⟩ := exists_subsuperset_card_eq h2 (hK ▸ h3) hc
  exact ⟨T, h1.trans h5, h6, h7, le_bot_iff.1 (h4 ▸ Submodule.comap_mono (RS_anti pt K h5))⟩

/-- d ↦ (∑ d_j X^j) V -/
noncomputable def mulV (pt : ι → E) (ρ : ℕ) (V : ι → E) : (Fin ρ → E) →ₗ[E] (ι → E) :=
  Fintype.linearCombination E fun (j : Fin ρ) x => pt x ^ (j : ℕ) * V x

lemma nosol {pt : ι → E} {k r : ℕ} {S : Finset ι} {V : ι → E} (h : ¬ ∃ D P, Sol pt k r S V D P) :
    (RS pt (k + r) S).comap (mulV pt (r + 1) V) = ⊥ := by
  rw [eq_bot_iff]
  rintro d ⟨P, hP, hf⟩
  by_contra hd
  obtain ⟨j0, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.1 hd
  let D : E[X] := ∑ j : Fin (r + 1), C (d j) * X ^ (j : ℕ)
  have hD : D ≠ 0 := by
    intro h
    have : D.coeff j0 = d j0 := by
      simp only [D, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j0] <;> simp +contextual [Fin.val_inj, eq_comm]
    rw [h] at this; exact hj (by simpa using this.symm)
  have hdeg : D.natDegree < r + 1 := by
    rw [natDegree_lt_iff_degree_lt hD]; exact degree_sum_fin_lt _
  refine h ⟨D, P, hD, by omega, hP, fun x hx => ?_⟩
  rw [← hf x hx]
  simp [D, mulV, Fintype.linearCombination_apply, eval_finsetSum, sum_mul, mul_assoc]
end Ext

section Desc
variable {B E ι : Type*} [Field B] [Field E] [Algebra B E]

noncomputable def desc (f : E →ₗ[B] B) (P : E[X]) : B[X] := P.sum fun n a => monomial n (f a)

lemma desc_coeff (f : E →ₗ[B] B) (P : E[X]) (n : ℕ) : (desc f P).coeff n = f (P.coeff n) := by
  simp only [desc, sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

lemma desc_deg (f : E →ₗ[B] B) (P : E[X]) : (desc f P).degree ≤ P.degree := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [desc_coeff, coeff_eq_zero_of_degree_lt hm, map_zero]

lemma desc_eval (f : E →ₗ[B] B) (P : E[X]) (x : B) :
    (desc f P).eval x = f (P.eval (algebraMap B E x)) := by
  rw [eval_eq_sum (p := P)]
  simp only [desc, sum_def, eval_finsetSum, eval_monomial, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← map_pow, mul_comm (P.coeff n), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- a common denominator over an extension gives one over the base field -/
lemma descend {pt : ι → B} {k r w : ℕ} {S : Finset ι} {U : Fin w → ι → B} {D : E[X]}
    (h : ∀ i, ∃ P, Sol (fun x => algebraMap B E (pt x)) k r S (fun x => algebraMap B E (U i x)) D P) :
    ∃ D : B[X], ∀ i, ∃ P, Sol pt k r S (U i) D P := by
  by_cases hD : D = 0
  · exact ⟨0, fun i => let ⟨_, hs⟩ := h i; absurd hD hs.1⟩
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual B E, f D.leadingCoeff ≠ 0 := by
    by_contra hc
    push Not at hc
    exact leadingCoeff_ne_zero.2 hD ((Module.forall_dual_apply_eq_zero_iff B _).1 hc)
  refine ⟨desc f D, fun i => ?_⟩
  obtain ⟨P, _, h1, h2, h3⟩ := h i
  refine ⟨desc f P, fun e => hf ?_, (natDegree_le_natDegree (desc_deg f D)).trans h1,
    lt_of_le_of_lt (desc_deg f P) h2, fun x hx => ?_⟩
  · rw [leadingCoeff, ← desc_coeff, e, coeff_zero]
  · rw [desc_eval, desc_eval, ← h3 x hx, mul_comm (D.eval _), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm]
end Desc

section Main
variable {B B2 ι : Type*} [Field B] [Field B2] [Algebra B B2] [Fintype B2] [Fintype ι] {w ρ : ℕ}

/-- z_i = ∑_j y_j a_j^i X^j (i = 0..w-1) -/
noncomputable def zpoly (s : Fin ρ → B2 × B2) (i : Fin w) : B2[X] :=
  ∑ j : Fin ρ, C ((s j).1 * (s j).2 ^ (i : ℕ)) * X ^ (j : ℕ)

/-- U_z = U_0 + ∑ z_i U_i -/
noncomputable def Uz (pt : ι → B) (U : Fin w → ι → B) (U0 : ι → B2) (s : Fin ρ → B2 × B2) (x : ι) : B2 :=
  U0 x + ∑ i, (zpoly s i).eval (algebraMap B B2 (pt x)) * algebraMap B B2 (U i x)

open Classical in
/-- agreement set of g with U_z -/
noncomputable def agree (pt : ι → B) (U : Fin w → ι → B) (U0 : ι → B2) (s : Fin ρ → B2 × B2)
    (g : B2[X]) : Finset ι := {x | g.eval (algebraMap B B2 (pt x)) = Uz pt U U0 s x}

/-- the seed is bad: some g of degree < k+r has agreement ≥ A* without a common denominator over B -/
def Bad (pt : ι → B) (U : Fin w → ι → B) (U0 : ι → B2) (k r As : ℕ) (s : Fin (r + 1) → B2 × B2) : Prop :=
  ∃ g : B2[X], g.degree < (k + r : ℕ) ∧ As ≤ #(agree pt U U0 s g) ∧
    ¬ ∃ D : B[X], ∀ i, ∃ P, Sol pt k r (agree pt U U0 s g) (U i) D P

open Classical in
theorem pin_count_aux (E : Type*) [Field E] [Infinite E] [Algebra B E] [Algebra B2 E]
    [IsScalarTower B B2 E] {pt : ι → B} (hpt : Function.Injective pt) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As) (h2 : k + 3 * r ≤ As) :
    #{s | Bad pt U U0 k r As s} * As.choose (k + r) ≤
      (w * Fintype.card B2) ^ (r + 1) * (Fintype.card ι).choose (k + 2 * r + 1)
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
  let Pass : (Fin (r + 1) → B2 × B2) → Finset ι → Prop := fun s T =>
    (fun x => φ (U0 x)) + ∑ j, φ (s j).1 • mom φ (v j) (s j).2 ∈ RS pE (k + r) T
  have step1 : ∀ T ∈ Rig, #{s | Pass s T} ≤ (w * Fintype.card B2) ^ (r + 1) := by
    intro T hT
    obtain ⟨a, ha⟩ := (mem_filter.1 hT).2
    refine le_of_eq_of_le (by congr) (seed_count φ (r + 1) v (fun _ => a) (RS pE (k + r) T)
      (fun x => φ (U0 x)) fun d hd => ?_)
    rw [← Submodule.mem_bot E, ← ha, Submodule.mem_comap]
    convert hd using 1
    funext x
    simp only [mulV, Fintype.linearCombination_apply, v, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have step2 : ∀ s, Bad pt U U0 k r As s →
      As.choose (k + r) ≤ #{T ∈ Rig | Pass s T} * (k + 2 * r + 1).choose (r + 1) := by
    rintro s ⟨g, hg, hA, hno⟩
    set S := agree pt U U0 s g with hSdef
    obtain ⟨a, ha⟩ : ∃ a : Fin w → E, ¬ ∃ D P, Sol pE k r S (fun x => ∑ i, a i * UE i x) D P := by
      by_contra hc
      push Not at hc
      obtain ⟨D, hD⟩ := three_points hpE (h2.trans hA) UE hc
      exact hno (descend hD)
    have hS := nosol ha
    have hpass : Pass s S := by
      refine ⟨g.map φ, by rwa [degree_map], fun x hx => ?_⟩
      have hx' : g.eval (algebraMap B B2 (pt x)) = Uz pt U U0 s x := by
        simpa [hSdef, agree] using hx
      simp only [pE]
      rw [← hφ, eval_map, eval₂_hom, hx']
      simp only [Uz, zpoly, mom, v, pE, UE, map_add, map_sum, map_mul, map_pow, hφ, eval_finsetSum,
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
  calc _ = ∑ s ∈ {s | Bad pt U U0 k r As s}, As.choose (k + r) := by simp
    _ ≤ ∑ s ∈ {s | Bad pt U U0 k r As s}, #{T ∈ Rig | Pass s T} * (k + 2 * r + 1).choose (r + 1) :=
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
theorem pin_count {pt : ι → B} (hpt : Function.Injective pt) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As) (h2 : k + 3 * r ≤ As) :
    #{s | Bad pt U U0 k r As s} * As.choose (k + r) ≤
      (w * Fintype.card B2) ^ (r + 1) * (Fintype.card ι).choose (k + 2 * r + 1)
        * (k + 2 * r + 1).choose (r + 1) := by
  exact pin_count_aux (AlgebraicClosure B2) hpt U U0 k r As h1 h2

open Classical in
/-- Pr[bad seed] ≤ (w/Q)^ρ C(n,A) C(A,ρ) / C(A*,k+r), ρ = r+1, A = k+2r+1. -/
theorem pin_prob {pt : ι → B} (hpt : Function.Injective pt) (U : Fin w → ι → B) (U0 : ι → B2)
    (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As) (h2 : k + 3 * r ≤ As) :
    (#{s | Bad pt U U0 k r As s} : ℝ) / Fintype.card (Fin (r + 1) → B2 × B2) ≤
      ((w : ℝ) / Fintype.card B2) ^ (r + 1) * (Fintype.card ι).choose (k + 2 * r + 1)
        * (k + 2 * r + 1).choose (r + 1) / As.choose (k + r) := by
  have h := pin_count hpt U U0 k r As h1 h2
  have hQ : (0 : ℝ) < Fintype.card B2 := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < As.choose (k + r) := by exact_mod_cast Nat.choose_pos (by omega)
  have hcard : (Fintype.card (Fin (r + 1) → B2 × B2) : ℝ)
      = (Fintype.card B2 * Fintype.card B2) ^ (r + 1) := by simp
  rw [hcard, div_le_div_iff₀ (by positivity) hC]
  have h' : (#{s | Bad pt U U0 k r As s} : ℝ) * As.choose (k + r) ≤
      (w * Fintype.card B2) ^ (r + 1) * (Fintype.card ι).choose (k + 2 * r + 1)
        * (k + 2 * r + 1).choose (r + 1) := by exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  have : ((w : ℝ) * Fintype.card B2) = w / Fintype.card B2 * (Fintype.card B2 * Fintype.card B2) := by
    field_simp
  rw [this, mul_pow]; ring

omit [Fintype ι] in
/-- f_i = P_i / D depends only on (U, S) -/
theorem pin_unique {pt : ι → B} (hpt : Function.Injective pt) {k r : ℕ} {S : Finset ι} {V : ι → B}
    {D P D' P' : B[X]} (hS : k + 2 * r ≤ #S) (h : Sol pt k r S V D P) (h' : Sol pt k r S V D' P') :
    D * P' = D' * P := h.cross hpt h' (by omega)

#print axioms pin_count
#print axioms pin_prob
#print axioms pin_unique
end Main
end SeededPinCounts
