import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
/-! Three-point lemma, for any infinite field, from |S| ≥ k + 3r only. -/
namespace SeededPinCounts
open Polynomial Finset
variable {E ι : Type*} [Field E]

/-- (D,P) is a solution of weight d for the word V on S (pt = evaluation points). -/
def Sol (pt : ι → E) (k d : ℕ) (S : Finset ι) (V : ι → E) (D P : E[X]) : Prop :=
  D ≠ 0 ∧ D.natDegree ≤ d ∧ P.degree < (k + d : ℕ) ∧ ∀ x ∈ S, D.eval (pt x) * V x = P.eval (pt x)

lemma deg_lt_iff (P : E[X]) (n : ℕ) : P.degree < (n : ℕ) ↔ P = 0 ∨ P.natDegree < n := by
  by_cases h : P = 0
  · simp [h]
  · simp [h, natDegree_lt_iff_degree_lt h]

lemma deg_mul_lt {D P : E[X]} {d n m : ℕ} (hD : D.natDegree ≤ d) (hP : P.degree < (n : ℕ))
    (h : n + d ≤ m) : (D * P).degree < (m : ℕ) := by
  rw [deg_lt_iff] at hP ⊢
  rcases hP with rfl | hP
  · simp
  · right
    have := natDegree_mul_le (p := D) (q := P)
    omega

lemma deg_add_lt {P Q : E[X]} {n : ℕ} (hP : P.degree < (n : ℕ)) (hQ : Q.degree < (n : ℕ)) :
    (P + Q).degree < (n : ℕ) := lt_of_le_of_lt (degree_add_le _ _) (max_lt hP hQ)

lemma deg_sub_lt {P Q : E[X]} {n : ℕ} (hP : P.degree < (n : ℕ)) (hQ : Q.degree < (n : ℕ)) :
    (P - Q).degree < (n : ℕ) := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hP hQ)

variable {pt : ι → E} {k : ℕ} {S : Finset ι}

lemma Sol.mono {d d' : ℕ} {V : ι → E} {D P : E[X]} (h : Sol pt k d S V D P) (hd : d ≤ d') :
    Sol pt k d' S V D P :=
  ⟨h.1, h.2.1.trans hd, lt_of_lt_of_le h.2.2.1 (by exact_mod_cast Nat.add_le_add_left hd k), h.2.2.2⟩

/-- uniqueness of the fraction P/D -/
theorem Sol.cross (hpt : Function.Injective pt) {d d' : ℕ} {V : ι → E} {D P D' P' : E[X]}
    (h : Sol pt k d S V D P) (h' : Sol pt k d' S V D' P') (hS : k + d + d' ≤ #S) :
    D * P' = D' * P := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero S hpt.injOn ?_ ?_
  · exact deg_sub_lt (deg_mul_lt h.2.1 h'.2.2.1 (by omega)) (deg_mul_lt h'.2.1 h.2.2.1 (by omega))
  · intro x hx
    simp only [eval_sub, eval_mul, ← h.2.2.2 x hx, ← h'.2.2.2 x hx]; ring

/-- the denominator of a least-weight solution divides every other denominator -/
lemma Sol.dvd (hpt : Function.Injective pt) {m d : ℕ} {V : ι → E} {D0 P0 D P : E[X]}
    (h0 : Sol pt k m S V D0 P0) (hmin : ∀ m' < m, ¬ ∃ D P, Sol pt k m' S V D P)
    (h : Sol pt k d S V D P) (hS : k + m + d ≤ #S) : D0 ∣ D := by
  classical
  have hc := h0.cross hpt h hS
  set g := EuclideanDomain.gcd D0 D with hg
  have hb := EuclideanDomain.gcd_eq_gcd_ab D0 D
  rw [← hg] at hb
  set u := EuclideanDomain.gcdA D0 D
  set v := EuclideanDomain.gcdB D0 D
  obtain ⟨e, he⟩ : g ∣ D0 := EuclideanDomain.gcd_dvd_left _ _
  have hgD : g ∣ D := EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := fun h => h0.1 (by rw [he, h, zero_mul])
  have he0 : e ≠ 0 := fun h => h0.1 (by rw [he, h, mul_zero])
  have hP : P0 = e * (P0 * u + P * v) := by
    apply mul_left_cancel₀ hg0
    rw [← mul_assoc, ← he]
    linear_combination P0 * hb - v * hc
  have hdeg : D0.natDegree = g.natDegree + e.natDegree := by
    conv_lhs => rw [he]
    exact natDegree_mul hg0 he0
  by_cases hed : e.natDegree = 0
  · have : IsUnit e := by
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree he0, hed]; rfl
    rw [he]
    exact (this.mul_right_dvd).2 hgD
  · exfalso
    have h1 := h0.2.1
    refine hmin (m - 1) (by omega) ⟨g, P0 * u + P * v, hg0, by omega, ?_, ?_⟩
    · have h2 := h0.2.2.1
      rw [deg_lt_iff] at h2 ⊢
      by_cases hz : P0 * u + P * v = 0
      · exact Or.inl hz
      · right
        have h3 : P0.natDegree = e.natDegree + (P0 * u + P * v).natDegree := by
          conv_lhs => rw [hP]
          exact natDegree_mul he0 hz
        rcases h2 with h2 | h2
        · exact absurd (hP.symm.trans h2) (mul_ne_zero he0 hz)
        · omega
    · intro x hx
      rw [hb]
      simp only [eval_add, eval_mul, ← h.2.2.2 x hx, ← h0.2.2.2 x hx]; ring

lemma Sol.smul {d : ℕ} {V : ι → E} {D P : E[X]} (h : Sol pt k d S V D P) {c : E} (hc : c ≠ 0) :
    Sol pt k d S V (D * C c) (C c * P) := by
  refine ⟨mul_ne_zero h.1 (C_ne_zero.2 hc), ?_, deg_mul_lt (d := 0) (by simp) h.2.2.1 (by omega), ?_⟩
  · rw [natDegree_mul_C hc]; exact h.2.1
  · intro x hx
    simp only [eval_mul, eval_C, ← h.2.2.2 x hx]; ring

lemma Sol.comb {d : ℕ} {V V' : ι → E} {D P P' : E[X]} (h : Sol pt k d S V D P)
    (h' : Sol pt k d S V' D P') (s t : E) :
    Sol pt k d S (s • V + t • V') D (C s * P + C t * P') := by
  refine ⟨h.1, h.2.1, deg_add_lt (deg_mul_lt (d := 0) (by simp) h.2.2.1 (by omega))
    (deg_mul_lt (d := 0) (by simp) h'.2.2.1 (by omega)), ?_⟩
  intro x hx
  simp only [eval_add, eval_mul, eval_C, ← h.2.2.2 x hx, ← h'.2.2.2 x hx, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- The three-point lemma for a subspace of words. -/
theorem three_points_sub [Infinite E] (hpt : Function.Injective pt) {r : ℕ} (hS : k + 3 * r ≤ #S)
    (M : Submodule E (ι → E)) (h : ∀ V ∈ M, ∃ D P, Sol pt k r S V D P) :
    ∃ D, ∀ V ∈ M, ∃ P, Sol pt k r S V D P := by
  classical
  have hex : ∀ V : M, ∃ m, ∃ D P, Sol pt k m S V D P := fun V => ⟨r, h V V.2⟩
  let wt : M → ℕ := fun V => Nat.find (hex V)
  have hwr : ∀ V, wt V ≤ r := fun V => Nat.find_min' (hex V) (h V V.2)
  have hmin : ∀ V : M, ∀ m' < wt V, ¬ ∃ D P, Sol pt k m' S V D P :=
    fun V m' hm => Nat.find_min (hex V) hm
  have hmon : ∀ V : M, ∃ D P, D.Monic ∧ Sol pt k (wt V) S V D P := by
    intro V
    obtain ⟨D, P, hs⟩ := Nat.find_spec (hex V)
    exact ⟨_, _, monic_mul_leadingCoeff_inv hs.1,
      hs.smul (inv_ne_zero (leadingCoeff_ne_zero.2 hs.1))⟩
  choose Dm Pm hM hs using hmon
  obtain ⟨a, ha⟩ : ∃ a : M, ∀ V, wt V ≤ wt a := by
    have hb : ∃ n, ∃ a : M, r - wt a = n := ⟨_, 0, rfl⟩
    obtain ⟨a, ha⟩ := Nat.find_spec hb
    refine ⟨a, fun V => ?_⟩
    have := Nat.find_min' hb ⟨V, rfl⟩
    have := hwr V; have := hwr a
    omega
  refine ⟨Dm a, fun V hV => ?_⟩
  let b : M := ⟨V, hV⟩
  have hprod : ∀ t : E, Dm (a + t • b) ∣ Dm a * Dm b := by
    intro t
    have ha' := (hs a).mono (hwr a)
    have hb' := (hs b).mono (hwr b)
    refine (hs _).dvd hpt (hmin _) (d := r + r) (P := Dm b * Pm a + C t * (Dm a * Pm b))
      ⟨mul_ne_zero ha'.1 hb'.1, natDegree_mul_le.trans (add_le_add ha'.2.1 hb'.2.1), ?_, ?_⟩
      (by have := hwr (a + t • b); omega)
    · exact deg_add_lt (deg_mul_lt hb'.2.1 ha'.2.2.1 (by omega))
        (deg_mul_lt (d := 0) (by simp) (deg_mul_lt ha'.2.1 hb'.2.2.1 le_rfl) (by omega))
    · intro x hx
      simp only [eval_add, eval_mul, eval_C, ← ha'.2.2.2 x hx, ← hb'.2.2.2 x hx, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul]; ring
  have := fintypeSubtypeMonicDvd (Dm a * Dm b) (mul_ne_zero (hs a).1 (hs b).1)
  obtain ⟨t1, t2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : E => (⟨Dm (a + t • b), hM _, hprod t⟩ : {g : E[X] // g.Monic ∧ g ∣ Dm a * Dm b}))
  have heq' : Dm (a + t1 • b) = Dm (a + t2 • b) := congrArg Subtype.val heq
  have h1 := (hs (a + t1 • b)).mono (ha _)
  have h2 := (hs (a + t2 • b)).mono (ha _)
  rw [← heq'] at h2
  have hd : t1 - t2 ≠ 0 := sub_ne_zero.2 hne
  have hA := h1.comb h2 (-t2 / (t1 - t2)) (t1 / (t1 - t2))
  have hB := h1.comb h2 (1 / (t1 - t2)) (-1 / (t1 - t2))
  have eA : (-t2 / (t1 - t2)) • ((a + t1 • b : M) : ι → E) + (t1 / (t1 - t2)) • ((a + t2 • b : M) : ι → E)
      = (a : ι → E) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul]
    field_simp; ring
  have eB : (1 / (t1 - t2)) • ((a + t1 • b : M) : ι → E) + (-1 / (t1 - t2)) • ((a + t2 • b : M) : ι → E)
      = V := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul, b]
    field_simp; ring
  rw [eA] at hA; rw [eB] at hB
  have hw := hwr a
  have d1 := (hs a).dvd hpt (hmin a) hA (by omega)
  have d2 := hA.dvd hpt (hmin a) (hs a) (by omega)
  have : Dm a = Dm (a + t1 • b) :=
    eq_of_monic_of_associated (hM _) (hM _) (associated_of_dvd_dvd d1 d2)
  rw [this]
  exact ⟨_, hB.mono hw⟩

/-- **Three-point lemma.** -/
theorem three_points [Infinite E] (hpt : Function.Injective pt) {r w : ℕ} (hS : k + 3 * r ≤ #S)
    (U : Fin w → ι → E) (h : ∀ a : Fin w → E, ∃ D P, Sol pt k r S (fun x => ∑ i, a i * U i x) D P) :
    ∃ D, ∀ i, ∃ P, Sol pt k r S (U i) D P := by
  obtain ⟨D, hD⟩ := three_points_sub hpt hS (Submodule.span E (Set.range U)) (by
    intro V hV
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hV
    have e : ∑ i, a i • U i = fun x => ∑ i, a i * U i x := by funext x; simp
    rw [e]; exact h a)
  exact ⟨D, fun i => hD _ (Submodule.subset_span ⟨i, rfl⟩)⟩

#print axioms Sol.cross
#print axioms three_points
end SeededPinCounts
