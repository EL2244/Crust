import PolyMultipliers.UniformProbability
/-! From one denominator per combination to a common denominator, at `|S| ≥ k + 3r`. -/
open Polynomial Finset
open scoped Classical
namespace PolyMultLevels
variable {B E : Type} [Field B] [Field E] [Algebra B E] {Dom : Finset B} {M W : Type}
  {k : ℕ} {S : Finset Dom}

/-- the denominator of a least-weight fraction divides every other denominator -/
lemma Frac.dvd {m d : ℕ} {V : M → Dom → E} {D0 D : E[X]} {P0 P : M → E[X]}
    (h0 : Frac k m S V D0 P0) (hmin : ∀ m' < m, ¬ ∃ D P, Frac k m' S V D P)
    (h : Frac k d S V D P) (hS : k + m + d ≤ #S) : D0 ∣ D := by
  have hc := h0.cross h hS
  set g := EuclideanDomain.gcd D0 D with hg
  have hb := EuclideanDomain.gcd_eq_gcd_ab D0 D
  rw [← hg] at hb
  set u := EuclideanDomain.gcdA D0 D
  set v := EuclideanDomain.gcdB D0 D
  obtain ⟨e, he⟩ : g ∣ D0 := EuclideanDomain.gcd_dvd_left _ _
  have hgD : g ∣ D := EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := fun h => h0.ne (by rw [he, h, zero_mul])
  have he0 : e ≠ 0 := fun h => h0.ne (by rw [he, h, mul_zero])
  have hP : ∀ c, P0 c = e * (P0 c * u + P c * v) := fun c => by
    apply mul_left_cancel₀ hg0
    rw [← mul_assoc, ← he]
    linear_combination P0 c * hb - v * hc c
  have hdeg : D0.natDegree = g.natDegree + e.natDegree := by
    conv_lhs => rw [he]
    exact natDegree_mul hg0 he0
  by_cases hed : e.natDegree = 0
  · have : IsUnit e := by
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree he0, hed]; rfl
    rw [he]
    exact (this.mul_right_dvd).2 hgD
  · exfalso
    have h1 := h0.degD
    refine hmin (m - 1) (by omega) ⟨g, fun c => P0 c * u + P c * v, hg0, by omega, fun c => ?_,
      fun c x hx => ?_⟩
    · have h2 := h0.degP c
      rw [deg_lt_iff] at h2 ⊢
      by_cases hz : P0 c * u + P c * v = 0
      · exact Or.inl hz
      · right
        have h3 : (P0 c).natDegree = e.natDegree + (P0 c * u + P c * v).natDegree := by
          conv_lhs => rw [hP c]
          exact natDegree_mul he0 hz
        rcases h2 with h2 | h2
        · exact absurd ((hP c).symm.trans h2) (mul_ne_zero he0 hz)
        · omega
    · rw [hb]
      simp only [ev_add, ev_mul, ← h.eq c x hx, ← h0.eq c x hx]; ring

lemma Frac.smul {d : ℕ} {V : M → Dom → E} {D : E[X]} {P : M → E[X]} (h : Frac k d S V D P) {a : E}
    (ha : a ≠ 0) : Frac k d S V (D * C a) fun c => C a * P c :=
  ⟨mul_ne_zero h.ne (C_ne_zero.2 ha), by rw [natDegree_mul_C ha]; exact h.degD,
    fun c => deg_mul_lt (d := 0) (by simp) (h.degP c) (by omega), fun c x hx => by
      simp only [ev_mul, ev_C, ← h.eq c x hx]; ring⟩

lemma Frac.comb {d : ℕ} {V V' : M → Dom → E} {D : E[X]} {P P' : M → E[X]} (h : Frac k d S V D P)
    (h' : Frac k d S V' D P') (s t : E) :
    Frac k d S (s • V + t • V') D fun c => C s * P c + C t * P' c :=
  ⟨h.ne, h.degD, fun c => deg_add_lt (deg_mul_lt (d := 0) (by simp) (h.degP c) (by omega))
    (deg_mul_lt (d := 0) (by simp) (h'.degP c) (by omega)), fun c x hx => by
      simp only [ev_add, ev_mul, ev_C, ← h.eq c x hx, ← h'.eq c x hx, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring⟩

theorem three_points [Infinite E] {r : ℕ} (hS : k + 3 * r ≤ #S) (L : Submodule E (M → Dom → E))
    (h : ∀ V ∈ L, ∃ D, Denom k r S V D) : ∃ D, ∀ V ∈ L, Denom k r S V D := by
  have hex : ∀ V : L, ∃ m, ∃ D P, Frac k m S V.1 D P := fun V => ⟨r, h V V.2⟩
  let wt : L → ℕ := fun V => Nat.find (hex V)
  have hwr : ∀ V, wt V ≤ r := fun V => Nat.find_min' (hex V) (h V V.2)
  have hmin : ∀ V : L, ∀ m' < wt V, ¬ ∃ D P, Frac k m' S V.1 D P :=
    fun V m' hm => Nat.find_min (hex V) hm
  have hmon : ∀ V : L, ∃ D P, D.Monic ∧ Frac k (wt V) S V.1 D P := by
    intro V
    obtain ⟨D, P, hs⟩ := Nat.find_spec (hex V)
    exact ⟨_, _, monic_mul_leadingCoeff_inv hs.ne,
      hs.smul (inv_ne_zero (leadingCoeff_ne_zero.2 hs.ne))⟩
  choose Dm Pm hM hs using hmon
  obtain ⟨a, ha⟩ : ∃ a : L, ∀ V, wt V ≤ wt a := by
    have hb : ∃ n, ∃ a : L, r - wt a = n := ⟨_, 0, rfl⟩
    obtain ⟨a, ha⟩ := Nat.find_spec hb
    refine ⟨a, fun V => ?_⟩
    have := Nat.find_min' hb ⟨V, rfl⟩
    have := hwr V; have := hwr a
    omega
  refine ⟨Dm a, fun V hV => ?_⟩
  let b : L := ⟨V, hV⟩
  have hprod : ∀ t : E, Dm (a + t • b) ∣ Dm a * Dm b := by
    intro t
    have ha' := (hs a).mono (hwr a)
    have hb' := (hs b).mono (hwr b)
    refine (hs _).dvd (hmin _) (d := r + r) (P := fun c => Dm b * Pm a c + C t * (Dm a * Pm b c))
      ⟨mul_ne_zero ha'.ne hb'.ne, natDegree_mul_le.trans (add_le_add ha'.degD hb'.degD),
        fun c => ?_, fun c x hx => ?_⟩ (by have := hwr (a + t • b); omega)
    · exact deg_add_lt (deg_mul_lt hb'.degD (ha'.degP c) (by omega))
        (deg_mul_lt (d := 0) (by simp) (deg_mul_lt ha'.degD (hb'.degP c) le_rfl) (by omega))
    · simp only [ev_add, ev_mul, ev_C, ← ha'.eq c x hx, ← hb'.eq c x hx, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul]; ring
  have := fintypeSubtypeMonicDvd (Dm a * Dm b) (mul_ne_zero (hs a).ne (hs b).ne)
  obtain ⟨t1, t2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : E => (⟨Dm (a + t • b), hM _, hprod t⟩ : {g : E[X] // g.Monic ∧ g ∣ Dm a * Dm b}))
  have heq' : Dm (a + t1 • b) = Dm (a + t2 • b) := congrArg Subtype.val heq
  have h1 := (hs (a + t1 • b)).mono (ha _)
  have h2 := (hs (a + t2 • b)).mono (ha _)
  rw [← heq'] at h2
  have hd : t1 - t2 ≠ 0 := sub_ne_zero.2 hne
  have hA := h1.comb h2 (-t2 / (t1 - t2)) (t1 / (t1 - t2))
  have hB := h1.comb h2 (1 / (t1 - t2)) (-1 / (t1 - t2))
  have eA : (-t2 / (t1 - t2)) • (a + t1 • b : L).1 + (t1 / (t1 - t2)) • (a + t2 • b : L).1 = a.1 := by
    funext c x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul]
    field_simp; ring
  have eB : (1 / (t1 - t2)) • (a + t1 • b : L).1 + (-1 / (t1 - t2)) • (a + t2 • b : L).1 = V := by
    funext c x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul, b]
    field_simp; ring
  rw [eA] at hA; rw [eB] at hB
  have hw := hwr a
  have d1 := (hs a).dvd (hmin a) hA (by omega)
  have d2 := hA.dvd (hmin a) (hs a) (by omega)
  have : Dm a = Dm (a + t1 • b) :=
    eq_of_monic_of_associated (hM _) (hM _) (associated_of_dvd_dvd d1 d2)
  rw [this]
  exact ⟨_, hB.mono hw⟩
end PolyMultLevels
