import FractionLemma
import DualColumnRoundsLemmas
/-! The round of zeta for c = 3, d_0 = 2. -/
open Polynomial Finset PolyMultLevels
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B F K I : Type} [Field B] [Field F] [Field K] [IsAlgClosed K] [Algebra B F] [Algebra F K]
  [Algebra B K] [IsScalarTower B F K] [Fintype I] {μ k r : ℕ} {Dom : Finset B}
  (σ : Split B B I μ) (S : Finset Dom) (W : Dom → F)

/-- the points of S with g(x) = [W(x)](σ(x)) -/
noncomputable def pass3 (ζ : F) (g : B[X]) : Finset Dom :=
  {x ∈ S | ev g x = ev (aeval σ.sg (rep B ζ (W x))) x}

/-- the points in K -/
noncomputable def up (K : Type) [Field K] [Algebra B K] (x : Dom) : K := algebraMap B K x
lemma up_inj : Function.Injective (up K : Dom → K) :=
  (algebraMap B K).injective.comp Subtype.val_injective

lemma ev_aeval {E : Type} [Field E] [Algebra B E] (s p : E[X]) (x : Dom) :
    ev (aeval s p) x = p.eval (ev s x) := by rw [← comp_eq_aeval, ev, eval_comp, ev]

variable (h3 : Module.finrank B F = 3) {φ : K →ₐ[B] K} {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
  (hφ : ∀ ζ : F, IsGenerator B ζ → Three φ (algebraMap F K ζ))
include h3

lemma rep3 {ζ : F} (hζ : IsGenerator B ζ) (y : F) : (rep B ζ y).natDegree ≤ 2 ∧
    aeval (algebraMap F K ζ) (rep B ζ y) = algebraMap F K y := by
  have := Module.finite_of_finrank_eq_succ h3
  obtain ⟨h1, h2⟩ := rep_spec hζ y
  rw [h3] at h1
  exact ⟨natDegree_le_pred h1, by rw [aeval_algebraMap_apply, h2]⟩

include hZ hφ
lemma countFit (hk : 1 ≤ k) (hS : k + 2 * r ≤ #S) {s : ℕ} (Y : Finset Z) (g : Z → B[X])
    (hg : ∀ z ∈ Y, (g z).natDegree < k ∧ #S ≤ #(pass3 σ S W z (g z)) + r)
    (hs : ∀ z ∈ Y, #(Y.filter fun y : Z => pass3 σ S W y (g y) = pass3 σ S W z (g z)) ≤ s) :
    #Y ≤ ((#S - r) * r * 3 + (s - 1) + 3).choose 3 := by
  let ψ : Fin 3 → K →ₐ[B] K := ![AlgHom.id B K, φ, φ.comp φ]
  have ha : ∀ z : Z, Function.Injective fun j => ψ j (algebraMap F K z) := fun z => by
    convert (hφ z (hZ z z.2)).inj with j
    fin_cases j <;> rfl
  clear_value ψ
  have e : ∀ (z : Z) (g : B[X]), pass (fun (z : Z) j => ψ j (algebraMap F K z)) (σ.sg.map (algebraMap B K))
      (S.image (up K)) (fun j => (up K).extend (fun x => ψ j (algebraMap F K (W x))) 0) z
      (g.map (algebraMap B K)) = (pass3 σ S W z g).image (up K) := fun z g => by
    rw [pass, filter_image]
    refine congrArg _ (filter_congr fun x _ => ?_)
    obtain ⟨h1, h2⟩ := rep3 (K := K) h3 (hZ z z.2) (W x)
    simp only [up_inj.extend_apply, ← h2]
    rw [← lift_eq ψ (fun z : Z => algebraMap F K z) z (ha z) _ h1, ev_aeval]
    simp [up, ev, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
  have c := fun T : Finset Dom => card_image_of_injective T (up_inj (K := K))
  have := count (s := s) (k := k) (r := r) _ ha (fun j => (ψ j).injective.comp ((algebraMap F K).injective.comp
    Subtype.val_injective)) (σ.sg.map (algebraMap B K)) (S.image (up K))
    (fun j => (up K).extend (fun x => ψ j (algebraMap F K (W x))) 0) hk (by rwa [c]) Y
    (fun z => (g z).map (algebraMap B K)) (fun z hz => by rw [e, c, c, natDegree_map]; exact hg z hz)
    fun z hz => by simpa only [e, (image_injective up_inj).eq_iff] using hs z hz
  rwa [c] at this

lemma frac3 (Y : Finset Z) (hY : 27 < #Y) (T : Finset Dom) (hT : k + 4 * μ ≤ #T) (g : Z → B[X])
    (hg : ∀ z ∈ Y, (g z).natDegree < k ∧ pass3 σ S W z (g z) = T) : ∃ Δ P : F[X], Δ.Monic ∧
    Δ.natDegree ≤ 2 ∧ P.degree < (k + 2 * μ : ℕ) ∧
    (∀ x ∈ T, ev (aeval (σ.sg.map (algebraMap B F)) Δ) x * W x = ev P x) ∧ ∀ z ∈ Y,
      σ.sg.map (algebraMap B F) - C z.1 ∣ C (Δ.eval z.1) * (g z).map (algebraMap B F) - P := by
  have := Module.finite_of_finrank_eq_succ h3
  obtain ⟨⟨θ, hθ⟩, -⟩ := card_pos.1 (Nat.zero_lt_of_lt hY)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Dom → B, ∀ x, W x = algebraMap B F (c 0 x) + θ * algebraMap B F (c 1 x) +
      θ ^ 2 * algebraMap B F (c 2 x) := ⟨fun i x => (rep B θ (W x)).coeff i, fun x => by
    conv_lhs => rw [← (rep_spec (hZ θ hθ) (W x)).2, aeval_eq_sum_range' (n := 3)
      (Nat.lt_succ_of_le (rep3 (K := K) h3 (hZ θ hθ) _).1)]
    simp [sum_range_succ, Algebra.smul_def, mul_comm]⟩
  obtain ⟨D, P0, P1, P2, d0, d1, p0, p1, p2, e1, e2⟩ := fraction3 (ι := Y) σ (by rw [Fintype.card_coe]; omega)
    (hφ θ (hZ θ hθ)) (fun z => algebraMap F K z.1) (fun z => hφ _ (hZ _ z.1.2))
    ((algebraMap F K).injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    (fun z => rep B z.1.1 θ) (fun z => rep B z.1.1 (θ ^ 2)) (fun z => rep3 h3 (hZ _ z.1.2) _)
    (fun z => map_pow (algebraMap F K) θ 2 ▸ rep3 h3 (hZ _ z.1.2) _) T hT (c 0) (c 1) (c 2)
    (fun z => g z) (fun z => (hg z z.2).1) fun z x hx => by
      have hz := hZ _ z.1.2
      have := rep_unique hz (q := C (c 0 x) + C (c 1 x) * rep B z.1.1 θ + C (c 2 x) * rep B z.1.1 (θ ^ 2))
        (deg_add_lt (deg_add_lt (degree_C_lt.trans_le (by rw [h3]; decide))
          (deg_mul_lt (natDegree_C _).le (rep_spec hz _).1 le_rfl))
          (deg_mul_lt (natDegree_C _).le (rep_spec hz _).1 le_rfl))
      simp only [map_add, map_mul, aeval_C, (rep_spec hz _).2, mul_comm _ θ, mul_comm _ (θ ^ 2), ← hc] at this
      rw [← (hg z z.2).2] at hx
      rw [(mem_filter.1 hx).2, this]
      simp [mul_comm]
  have mp : ∀ q : B[X], (aeval σ.sg q).map (algebraMap B F) =
      aeval (σ.sg.map (algebraMap B F)) (q.map (algebraMap B F)) := fun q => by
    rw [← comp_eq_aeval, ← comp_eq_aeval, map_comp]
  have dm : ∀ (a : F) {P : B[X]}, P.degree < (k + 2 * μ : ℕ) →
      (C a * P.map (algebraMap B F)).degree < (k + 2 * μ : ℕ) := fun a P h =>
    deg_mul_lt (natDegree_C _).le (by rwa [degree_map]) le_rfl
  refine ⟨D.map (algebraMap B F), C 1 * P0.map (algebraMap B F) + C θ * P1.map (algebraMap B F) +
    C (θ ^ 2) * P2.map (algebraMap B F), d0.map _, natDegree_map_le.trans d1,
    deg_add_lt (deg_add_lt (dm _ p0) (dm _ p1)) (dm _ p2), fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨a, b, c⟩ := e1 x hx
    simp only [← mp, ev_add, ev_mul, ev_C, ev_map, ← a, ← b, ← c, hc, map_mul]; ring
  · have hq : ∀ q : F[X], σ.sg.map (algebraMap B F) - C z.1 ∣
        aeval (σ.sg.map (algebraMap B F)) q - C (q.eval z.1) := fun q => by
      simpa using map_dvd (aeval (σ.sg.map (algebraMap B F))) (X_sub_C_dvd_sub_C_eval (p := q) (a := z.1))
    have e := congrArg (Polynomial.map (algebraMap B F)) (e2 ⟨z, hz⟩)
    simp only [Polynomial.map_add, Polynomial.map_mul, mp] at e
    have a := hq ((rep B z.1 θ).map (algebraMap B F))
    have b := hq ((rep B z.1 (θ ^ 2)).map (algebraMap B F))
    rw [eval_map_algebraMap, (rep_spec (hZ _ z.2) _).2] at a b
    exact (((a.mul_right (P1.map _)).add (b.mul_right (P2.map _))).sub ((hq (D.map _)).mul_right
      ((g z).map _))).trans (dvd_of_eq (by rw [C_1]; linear_combination -e))

/-- **The round of zeta, c = 3.** -/
theorem zeta3 (hk : 1 ≤ k) (hS : k + 2 * r ≤ #S) (hT : k + 4 * μ + r ≤ #S) :
    ∃ L : Finset (Finset Dom × F[X] × F[X]), #L ≤ ((#S - r) * r * 3 + 3).choose 3 ∧
    (∀ t ∈ L, t.1 ⊆ S ∧ #S ≤ #t.1 + r ∧ t.2.1.Monic ∧ t.2.1.natDegree ≤ 2 ∧ t.2.2.degree < (k + 2 * μ : ℕ) ∧
      ∀ x ∈ t.1, ev (aeval (σ.sg.map (algebraMap B F)) t.2.1) x * W x = ev t.2.2 x) ∧
    ∀ (Ψ : F[X] →ₗ[F] F[X]) (h : F[X]) (s : ℕ), (∀ p, Ψ (σ.sg.map (algebraMap B F) * p) = X * Ψ p) →
      27 ≤ s → (∀ t ∈ L, (t.2.1 * h - Ψ t.2.2).natDegree ≤ s) → ∃ bad : Finset Z,
      #bad ≤ ((#S - r) * r * 3 + (s - 1) + 3).choose 3 ∧
      ∀ z ∉ bad, ∀ g : B[X], g.natDegree < k → #S ≤ #(pass3 σ S W z g) + r →
        (Ψ (g.map (algebraMap B F))).eval z.1 = h.eval z.1 →
        ∃ t ∈ L, t.1 = pass3 σ S W z g ∧ t.2.1 * h = Ψ t.2.2 := by
  obtain ⟨Cl, hCl⟩ : ∃ Cl : Finset Z, ∀ z, z ∈ Cl ↔
    ∃ g : B[X], g.natDegree < k ∧ #S ≤ #(pass3 σ S W z g) + r := ⟨univ.filter _, fun z => by simp; rfl⟩
  choose! G hG using fun z => (hCl z).1
  obtain ⟨T, hTz⟩ : ∃ T : Z → Finset Dom, ∀ z : Z, pass3 σ S W z (G z) = T z := ⟨_, fun _ => rfl⟩
  obtain ⟨cls, hcls⟩ : ∃ cls : Finset Dom → Finset Z, ∀ y U, y ∈ cls U ↔ y ∈ Cl ∧ T y = U :=
    ⟨fun U => {z ∈ Cl | T z = U}, fun y U => mem_filter⟩
  have ct := fun s Y => countFit (s := s) σ S W h3 hZ hφ hk hS Y G
  simp only [hTz] at hG ct
  choose! Δ P hΔ using fun U (h : 27 < #(cls U)) => frac3 (k := k) σ S W h3 hZ hφ (cls U) h U (by
      obtain ⟨z, hz⟩ := card_pos.1 (Nat.zero_lt_of_lt h)
      have := (hG z ((hcls _ _).1 hz).1).2
      rw [((hcls _ _).1 hz).2] at this; omega) G
    fun z hz => ⟨(hG z ((hcls _ _).1 hz).1).1, (hTz z).trans ((hcls _ _).1 hz).2⟩
  obtain ⟨L, hL, hL'⟩ : ∃ L : Finset (Finset Dom × F[X] × F[X]), #L ≤ #(Cl.image T) ∧ ∀ t, t ∈ L ↔
      ∃ z ∈ Cl, 27 < #(cls (T z)) ∧ (T z, Δ (T z), P (T z)) = t :=
    ⟨((Cl.image T).filter fun U => 27 < #(cls U)).image fun U => (U, Δ U, P U),
      card_image_le.trans (card_filter_le _ _), fun t => by simp [and_assoc]⟩
  refine ⟨L, hL.trans ?_, fun t ht => ?_, fun Ψ h s hΨ hs hdeg => ?_⟩
  · obtain ⟨Y, hY, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := T) (Cl : Set Z)
      (Cl.image T) (by simp [Set.SurjOn])
    have := ct 1 Y (fun z hz => hG z (hY hz)) fun z hz => card_le_one.2 fun x hx y hy =>
      hi (mem_filter.1 hx).1 (mem_filter.1 hy).1 ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    rw [Nat.sub_self, add_zero] at this
    exact he ▸ card_image_le.trans this
  · obtain ⟨z, hz, hn, rfl⟩ := (hL' t).1 ht
    obtain ⟨h1, h2, h3, h4, -⟩ := hΔ _ hn
    dsimp only
    exact ⟨hTz z ▸ filter_subset _ _, (hG z hz).2, h1, h2, h3, h4⟩
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset Z, ∀ z, z ∈ bad ↔ z ∈ Cl ∧ (27 < #(cls (T z)) →
      Δ (T z) * h - Ψ (P (T z)) ≠ 0 ∧ (Δ (T z) * h - Ψ (P (T z))).eval z.1 = 0) :=
    ⟨Cl.filter _, fun z => mem_filter⟩
  refine ⟨bad, ct s bad (fun z hz => hG z ((hbad z).1 hz).1) fun z hz => ?_,
    fun z hz g hg hc hchk => ?_⟩
  · have hz' := (hbad z).1 hz
    by_cases hn : 27 < #(cls (T z))
    · have h0 := (hz'.2 hn).1
      refine le_trans (card_le_card_of_injOn (t := (Δ (T z) * h - Ψ (P (T z))).roots.toFinset)
        Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn) ((Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans (by simpa only using hdeg _ ((hL' _).2 ⟨z, hz'.1, hn, rfl⟩))))
      obtain ⟨h2, h1⟩ := mem_filter.1 (mem_coe.1 hy)
      have h2 := ((hbad y).1 h2).2
      rw [h1] at h2
      exact mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots h0).2 (h2 hn).2))
    · exact (card_le_card fun y hy => (hcls _ _).2 ⟨((hbad y).1 (mem_filter.1 hy).1).1,
        (mem_filter.1 hy).2⟩).trans ((not_lt.1 hn).trans hs)
  · have hz1 : z ∈ Cl := (hCl z).2 ⟨g, hg, hc⟩
    obtain rfl : g = G z := by
      have h1 := card_union_add_card_inter (pass3 σ S W z g) (pass3 σ S W z (G z))
      have h2 : #(pass3 σ S W z g ∪ pass3 σ S W z (G z)) ≤ #S :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      obtain ⟨h4, h3⟩ := hG z hz1
      rw [← hTz] at h3
      refine sub_eq_zero.1 (eq_zero_of_ev (S := pass3 σ S W z g ∩ pass3 σ S W z (G z)) ((deg_lt_iff _ _).2
        (Or.inr ((natDegree_sub_le _ _).trans_lt (by omega)))) fun x hx => ?_)
      rw [ev_sub, (mem_filter.1 (mem_inter.1 hx).1).2, (mem_filter.1 (mem_inter.1 hx).2).2, sub_self]
    have hz2 := mt (fun h => (hbad z).2 ⟨hz1, h⟩) hz
    push Not at hz2
    obtain ⟨hn, hz2⟩ := hz2
    refine ⟨_, (hL' _).2 ⟨z, hz1, hn, rfl⟩, (hTz z).symm, ?_⟩
    dsimp only
    refine sub_eq_zero.1 (by_contra fun h0 => hz2 h0 ?_)
    obtain ⟨q, hq⟩ := (hΔ _ hn).2.2.2.2 z ((hcls _ _).2 ⟨hz1, rfl⟩)
    have h1 := congrArg (fun p => (Ψ p).eval z.1) hq
    simp only [sub_mul, C_mul', map_sub, map_smul, hΨ, eval_sub, eval_smul, eval_mul, eval_X,
      smul_eq_mul, sub_self, hchk] at h1
    rw [eval_sub, eval_mul, h1]
#print axioms zeta3
end ShortAgreementSets
