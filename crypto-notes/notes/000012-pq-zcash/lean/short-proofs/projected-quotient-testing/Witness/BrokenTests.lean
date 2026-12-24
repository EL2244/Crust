import Statements
import StaggeredStatements
/-! Each ingredient of `Names` is needed: without the gap, the fractions, the sample or the threshold it is false. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest.Witness
open PolyMultLevels (Pr IsGenerator)

lemma exists_not {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} {ε : ℝ} (h : Pr E ≤ ε) (h1 : ε < 1) :
    ∃ a, ¬ E a := by
  by_contra c
  rw [PolyMultLevels.Pr_congr (F := fun _ => True) fun a => iff_true_intro (not_not.1 (not_exists.1 c a))] at h
  simp [Pr] at h
  linarith

lemma gap_unit {B : Type} [Field B] (c : ℕ) : Gap B PUnit c := gap_iff.2 fun _ _ _ _ _ => rfl

variable {B W ι Ω : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω] [Nonempty Ω]
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
  {d s As r r₀ c' : ℕ} {x : ι → B} {ε₁ εγ : ℝ}

lemma frac_one (f : W → B[X]) : IsFrac ((1, f) : Vec B W) := ⟨monic_one, fun _ h _ => isUnit_of_dvd_one h⟩

/-- A false final claim of order `m` forces `εγ ≥ Q^(-s m)`: the gap and the last term of `epsG` are needed. -/
theorem needs_gap (hg : ∀ o, Gap B (R o) 2) {S : Finset ι} (hS : Tr x S) (hA : #S = As) (hd : d < As)
    {R' : Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
    (h2 : Gap B R' 2) (hc : Gap B R' c') {v₀ : R'} (hv : v₀ ≠ 0) (h1 : ε₁ < 1) (hγ : εγ < 1)
    (h : Names d x (fun _ _ => 0) ψ s As r r₀ c' ∅ ε₁ εγ) :
    1 / (Fintype.card B : ℝ) ^ (s * ord B v₀) ≤ εγ := by
  obtain ⟨o, ho⟩ := exists_not h h1
  obtain ⟨φs, a, b⟩ := not_not.1 ho 0
  have n : φs = some (1, 0) := by
    refine honest_name (d := d) (r₀ := r₀) (m := r) (s := s) (ψ := ψ o) (ψ' := fun _ => (0 : R')) (f := 0) (hg o) h2
      (fun i => by simpa using WithBot.bot_lt_coe _) hS (hA ▸ hd) (fun φ h => (a φ h).1) ?_
    have := (b R' hc (fun _ => 0) 0).trans_lt hγ
    simpa [hA] using this
  have p := false_claim (d := d) (s := s) (U := fun (_ : ι) (_ : W) => (0 : B)) (f := 0)
    (ψ := fun i => (ψ o i, (0 : R'))) ((hg o).prod h2) hS (by simp) (by simp) (0, v₀)
  have q : ord B ((0, v₀) : R o × R') ≤ ord B v₀ := ord_map_le (B := B) (LinearMap.inr B[X] (R o) R') v₀
  have Q1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
  refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ Q1 (Nat.mul_le_mul_left _ q)))
    (p.trans ((PolyMultLevels.Pr_mono fun γ ⟨g, hg⟩ k => ?_).trans (b R' hc (fun _ => 0) v₀)))
  obtain ⟨φ, m, -, z, -⟩ := k g S hS hA (by simpa using hg)
  rw [n] at m
  obtain rfl := Option.some.inj m
  simp [defect_apply, hv] at z

/-- Rows with a pole force `εγ ≥ Q^(-s)` if only polynomials (`r₀ = 0`) may be named. -/
theorem needs_fractions [Nonempty W] (hg : ∀ o, Gap B (R o) 2) {S : Finset ι} (hS : Tr x S) (hA : #S = As)
    (hd : d + 2 ≤ As) {θ : B} (hθ : ∀ p ∈ S, x p ≠ θ) (h1 : ε₁ < 1)
    (h : Names d x (fun p _ => 1 / (x p - θ)) ψ s As r 0 c' ∅ ε₁ εγ) : 1 / (Fintype.card B : ℝ) ^ s ≤ εγ := by
  obtain ⟨o, ho⟩ := exists_not h h1
  let v : R o := inv (X - C θ : B[X]) (∑ i, ψ o i)
  obtain ⟨φs, a, b⟩ := not_not.1 ho v
  have hv : (X - C θ : B[X]) • ((v, 0) : R o × PUnit) = ∑ i, (1 : B[X]) • ((ψ o i, 0) : R o × PUnit) := by
    refine Prod.ext ?_ rfl
    exact (smul_inv ((hg o).lin θ) (∑ i, ψ o i)).trans (by simp [Prod.fst_sum])
  have p := pole (d := d) (s := s) (U := fun p (_ : W) => 1 / (x p - θ)) (P := fun _ => 1) ((hg o).prod (gap_unit 2))
    hS (by simp) hθ (by simp) hv
  refine p.trans ((PolyMultLevels.Pr_mono fun γ ⟨g, hg⟩ k => ?_).trans (b PUnit (gap_unit _) (fun _ => 0) 0))
  obtain ⟨φ, m, ⟨n, -⟩, -, -, z⟩ := k g S hS hA hg
  obtain ⟨f, e⟩ := z (X - C θ, fun _ => 1) (mem_NS.2 ⟨⟨by
      rw [degree_X_sub_C]; exact_mod_cast (show 1 < #S - d by omega),
    fun i => by rw [degree_one]; exact_mod_cast (show 0 < d + (#S - d) by omega),
    fun p hp i => by have := sub_ne_zero.2 (hθ p hp); simp [this]⟩, by rw [defect_apply, hv, sub_self], by simp⟩)
  have e1 : X - C θ = f * φ.1 := congrArg Prod.fst e
  have e2 : (1 : B[X]) = f * φ.2 (Classical.arbitrary W) := congrFun (congrArg Prod.snd e) _
  have d1 : φ.1 = 1 := (a φ m).1.1.natDegree_eq_zero.1 (by unfold nrm at n; omega)
  rw [d1, mul_one] at e1
  exact not_isUnit_X_sub_C θ (e1 ▸ IsUnit.of_mul_eq_one _ e2.symm)

/-- Without a sample (`ψ = 0`) nothing is named once two disjoint sets of `A` points exist. -/
theorem needs_sample [Nonempty W] {S T : Finset ι} (hS : Tr x S) (hT : Tr x T) (hA : #S = As) (hA' : #T = As)
    (hD : Disjoint S T) (hd : d < As) (h1 : ε₁ < 1) (hγ : εγ < 1) :
    ¬ Names d x (fun p (_ : W) => if p ∈ S then (0 : B) else 1) (fun o _ => (0 : R o)) s As r r₀ c' ∅ ε₁ εγ := fun h => by
  obtain ⟨o, ho⟩ := exists_not h h1
  obtain ⟨φs, a, b⟩ := not_not.1 ho 0
  obtain ⟨γ, k⟩ := exists_not (b PUnit (gap_unit _) (fun _ => 0) 0) hγ
  have ag : ∀ p, Agrees d x (fun p (_ : W) => if p ∈ S then (0 : B) else 1) ∅
      (fun _ => ((0, 0) : R o × PUnit)) (0, 0) γ 0 p := fun p a => by
    have : word x (fun p (_ : W) => if p ∈ S then (0 : B) else 1) ∅ (fun _ => ((0, 0) : R o × PUnit)) (0, 0) p = 0 :=
      Prod.ext (by simp only [word, quo, defect_apply, Prod.mk_zero_zero, smul_zero, sum_const_zero, sub_zero,
        map_zero, Prod.fst_zero]) (Subsingleton.elim _ _)
    rw [this]; simp
  have key : ∀ (c : B) (E : Finset ι), Tr x E → #E = As → (∀ p ∈ E, (if p ∈ S then (0 : B) else 1) = c) →
      φs = some (1, fun _ => C c) := fun c E e1 e2 e3 => by
    obtain ⟨φ, m, -, -, -, z⟩ := not_not.1 k 0 E e1 e2 fun p _ => ag p
    obtain ⟨f, e⟩ := z (1, fun _ => C c) (mem_NS.2 ⟨⟨by
        rw [degree_one]; exact_mod_cast (show 0 < #E - d by omega),
      fun i => degree_C_le.trans_lt (by exact_mod_cast (show 0 < d + (#E - d) by omega)),
      fun p hp i => by simp [e3 p hp]⟩, by
        simp only [defect_apply, Prod.mk_zero_zero, smul_zero, sum_const_zero, sub_zero], by simp⟩)
    rw [Option.mem_def.1 m, frac_unique (frac_one _) (a φ m).1 one_ne_zero ((one_smul _ _).trans e)]
  have e := (key 0 S hS hA fun p hp => if_pos hp).symm.trans
    (key 1 T hT hA' fun p hp => if_neg (disjoint_right.1 hD hp))
  have := congrFun (congrArg Prod.snd (Option.some.inj e)) (Classical.arbitrary W)
  simp at this

/-- At the threshold `A = k - 1` nothing is found. -/
theorem needs_threshold {U : ι → W → B} {S : Finset ι} (hS : Tr x S) (hA : #S = d) (h1 : ε₁ < 1) (hγ : εγ < 1) :
    ¬ Names d x U ψ s d r r₀ c' ∅ ε₁ εγ := fun h => by
  obtain ⟨o, ho⟩ := exists_not h h1
  obtain ⟨φs, -, b⟩ := not_not.1 ho 0
  obtain ⟨γ, k⟩ := exists_not (b PUnit (gap_unit _) (fun _ => 0) 0) hγ
  obtain ⟨g, hg⟩ := interp_points (U := U) (ψ := fun i => ((ψ o i, 0) : R o × PUnit)) (v := (0, 0)) ∅ hS hA.le γ
  obtain ⟨φ, -, -, -, z, -⟩ := not_not.1 k g S hS hA hg
  refine z ((Submodule.eq_bot_iff _).2 fun χ hχ => Lev_det hS (by omega) (NS_le hχ) ?_)
  have := (NS_le hχ).1
  rw [hA, Nat.sub_self] at this
  exact degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 this)

/-- At the running example (`ε₁ = 2^-128`, `εγ = 2^-125`, any sample of gap 2): `Names` is false for final claims of
gap 3 in place of 4, and for `r₀ = 0` in place of 3. -/
theorem example_mutants_false [Nonempty W] {F : Type} [Field F] [Algebra B F] [Fintype F] {Dom : Finset B}
    (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 3) (hn : #Dom = 230685) (hg : ∀ o, Gap B (R o) 2) :
    ¬ (∀ U : Dom → W → B, Names 413 Subtype.val U ψ 1 729 174 3 3 ∅ (1 / 2 ^ 128) (1 / 2 ^ 125)) ∧
    ¬ (∀ U : Dom → W → B, Names 413 Subtype.val U ψ 1 729 174 0 4 ∅ (1 / 2 ^ 128) (1 / 2 ^ 125)) := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset Dom)) (n := 729) (by simp [hn])
  have t : Tr (Subtype.val : Dom → B) S := Subtype.val_injective.injOn
  constructor <;> intro h
  · obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element_of_finite_top B F
    have g := gap_field (B := B) (ξ := ζ) hζ
    have o : ord B (AEval.of B F ζ 1) ≤ 3 := (ord_le (minp_ne ζ) (by
      rw [← AEval.of_aeval_smul, minpoly.aeval, zero_smul, map_zero])).trans ((gen_deg hζ).trans hF).le
    have := needs_gap hg t hS (by norm_num) (g.mono (by omega)) (hF ▸ g) (v₀ := AEval.of B F ζ 1)
      (by simp) (by norm_num) (by norm_num) (h _)
    rw [hB] at this
    have := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left 1 o))).trans this
    norm_num at this
  · obtain ⟨θ, -, hθ⟩ := exists_mem_notMem_of_card_lt_card (s := Dom) (t := univ) (by rw [card_univ, hB, hn]; norm_num)
    have := needs_fractions hg t hS (by norm_num) (θ := θ) (fun p _ e => hθ (e ▸ p.2)) (by norm_num) (h _)
    rw [hB] at this
    norm_num at this

/-- The hypotheses of `main_theorem_example` hold together. -/
theorem main_example_exists : ∃ (B K : Type) (_ : Field B) (_ : Fintype B) (_ : Field K) (_ : Fintype K)
    (_ : Algebra B K) (Dom : Finset B), Fintype.card B = 2 ^ 32 ∧ #Dom = 230685 ∧ finrank B K = 242 ∧
      (gens B K).Nonempty := by
  obtain ⟨B, K, _, _, _, _, _, hB, hK⟩ := fields_exist (L := 32) (e := 242) (by norm_num)
  obtain ⟨Dom, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := 230685) (by rw [card_univ, hB]; norm_num)
  obtain ⟨ξ, h⟩ := Field.exists_primitive_element_of_finite_top B K
  exact ⟨B, K, _, _, _, _, _, Dom, hB, hn, hK, ξ, mem_filter.2 ⟨mem_univ _, h⟩⟩
end ProjQuotientTest.Witness
