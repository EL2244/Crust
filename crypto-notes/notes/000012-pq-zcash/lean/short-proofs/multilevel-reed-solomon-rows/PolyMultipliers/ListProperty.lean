import PolyMultipliers.LateMultipliers
/-! Levels with the list property. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels

variable {B F I W O P Ch Cells : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
  [Fintype Ch] {μ : ℕ}

theorem list_joint (σ : Split B B I μ) {H ℒ r' : ℕ} {naming : Proto P}
    {Λ : P → Finset (W → RatFunc B)} {εζ εz : ℝ≥0} {Z : Finset F}
    {surv : Hand P O F Ch → Cells → Prop} {G : Hand P O F Ch → Cells → B[X]}
    {ψ : Hand P O F Ch → W → B[X]} {solve : Hand P O F Ch → Cells → W → RatFunc B}
    (hΛ : ListProperty σ H ℒ r' naming Λ εζ Z εz surv G ψ solve) {π : P → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Wit : P → O → (W → RatFunc B) → Prop}
    (hπ : ∀ p, #(Λ p) ≤ ℒ → (π p).RBR fun o => ∀ φ ∈ Λ p, ¬ Wit p o φ → ∀ h : degreeLT F H,
      h.1 ∈ Adm o → rat h.1 ≠ foldRat (y o) fun j => σ.cmpRat (φ j.1) j.2)
    {Φ : Hand P O F Ch → B[X] → F}
    (hR : ∀ t : Hand P O F Ch, t.ζ ∈ Z → ∃ d, Realises σ t.ζ (y t.out) d (Φ t) (ψ t)) :
    (frame naming π H (εζ + ℒ * ((H + r' - 1 : ℕ) / #Z)) Z εz Ch).RBR fun t =>
      ∀ f, surv t f → t.h ∈ Adm t.out → Φ t (G t f) = t.h.eval t.ζ → Wit t.past t.out (solve t f) := by
  refine (Proto.rbr_bind _ _).2 (Proto.RBR.mono (fun p hp => ?_) hΛ)
  obtain ⟨h1, h2, h3⟩ := hp
  refine (Proto.rbr_bind _ _).2 ((hπ p h1).mono fun o ho h => ?_)
  have hb : ∀ φ ∈ Λ p, ∃ bad : Finset F, #bad ≤ H + r' - 1 ∧ ∀ ζ ∉ bad, ∀ d Φ Mu,
      Realises σ ζ (y o) d Φ Mu → ∀ g, h.1 ∈ Adm o → Φ g = h.1.eval ζ →
        rat g = ∑ i, rat (Mu i) * φ i → Wit p o φ := fun φ hφ => by
    by_cases hw : h.1 ∈ Adm o → Wit p o φ
    · exact ⟨∅, by simp, fun _ _ _ _ _ _ _ hh _ _ => hw hh⟩
    rw [Classical.not_imp] at hw
    have h0 := ho φ hφ hw.2 h hw.1
    obtain ⟨Δ, Q, a, b, c⟩ := h2 φ hφ
    obtain ⟨bad, b1, b2⟩ := second_sound_masked σ (d := 0) (P := Q) a b one_ne_zero (by simp)
      (fun i => by rw [add_zero, mul_comm r', ← mul_add]; exact (c i).1) (y o) (mem_degreeLT.1 h.2)
      (by simpa only [mul_one, ← fun i => (c i).2] using h0)
    refine ⟨bad, b1, fun ζ hζ d Φ Mu hR g _ hg e => (b2 ζ hζ d Φ Mu hR g hg ?_).elim⟩
    simpa only [mul_one, ← fun i => (c i).2] using e
  choose! bad b1 b2 using hb
  obtain ⟨bζ, c1, c2⟩ := h3 o h
  have hu := Pr_union (Λ p) (fun φ (ζ : Z) => ζ.1 ∈ bad φ) (ε := ((H + r' - 1 : ℕ) : ℝ) / #Z)
    fun φ hφ => by
      rw [Pr_mem]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2
        ((card_le_card inter_subset_right).trans (b1 φ hφ))) (Nat.cast_nonneg _)
  refine ⟨fun ζ => bζ ζ ∨ ∃ φ ∈ Λ p, ζ.1 ∈ bad φ, (Pr_or_le _ _).trans ((add_le_add c1 (hu.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) (by positivity)))).trans_eq (by
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast])),
    fun ζ hζ => ?_⟩
  obtain ⟨bz, d1, d2⟩ := c2 ζ fun h => hζ (Or.inl h)
  refine ⟨bz, d1, fun c hc f hf hh hΦ => ?_⟩
  obtain ⟨e1, e2⟩ := d2 c hc f hf
  obtain ⟨d, hd⟩ := hR ⟨p, o, h, ζ, c⟩ ζ.2
  exact b2 _ e1 ζ (fun h => hζ (Or.inr ⟨_, e1, h⟩)) d _ _ hd _ hh hΦ e2

theorem list_frame (σ : Split B B I μ) {H ℒ r' : ℕ} {naming : Proto P}
    {Λ : P → Finset (W → RatFunc B)} {εζ εz : ℝ≥0} {Z : Finset F}
    {surv : Hand P O F Ch → Cells → Prop} {G : Hand P O F Ch → Cells → B[X]}
    {ψ : Hand P O F Ch → W → B[X]} {solve : Hand P O F Ch → Cells → W → RatFunc B}
    (hΛ : ListProperty σ H ℒ r' naming Λ εζ Z εz surv G ψ solve) {π : P → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Wit : P → O → (W → RatFunc B) → Prop}
    (hπ : ∀ p, ∀ φ ∈ Λ p, (π p).RBR fun o => ¬ Wit p o φ → ∀ h : degreeLT F H,
      h.1 ∈ Adm o → rat h.1 ≠ foldRat (y o) fun j => σ.cmpRat (φ j.1) j.2)
    {Φ : Hand P O F Ch → B[X] → F}
    (hR : ∀ t : Hand P O F Ch, t.ζ ∈ Z → ∃ d, Realises σ t.ζ (y t.out) d (Φ t) (ψ t)) :
    (frame naming (fun p => (π p).times ℒ) H (εζ + ℒ * ((H + r' - 1 : ℕ) / #Z)) Z εz Ch).RBR fun t =>
      ∀ f, surv t f → t.h ∈ Adm t.out → Φ t (G t f) = t.h.eval t.ζ → Wit t.past t.out (solve t f) :=
  list_joint σ hΛ (fun p hp => rbr_scale hp (π p) (hπ p)) hR

theorem list_pinned {Tb Ξ Y O₁ Q Γ : Type} [AddCommGroup Tb] [Module B Tb] [Fintype Ξ] [Fintype Q]
    [Fintype Γ] {T : Finset Tb} {ℒ : ℕ} (hT : #T ≤ ℒ) {pin : Ξ → Tb → Y} {η εq εγ : ℝ≥0}
    (hp : KeepsRank B pin 1 η) {Rel : Tb → Prop} {early : Ξ → Y → Proto O₁}
    {holds : Tb → O₁ → Q → Prop} {rest : Ξ → Y → O₁ → Q → Γ → Proto O} {good : Tb → O → Prop}
    (h₁ : ∀ ξ υ f, ¬ Rel f → (early ξ υ).RBR fun o => Pr (holds f o) ≤ εq)
    (h₂ : ∀ ξ υ o q f, ¬ (holds f o q ∧ pin ξ f = υ) →
      (Proto.coin εγ Γ (rest ξ υ o q)).RBR (good f)) :
    (Proto.coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => (early ξ υ).bind fun o =>
      .coin (εq + ℒ * εγ) (Q × Γ) fun c => (rest ξ υ o c.1 c.2).times ℒ).RBR
      fun o => ∀ f ∈ T, ¬ Rel f → good f o := by
  refine ⟨_, (names_separate η.2 hp (A := (T : Set Tb)) (L := ℒ) (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hT)).trans_eq (by simp),
    fun ξ hξ υ => (Proto.rbr_bind _ _).2 ?_⟩
  have one : (early ξ υ).RBR fun o =>
      Pr (fun q => ∃ f ∈ T, ¬ Rel f ∧ holds f o q ∧ pin ξ f = υ) ≤ εq := by
    by_cases h : ∃ f ∈ T, ¬ Rel f ∧ pin ξ f = υ
    · obtain ⟨f, a, b, c⟩ := h
      refine (h₁ ξ υ f b).mono fun o ho => le_trans ?_ ho
      apply Pr_mono
      rintro q ⟨f', a', -, b', c'⟩
      exact not_not.1 hξ a' a (c'.trans c.symm) ▸ b'
    · exact Proto.rbr_of_forall (fun o => (Pr_false fun q ⟨f, a, b, _, c⟩ =>
        h ⟨f, a, b, c⟩).trans_le εq.2) _
  refine one.mono fun o ho => ⟨fun c => ¬ ((rest ξ υ o c.1 c.2).times ℒ).RBR
    fun o => ∀ f ∈ T, ¬ Rel f → good f o, ?_, fun _ => not_not.1⟩
  refine (Pr_prod_le (Bad := fun q => ∃ f ∈ T, ¬ Rel f ∧ holds f o q ∧ pin ξ f = υ)
    (q := ((ℒ * εγ : ℝ≥0) : ℝ)) zero_le_one (NNReal.coe_nonneg _) (fun _ _ => Pr_le_one _)
    fun q hq => ?_).trans (by rw [mul_one, NNReal.coe_add]; exact add_le_add ho le_rfl)
  obtain ⟨bad, b1, b2⟩ := rbr_scale (A := {f ∈ T | ¬ Rel f}) ((card_filter_le _ _).trans hT)
    (.coin εγ Γ (rest ξ υ o q)) fun f hf => h₂ ξ υ o q f fun h =>
      hq ⟨f, (mem_filter.1 hf).1, (mem_filter.1 hf).2, h⟩
  refine le_trans ?_ b1
  apply Pr_mono
  exact fun γ hn => by_contra fun hb => hn ((b2 γ hb).mono fun _ ho f a b =>
    ho f (mem_filter.2 ⟨a, b⟩))

theorem pins_keepRank {Tb Ξ Y : Type} [AddCommGroup Tb] [Module B Tb] [AddCommGroup Y] [Fintype Ξ]
    {l : Ξ → Tb →+ Y} {η : ℝ} (h : ∀ f ≠ 0, Pr (fun ξ => l ξ f = 0) ≤ η) (τ : ℕ) :
    KeepsRank B (fun (ξ : Fin τ → Ξ) f i => l (ξ i) f) 1 (η ^ τ) := by
  intro g₀ g hg
  refine le_trans ?_ (pow_le_pow_left₀ (Pr_nonneg _) (h _ (hg.ne_zero 0)) τ)
  rw [← Fin.prod_const, ← Pr_pi]
  convert Pr_mono (α := Fin τ → Ξ) (F := fun ξ => ∀ i, l (ξ i) (g 0 - g₀) = 0) ?_
  intro ξ e i
  rw [map_sub, sub_eq_zero]
  exact congrFun (e 0) i

theorem row_list {Dom : Finset B} {As : ℕ} [FiniteDimensional B F] (σ : Split B B I μ) {H t d ℒ : ℕ} {εz : ℝ≥0}
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hd : d ≤ t)
    (hA : μ * H + t + 2 * (finrank B F * μ) + d ≤ As)
    (hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
      Pr (fun χ => ¬ ForAllResponses (μ * H + finrank B F * μ + t) As U₀ U (fun _ => z χ)
        (CommonDenom (μ * H + finrank B F * μ) d U)) ≤ εz)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) {Mu : O → F → W → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ finrank B F * μ + t)
    (A : Solver (μ * H + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W → Dom → B) O F Ch) i => Mu p.out p.ζ i + m p.ζ * z p.late i
    ∃ Λ, ListProperty σ H ℒ (finrank B F + d) (.send (W → Dom → B) .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (μ * H + finrank B F * μ + t : ℕ) ∧
        As ≤ #(passing univ p.past (ψ p) G))
      (fun _ G => G) ψ fun p G i => A.fracs (fun i _ x => ev (m p.ζ) x * p.past i x)
        (passing univ p.past (ψ p) G) (i, ()) / rat (m p.ζ) := by
  intro m ψ
  let Ls : (W → Dom → B) → Set (W → RatFunc B) := fun U => {φ | ∃ (ζ : F) (S : Finset Dom) (D : B[X])
    (P : W → B[X]), As ≤ #S ∧ Frac (μ * H + finrank B F * μ) d S (fun i x => ev (m ζ) x * U i x) D P ∧
    φ = fun i => rat (P i) / rat (m ζ * D)}
  have hl : ∀ U, (Ls U).encard ≤ ℒ := fun U => by
    refine le_trans (Set.encard_le_encard ?_) ((fracList_le (k := μ * H) U
      (d := finrank B F * μ + d) (a := As) (by omega)).trans (by exact_mod_cast hℒ))
    rintro φ ⟨ζ, S, D, P, a, b, c⟩
    exact ⟨S, _, P, a, b.unmask (mask_ne σ ζ) (mask_deg σ ζ), c⟩
  have hf := fun U => Set.finite_of_encard_le_coe (hl U)
  refine ⟨fun U => (hf U).toFinset, fun U => ⟨?_, fun φ hφ => ?_, fun o h =>
    Proto.rbr_coin_of_forall fun ζ => ?_⟩⟩
  · have := hl U
    rwa [(hf U).encard_eq_coe_toFinset_card, Nat.cast_le] at this
  · obtain ⟨ζ, S, D, P, -, b, rfl⟩ := (hf U).mem_toFinset.1 hφ
    obtain ⟨N, D', hN, h1, e, -, h2⟩ := σ.components (B₀ := B) b.ne b.degD
    rw [finrank_self, one_mul] at h1 h2
    have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
    refine ⟨minpoly B ζ * N, fun i => D' * P i, mul_ne_zero (minpoly.ne_zero_of_finite B ζ) hN.ne_zero,
      natDegree_mul_le_of_le (minpoly.natDegree_le _) h1, fun i => ⟨?_, ?_⟩⟩
    · dsimp only
      rw [← σ.asm_cmp (D' * P i), ← add_assoc]
      exact σ.asm_deg (h2 (H + finrank B F) _ (by rw [mul_add, mul_comm μ (finrank B F)]; exact b.degP i))
    · have := rat_ne hD'
      rw [map_mul, ← e, ← mul_assoc, mul_comm _ D']
      simp only [rat, map_mul _ D'] at this ⊢
      rw [mul_div_mul_left _ _ this]
  refine ⟨_, hC (fun _ _ x => ∑ i, ev (Mu o ζ i) x * U i x) (fun i _ x => ev (m ζ) x * U i x)
    ⟨_, fun _ => Mu o ζ, mask_ne σ ζ.1, mask_deg σ ζ.1, mask_root σ (hZ ζ ζ.2), fun _ => hM o ζ ζ.2,
      fun _ _ x => by simp [m, mul_sum, mul_left_comm]⟩, fun χ hχ G ⟨hG, hS⟩ => ?_⟩
  have hF' := A.spec _ _ (not_not.1 hχ (fun _ _ => G) (fun _ _ => hG) _ (fun x hx => by
    simpa [mem_agree, passing, ψ, add_mul, sum_add_distrib, mul_assoc, mul_left_comm] using hx) hS)
  dsimp only [Solver.fracs] at hS hF' ⊢
  generalize A.D _ _ = D₀ at hF' ⊢
  generalize A.P _ _ = P₀ at hF' ⊢
  have hF : Frac (μ * H + finrank B F * μ) d _ (fun i x => ev (m ζ) x * U i x) D₀ fun i => P₀ (i, ()) :=
    ⟨hF'.ne, hF'.degD, fun i => hF'.degP (i, ()), fun i => hF'.eq (i, ())⟩
  have e : ∀ i, rat (P₀ (i, ())) / rat D₀ / rat (m ζ) = rat (P₀ (i, ())) / rat (m ζ * D₀) := fun i => by
    rw [div_div, mul_comm (m ζ)]; exact congrArg _ (map_mul _ _ _).symm
  simp only [e]
  refine ⟨(hf U).mem_toFinset.2 ⟨ζ.1, _, _, _, hS, hF, rfl⟩, by_contra fun hn => ?_⟩
  have := passing_lt (hF.unmask (mask_ne σ _) (mask_deg σ _)) (fun i => natDegree_add_le_of_degree_le
    (hM o ζ ζ.2 i) (natDegree_mul_le_of_le (mask_deg σ ζ.1) (hz χ i))) (add_assoc (μ * H) _ t ▸ hG) hn
  simp only [passing, ψ, m, filter_filter, and_self] at this hS
  omega
end PolyMultLevels
