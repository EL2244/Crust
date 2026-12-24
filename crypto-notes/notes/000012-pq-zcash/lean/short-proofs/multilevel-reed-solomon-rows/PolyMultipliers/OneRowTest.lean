import PolyMultipliers.LateMultipliers
/-! One row for test and claim: denominators give a list. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I W O St Ch : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
  [Fintype Ch] {Dom : Finset B} {μ H : ℕ}

theorem Counts.low {K M : Type} [Field K] [Algebra B K] [Fintype M] {s N As k r : ℕ} {ε : ℝ}
    {mean : ℕ → ℝ} {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B} {z : Ch → Fin s → W → K[X]}
    (h : Counts U₀ U z N As k r ε mean) (hN : N ≤ As) (ν₀ : ℕ) :
    Pr (fun χ => ¬ ForAllResponses N As U₀ U (z χ) (CommonDenom k ν₀ U)) ≤
      ε + ∑ ν ∈ Icc (ν₀ + 1) r, mean ν := by
  refine le_trans ?_ ((h.high (ν₀ + 1) one_pos).trans_eq (by rw [Nat.cast_one, div_one]))
  apply Pr_mono
  refine fun χ hn ⟨c2, c3⟩ => hn fun g hg S hS hA => ?_
  have hl := hA.trans (card_le_card hS)
  have hcd := c2 g hg _ Subset.rfl hl
  have ex : ∃ ν, CommonDenom k ν U (agree U₀ U (z χ) g) := ⟨r, hcd⟩
  have hle : Nat.find ex ≤ ν₀ := not_lt.1 fun hlt => by
    have h1 := sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c3) _ (mem_Icc.2 ⟨hlt, Nat.find_min' ex hcd⟩)
    rw [Set.ncard_eq_zero ((Set.finite_of_encard_le_coe (live_le hN)).subset
      fun g hg => hg.1), Set.eq_empty_iff_forall_notMem] at h1
    exact h1 (fun a c => ⟨g a c, mem_degreeLT.2 (hg a c)⟩)
      ⟨hl, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨D, hD⟩ := Nat.find_spec ex
  exact ⟨D, fun i => (hD i).imp fun _ h => (h.mono hle).subset hS⟩

theorem invalid_rare {Q : Type} [Fintype Q] {Θ : ℕ} {εq : ℝ} {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {eqs : Prop}
    {pass : Dom → Prop} (h : ¬ (eqs ∧ Θ < #{x | pass x})) :
    Pr (fun q => eqs ∧ ∀ x ∈ pts q, pass x) ≤ εq := by
  by_cases h0 : eqs
  · refine le_trans ?_ (hq {x | pass x} (not_lt.1 fun hc => h ⟨h0, hc⟩))
    apply Pr_mono
    exact fun q hq x hx => mem_filter.2 ⟨mem_univ _, hq.2 x hx⟩
  · exact (Pr_false fun q hq => h0 hq.1).trans_le ((Pr_nonneg _).trans (hq ∅ (by simp)))

theorem next_valid {Q J : Type} [Fintype Q] [Fintype J] [Fintype F] {l n H Θ : ℕ} {εq : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      eqs f ∧ ∀ x ∈ pts q, pass f x) :
    S1 (fun f => eqs f ∧ Θ < #{x | pass f x}) (handDown εq w v) (fun o j => eqw o.1 (idx j))
      fun o => {h | o.2.1 h = o.2.2} := by
  refine handDown_tables idx w v fun f hf => ?_
  by_cases h0 : eqs f
  · refine le_trans ?_ (hq {x | pass f x} (not_lt.1 fun hc => hf ⟨h0, hc⟩))
    apply Pr_mono
    exact fun q hq x hx => mem_filter.2 ⟨mem_univ _, (h f q hq).2 x hx⟩
  · exact (Pr_false fun q hq => h0 (h f q hq).1).trans_le εq.2

variable [FiniteDimensional B F] (σ : Split B B I μ)
theorem row_sound {t ν₀ As ℒ : ℕ} {εz : ℝ} {ε' : ℝ≥0} {z : Ch → W → B[X]}
    (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hν : ν₀ ≤ t)
    (hA : μ * H + t + 2 * (finrank B F * μ) + ν₀ ≤ As)
    (hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + ν₀)) ≤ ℒ)
    (hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
      Pr (fun χ => ¬ ForAllResponses (μ * H + finrank B F * μ + t) As U₀ U (fun _ => z χ)
        (CommonDenom (μ * H + finrank B F * μ) ν₀ U)) ≤ εz)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) {π : St → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm) {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (finrank B F * μ + t) (Φ o ζ) (Mu o ζ))
    (pr : Projection B H) (hε : ℒ * (((H + finrank B F + ν₀ - 1 : ℕ) : ℝ) / #Z) + εz ≤ ε') :
    (late W Dom (fun st => (π st).times ℒ) H ε' Z Ch).RBR fun p =>
      let m := aeval σ.sg (minpoly B p.ζ)
      ∀ G : B[X], G.degree < (μ * H + finrank B F * μ + t : ℕ) → p.h ∈ Adm p.out →
        Φ p.out p.ζ G = p.h.eval p.ζ →
        let S := passing univ p.U (fun i => Mu p.out p.ζ i + m * z p.χ i) G
        As ≤ #S → (∃ D, Denom (μ * H + finrank B F * μ) ν₀ S (fun i x => ev m x * p.U i x) D) ∧
          ∀ D P, Frac (μ * H + finrank B F * μ) ν₀ S (fun i x => ev m x * p.U i x) D P →
            Rel p.st fun j => pr.pr (σ.cmpRat (rat (P j.1) / rat (m * D)) j.2) := by
  intro U st
  let Ls : Set (W → RatFunc B) := {φ | (∃ (ζ : F) (S : Finset Dom) (D : B[X]) (P : W → B[X]),
    As ≤ #S ∧ Frac (μ * H + finrank B F * μ) ν₀ S (fun i x => ev (aeval σ.sg (minpoly B ζ)) x * U i x) D P ∧
    φ = fun i => rat (P i) / rat (aeval σ.sg (minpoly B ζ) * D)) ∧
    ¬ Rel st fun j => pr.pr (σ.cmpRat (φ j.1) j.2)}
  have hl : Ls.encard ≤ ℒ := by
    refine le_trans (Set.encard_le_encard ?_) ((fracList_le (k := μ * H) U
      (d := finrank B F * μ + ν₀) (a := As) (by omega)).trans (by exact_mod_cast hℒ))
    rintro φ ⟨⟨ζ, S, D, P, a, b, c⟩, -⟩
    exact ⟨S, _, P, a, b.unmask (mask_ne σ ζ) (mask_deg σ ζ), c⟩
  have hf := Set.finite_of_encard_le_coe hl
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le] at hl
  refine (Proto.rbr_bind _ _).2 ((rbr_scale hl (π st) fun φ hφ => avoid_proj pr (s1 st)
    (φ := fun j => σ.cmpRat (φ j.1) j.2) (hf.mem_toFinset.1 hφ).2).mono fun o ho h => ?_)
  by_cases hh : h.1 ∈ Adm o
  swap
  · refine Proto.rbr_coin_of_forall fun c => ?_
    exact fun G _ ha => (hh ha).elim
  have hb : ∀ φ ∈ hf.toFinset, ∃ bad : Finset F, #bad ≤ H + finrank B F + ν₀ - 1 ∧ ∀ ζ ∉ bad,
      ∀ d' Φ Mu, Realises σ ζ (y o) d' Φ Mu → ∀ g, Φ g = h.1.eval ζ →
        rat g ≠ ∑ i, rat (Mu i) * φ i := fun φ hφ => by
    have h0 := ho φ hφ h hh
    obtain ⟨⟨ζ, S, D, P, -, b, rfl⟩, -⟩ := hf.mem_toFinset.1 hφ
    exact second_sound_masked σ (minpoly.ne_zero_of_finite B ζ) (minpoly.natDegree_le _) b.ne b.degD
      b.degP _ (mem_degreeLT.1 h.2) h0
  choose! bad b1 b2 using hb
  let off : F → Fin 1 → Unit → Dom → B := fun ζ _ _ x => ∑ i, ev (Mu o ζ i) x * U i x
  let row : F → W → Unit → Dom → B := fun ζ i _ x => ev (aeval σ.sg (minpoly B ζ)) x * U i x
  have hi : ∀ ζ : Z, _ := fun ζ => hC (off ζ) (row ζ) ⟨_, fun _ => Mu o ζ, mask_ne σ ζ.1, mask_deg σ ζ.1,
    mask_root σ (hZ ζ ζ.2), fun _ => (hR o ζ ζ.2).deg, fun _ _ x => by
      simp [off, row, mul_sum, mul_left_comm]⟩
  have h0 := (Pr_nonneg _).trans (hC 0 0 ⟨1, 0, by simp⟩)
  refine ⟨fun c => (∃ φ ∈ hf.toFinset, c.1.1 ∈ bad φ) ∨ ¬ ForAllResponses (μ * H + finrank B F * μ + t)
    As (off c.1) (row c.1) (fun _ => z c.2) (CommonDenom (μ * H + finrank B F * μ) ν₀ (row c.1)),
    (Pr_or_le _ _).trans (le_trans (add_le_add
        ((Pr_fst fun ζ : Z => ∃ φ ∈ hf.toFinset, ζ.1 ∈ bad φ).trans ?_) ?_) hε), ?_⟩
  · refine (Pr_union _ (fun φ (ζ : Z) => ζ.1 ∈ bad φ) (ε := ((H + finrank B F + ν₀ - 1 : ℕ) : ℝ) / #Z)
      fun φ hφ => ?_).trans (by gcongr)
    rw [Pr_mem]
    gcongr
    exact (card_le_card inter_subset_right).trans (b1 φ hφ)
  · exact Pr_prod_le' h0 hi
  rintro ⟨ζ, χ⟩ hc G hG - hΦ
  rw [not_or, not_not] at hc
  obtain ⟨c1, c2⟩ := hc
  dsimp only at hΦ c1 c2 ⊢
  have eS : agree (off ζ) (row ζ) (fun _ => z χ) (fun _ _ => G) =
      passing univ U (fun i => Mu o ζ i + aeval σ.sg (minpoly B ζ.1) * z χ i) G := by
    ext x
    simp [mem_agree, passing, off, row, add_mul, sum_add_distrib, mul_assoc, mul_left_comm]
  intro hS
  have hcd := c2 (fun _ _ => G) (fun _ _ => hG) _ eS.ge hS
  obtain ⟨A⟩ := solver_exists (Dom := Dom) (W := W) (M := Unit) (μ * H + finrank B F * μ) ν₀
  have hF' := A.spec _ _ hcd
  generalize A.D _ _ = D₀ at hF'
  generalize A.P _ _ = P₀ at hF'
  have hF : Frac (μ * H + finrank B F * μ) ν₀ _
      (fun i x => ev (aeval σ.sg (minpoly B ζ.1)) x * U i x) D₀ fun i => P₀ (i, ()) :=
    ⟨hF'.ne, hF'.degD, fun i => hF'.degP (i, ()), fun i => hF'.eq (i, ())⟩
  refine ⟨⟨_, _, hF⟩, fun D P hP => by_contra fun hn => ?_⟩
  have e : ∀ i, rat (P i) / rat (aeval σ.sg (minpoly B ζ.1) * D) =
      rat (P₀ (i, ())) / rat (aeval σ.sg (minpoly B ζ.1) * D₀) := fun i => by
    have := hP.fracs_eq hF (by omega) i
    simp only [rat, map_mul, div_mul_eq_div_div_swap] at this ⊢
    rw [this]
  simp only [e] at hn
  have hm := hf.mem_toFinset.2 ⟨⟨ζ.1, _, _, _, hS, hF, rfl⟩, hn⟩
  have hl := (hR o ζ ζ.2).late (hz χ)
  have := passing_lt (hF.unmask (mask_ne σ _) (mask_deg σ _)) hl.deg (add_assoc (μ * H) _ t ▸ hG)
    (b2 _ hm ζ (fun h => c1 ⟨_, hm, h⟩) _ _ _ hl G hΦ)
  simp only [passing, filter_filter, and_self] at this hS
  omega
end PolyMultLevels
