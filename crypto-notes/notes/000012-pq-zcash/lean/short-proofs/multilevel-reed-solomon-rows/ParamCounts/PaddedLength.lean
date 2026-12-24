import ParamCounts.DeferredTowerDefinitions
import PolyMultipliers.ListProperty
import PolyMultipliers.PackedRows
import PolyMultipliers.WholeTowers
/-! The list lemma and one-row levels with a padded length, with `k` in place of `μ H`. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {B F I W Ch St O Q Wit : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
  [Fintype Ch] [Fintype Q] {Dom : Finset B} [FiniteDimensional B F] {μ H : ℕ}

theorem pad_list (σ : Split B B I μ) {As k s t d ℒ : ℕ} {εz : ℝ≥0} (hk : k ≤ μ * (H + s))
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hd : d ≤ t)
    (hA : k + t + 2 * (finrank B F * μ) + d ≤ As)
    (hℒ : pack Dom As (k + 2 * (finrank B F * μ + d)) ≤ ℒ)
    {Z : Finset F} {Mu : O → F → W → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ finrank B F * μ + t)
    (hC : ∀ (U : W → Dom → B) o, ∀ ζ ∈ Z,
      let row := fun i (_ : Unit) x => ev (aeval σ.sg (minpoly B ζ)) x * U i x
      Pr (fun χ => ¬ ForAllResponses (k + finrank B F * μ + t) As
        (fun (_ : Fin 1) _ x => ∑ i, ev (Mu o ζ i) x * U i x) row (fun _ => z χ)
        (CommonDenom (k + finrank B F * μ) d row)) ≤ εz)
    (A : Solver (k + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W → Dom → B) O F Ch) i => Mu p.out p.ζ i + m p.ζ * z p.late i
    ∃ Λ : (W → Dom → B) → Finset (W → RatFunc B), (∀ U, ↑(Λ U) = Fr σ Z (k + finrank B F * μ) d As U) ∧
      ListProperty σ H ℒ (finrank B F + s + d) (.send (W → Dom → B) .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (k + finrank B F * μ + t : ℕ) ∧
        As ≤ #(passing univ p.past (ψ p) G))
      (fun _ G => G) ψ fun p G i => A.fracs (fun i _ x => ev (m p.ζ) x * p.past i x)
        (passing univ p.past (ψ p) G) (i, ()) / rat (m p.ζ) := by
  intro m ψ
  let Ls : (W → Dom → B) → Set (W → RatFunc B) := Fr σ Z (k + finrank B F * μ) d As
  have hl : ∀ U, (Ls U).encard ≤ ℒ := fun U => by
    refine le_trans (Set.encard_le_encard ?_) ((fracList_le (k := k) U
      (d := finrank B F * μ + d) (a := As) (by omega)).trans (by exact_mod_cast hℒ))
    rintro φ ⟨ζ, -, S, D, P, a, b, c⟩
    exact ⟨S, _, P, a, b.unmask (mask_ne σ ζ) (mask_deg σ ζ), c⟩
  have hf := fun U => Set.finite_of_encard_le_coe (hl U)
  refine ⟨fun U => (hf U).toFinset, fun U => (hf U).coe_toFinset, fun U => ⟨?_, fun φ hφ => ?_, fun o h =>
    Proto.rbr_coin_of_forall fun ζ => ?_⟩⟩
  · have := hl U
    rwa [(hf U).encard_eq_coe_toFinset_card, Nat.cast_le] at this
  · obtain ⟨ζ, -, S, D, P, -, b, rfl⟩ := (hf U).mem_toFinset.1 hφ
    obtain ⟨N, D', hN, h1, e, -, h2⟩ := σ.components (B₀ := B) b.ne b.degD
    rw [finrank_self, one_mul] at h1 h2
    have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
    refine ⟨minpoly B ζ * N, fun i => D' * P i, mul_ne_zero (minpoly.ne_zero_of_finite B ζ) hN.ne_zero,
      natDegree_mul_le_of_le ((minpoly.natDegree_le _).trans (Nat.le_add_right _ s)) h1, fun i => ⟨?_, ?_⟩⟩
    · dsimp only
      rw [← σ.asm_cmp (D' * P i), ← add_assoc]
      exact σ.asm_deg (h2 (H + (finrank B F + s)) _ (deg_lt_mono (b.degP i) (by nlinarith)))
    · have := rat_ne hD'
      rw [map_mul, ← e, ← mul_assoc, mul_comm _ D']
      simp only [rat, map_mul _ D'] at this ⊢
      rw [mul_div_mul_left _ _ this]
  refine ⟨_, hC U o ζ ζ.2, fun χ hχ G ⟨hG, hS⟩ => ?_⟩
  have hF' := A.spec _ _ (not_not.1 hχ (fun _ _ => G) (fun _ _ => hG) _ (fun x hx => by
    simpa [mem_agree, passing, ψ, m, add_mul, sum_add_distrib, mul_assoc, mul_left_comm] using hx) hS)
  dsimp only [Solver.fracs, m] at hS hF' ⊢
  generalize A.D _ _ = D₀ at hF' ⊢
  generalize A.P _ _ = P₀ at hF' ⊢
  have hF : Frac (k + finrank B F * μ) d _ (fun i x => ev (aeval σ.sg (minpoly B ζ.1)) x * U i x) D₀ fun i => P₀ (i, ()) :=
    ⟨hF'.ne, hF'.degD, fun i => hF'.degP (i, ()), fun i => hF'.eq (i, ())⟩
  have e : ∀ i, rat (P₀ (i, ())) / rat D₀ / rat (aeval σ.sg (minpoly B ζ.1)) = rat (P₀ (i, ())) / rat (aeval σ.sg (minpoly B ζ.1) * D₀) := fun i => by
    rw [div_div, mul_comm (aeval σ.sg (minpoly B ζ.1))]; exact congrArg _ (map_mul _ _ _).symm
  simp only [e]
  refine ⟨(hf U).mem_toFinset.2 ⟨ζ.1, ζ.2, _, _, _, hS, hF, rfl⟩, by_contra fun hn => ?_⟩
  have := passing_lt (hF.unmask (mask_ne σ _) (mask_deg σ _)) (fun i => natDegree_add_le_of_degree_le
    (hM o ζ ζ.2 i) (natDegree_mul_le_of_le (mask_deg σ ζ.1) (hz χ i))) (add_assoc k _ t ▸ hG) hn
  simp only [passing, ψ, m, filter_filter, and_self] at this hS
  omega

theorem pad_packed {A : Type} [Fintype A] (σ : Split B B I μ) {As k s t d ℒ : ℕ} {εz : ℝ≥0}
    (hk : k ≤ μ * (H + s))
    {τ : B →+* B} (hD : ∀ x : Dom, τ x = x) (hσ : σ.sg.map τ = σ.sg) {θ lam lam' : A → B}
    (hθ : ∀ a b, lam a * θ b + lam' a * τ (θ b) = if a = b then 1 else 0)
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t)
    (hA : k + finrank B F * μ + t + 2 * (finrank B F * μ + d) ≤ As)
    (hℒ : pack Dom As (k + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun χ (_ : Fin 1) => z χ)
      (k + finrank B F * μ + t) As (CommonDenom (k + finrank B F * μ) d) εz)
    {Z : Finset F} {Mu : O → F → W × A → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ j, (Mu o ζ j).natDegree ≤ finrank B F * μ + t)
    (Sol : Solver (k + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) j =>
      Mu p.out p.ζ j + m p.ζ * (C (θ j.2) * z p.late j.1)
    let S := fun p G => passing univ (fun j x => (p.past j x).1) (ψ p) G
    let row := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) i (_ : Unit) x =>
      ev (m p.ζ) x * ∑ a, θ a * (p.past (i, a) x).1
    ∃ Λ, ListProperty σ H ℒ (2 * (finrank B F + s + d)) (.send _ .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (k + finrank B F * μ + t : ℕ) ∧ As ≤ #(S p G))
      (fun _ G => G) ψ fun p G => halves τ lam lam' (m p.ζ * Sol.D (row p) (S p G))
        fun i => Sol.P (row p) (S p G) (i, ()) := by
  intro m ψ S row
  let Ls : (W × A → Dom → {b // τ b = b}) → Set (W × A → RatFunc B) := fun V => {φ |
    ∃ (T : Finset Dom) (ζ : F) (D : B[X]) (P : W → B[X]), As ≤ #T ∧ Frac (k + finrank B F * μ) d T
      (fun i x => ev (m ζ) x * ∑ a, θ a * (V (i, a) x).1) D P ∧ φ = halves τ lam lam' (m ζ * D) P}
  have hl : ∀ V, (Ls V).encard ≤ ℒ := fun V => by
    choose! T ζ D P hT using fun φ (h : φ ∈ Ls V) => h
    refine (encard_le_pack T (by omega) (fun φ h => (hT φ h).1) fun φ h φ' h' hc => ?_).trans
      (Nat.cast_le.2 hℒ)
    have a := ((hT φ h).2.1.unmask (mask_ne σ _) (mask_deg σ _)).subset (inter_subset_left (s₂ := T φ'))
    have b := ((hT φ' h').2.1.unmask (mask_ne σ _) (mask_deg σ _)).subset (inter_subset_right (s₁ := T φ))
    exact (hT φ h).2.2.trans ((halves_congr a.ne b.ne (a.fracs_eq b hc)).trans (hT φ' h').2.2.symm)
  have hf := fun V => Set.finite_of_encard_le_coe (hl V)
  refine ⟨fun V => (hf V).toFinset, fun V => ⟨?_, fun φ hφ => ?_, fun o h =>
    Proto.rbr_coin_of_forall fun ζ => ?_⟩⟩
  · have := hl V
    rwa [(hf V).encard_eq_coe_toFinset_card, Nat.cast_le] at this
  · obtain ⟨T, ζ, D, P, -, b, rfl⟩ := (hf V).mem_toFinset.1 hφ
    refine Split.Height.halves hσ (mul_ne_zero (mask_ne σ ζ) b.ne) ?_
    obtain ⟨N, D', hN, h1, e, -, h2⟩ := σ.components (B₀ := B) b.ne b.degD
    rw [finrank_self, one_mul] at h1 h2
    have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
    refine ⟨minpoly B ζ * N, fun i => D' * P i, mul_ne_zero (minpoly.ne_zero_of_finite B ζ) hN.ne_zero,
      natDegree_mul_le_of_le ((minpoly.natDegree_le _).trans (Nat.le_add_right _ s)) h1, fun i => ⟨?_, ?_⟩⟩
    · dsimp only
      rw [← σ.asm_cmp (D' * P i), ← add_assoc]
      exact σ.asm_deg (h2 (H + (finrank B F + s)) _ (deg_lt_mono (b.degP i) (by nlinarith)))
    · have := rat_ne hD'
      rw [map_mul, ← e, ← mul_assoc, mul_comm _ D']
      simp only [rat, map_mul _ D'] at this ⊢
      rw [mul_div_mul_left _ _ this]
  refine ⟨_, hC (fun _ _ x => ∑ j, ev (Mu o ζ j) x * (V j x).1) (Set.mem_univ _)
    (fun i _ x => ev (m ζ) x * ∑ a, θ a * (V (i, a) x).1), fun χ hχ G ⟨hG, hS⟩ => ?_⟩
  have hF' := Sol.spec _ _ (not_not.1 hχ (fun _ _ => G) (fun _ _ => hG) _ (fun x hx => by
    refine mem_agree.2 fun _ _ => (mem_filter.1 hx).2.trans ?_
    simp only [ψ, ev_add, ev_mul, ev_C, add_mul, sum_add_distrib, Algebra.algebraMap_self,
      RingHom.id_apply, mul_sum]
    rw [Fintype.sum_prod_type (f := fun j : W × A => ev (m ζ) x * (θ j.2 * ev (z χ j.1) x) * (V j x).1)]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)) hS)
  dsimp only [row] at hS hF' ⊢
  generalize Sol.D _ _ = D₀ at hF' ⊢
  generalize Sol.P _ _ = P₀ at hF' ⊢
  have hF : Frac (k + finrank B F * μ) d _
      (fun i x => ev (m ζ) x * ∑ a, θ a * (V (i, a) x).1) D₀ fun i => P₀ (i, ()) :=
    ⟨hF'.ne, hF'.degD, fun i => hF'.degP (i, ()), fun i => hF'.eq (i, ())⟩
  refine ⟨(hf V).mem_toFinset.2 ⟨_, ζ.1, _, _, hS, hF, rfl⟩, by_contra fun hn => ?_⟩
  have h1 := hF.unmask (mask_ne σ _) (mask_deg σ _)
  have h2 := h1.halves (V := fun j x => (V j x).1) (lam := lam) (lam' := lam') hD fun j x => by
    simp only [map_sum, map_mul, (V _ x).2, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, hθ]
    simp
  simp only [halves_eq h1.ne] at hn
  have := passing_lt h2 (fun j => natDegree_add_le_of_degree_le (hM o ζ ζ.2 j) (natDegree_mul_le_of_le
    (mask_deg σ ζ.1) ((natDegree_C_mul_le _ _).trans (hz χ j.1)))) (add_assoc k _ t ▸ hG) hn
  simp only [S, passing, ψ, m, filter_filter, and_self] at this hS
  omega

lemma PadRow.real (lv : PadRow F I W Ch Dom H) {ζ : F} (hζ : ζ ∈ lv.Z) (y' : W → F) (y'' : I → F) :
    Realises lv.σ ζ (fun j => y' j.1 * y'' j.2) (finrank B F * lv.μ + lv.t)
      (fun p => ∑ u, y'' u * aeval ζ (lv.σ.cmp p u)) fun i => aeval lv.σ.sg (rep B ζ (y' i)) :=
  have h := realises_product lv.σ (lv.hZ ζ hζ).1 y' y''
  ⟨h.add, h.semi, fun i => (h.deg i).trans
    ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)), h.weight⟩

theorem joint_sound (σ : Split B B I μ) {k s t ν₀ As ℒ : ℕ} (hk : k ≤ μ * (H + s)) {εz : ℝ} {ε' : ℝ≥0} {z : Ch → W → B[X]}
    (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hν : ν₀ ≤ t)
    (hA : k + t + 2 * (finrank B F * μ) + ν₀ ≤ As)
    (hℒ : pack Dom As (k + 2 * (finrank B F * μ + ν₀)) ≤ ℒ)
    (hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
      Pr (fun χ => ¬ ForAllResponses (k + finrank B F * μ + t) As U₀ U (fun _ => z χ)
        (CommonDenom (k + finrank B F * μ) ν₀ U)) ≤ εz)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) {π : St → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, SoundAll ℒ (Rel st) (π st) y Adm) {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (finrank B F * μ + t) (Φ o ζ) (Mu o ζ))
    (pr : Projection B H) (hε : ℒ * (((H + (finrank B F + s) + ν₀ - 1 : ℕ) : ℝ) / #Z) + εz ≤ ε') :
    (late W Dom π H ε' Z Ch).RBR fun p =>
      let m := aeval σ.sg (minpoly B p.ζ)
      ∀ G : B[X], G.degree < (k + finrank B F * μ + t : ℕ) → p.h ∈ Adm p.out →
        Φ p.out p.ζ G = p.h.eval p.ζ →
        let S := passing univ p.U (fun i => Mu p.out p.ζ i + m * z p.χ i) G
        As ≤ #S → (∃ D, Denom (k + finrank B F * μ) ν₀ S (fun i x => ev m x * p.U i x) D) ∧
          ∀ D P, Frac (k + finrank B F * μ) ν₀ S (fun i x => ev m x * p.U i x) D P →
            Rel p.st fun j => pr.pr (σ.cmpRat (rat (P j.1) / rat (m * D)) j.2) := by
  intro U st
  let Ls : Set (W → RatFunc B) := {φ | (∃ (ζ : F) (S : Finset Dom) (D : B[X]) (P : W → B[X]),
    As ≤ #S ∧ Frac (k + finrank B F * μ) ν₀ S (fun i x => ev (aeval σ.sg (minpoly B ζ)) x * U i x) D P ∧
    φ = fun i => rat (P i) / rat (aeval σ.sg (minpoly B ζ) * D)) ∧
    ¬ Rel st fun j => pr.pr (σ.cmpRat (φ j.1) j.2)}
  have hl : Ls.encard ≤ ℒ := by
    refine le_trans (Set.encard_le_encard ?_) ((fracList_le (k := k) U
      (d := finrank B F * μ + ν₀) (a := As) (by omega)).trans (by exact_mod_cast hℒ))
    rintro φ ⟨⟨ζ, S, D, P, a, b, c⟩, -⟩
    exact ⟨S, _, P, a, b.unmask (mask_ne σ ζ) (mask_deg σ ζ), c⟩
  have hf := Set.finite_of_encard_le_coe hl
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le] at hl
  refine (Proto.rbr_bind _ _).2 ((s1 st (hf.toFinset.image fun φ j => pr.pr (σ.cmpRat (φ j.1) j.2))
    (card_image_le.trans hl)).mono fun o ho' h => ?_)
  have ho : ∀ φ ∈ hf.toFinset, ∀ h : degreeLT F H, h.1 ∈ Adm o →
      rat h.1 ≠ foldRat (y o) fun j => σ.cmpRat (φ j.1) j.2 := fun φ hφ h hh e =>
    ho' _ (mem_image_of_mem _ hφ) (hf.mem_toFinset.1 hφ).2 (by
      rwa [← pr.fold_eq (mem_degreeLT.1 h.2) e])
  by_cases hh : h.1 ∈ Adm o
  swap
  · refine Proto.rbr_coin_of_forall fun c => ?_
    exact fun G _ ha => (hh ha).elim
  have hb : ∀ φ ∈ hf.toFinset, ∃ bad : Finset F, #bad ≤ H + (finrank B F + s) + ν₀ - 1 ∧ ∀ ζ ∉ bad,
      ∀ d' Φ Mu, Realises σ ζ (y o) d' Φ Mu → ∀ g, Φ g = h.1.eval ζ →
        rat g ≠ ∑ i, rat (Mu i) * φ i := fun φ hφ => by
    have h0 := ho φ hφ h hh
    obtain ⟨⟨ζ, S, D, P, -, b, rfl⟩, -⟩ := hf.mem_toFinset.1 hφ
    exact second_sound_masked σ (minpoly.ne_zero_of_finite B ζ) ((minpoly.natDegree_le _).trans (Nat.le_add_right _ s))
      b.ne b.degD (fun i => deg_lt_mono (b.degP i) (by nlinarith)) _ (mem_degreeLT.1 h.2) h0
  choose! bad b1 b2 using hb
  let off : F → Fin 1 → Unit → Dom → B := fun ζ _ _ x => ∑ i, ev (Mu o ζ i) x * U i x
  let row : F → W → Unit → Dom → B := fun ζ i _ x => ev (aeval σ.sg (minpoly B ζ)) x * U i x
  have hi : ∀ ζ : Z, _ := fun ζ => hC (off ζ) (row ζ) ⟨_, fun _ => Mu o ζ, mask_ne σ ζ.1, mask_deg σ ζ.1,
    mask_root σ (hZ ζ ζ.2), fun _ => (hR o ζ ζ.2).deg, fun _ _ x => by
      simp [off, row, mul_sum, mul_left_comm]⟩
  have h0 := (Pr_nonneg _).trans (hC 0 0 ⟨1, 0, by simp⟩)
  refine ⟨fun c => (∃ φ ∈ hf.toFinset, c.1.1 ∈ bad φ) ∨ ¬ ForAllResponses (k + finrank B F * μ + t)
    As (off c.1) (row c.1) (fun _ => z c.2) (CommonDenom (k + finrank B F * μ) ν₀ (row c.1)),
    (Pr_or_le _ _).trans (le_trans (add_le_add
        ((Pr_fst fun ζ : Z => ∃ φ ∈ hf.toFinset, ζ.1 ∈ bad φ).trans ?_) ?_) hε), ?_⟩
  · refine (Pr_union _ (fun φ (ζ : Z) => ζ.1 ∈ bad φ) (ε := ((H + (finrank B F + s) + ν₀ - 1 : ℕ) : ℝ) / #Z)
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
  obtain ⟨A⟩ := solver_exists (Dom := Dom) (W := W) (M := Unit) (k + finrank B F * μ) ν₀
  have hF' := A.spec _ _ hcd
  generalize A.D _ _ = D₀ at hF'
  generalize A.P _ _ = P₀ at hF'
  have hF : Frac (k + finrank B F * μ) ν₀ _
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
  have := passing_lt (hF.unmask (mask_ne σ _) (mask_deg σ _)) hl.deg (add_assoc k _ t ▸ hG)
    (b2 _ hm ζ (fun h => c1 ⟨_, hm, h⟩) _ _ _ hl G hΦ)
  simp only [passing, filter_filter, and_self] at this hS
  omega

theorem joint_level (lv : PadRow F I W Ch Dom H) {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F}
    {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) :
    (late W Dom π H lv.ε lv.Z Ch).RBR fun p => ∀ G, lv.eqs y'' Adm p G ∧ lv.As - 1 < #{x | lv.pass y' p G x} →
      Rel p.st (lv.solve y' p G) := by
  refine (joint_sound lv.σ lv.hk lv.hz lv.hd lv.hA lv.hℒ lv.hC (fun ζ h => (lv.hZ ζ h).2) s1
    (fun o ζ h => lv.real h (y' o) (y'' o)) lv.pr lv.hε).mono fun p hp G ⟨a, b⟩ => ?_
  have hp := hp G (mem_degreeLT.1 G.2) a.1.2 a.2
  have eS : passing univ p.U (fun i => aeval lv.σ.sg (rep B p.ζ (y' p.out i)) +
      aeval lv.σ.sg (minpoly B p.ζ) * lv.z p.χ i) G = ({x | lv.pass y' p G x} : Finset Dom) := by
    ext x; rw [passing, mem_filter, mem_filter]; rfl
  dsimp only at hp
  rw [eS] at hp
  obtain ⟨⟨D, P, c⟩, e⟩ := hp (by omega)
  have hF := lv.sol.spec (fun i _ x => ev (aeval lv.σ.sg (minpoly B p.ζ)) x * p.U i x) _
    ⟨D, fun i => ⟨fun _ => P i, c.ne, c.degD, fun _ => c.degP i, fun _ => c.eq i⟩⟩
  have := e _ (fun i => lv.sol.P _ _ (i, ())) ⟨hF.ne, hF.degD, fun i => hF.degP (i, ()),
    fun i => hF.eq (i, ())⟩
  convert this using 1
  funext j
  rw [PadRow.solve, Solver.fracs, div_div, mul_comm (rat _)]
  simp only [rat, map_mul]

end SeedParamCount
