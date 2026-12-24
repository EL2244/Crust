import SumsOfProducts.Layers.Shares
import SumsOfProducts.Gathering
import SumsOfProducts.Views

/-!
# Gathering for all the digits (Lemma 12.1)

A gate has a number `τ` with `H` digits, and there is a collector for each value of each digit. Gathering for the first
digit leaves a few bits that do not depend on that digit, shared among the intermediaries. These take the place of the
old players for the next digit. What is left after the last digit is short enough to announce.

The protocol is kept apart from the choice of the views. `CanGather` says what given views allow the players to do, and
`exists_collectors` finds such views in tensor families.

The exponents `lo` and `hi` are the paper's `Λ*` and `c`.
-/

noncomputable section

namespace SumsOfProducts

open Filter Set

variable {X P P' R : Type} [Fintype X] [Fintype P] [Fintype P']

/-! ## The protocol -/

/-- The conclusion of Lemma 10.3, for the old players `U`, the intermediaries `U'` and the collectors `L`. -/
def CanGatherDigit (c c' u : ℕ) (U : P → View X) (U' : P' → View X) (L : R → View X) : Prop :=
  ∀ (Y I : Type) [Finite Y] [Fintype I] (𝒦 : Set (BoolFun (X ⊕ Y))) (m : ℕ) (σ : I → R → BoolFun (X ⊕ Y)),
    Fintype.card I ≤ u ^ c → 0 < m → m ≤ u ^ c → (∀ i τ, σ i τ ∈ shares c u m 𝒦 fun v => seen Y (U v)) →
    ∃ 𝒦', Extends c' u (m * u) (seen Y '' range U') 𝒦 (m * u ^ 4) 𝒦' ∧
      ∃ (J : Type) (_ : Fintype J) (χ : R → J → 𝔽₂) (π : I → J → BoolFun (X ⊕ Y)), Fintype.card J ≤ u ^ 4 ∧
        (∀ i j, π i j ∈ shares c' u (m * u) 𝒦' fun v => seen Y (U' v)) ∧
        ∀ i τ, σ i τ + ∑ j, χ τ j • π i j ∈ computed c' u (m * u) 𝒦' (seen Y (L τ))

/-- Let the players `U` hold shares of `m` bits for each number `τ` with `H` digits. After a few messages from speakers
with views in `𝒲`, each of these bits is a public bit plus `H` shares, which are held by the collectors `L h (τ h)`. -/
def CanGather (c c' u H : ℕ) (𝒲 : Set (View X)) (U : P → View X) (L : Fin H → R → View X) : Prop :=
  ∀ (Y I : Type) [Finite Y] [Fintype I] (𝒦 : Set (BoolFun (X ⊕ Y))) (m : ℕ) (σ : I → (Fin H → R) → BoolFun (X ⊕ Y)),
    Fintype.card I ≤ m → 0 < m → m ≤ u ^ c → (∀ i τ, σ i τ ∈ shares c u m 𝒦 fun v => seen Y (U v)) →
    ∃ 𝒦', Extends c' u (m * u ^ (5 * H)) (seen Y '' 𝒲) 𝒦 (m * u ^ (5 * H + 1)) 𝒦' ∧
      ∀ i τ, ∃ part : Fin H → BoolFun (X ⊕ Y),
        (∀ h, part h ∈ computed c' u (m * u ^ (5 * H)) 𝒦' (seen Y (L h (τ h)))) ∧ σ i τ + ∑ h, part h ∈ 𝒟 𝒦'

/-- With no digit left, the players announce their shares. -/
theorem canGather_zero {c u : ℕ} (U : P → View X) (L : Fin 0 → R → View X) (few : Fintype.card P ≤ u) :
    CanGather c c u 0 (range U) U L := by
  intro Y I _ _ 𝒦 m σ hI _ _ held
  obtain ⟨𝒦', talk, revealed⟩ := reveal_shares fun i => held i Fin.elim0
  refine ⟨𝒦', ?_, fun i τ => ⟨Fin.elim0, fun h => h.elim0, ?_⟩⟩
  · rw [← range_comp, Nat.mul_zero, pow_zero, mul_one, pow_one]
    exact talk.mono_length (Nat.mul_le_mul hI few)
  · simpa [Subsingleton.elim τ Fin.elim0] using revealed i

/-- Gather for the first digit, and pass what is left on to the others. -/
theorem CanGatherDigit.cons [Fintype R] {ρ c c₁ c₂ u H : ℕ} {𝒲 : Set (View X)} {U : P → View X} {U' : P' → View X}
    {L₀ : R → View X} {L : Fin H → R → View X} (first : CanGatherDigit (c + ρ * H) c₁ u U U' L₀)
    (others : CanGather (c₁ + (c + 4)) c₂ u H 𝒲 U' L) (hR : Fintype.card R ≤ u ^ ρ) (hu : 2 ≤ u) :
    CanGather c (c₁ + (4 + c₂)) u (H + 1) (range U' ∪ 𝒲) U (Fin.cons L₀ L) := by
  intro Y I _ _ 𝒦 m σ hI m_pos hm held
  have u_pos : 0 < u := by omega
  have fanIn {a b : ℕ} (h : a ≤ b) : m * u ^ a ≤ m * u ^ b := Nat.mul_le_mul_left m (Nat.pow_le_pow_right u_pos h)
  have fanIn₁ {b : ℕ} (h : 1 ≤ b) : m * u ≤ m * u ^ b := by simpa using fanIn h
  have fanIn₂ : m * u ^ 4 * u ^ (5 * H) ≤ m * u ^ (5 * (H + 1)) := by rw [mul_assoc, ← pow_add]; exact fanIn (by omega)
  -- The same messages serve all values of the other digits.
  obtain ⟨𝒦₁, talk₁, J, _, χ, π, hJ, leftOver, collected⟩ :=
    first Y (I × (Fin H → R)) 𝒦 m (fun p τ₀ => σ p.1 (Fin.cons τ₀ p.2))
      (by rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add, pow_mul]
          exact Nat.mul_le_mul (hI.trans hm) (Nat.pow_le_pow_left hR H))
      m_pos (hm.trans (Nat.pow_le_pow_right u_pos (by omega)))
      fun _ _ => shares_mono (by omega) le_rfl le_rfl u_pos m_pos (held _ _)
  obtain ⟨𝒦₂, talk₂, gathered⟩ := others Y (I × J) 𝒦₁ (m * u ^ 4) (fun p τ => π (p.1, τ) p.2)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hI hJ) (by positivity)
    ((Nat.mul_le_mul_right _ hm).trans (pow_add u c 4 ▸ Nat.pow_le_pow_right u_pos (by omega)))
    fun _ _ => shares_mono (by omega) (fanIn₁ (by omega)) le_rfl u_pos (by positivity) (leftOver _ _)
  refine ⟨𝒦₂, ?_, fun i τ => ?_⟩
  · refine ((talk₁.mono (by omega) (fanIn₁ (by omega)) (seen_speakers subset_union_left) le_rfl u_pos
      (by positivity)).trans (talk₂.mono (by omega) fanIn₂ (seen_speakers subset_union_right) le_rfl)).mono_length ?_
    calc m * u ^ 4 + m * u ^ 4 * u ^ (5 * H + 1)
        ≤ m * u ^ (5 * H + 5) + m * u ^ 4 * u ^ (5 * H + 1) := Nat.add_le_add_right (fanIn (by omega)) _
      _ = m * u ^ (5 * H + 5) * 2 := by ring
      _ ≤ m * u ^ (5 * H + 5) * u := Nat.mul_le_mul_left _ hu
      _ = m * u ^ (5 * (H + 1) + 1) := by ring
  · choose part known isPublic using fun j => gathered (i, j) (Fin.tail τ)
    refine ⟨Fin.cons (σ i τ + ∑ j, χ (τ 0) j • π (i, Fin.tail τ) j) fun h => ∑ j, χ (τ 0) j • part j h,
      Fin.forall_fin_succ.2 ⟨?_, fun h => ?_⟩, ?_⟩
    · simpa using computed_mono (c' := c₁ + (4 + c₂)) (by omega) (fanIn₁ (b := 5 * (H + 1)) (by omega)) talk₂.subset
        le_rfl u_pos (by positivity) (collected (i, Fin.tail τ) (τ 0))
    · simp only [Fin.cons_succ]
      exact computed_mono (c := 4 + c₂) (by omega) fanIn₂ le_rfl le_rfl u_pos (by positivity)
        (sum_mem_computed hJ fun j _ => smul_mem_computed _ (known j h))
    · have sum := (𝒟 𝒦₂).sum_mem (t := Finset.univ) fun j _ => (𝒟 𝒦₂).smul_mem (χ (τ 0) j) (isPublic j)
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum] at sum
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rwa [← add_assoc, ← add_assoc, ZModModule.add_self, zero_add, Finset.sum_comm]

/-! ## The views -/

/-- Lemma 10.3 in the transfer system of Proposition 11.8. The number of labels that a collector needs depends on the
exponent `hi`, and the exponent `Λ₁` does not. -/
theorem exists_intermediaries {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ρ Λ : ℕ) :
    ∃ Λ₁ : ℕ, ∀ hi : ℕ, ∃ Λ₂ : ℕ, ∀ᶠ w : ℕ in atTop, ∀ c, ∃ c', ∀ᶠ u : ℕ in atTop,
      ∀ (X : Type) [Fintype X] (l Q E z : ℕ) (F : TensorFamily X (w ^ a) l),
        F.Bounded Q ((w ^ a) ^ Λ) E z → ((w ^ a) ^ Λ₁) ^ l ≤ u → u ≤ ((w ^ a) ^ l) ^ hi →
        ∃ (F' G : TensorFamily X (w ^ a) l) (collector : Fin (u ^ ρ) → G.Word),
          F'.Bounded Q ((w ^ a) ^ Λ₁) (E * w) z ∧ G.Bounded Q ((w ^ a) ^ Λ₂) (E * w) (z + l / b) ∧
          CanGatherDigit c c' u F.view F'.view fun τ => G.view (collector τ) := by
  obtain ⟨Λ₁, e, Δ, transfer⟩ := exists_transferSystem a b Λ ha hb
  refine ⟨Λ₁, fun hi => ?_⟩
  obtain ⟨n, gather⟩ := gather_digit ρ (e * (hi + 1))
  obtain ⟨Λ₂, transfer⟩ := transfer n
  refine ⟨Λ₂, ?_⟩
  filter_upwards [transfer, eventually_gt_atTop 0] with w transfer w_pos c
  obtain ⟨c', gather⟩ := gather c Δ
  refine ⟨c', ?_⟩
  filter_upwards [gather, eventually_gt_atTop 0] with u gather u_pos X _ l Q E z F bounded short long
  obtain ⟨S, _, labels, fewLabels, gather⟩ := gather (Fin (u ^ ρ)) (by simp)
  obtain ⟨F', G, boundedF', boundedG, Θ, _, intermediary, collector, fewClasses, system⟩ :=
    transfer X S l Q E z F bounded <| (Nat.pow_le_pow_iff_left hi.succ_ne_zero).1 <| by
      rw [← pow_mul]
      exact fewLabels.trans (long.trans (Nat.pow_le_pow_right (by positivity) hi.le_succ))
  refine ⟨F', G, fun τ => collector (labels τ), boundedF', boundedG, fun Y I _ _ 𝒦 m σ hI m_pos hm held => ?_⟩
  choose share known sum using held
  obtain ⟨𝒦', talk, J, _, χ, π, hJ, leftOver, collected⟩ := gather _ F.Word Θ I _ _ _ 𝒦 m share
    (isTransferSystem_seen (Y := Y) system) (fewClasses.trans short) hI m_pos hm known
  refine ⟨𝒦', talk.mono le_rfl le_rfl ?_ le_rfl, J, inferInstance, χ, π, hJ, fun i j => ?_,
    fun i τ => sum i τ ▸ collected i τ⟩
  · rintro _ ⟨ξ, θ, rfl⟩
    exact ⟨_, mem_image_of_mem _ (mem_range_self _), le_rfl⟩
  · obtain ⟨ξ, θ, h⟩ := leftOver i j
    exact computed_subset_shares (intermediary ξ θ) h

/-- The views of all tensor families with the given bounds, over any alphabet. -/
def tensorViews (X : Type) [Fintype X] (W l Q E z : ℕ) : Set (View X) :=
  {U | ∃ (F : TensorFamily X W l) (N : ℕ), F.Bounded Q N E z ∧ U ∈ range F.view}

/-- **Lemma 12.1.** For each digit, the collectors come from one tensor family. -/
theorem exists_collectors {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ρ H Λ : ℕ) :
    ∃ lo : ℕ, ∀ hi : ℕ, ∃ Λ' : ℕ, ∀ᶠ w : ℕ in atTop, ∀ c, ∃ c', ∀ᶠ u : ℕ in atTop,
      ∀ (X : Type) [Fintype X] (l Q E z : ℕ) (F : TensorFamily X (w ^ a) l),
        F.Bounded Q ((w ^ a) ^ Λ) E z → ((w ^ a) ^ lo) ^ l ≤ u → u ≤ ((w ^ a) ^ l) ^ hi →
        ∃ (L : Fin H → Fin (u ^ ρ) → View X) (𝒲 : Set (View X)),
          (∀ h, ∃ G : TensorFamily X (w ^ a) l,
            G.Bounded Q ((w ^ a) ^ Λ') (E * w ^ H) (z + l / b) ∧ ∀ τ, L h τ ∈ range G.view) ∧
          IsList ((H + 1) * u) (tensorViews X (w ^ a) l Q (E * w ^ H) z) 𝒲 ∧ CanGather c c' u H 𝒲 F.view L := by
  induction H generalizing Λ with
  | zero =>
    refine ⟨Λ, fun hi => ⟨0, .of_forall fun w c => ⟨c, .of_forall fun u X _ l Q E z F bounded short _ => ?_⟩⟩⟩
    have few := bounded.card_word.trans short
    exact ⟨Fin.elim0, range F.view, fun h => h.elim0,
      .range (by omega) fun v => ⟨F, _, by simpa using bounded, v, rfl⟩, canGather_zero _ _ few⟩
  | succ H ih =>
    obtain ⟨Λ₁, first⟩ := exists_intermediaries ha hb ρ Λ
    obtain ⟨lo, others⟩ := ih Λ₁
    refine ⟨Λ₁ + lo, fun hi => ?_⟩
    obtain ⟨Λ₂, first⟩ := first hi
    obtain ⟨Λ', others⟩ := others hi
    refine ⟨Λ₂ + Λ', ?_⟩
    filter_upwards [first, others, eventually_gt_atTop 0] with w first others w_pos c
    obtain ⟨c₁, first⟩ := first (c + ρ * H)
    obtain ⟨c₂, others⟩ := others (c₁ + (c + 4))
    refine ⟨c₁ + (4 + c₂), ?_⟩
    filter_upwards [first, others, eventually_ge_atTop 2] with u first others hu X _ l Q E z F bounded short long
    have more {i j : ℕ} (h : i ≤ j) : (w ^ a) ^ i ≤ (w ^ a) ^ j := Nat.pow_le_pow_right (by positivity) h
    have short' {i : ℕ} (h : i ≤ Λ₁ + lo) : ((w ^ a) ^ i) ^ l ≤ u := (Nat.pow_le_pow_left (more h) l).trans short
    obtain ⟨F', G, collector, boundedF', boundedG, first⟩ := first X l Q E z F bounded (short' (by omega)) long
    obtain ⟨L, 𝒲, families, speakers, others⟩ := others X l Q (E * w) z F' boundedF' (short' (by omega)) long
    have wider : E * w ≤ E * w * w ^ H := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ', ← mul_assoc]
    refine ⟨Fin.cons (fun τ => G.view (collector τ)) L, range F'.view ∪ 𝒲, Fin.forall_fin_succ.2 ⟨?_, fun h => ?_⟩, ?_,
      first.cons others (by simp) hu⟩
    · exact ⟨G, boundedG.mono le_rfl (more (by omega)) wider le_rfl, fun τ => ⟨collector τ, by simp⟩⟩
    · obtain ⟨G, boundedG, views⟩ := families h
      exact ⟨G, boundedG.mono le_rfl (more (by omega)) le_rfl le_rfl, by simpa only [Fin.cons_succ] using views⟩
    · rw [Nat.succ_mul, add_comm]
      exact .union (.range (boundedF'.card_word.trans (short' (by omega))) fun v =>
        ⟨F', _, boundedF'.mono le_rfl le_rfl wider le_rfl, v, rfl⟩) speakers

end SumsOfProducts
