import RandomizedEncodings.Stacking.Hidden
import RandomizedEncodings.Calls.Rules
import RandomizedEncodings.Calls.Tables
import RandomizedEncodings.Fourier.Shifts

/-!
# Bringing the arity down (Section 9.2)

Stack the tables, and deliver the shift calls in the Fourier basis. Lookups of arity `b` become lookups of arity
`O(log b)`. For each opened run there are `2 ^ k - 1` closed runs, which carry the key, and the lookups for all of them
together number at most those of `2 ^ k + 6` runs. So the rate hardly changes.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

variable {b k ν t D : ℕ} {Y Ω K In : Type} {q : Ω → Y → F2} {𝒞 : Set (Call Y)}

/-- The lookups of arity `ℓ` whose address bits are sums of at most `2 ^ ℓ` symbols. -/
abbrev smallLookups (q : Ω → Y → F2) (ℓ : ℕ) : Set (Call Y) := lookupsOf ℓ (sumsOf (2 ^ ℓ) (Set.range q))

theorem subset_smallLookups {S : Set (Y → F2)} {ℓ ℓ' : ℕ} (hℓ : ℓ' ≤ ℓ) (hk : k ≤ ℓ) (hS : S ⊆ Set.range q) :
    lookupsOf ℓ' (sumsOf (2 ^ k) S) ⊆ smallLookups q ℓ := by
  rintro _ ⟨P, hP, ψ, harity, hψ, rfl⟩
  exact ⟨P, hP, ψ, harity.trans hℓ, fun l => sumsOf_mono (Nat.pow_le_pow_right two_pos hk) hS (hψ l), rfl⟩

/-- A batch of `ν` shift calls, with at most `t` address symbols and `t` tables each, costs one call for each result and
one more for every `t` cells. -/
def CheapShifts (q : Ω → Y → F2) (𝒞 : Set (Call Y)) (ν t D : ℕ) : Prop :=
  ∀ (P S W : Type) [Finite P] [Finite S] [Fintype W] (ω : P → Ω) (s : S → P → F2) (γ : S → W → F2) (extra : ℕ),
    Nat.card P ≤ t → Fintype.card W ≤ t → 2 ^ Nat.card P ≤ t * extra →
    EncodedBy (shifts (Fin ν) (fun y l => q (ω l) y) s γ) 𝒞 (ν * (Nat.card S + extra)) D D

/-- Lemma 9.3, for any long enough batch. -/
theorem cheapShifts : ∃ C : ℕ, ∀ k ≥ 1, ∀ ℓ, C * k ≤ ℓ → k ≤ ℓ → ∀ (Y Ω : Type) (q : Ω → Y → F2),
    CheapShifts q (smallLookups q ℓ) (2 ^ 2 ^ ℓ) (2 ^ k) (2 ^ ℓ) := by
  obtain ⟨C, hC⟩ := shifts_from_lookups
  refine ⟨C, fun k hk ℓ hℓ hkℓ Y Ω q P S W _ _ _ ω s γ extra hP hW hextra => ?_⟩
  have depth := Nat.pow_le_pow_right two_pos hℓ
  obtain ⟨Z, hZ⟩ := pow_dvd_pow 2 depth
  obtain ⟨n, hn, batch⟩ := hC k hk Y (Fin (2 ^ 2 ^ (C * k))) P S W (fun y l => q (ω l) y) s γ hP hW (Nat.card_fin _)
  generalize 2 ^ 2 ^ (C * k) = J at hZ hn batch
  have count : n ≤ J * (Nat.card S + extra) := by
    have : (2 : ℝ) ^ Nat.card P / 2 ^ k ≤ extra := (div_le_iff₀' (by positivity)).2 (by exact_mod_cast hextra)
    rw [Nat.card_fin] at hn
    have : (n : ℝ) ≤ J * (Nat.card S + extra) := hn.trans (by gcongr)
    exact_mod_cast this
  have e : Fin Z × Fin J ≃ Fin (2 ^ 2 ^ ℓ) := finProdFinEquiv.trans (finCongr (by rw [hZ, mul_comm]))
  have all := (batch.of_subset (subset_smallLookups hℓ hkℓ (Set.range_comp_subset_range ω q))).copies (Fin Z)
  refine (all.rename ((Equiv.prodAssoc _ _ _).symm.trans (e.prodCongr (Equiv.refl S))) ?_).mono ?_ depth depth
  · exact fun a ⟨z, hz⟩ i => ⟨fun j => z (e (i, j)), fun y j σ => hz y (e (i, j)) σ⟩
  · rw [Nat.card_fin, hZ, mul_comm J, mul_assoc]
    exact Nat.mul_le_mul_left _ count

theorem CheapShifts.batches (h : CheapShifts q 𝒞 ν t D) {A P S W : Type} [Finite A] [Finite P] [Finite S] [Fintype W]
    (ω : A → P → Ω) (s : A → S → P → F2) (γ : S → W → F2) (extra : ℕ) (hP : Nat.card P ≤ t) (hW : Fintype.card W ≤ t)
    (hextra : 2 ^ Nat.card P ≤ t * extra) :
    EncodedBy (batches q ν ω s γ) 𝒞 (Nat.card A * (ν * (Nat.card S + extra))) D D := by
  have := Fintype.ofFinite A
  refine ((EncodedBy.concat fun α => h P S W (ω α) (s α) γ extra hP hW hextra).rename
    (Equiv.sigmaEquivProd A (Fin ν × S)) ?_).mono (by simp) le_rfl le_rfl
  exact fun _ ha => ha

variable [Finite Ω] [Finite K]

/-- For each opened run, the opened strings cost as much as 4 runs and the useful cells as much as `2 ^ k + 1`. -/
theorem CheapShifts.shiftCalls [Finite In] (h : CheapShifts q 𝒞 ν t D) (L : Layout b k) (hb : 4 * b ^ 2 < t)
    (hk : 2 ^ k * 2 ^ k ≤ t) (hIn : Nat.card In ≤ 2 * Nat.card (K × (Fin b → Ω)))
    (γ : L.Useful → Option (Position b) → F2) :
    EncodedBy (L.shiftCalls q ν K In γ) 𝒞 (L.openedRuns ν Ω * (2 ^ k + 5) * Nat.card (K × (Fin b → Ω))) D D := by
  have := L.add_rest
  have position := card_position b
  have opened := h.batches (A := L.Bucket Ω × In) (fun α => α.1.2) (fun α o => L.offset α.1.1 (.inl o))
    (fun _ (_ : Unit) => 1) L.opened (by rw [Nat.card_fin]; omega) (by rw [Fintype.card_unit]; omega)
    (by rw [Nat.card_fin, ← L.opened_eq]; exact Nat.mul_le_mul_right _ ((Nat.le_mul_self _).trans hk))
  have cells := h.batches (A := K × (Position b → Ω)) (fun cube => cube.2) (fun _ => L.spot) γ (2 * L.dirs * L.opened)
    (by omega) (by rw [Fintype.card_option, ← Nat.card_eq_fintype_card]; omega)
    (L.cube_eq.trans_le (Nat.mul_le_mul_right _ hk))
  refine (opened.append (B := L.shiftCalls q ν K In γ) cells fun _ ha => ha).mono ?_ le_rfl le_rfl
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ k = c + 1 := ⟨2 ^ k - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [L.card_cubes]
  generalize Nat.card (K × (Fin b → Ω)) = n at hIn ⊢
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [L.closed_eq, hc, Nat.add_sub_cancel]
  calc _ = L.openedRuns ν Ω * (2 * Nat.card In + (c + 2) * n) := by rw [Layout.openedRuns]; ring
    _ ≤ L.openedRuns ν Ω * (2 * (2 * n) + (c + 2) * n) := by gcongr
    _ = _ := by ring

/-- The hints cost as much as `2 ^ O(b)` runs, once for the whole stack. -/
theorem hints_encodedBy [Nonempty Ω] [Nonempty K] (hb : 1 ≤ b) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    EncodedBy (calls (hintCall (b := b) (K := K) q)) (smallLookups q ℓ) (2 ^ (5 * b + 4) * Nat.card (K × (Fin b → Ω)))
      (10 * b + 10) (10 * b + 10) := by
  have small : ∀ h : Hint b Ω K, hintCall q h ∈ lookupsOf b (Set.range q)
    | .inl ω => ⟨Unit, inferInstance, fun _ => q ω, by simpa using hb, fun _ => ⟨_, rfl⟩, rfl⟩
    | .inr (.inl j) => ⟨Fin b, inferInstance, fun l => q (j.2 l), by simp, fun _ => ⟨_, rfl⟩, rfl⟩
    | .inr (.inr ξ) => ⟨Fin b, inferInstance, fun l => q (ξ.1 l), by simp, fun _ => ⟨_, rfl⟩, rfl⟩
  refine ((EncodedBy.each fun h => lookup_from_labels (Set.range_nonempty q) (small h)).weaken ?_).mono ?_ le_rfl le_rfl
  · rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩
    exact ⟨_, ⟨Unit, inferInstance, fun _ => q ω, by simpa using hℓ,
      fun _ => Set.subset_nsmul (Set.mem_insert 0 _) (Nat.two_pow_pos ℓ).ne' (.inr ⟨ω, rfl⟩), rfl⟩,
      fun _ hf _ _ e => hf (congrFun e ())⟩
  · have lists : Nat.card Ω ^ b ≤ Nat.card (K × (Fin b → Ω)) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
      exact Nat.le_mul_of_pos_left _ Nat.card_pos
    rw [Nat.card_sum, Nat.card_sum]
    generalize Nat.card (K × (Fin b → Ω)) = n at lists ⊢
    have symbols := (Nat.le_self_pow (by omega) (Nat.card Ω)).trans lists
    have pads : Nat.card (Pad b Ω) ≤ 2 * (2 ^ (3 * b) * n) := by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      have := b.lt_two_pow_self.le
      calc _ ≤ n * (2 ^ b * (2 ^ b * 2 * 2 ^ b)) := by gcongr
        _ = _ := by ring
    have : n ≤ 2 ^ (3 * b) * n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    calc _ ≤ 4 * (2 ^ (3 * b) * n) * 2 ^ (2 * b + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- An encoding of a key by lookups of arity `b ≤ 2 ^ κ` gives an encoding of a longer key by lookups of arity `O(κ)`.
The rate grows by the factor `(2 ^ k + 6) / (2 ^ k - 1)`. -/
theorem arity_reduction : ∃ C : ℕ, ∀ κ ≥ 1, ∀ b ≤ 2 ^ κ, ∀ k ≤ κ, k < b →
    ∀ (Y Ω K ι : Type) [Finite Ω] [Nonempty Ω] [Finite K] [Finite ι] [Nonempty ι] (q : Ω → Y → F2) (ψ : Y → F2)
      (T D : ℕ),
    Nat.card Ω ≤ 2 ^ 2 ^ κ → Encodes (key ι ψ) (calls fun j : K × (Fin b → Ω) => lookup fun y l => q (j.2 l) y) T D →
    ∃ U, 1 ≤ U ∧ U ≤ 2 ^ 2 ^ (C * κ) ∧
      EncodedBy (key (Fin (U * (2 ^ k - 1) * Nat.card ι)) ψ) (smallLookups q (C * κ))
        (U * (2 ^ k + 6) * Nat.card (K × (Fin b → Ω))) (T + 2 ^ (C * κ)) (T + D + 2 ^ (C * κ)) := by
  obtain ⟨C, hC⟩ := cheapShifts
  refine ⟨5 * C + 12, fun κ hκ b hb k hk hkb Y Ω K ι _ _ _ _ hι q ψ T D hΩ ⟨ρ, _, E, dec, hE, hT, hD⟩ => ?_⟩
  obtain ⟨L⟩ := nonempty_layout hkb
  have coins := hE.card_coins
  have : Nonempty K := (Nat.card_pos_iff.1 (coins ▸ Nat.add_pos_left Nat.card_pos _)).1.map Prod.fst
  -- The sizes, in increasing order: `b`, the cube `4 b²`, `2 ^ (5 κ)`, and the logarithm `2 ^ ℓ` of the batch.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C * (5 * κ) + 5 * κ := ⟨_, rfl⟩
  rw [show (5 * C + 12) * κ = ℓ + 7 * κ by rw [hℓ]; ring]
  have mono {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have two_le : 2 ≤ 2 ^ κ := mono hκ
  have square : 8 * (2 ^ κ) ^ 2 ≤ 2 ^ (5 * κ) := le_trans (le_of_eq (by ring)) (mono (by omega : 2 * κ + 3 ≤ 5 * κ))
  have := Nat.pow_le_pow_left hb 2
  have := Nat.le_self_pow two_ne_zero (2 ^ κ)
  have batch : 2 ^ (5 * κ) ≤ 2 ^ ℓ := mono (by omega)
  have final : 64 * (2 ^ κ * 2 ^ ℓ) ≤ 2 ^ (ℓ + 7 * κ) :=
    le_trans (le_of_eq (by ring)) (mono (by omega : κ + ℓ + 6 ≤ ℓ + 7 * κ))
  have := Nat.le_mul_of_pos_left (2 ^ ℓ) (Nat.two_pow_pos κ)
  have cube : 4 * b ^ 2 ≤ 2 ^ ℓ := by omega
  have stack := L.encodes_by_shifts hι.some cube hE hT hD
  have hints := (hints_encodedBy (q := q) (K := K) (b := b) (ℓ := ℓ) (by omega) (by omega)).mono
    (T' := 10 * 2 ^ ℓ) (D' := 10 * 2 ^ ℓ)
    (Nat.mul_le_mul_right _ ((mono (by omega : 5 * b + 4 ≤ 2 ^ ℓ)).trans (L.le_openedRuns (Ω := Ω))))
    (by omega) (by omega)
  have shifts := ((hC (5 * κ) (by omega) ℓ (by omega) (by omega) Y Ω q).shiftCalls (K := K) (In := Input ι ρ) L
    (by omega) (by rw [← pow_add]; exact mono (by omega)) (card_input_le coins) fun σ => affineWeights (L.spot σ)).mono
    (T' := 10 * 2 ^ ℓ) (D' := 10 * 2 ^ ℓ) le_rfl (by omega) (by omega)
  refine ⟨L.openedRuns (2 ^ 2 ^ ℓ) Ω, Nat.one_le_two_pow.trans L.le_openedRuns,
    (L.openedRuns_le hΩ cube).trans (mono (by rw [add_mul]; omega)), ?_⟩
  exact (((stack.encodedBy (hints.append shifts fun _ ha => ha)).shorten (by rw [Nat.card_fin, L.card_label])).of_subset
    (subset_smallLookups (by omega) (by omega) subset_rfl)).mono (le_of_eq (by ring)) (by omega) (by omega)

end RandomizedEncodings.Stacking
