import NodeHiding.AttemptStopChance
import NodeHiding.SetupInstance
/-! field_span_f2 and stops_bound.  q = |F| = 2^192, |K| = 2^64. -/
open Finset Classical Module
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2]

/-- spanning over 𝔽₂ is additive closure -/
theorem field_span_f2 [Finite F] (hF : Nat.card F = 2 ^ 192) : ((unif (Fin 10 → F)).Pr fun r =>
    AddSubgroup.closure {v | ∃ i < 2 ^ 10, v = eqn 10 (nat r) i} ≠ ⊤) ≤ 4.01 / 2 ^ 192 := by
  letI := ZMod.algebra F 2
  refine (Pr_le _ fun r hr e => hr ?_).trans (span10 hF)
  exact clo_scale _ r one_ne_zero (fun b => by rw [eqn_set, mul_one]; exact ⟨b, rfl⟩) e

theorem field_span_k (h3 : finrank K F = 3) (r : Fin 4 → F) :
    Submodule.span K {v | ∃ i < 2 ^ 4, v = eqn 4 (nat r) i} = ⊤ ↔
      ∃ e e', e ≠ e' ∧ r e ∉ Set.range (algebraMap K F) ∧ r e' ∉ Set.range (algebraMap K F) := by
  rw [eqn_set]; exact span_iff h3 r

/-- emptiness test: seven coins never span, so the bound of field_span_f2 needs the later coins -/
theorem field_span_f2_seven [Finite F] (hF : Nat.card F = 2 ^ 192) (r : Fin 7 → F) :
    AddSubgroup.closure {v | ∃ i < 2 ^ 7, v = eqn 7 (nat r) i} ≠ ⊤ := fun e => by
  letI := ZMod.algebra F 2
  rw [eqn_set] at e
  have a : eqSpan (ZMod 2) r = ⊤ := eq_top_iff.mpr fun v _ =>
    (AddSubgroup.closure_le (eqSpan (ZMod 2) r).toAddSubgroup).mpr Submodule.subset_span (e ▸ AddSubgroup.mem_top v)
  have b := finrank_range_le_card (R := ZMod 2) (eqv r)
  rw [Set.finrank, show Submodule.span _ _ = ⊤ from a, finrank_top, rk192 hF] at b
  simp at b

variable [Finite K] [Finite F]
/-- the first four tests (Live at 41 coins) on uniform coins; second coins and columns b, t are arbitrary -/
theorem stops_bound (S : Setup K F) (hK : Nat.card K = 2 ^ 64) (hF : Nat.card F = 2 ^ 192)
    (b : (Fin 41 → F) → ℕ → F) (t : (Fin 41 → F) → ℕ → Option (Fin 48 ↪ Fin n0)) :
    ((unif (Fin 41 → F)).Pr fun r => ¬ Live S (fun i => ⟨nat r i, b r i, t r i⟩) 41) < 81 / 2 ^ 192 ∧
    (81 : ℝ) / 2 ^ 192 < 2 ^ (-185.6 : ℝ) := by
  refine ⟨stops S hK hF b t, ?_⟩
  rw [show (-185.6 : ℝ) = 32 * ((5 : ℕ) : ℝ)⁻¹ - (192 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast,
    Real.rpow_mul (by norm_num)]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rw [Real.lt_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
  norm_num

omit [CharP F 2] in
/-- the last test on a plain model: n uniform tail coins, wd cuts one into words, two searches on uniform answers -/
theorem stops_bound_tail (hK : Nat.card K = 2 ^ 64) (hF : Nat.card F = 2 ^ 192) {n : ℕ} (wd : F ≃ (Fin 3 → K))
    (at' : Fin 22 → Fin n) (i₀ : Fin n) :
    ((unif ((Fin n → F) × (Fin (2 ^ (21 + 8)) → Fin (2 ^ 21)) × (Fin (2 ^ (16 + 8)) → Fin (2 ^ 16)))).Pr fun w =>
      wd (w.1 i₀) 2 = 0 ∨ (∃ i, w.1 (at' i) = 0 ∨ w.1 (at' i) = 1) ∨ (∀ i, w.2.1 i ≠ 0) ∨ ∀ i, w.2.2 i ≠ 0)
      < 1 / 2 ^ 64 + 44 / 2 ^ 192 + 2 * Real.exp (-256) := tail hK hF wd at' i₀ 21 16

omit [CharP F 2] [Finite K] in
/-- emptiness test: the stops do happen, with chance at least 1/q -/
theorem stops_bound_low (S : Setup K F) (b : (Fin 41 → F) → ℕ → F)
    (t : (Fin 41 → F) → ℕ → Option (Fin 48 ↪ Fin n0)) : ((Nat.card F : ℝ))⁻¹ ≤
    (unif (Fin 41 → F)).Pr fun r => ¬ Live S (fun i => ⟨nat r i, b r i, t r i⟩) 41 := by
  rw [← Pr_eq (0 : F), ← Pr_coord (0 : Fin 41) fun a : F => a = 0]
  exact Pr_le _ fun r e h => h.2.1 (by norm_num) e

/-- coins that pass every test and cut exist -/
theorem passing_coins (S : Setup K F) (hK : Nat.card K = 2 ^ 64) (hF : Nat.card F = 2 ^ 192) :
    ∃ c : ℕ → Coin F, ∀ i, Cut S c i := by
  have := stops S hK hF (fun _ _ => 0) fun _ _ => some (Fin.castLEEmb (by norm_num))
  by_contra n
  rw [Pr_not, Pr_false _ fun r h => n ⟨_, fun i => ⟨⟨fun _ => h.1 (by omega), fun _ => h.2.1 (by omega),
    fun _ => h.2.2.1 (by omega), fun _ => h.2.2.2.1 (by omega), fun _ => by simp⟩,
    fun _ => left_ne_zero_of_mul (h.2.2.1 (by omega)).1, fun _ => (h.2.2.2.1 (by omega)).2⟩⟩] at this
  norm_num at this

/-- non-vacuity: fields of sizes 2^64 and 2^192 with all data of Setup -/
theorem setup_instance : Nat.card K64 = 2 ^ 64 ∧ Nat.card F192 = 2 ^ 192 ∧ finrank K64 F192 = 3 ∧ CharP F192 2 ∧
    Nonempty (Setup K64 F192) := ⟨card64, card192, rank3, inferInstance, setup_exists⟩
end NodeHiding.HidingResults
