import LogDepthKeys.Chain.Privacy
import LogDepthKeys.Circuits.Bridge
import RandomizedEncodings.Labels.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# From the steps of the companion note 000121 to a chain

`RandomizedEncodings.FewSteps` is Theorem 7.7 of both papers. Each of its steps gives a link. Repeating the lists
`τ ≤ u³` times before each of the at most `√u` links keeps their length at `2 ^ O(u)`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Finset Matrix
open RandomizedEncodings (HasStep FewSteps outputBit linearForms)

variable {Y Z ι : Type} {ℓ ρ K D : ℕ}

theorem HasDepth.of_companion {S : Set (Y → F2)} {f : Y → F2} (h : RandomizedEncodings.HasDepth S D f) :
    HasDepth S D f := by
  induction h with
  | input hf => exact .input hf
  | const c => exact .const c
  | gate op _ _ ihf ihg => exact .gate op ihf ihg

/-- A step gives a link for any list. -/
theorem exists_link [Nonempty Z] [Fintype ι] (state : Z → Y) {S S' : Set (Y → F2)} (step : HasStep ρ K D S S')
    {ψ : ι → Y → F2} (hψ : ∀ i, ψ i ∈ S) :
    ∃ m ≤ ρ * (Fintype.card ι + K), ∃ (φ : Fin m → Y → F2) (d : Str m → ι → F2), (∀ j, φ j ∈ S') ∧
      IsLink (fun i z => ψ i (state z)) (fun j z => φ j (state z)) d ∧ ∀ i, HasDepth (coords _) D fun x => d x i := by
  let e := Fintype.equivFin ι
  obtain ⟨m, hm, φ, E, d, hφ, fixed, -, shallow⟩ := step _ (fun i => ψ (e.symm i)) fun _ => hψ _
  refine ⟨m, hm, φ, fun x i => d x (e i), hφ, ?_, fun i => ?_⟩
  · refine .of_encoding (fun pairs ξ => E.encoder (fun i => pairs (e.symm i), ξ)) ?_
      (fun z pairs ξ => funext fun i => ?_) fun z pairs => E.injective (state z) _
    · classical
      simp [← pow_add, Nat.add_sub_cancel' E.le]
    · have := congrFun (E.correct (state z) (fun i => pairs (e.symm i)) ξ) (e i)
      rw [fixed] at this
      exact this.trans (by simp [RandomizedEncodings.labels, labels])
  · refine (HasDepth.of_companion (shallow ⟨e i, ()⟩)).of_subset ?_
    rintro _ ⟨⟨j, _⟩, rfl⟩
    exact ⟨j, rfl⟩

theorem exists_dotProduct_of_mem_linearForms {ψ : (Fin ℓ → Bool) → F2} (h : ψ ∈ linearForms ℓ) :
    ∃ c : Str ℓ, ∀ z : Str ℓ, ψ (fun i => F2.toBool (z i)) = c ⬝ᵥ z := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 h
  refine ⟨c, fun z => (Finset.sum_apply ..).trans (sum_congr rfl fun i _ => ?_)⟩
  exact congrArg (c i * ·) (F2.ofBool_toBool (z i))

/-- Steps in series give a chain. The rates multiply and the paddings add. -/
theorem hasChain_of_steps {τ T u n r : ℕ} (hτ : τ ≤ T) (hT : 1 ≤ T) {S : ℕ → Set ((Fin ℓ → Bool) → F2)} {ρ : ℕ → ℕ}
    (bottom : S 0 ⊆ linearForms ℓ) (steps : ∀ i < r, 1 ≤ ρ i ∧ HasStep (ρ i) K u (S (i + 1)) (S i)) [Fintype ι]
    {ψ : ι → (Fin ℓ → Bool) → F2} (hψ : ∀ i, ψ i ∈ S r)
    (room : (Fintype.card ι + r * K) * ∏ i ∈ range r, T * ρ i ≤ 2 ^ n) :
    HasChain τ u n r fun i (z : Str ℓ) => ψ i fun j => F2.toBool (z j) := by
  induction r generalizing ι with
  | zero => exact .linear (by simpa using room) fun i => exists_dotProduct_of_mem_linearForms (bottom (hψ i))
  | succ r ih =>
    have positive : 0 < ∏ i ∈ range (r + 1), T * ρ i := prod_pos fun i hi => Nat.mul_pos hT (steps i (mem_range.1 hi)).1
    obtain ⟨rate, step⟩ := steps r r.lt_succ_self
    obtain ⟨m, hm, φ, d, hφ, link, shallow⟩ :=
      exists_link (fun (z : Str ℓ) j => F2.toBool (z j)) step fun p : ι × Fin τ => hψ p.1
    refine .link (((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ positive)).trans room) link shallow
      (ih (fun i hi => steps i (by omega)) hφ (le_trans ?_ room))
    rw [prod_range_succ, mul_comm _ (T * ρ r), ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [Fintype.card_prod, Fintype.card_fin] at hm
    calc Fintype.card (Fin m) + r * K ≤ ρ r * (Fintype.card ι * τ + K * 1) + r * K * (1 * 1) := by simpa using hm
      _ ≤ ρ r * (Fintype.card ι * T + K * T) + r * K * (T * ρ r) := by gcongr
      _ = _ := by ring

theorem shortChains_of_fewSteps (steps : FewSteps) : ShortChains := by
  intro δ hδ
  obtain ⟨c, hc, -, C, large⟩ := steps (min δ (1 / 2)) (lt_min hδ (by norm_num))
  have slow : ∀ᶠ u : ℕ in atTop, 3 * ((Nat.log 2 u : ℝ) + 1) * (u : ℝ) ^ (1 / 2 : ℝ) ≤ u := by growth
  refine ⟨c, hc, C + 4, ?_⟩
  filter_upwards [large, slow, eventually_ge_atTop 1] with u large slow hu ℓ f hf τ hτ ι _ hι
  obtain ⟨s, hs, circuit⟩ := hasCircuit_iff.1 hf
  obtain ⟨r, S, ρ, -, few, top, bottom, steps, rate⟩ := large ℓ 1 (fun x _ => onBool f x)
    ⟨hf.card_le, by simpa using Nat.one_le_two_pow, (MapInSizeDepth.reindex circuit fun _ => ()).mono (by omega) le_rfl⟩
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  refine ⟨r, few.trans (Real.rpow_le_rpow_of_exponent_le hu' (min_le_left _ _)), ?_⟩
  have repeated : 3 * (Nat.log 2 u + 1) * r ≤ u := by
    have := few.trans (Real.rpow_le_rpow_of_exponent_le hu' (min_le_right _ _))
    exact_mod_cast (mul_le_mul_of_nonneg_left this (by positivity)).trans slow
  have hT : τ ≤ 2 ^ (3 * (Nat.log 2 u + 1)) := by
    rw [mul_comm, pow_mul]
    exact hτ.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two u).le 3)
  have hr : r ≤ 2 ^ u := ((Nat.le_mul_of_pos_left r (by omega)).trans repeated).trans Nat.lt_two_pow_self.le
  have same : f = fun z => outputBit (fun x (_ : Fin 1) => onBool f x) 0 fun j => F2.toBool (z j) :=
    (onBits_onBool f).symm
  rw [same]
  refine hasChain_of_steps hT Nat.one_le_two_pow bottom steps (fun _ => top ▸ ⟨0, rfl⟩) ?_
  rw [prod_mul_distrib, prod_const, card_range, ← pow_mul]
  calc _ ≤ (2 ^ u * 2 ^ (C * u) + 2 ^ u * 2 ^ (C * u)) * (2 ^ u * 2 ^ u) :=
        Nat.mul_le_mul (Nat.add_le_add (hι.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
          (Nat.mul_le_mul_right _ hr)) (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos repeated) rate)
    _ = 2 ^ (C * u + 3 * u + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [add_mul]; omega)

end LogDepthKeys
