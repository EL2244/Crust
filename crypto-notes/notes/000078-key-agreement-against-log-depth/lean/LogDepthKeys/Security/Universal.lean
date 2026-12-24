import LogDepthKeys.Security.Iteration
import LogDepthKeys.Security.Majority
import Shared.LinearAlgebra.GrowthTactic

/-!
# A universal function for size and depth (Lemma 9.2)

Control bits choose the gate at each node of a complete binary tree, and the input at each leaf. One such tree for each
wire carries out a slice of a circuit, and the slice is repeated.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Finset

/-- One formula `U` becomes any formula of depth `d` when its control bits are set. -/
theorem exists_universal_formula (W : Type) [Fintype W] {v : ℕ} (hW : Fintype.card W ≤ 2 ^ v) (d : ℕ) :
    ∃ (Control : Type) (_ : Fintype Control) (U : (Control → F2) → (W → F2) → F2),
      Fintype.card Control ≤ 2 ^ (v + 2 + 2 * d) ∧ (∀ f, HasDepth (coords W) d f → ∃ c, U c = f) ∧
      ∀ (X : Type) (S : Set (X → F2)) (c : X → Control → F2) (x : X → W → F2), bitsOf c ⊆ S → bitsOf x ⊆ S →
        HasDepth S (v + 2 + 4 * d) fun y => U (c y) (x y) := by
  classical
  induction d with
  | zero =>
    refine ⟨Option W, inferInstance, fun c x => ∑ w, c (some w) * x w + c none, ?_, fun f hf => ?_,
      fun X S c x hc hx => ?_⟩
    · have := Nat.two_pow_pos v
      rw [Fintype.card_option, mul_zero, add_zero, pow_add]
      omega
    · cases hf with
      | input hf =>
        obtain ⟨w, rfl⟩ := hf
        exact ⟨fun o => if o = some w then 1 else 0, by simp⟩
      | const b => exact ⟨fun o => if o = none then b else 0, by simp⟩
    · exact ((HasDepth.sum_univ hW fun w => (HasDepth.input (d := 0) (hc (mem_bitsOf c (some w)))).mul
        (.input (hx (mem_bitsOf x w)))).add (.input (hc (mem_bitsOf c none)))).mono (by omega)
  | succ d ih =>
    obtain ⟨Control, _, U, size, universal, shallow⟩ := ih
    refine ⟨(F2 × F2) ⊕ Control ⊕ Control, inferInstance,
      fun c x => c (.inl (U (fun i => c (.inr (.inl i))) x, U (fun i => c (.inr (.inr i))) x)), ?_, fun f hf => ?_,
      fun X S c x hc hx => ?_⟩
    · have : 2 ^ 2 ≤ 2 ^ (v + 2 + 2 * d) := Nat.pow_le_pow_right two_pos (by omega)
      rw [mul_add, ← add_assoc, pow_add]
      simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
      omega
    · obtain ⟨op, f₁, f₂, h₁, h₂, rfl⟩ : ∃ (op : F2 → F2 → F2) (f₁ f₂ : (W → F2) → F2),
          HasDepth (coords W) d f₁ ∧ HasDepth (coords W) d f₂ ∧ f = fun x => op (f₁ x) (f₂ x) := by
        cases hf with
        | input hf => exact ⟨fun a _ => a, f, f, .input hf, .input hf, rfl⟩
        | const b => exact ⟨fun a _ => a, _, _, .const b, .const b, rfl⟩
        | gate op hf hg => exact ⟨op, _, _, hf, hg, rfl⟩
      obtain ⟨c, rfl⟩ := universal f₁ h₁
      obtain ⟨c', rfl⟩ := universal f₂ h₂
      exact ⟨Sum.elim (fun p => op p.1 p.2) (Sum.elim c c'), rfl⟩
    · have subtree (side : Control → (F2 × F2) ⊕ Control ⊕ Control) :=
        shallow X S (fun y i => c y (side i)) x (Set.range_subset_iff.2 fun i => hc (mem_bitsOf c _)) hx
      exact (HasDepth.sum_univ (k := 2) (by simp) fun p : F2 × F2 =>
        (HasDepth.gate (fun a b => if (a, b) = p then 1 else 0) (subtree (.inr <| .inl ·))
          (subtree (.inr <| .inr ·))).mul (.input (hc (mem_bitsOf c (.inl p))))).congr (by simp)

/-- A universal function for `k` slices of depth `v`. -/
theorem exists_universal_of_slices (v k : ℕ) : ∃ (ℓ : ℕ) (f : Str ℓ → F2),
    HasCircuit f ((k + 2) * 2 ^ (6 * v + 6)) (k * (5 * v + 4) : ℕ) ∧
      ∀ (ι : Type) [Fintype ι] (g : (ι → F2) → F2), HasCircuit g (2 ^ v) (v * k : ℕ) → IsRestriction g f := by
  obtain ⟨W, _, out, hW⟩ : ∃ (W : Type) (_ : Fintype W) (_ : W), Fintype.card W = 2 ^ (v + 2) :=
    ⟨Fin _, inferInstance, ⟨0, Nat.two_pow_pos _⟩, Fintype.card_fin _⟩
  obtain ⟨Control, _, U, size, universal, shallow⟩ := exists_universal_formula W hW.le v
  let after (t : ℕ) (y : (W × Control) ⊕ W → F2) : W → F2 :=
    (fun x w => U (fun c => y (.inl (w, c))) x)^[t] fun w => y (.inr w)
  have circuit := (circ_of_layers (S := coords _) after (Set.range_subset_iff.2 fun w => ⟨.inr w, rfl⟩) (fun t w =>
    (shallow _ _ (fun y c => y (.inl (w, c))) (after t) (Set.range_subset_iff.2 fun c => .inl ⟨_, rfl⟩)
      Set.subset_union_right).congr fun y => by simp only [after, Function.iterate_succ_apply']) k).hasCircuit
    (mem_bitsOf _ out)
  let e := Fintype.equivFin ((W × Control) ⊕ W)
  refine ⟨_, _, (circuit.rename e).mono ?_ (Nat.cast_le.2 (Nat.mul_le_mul_left k (by omega))), fun ι _ g hg => ?_⟩
  · have wires : 2 ^ (v + 2) ≤ 2 ^ (6 * v + 6) := Nat.pow_le_pow_right two_pos (by omega)
    have controls : 2 ^ (v + 2) * Fintype.card Control ≤ 2 ^ (6 * v + 6) :=
      (Nat.mul_le_mul_left _ size).trans (pow_add 2 _ _ ▸ Nat.pow_le_pow_right two_pos (by omega))
    rw [Fintype.card_sum, Fintype.card_prod, hW, mul_assoc, ← pow_add, add_mul,
      show v + 2 + (v + 2 + 2 + 4 * v) = 6 * v + 6 by omega]
    omega
  · obtain ⟨round, start, hround, computes⟩ :=
      hg.exists_iterate (by have := Nat.two_pow_pos v; rw [hW, pow_add]; omega) out
    choose c hc using fun w => universal (round^[v] · w) ((HasDepth.iterate hround v w).mono (by omega))
    refine ⟨fun i => (e.symm i).elim (fun p => .inr (c p.1 p.2)) start, fun z => ?_⟩
    simp [computes _ le_rfl, after, hc, Function.iterate_mul]

/-- Every function of size `2 ^ v` and depth `v ^ (1 + c)` is a restriction of `f`, for `v` up to `u / 12`. -/
def IsUniversal (c : ℝ) (u : ℕ) {ℓ : ℕ} (f : Str ℓ → F2) : Prop :=
  ∀ v : ℕ, 12 * v ≤ u → ∀ (ι : Type) [Fintype ι] (g : (ι → F2) → F2),
    HasCircuit g (2 ^ v) ((v : ℝ) ^ (1 + c)) → IsRestriction g f

/-- **Lemma 9.2.** -/
theorem exists_universal {c : ℝ} (hc : 0 < c) : ∀ᶠ u : ℕ in atTop,
    ∃ (ℓ : ℕ) (f : Str ℓ → F2), HasCircuit f (2 ^ u) ((u : ℝ) ^ (1 + c)) ∧ IsUniversal c u f := by
  have few : ∀ᶠ v : ℕ in atTop, ⌈(v : ℝ) ^ c⌉₊ + 2 ≤ 2 ^ v := by growth
  filter_upwards [(Nat.tendsto_div_const_atTop (n := 12) (by omega)).eventually (few.and (eventually_ge_atTop 4))]
    with u ⟨few, large⟩
  obtain ⟨v, hv⟩ : ∃ v, v = u / 12 := ⟨_, rfl⟩
  rw [← hv] at few large
  obtain ⟨ℓ, f, circuit, universal⟩ := exists_universal_of_slices v ⌈(v : ℝ) ^ c⌉₊
  refine ⟨ℓ, f, circuit.mono ?_ ?_, fun v' hv' ι _ g hg =>
    universal ι g (hg.mono (Nat.pow_le_pow_right two_pos (by omega)) ?_)⟩
  · exact (Nat.mul_le_mul_right _ few).trans (pow_add 2 _ _ ▸ Nat.pow_le_pow_right two_pos (by omega))
  · have slices : (⌈(v : ℝ) ^ c⌉₊ : ℝ) ≤ 2 * (v : ℝ) ^ c :=
      Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_rpow (Nat.one_le_cast.2 (by omega)) hc.le))
    rw [Real.rpow_one_add' u.cast_nonneg (by positivity), Nat.cast_mul]
    calc _ ≤ 2 * (v : ℝ) ^ c * (5 * v + 4 : ℕ) := by gcongr
      _ = (2 * (5 * v + 4) : ℕ) * (v : ℝ) ^ c := by push_cast; ring
      _ ≤ _ := by gcongr <;> omega
  · rw [Real.rpow_one_add' v'.cast_nonneg (by positivity), Nat.cast_mul]
    calc _ ≤ (v : ℝ) * (v : ℝ) ^ c := by gcongr <;> omega
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) v.cast_nonneg

end LogDepthKeys
