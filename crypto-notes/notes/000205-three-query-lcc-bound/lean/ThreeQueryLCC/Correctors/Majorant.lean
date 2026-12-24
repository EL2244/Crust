import ThreeQueryLCC.Correctors.Multilinear

/-!
# A small vector on which the corrector makes the same error (Section 3.6)

A corrector that errs fixes the vector `F` of a codeword only roughly. To get a vector that is fixed exactly, we
subtract from `F` a small solution `Z` of a polynomial equation `Z = Φ Z`.

The paper finds `Z` by Brouwer's theorem. Here it is enough to compare `Φ` with a real polynomial `φ` that bounds both
its values and its increments. Iterating `Φ` from zero then takes shorter steps than iterating `φ`, which never passes a
point with `φ ζ ≤ ζ`.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Finset Matrix

variable {ι A : Type} [Fintype A] {q : ℕ} {δ ε : ℝ} {φ ψ : ℝ → ℝ} {Φ Ψ : (ι × A → ℝ) → ι × A → ℝ}

/-- The continuous function `φ` bounds the sizes of the values and of the increments of the continuous map `Φ`. -/
structure Majorizes (φ : ℝ → ℝ) (Φ : (ι × A → ℝ) → ι × A → ℝ) : Prop where
  continuous_bound : Continuous φ
  continuous : Continuous Φ
  value : ∀ {Z a}, SizeLE Z a → SizeLE (Φ Z) (φ a)
  increment : ∀ {Z Z' a b}, SizeLE Z a → SizeLE (Z' - Z) (b - a) → SizeLE (Φ Z' - Φ Z) (φ b - φ a)

namespace Majorizes

theorem const {F : ι × A → ℝ} {c : ℝ} (h : SizeLE F c) : Majorizes (fun _ => c) fun _ => F :=
  ⟨continuous_const, continuous_const, fun _ => h, fun _ _ => by simpa using SizeLE.zero le_rfl⟩

theorem id : Majorizes (fun a => a) fun Z : ι × A → ℝ => Z :=
  ⟨continuous_id, continuous_id, fun h => h, fun _ h => h⟩

theorem add (h : Majorizes φ Φ) (h' : Majorizes ψ Ψ) : Majorizes (fun a => φ a + ψ a) fun Z => Φ Z + Ψ Z where
  continuous_bound := h.continuous_bound.add h'.continuous_bound
  continuous := h.continuous.add h'.continuous
  value hZ := (h.value hZ).add (h'.value hZ)
  increment hZ d := by simpa only [add_sub_add_comm] using (h.increment hZ d).add (h'.increment hZ d)

theorem neg (h : Majorizes φ Φ) : Majorizes φ fun Z => -Φ Z where
  continuous_bound := h.continuous_bound
  continuous := h.continuous.neg
  value hZ p := by simpa using h.value hZ p
  increment hZ d p := by simpa only [Pi.sub_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm] using h.increment hZ d p

theorem sub (h : Majorizes φ Φ) (h' : Majorizes ψ Ψ) : Majorizes (fun a => φ a + ψ a) fun Z => Φ Z - Ψ Z := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (h : Majorizes φ Φ) {c : ℝ} (hc : 0 ≤ c) : Majorizes (fun a => c * φ a) fun Z => c • Φ Z where
  continuous_bound := continuous_const.mul h.continuous_bound
  continuous := h.continuous.const_smul c
  value hZ := (h.value hZ).smul hc
  increment hZ d := by simpa only [smul_sub, mul_sub] using (h.increment hZ d).smul hc

theorem sum {φ : Fin q → ℝ → ℝ} {Φ : Fin q → (ι × A → ℝ) → ι × A → ℝ} (h : ∀ k, Majorizes (φ k) (Φ k))
    (s : Finset (Fin q)) : Majorizes (fun a => ∑ k ∈ s, φ k a) fun Z => ∑ k ∈ s, Φ k Z := by
  induction s using Finset.induction_on with
  | empty => exact const (SizeLE.zero le_rfl)
  | insert k s new ih => simpa only [sum_insert new] using (h k).add ih

variable [Fintype ι]

theorem eval [DecidableEq ι] [DecidableEq A] (T : SmoothMap q δ ι A) {φ : Fin q → ℝ → ℝ}
    {Φ : Fin q → (ι × A → ℝ) → ι × A → ℝ} (h : ∀ k, Majorizes (φ k) (Φ k)) :
    Majorizes (fun a => ∏ k, φ k a) fun Z => T.eval fun k => Φ k Z where
  continuous_bound := continuous_finsetProd _ fun k _ => (h k).continuous_bound
  continuous := by
    have each (k v) : Continuous fun Z => Φ k Z v := continuous_pi_iff.1 (h k).continuous v
    unfold SmoothMap.eval
    fun_prop
  value hZ := T.sizeLE_eval fun k => (h k).value hZ
  increment {Z Z' a b} hZ d p := by
    have hZ' : SizeLE Z' b := by simpa using d.add hZ
    simp only [T.eval_sub_eval, prod_sub_prod, T.slot_mulVec, Finset.sum_apply]
    refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans (sum_comm.trans_le (sum_le_sum fun k _ => ?_))
    exact (T.sizeLE_eval (sizeLE_update (sizeLE_hybrid (fun k => (h k).value hZ) (fun k => (h k).value hZ') k)
      ((h k).increment hZ d) k) p).trans_eq (prod_comp_update (mem_univ k) (fun _ y => y) _ _)

/-- If the majorant does not increase `ζ`, then the map has a fixed point of size at most `ζ`. -/
theorem exists_fixed_point [Nonempty ι] (h : Majorizes φ Φ) {ζ : ℝ} (hζ : 0 ≤ ζ) (stop : φ ζ ≤ ζ) :
    ∃ Z, SizeLE Z ζ ∧ Φ Z = Z := by
  -- The two iterations run side by side in the compact set `S`. At its last point they stand still.
  let S : Set ((ι × A → ℝ) × ℝ) :=
    {s | s.2 ≤ ζ} ∩ ({s | SizeLE s.1 s.2} ∩ {s | SizeLE (Φ s.1 - s.1) (φ s.2 - s.2)})
  have closed {Y : (ι × A → ℝ) → ι × A → ℝ} {y : ℝ → ℝ} (hY : Continuous Y) (hy : Continuous y) :
      IsClosed {s : (ι × A → ℝ) × ℝ | SizeLE (Y s.1) (y s.2)} := by
    simp only [SizeLE, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le (by fun_prop) (by fun_prop)
  have compact : IsCompact S := ((isCompact_closedBall 0 ζ).prod (isCompact_Icc (a := 0) (b := ζ))).of_isClosed_subset
    ((isClosed_le continuous_snd continuous_const).inter ((closed continuous_id continuous_id).inter
      (closed (h.continuous.sub continuous_id) (h.continuous_bound.sub continuous_id))))
    fun s ⟨le, size, _⟩ => ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hζ).2 (SizeLE.mono size le).abs_le),
      SizeLE.nonneg size, le⟩
  have zero : SizeLE (0 : ι × A → ℝ) 0 := SizeLE.zero le_rfl
  obtain ⟨⟨Z, a⟩, ⟨le : a ≤ ζ, size : SizeLE Z a, step : SizeLE (Φ Z - Z) (φ a - a)⟩, last⟩ :=
    compact.exists_isMaxOn ⟨(0, 0), hζ, zero, by simpa using h.value zero⟩ continuous_snd.continuousOn
  have mono : 0 ≤ φ ζ - φ a := (h.increment (Z' := Z) size (by simpa using SizeLE.zero (sub_nonneg.2 le))).nonneg
  have still : φ a ≤ a :=
    isMaxOn_iff.1 last (Φ Z, φ a) ⟨show φ a ≤ ζ by linarith, h.value size, h.increment size step⟩
  exact ⟨Z, size.mono le, funext fun v => sub_eq_zero.1 (abs_nonpos_iff.1 ((step.abs_le v).trans (by linarith)))⟩

/-- If `Φ Z` is much smaller than `Z`, then `F - Z = λ (T (F, …, F) - Φ Z)` for some `Z` of size at most `2 ε`. -/
theorem exists_same_error [Nonempty ι] [DecidableEq A] (h : Majorizes φ Φ) {T : SmoothMap q δ ι A} {x : ι → A}
    (hx : T.Corrects ε x) (hε : 0 ≤ ε) (hε1 : ε < 1) (small : φ (2 * ε) ≤ ε - 2 * ε ^ 2) :
    ∃ Z, SizeLE Z (2 * ε) ∧ (1 - ε)⁻¹ • ((T.eval fun _ => indicator x) - Φ Z) = indicator x - Z := by
  have pos : 0 < 1 - ε := by linarith
  obtain ⟨Z, size, fixed⟩ := ((const (T.sizeLE_defect hx hε1)).add (h.smul (inv_pos.2 pos).le)).exists_fixed_point
    (ζ := 2 * ε) (by positivity) (by rw [← mul_add, inv_mul_le_iff₀ pos]; linarith)
  refine ⟨Z, size, ?_⟩
  conv_rhs => rw [← fixed]
  rw [smul_sub]
  abel

end Majorizes

end ThreeQueryLCC.Correctors
