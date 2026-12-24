import RandomizedEncodings.Calls.Rules
import RandomizedEncodings.Stacking.DegreeReduction
import RandomizedEncodings.Junk.Code
import Shared.Algebra.MvPolynomial.FiniteField
import Shared.LinearAlgebra.Estimates

/-!
# The loop that crosses one layer (Figure 3)

A lookup of arity `ℓ` in the sums of one layer is a polynomial of degree `2 ℓ` in the layer below, and degree reduction
turns polynomials of degree `t` into lookups of arity `O(log t)`. So for large `t` the arity ends no higher than it
began. One number `t` serves as the degree, as `1 / ε`, and as the bound on the parameters of the code.
-/

noncomputable section

namespace RandomizedEncodings.Loop

open Complexity Finset

/-- Degree reduction takes degree `t` to arity `ℓ`, at the rate `1 + 1 / t` and with the overhead `ϰ`. -/
def ReducesDegree (t ℓ ϰ : ℕ) : Prop :=
  ∀ (Y Ω N : Type) [Fintype Ω] [Fintype N] (q : Ω → Y → F2) (v : N → Y → F2), IsFamily q t t v →
    Fintype.card N ≤ 2 ^ t → ∀ (ψ : Y → F2) (B n T D : ℕ), 1 ≤ B → EncodedBy (key (Fin B) ψ) {polynomial v t} n T D →
    ∃ M n' : ℕ, 1 ≤ M ∧ M ≤ 2 ^ ϰ ∧ (n' : ℝ) ≤ (1 + 1 / t) * (M * n) ∧
      EncodedBy (key (Fin (M * B)) ψ) (lookupsOf ℓ (sumsOf ϰ (Set.range q))) n' (T + ϰ) (T + D + ϰ)

/-- The loop closes with parameters that are polynomial in the depth `d`. -/
theorem closes : ∃ C : ℕ, ∀ d ≥ 2, ∃ t ℓ ϰ : ℕ, ReducesDegree t ℓ ϰ ∧ 1 ≤ ℓ ∧ 2 * ℓ ≤ t ∧ 2 * d ^ 2 ≤ t ∧
    t ≤ d ^ C ∧ 2 ^ ℓ ≤ d ^ C ∧ ϰ ≤ d ^ C := by
  obtain ⟨C, hC⟩ := degree_reduction
  refine ⟨(4 * C + 4) * (2 * (C + 1)), fun d hd => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 d + (4 * C + 3) := ⟨_, rfl⟩
  have large : 2 * d ≤ 2 ^ j := (Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self one_lt_two d).le).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega))
  have small : 2 ^ j ≤ d ^ (4 * C + 4) := by
    rw [hj, pow_add, pow_succ' d (4 * C + 3)]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_le_pow_left hd _)
  have poly {e : ℕ} (he : e ≤ j * (2 * (C + 1))) : 2 ^ e ≤ d ^ ((4 * C + 4) * (2 * (C + 1))) :=
    (Nat.pow_le_pow_right two_pos he).trans (by rw [pow_mul 2 j, pow_mul d]; exact Nat.pow_le_pow_left small _)
  have hCj : 4 * C + 2 ≤ j := by omega
  refine ⟨2 ^ (j * 2), C * (j * 2) + 1, 2 ^ (C * (j * 2)), fun Y Ω N _ _ q v hq hN ψ B n T D hB h => ?_, by omega,
    ?_, ?_, poly (Nat.mul_le_mul_left j (by omega)), poly (by nlinarith), poly (by nlinarith)⟩
  · obtain ⟨M, n', hM, hM', hn', h⟩ := hC (j * 2) (by omega) Y Ω N q v hq hN ψ B n T D hB h
    exact ⟨M, n', hM, hM', by rwa [Nat.cast_pow, Nat.cast_ofNat],
      h.of_subset fun _ ⟨P, hP, ψ, hcard, h⟩ => ⟨P, hP, ψ, by omega, h⟩⟩
  · rw [pow_mul]
    exact le_trans (by nlinarith) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
  · rw [pow_mul]
    exact le_trans (by nlinarith) (Nat.pow_le_pow_left large 2)

variable {Y N : Type} {t ℓ ϰ i : ℕ} {f : Y → F2} {S S' : Set (Y → F2)}

/-- The degree at most doubles with each layer. -/
theorem degree_of_hasDepth {V : Finset (Y → F2)} {d : ℕ} (h : HasDepth ↑V d f) :
    HasDegreeLEIn (fun y (v : V) => v.val y) f (2 ^ d) := by
  induction h with
  | input hf => exact (HasDegreeLEIn.coord (v := fun y (v : V) => v.val y) ⟨_, hf⟩).mono Nat.one_le_two_pow
  | const c => exact .const c
  | @gate d f g op _ _ hf hg =>
    have unary (u : F2 → F2) : HasDegreeLEIn (fun y (v : V) => v.val y) (fun y => u (f y)) (2 ^ d) :=
      ((HasDegreeLEIn.const (u 0)).add (hf.const_mul (u 0 + u 1))).congr fun y => (F2.apply_eq u (f y)).symm
    exact ((((unary (op · 0)).mono (Nat.le_add_right _ _)).add ((unary fun b => op b 0 + op b 1).mul hg)).congr
      fun y => (F2.apply_eq (op (f y)) (g y)).symm).mono (by omega)

/-- A lookup of arity `ℓ` whose address bits have degree `e` is a polynomial call of degree `ℓ e`. -/
theorem lookup_subset_polynomial {v : N → Y → F2} {e : ℕ} {C : Call Y} (hC : C ∈ lookupsOf ℓ S)
    (hS : S ⊆ polynomial v e) (ht : e * ℓ ≤ t) : C ⊆ polynomial v t := by
  obtain ⟨P, _, ψ, hP, hψ, rfl⟩ := hC
  have := Fintype.ofFinite P
  intro f hf
  refine (((hasDegreeLE_card (table (fun y l => ψ l y) f)).comp (g := fun y l => ψ l y) fun l => hS (hψ l)).congr
    (table_apply hf)).mono (le_trans ?_ ht)
  simpa [mul_comm] using Nat.mul_le_mul_left e hP

/-- After `i` turns of the loop, a key for `f` has an encoding by lookups with address bits in `S`. -/
def After (t ℓ ϰ i : ℕ) (f : Y → F2) (S : Set (Y → F2)) : Prop :=
  ∃ B n : ℕ, 1 ≤ B ∧ B ≤ 2 ^ (i * ϰ) ∧ (n : ℝ) ≤ (1 + 1 / t) ^ i * B ∧
    EncodedBy (key (Fin B) f) (lookupsOf ℓ S) n (i * ϰ) (i ^ 2 * ϰ)

theorem After.mono (h : After t ℓ ϰ i f S) (hS : S ⊆ S') : After t ℓ ϰ i f S' :=
  let ⟨B, n, hB, hB', hn, h⟩ := h
  ⟨B, n, hB, hB', hn, h.of_subset fun _ ⟨P, hP, ψ, hcard, hψ, e⟩ => ⟨P, hP, ψ, hcard, fun l => hS (hψ l), e⟩⟩

theorem After.zero (hℓ : 1 ≤ ℓ) (hf : f ∈ S) : After t ℓ ϰ 0 f S := by
  refine ⟨1, _, le_rfl, Nat.one_le_two_pow, ?_, (EncodedBy.refl (𝒞 := {label f}) fun _ : Fin 1 => rfl).weaken ?_⟩
  · simp
  · rintro _ rfl
    exact ⟨_, ⟨Unit, inferInstance, fun _ => f, by simpa using hℓ, fun _ => hf, rfl⟩,
      fun g hg y y' e => hg (congrFun e ())⟩

/-- One turn leads from the sums of the layer `O` to short sums of the symbols of a code for the layer `V` below it. -/
theorem After.turn {Ω : Type} [Fintype Ω] {O : Set (Y → F2)} {V : Finset (Y → F2)} {q : Ω → Y → F2}
    (h : After t ℓ ϰ i f (Submodule.span F2 O)) (reduce : ReducesDegree t ℓ ϰ) (ht : 2 * ℓ ≤ t)
    (hO : ∀ g ∈ O, HasDepth ↑V 1 g) (hV : #V ≤ 2 ^ t) (hq : IsFamily q t t fun v : V => v.val) :
    After t ℓ ϰ (i + 1) f (sumsOf ϰ (Set.range q)) := by
  obtain ⟨B, n, hB, hB', hn, h⟩ := h
  have quadratic : Submodule.span F2 O ≤ lowDegreeIn (fun y (v : V) => v.val y) 2 :=
    Submodule.span_le.2 fun g hg => degree_of_hasDepth (hO g hg)
  obtain ⟨M, n', hM, hM', hn', h⟩ := reduce Y Ω V q _ hq (by simpa using hV) f B n _ _ hB
    (h.weaken fun C hC => ⟨_, rfl, lookup_subset_polynomial (v := fun v : V => v.val) hC (fun _ hg => quadratic hg) ht⟩)
  refine ⟨M * B, n', Nat.mul_pos hM hB, (Nat.mul_le_mul hM' hB').trans_eq (by ring), ?_,
    h.mono le_rfl (by linarith) (by nlinarith [Nat.zero_le (i * ϰ)])⟩
  calc (n' : ℝ) ≤ (1 + 1 / t) * (M * ((1 + 1 / t) ^ i * B)) := hn'.trans (by gcongr)
    _ = _ := by rw [pow_succ, Nat.cast_mul]; ac_rfl

/-- The rate of all the turns together is a constant. -/
theorem rate_le_two (hi : 2 * i ≤ t) : (1 + 1 / t : ℝ) ^ i ≤ 2 := by
  have small : 2 * i * (1 / t : ℝ) ≤ 1 := by
    rw [mul_one_div]; exact div_le_one_of_le₀ (by exact_mod_cast hi) t.cast_nonneg
  linarith [Real.one_add_pow_le_one_add_two_mul (x := 1 / t) (n := i) (by positivity) (by linarith)]

/-- After `i` turns we have crossed the top `i` layers of a formula. -/
theorem cross_layers {d : ℕ} (reduce : ReducesDegree t ℓ ϰ) (hℓ : 1 ≤ ℓ) (ht : 2 * ℓ ≤ t) (hd : 2 * d ^ 2 ≤ t)
    (hf : HasDepth S d f) (hi : i ≤ d) : ∃ O : Finset (Y → F2), #O ≤ 2 ^ i ∧ (∀ g ∈ O, HasDepth S (d - i) g) ∧
      After t ℓ ϰ i f (Submodule.span F2 (O : Set (Y → F2))) := by
  induction i with
  | zero => exact ⟨{f}, by simp, by simpa using hf, .zero hℓ (Submodule.subset_span (by simp))⟩
  | succ i ih =>
    obtain ⟨O, hO, depth, after⟩ := ih (by omega)
    obtain ⟨V, hV, below, layer⟩ :=
      HasDepth.exists_layer (d := d - (i + 1)) (e := 1) fun g hg => (depth g hg).mono (by omega)
    have width {e : ℕ} (he : i + 1 ≤ e) : #V ≤ 2 ^ e := le_trans (by omega) (Nat.pow_le_pow_right two_pos he)
    have square : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
    obtain ⟨Ω, _, q, hq, symbols⟩ := exists_code (d := d) (fun v : V => v.val) (by omega) (by simpa using width hi)
    refine ⟨V, width le_rfl, below,
      (after.turn reduce ht layer (width (by omega)) (hq.mono (by linarith) (by omega))).mono (sumsOf_subset ?_)⟩
    rintro _ ⟨ω, rfl⟩
    exact Submodule.span_mono (Set.range_subset_iff.2 Subtype.property) (symbols ω)

end RandomizedEncodings.Loop
