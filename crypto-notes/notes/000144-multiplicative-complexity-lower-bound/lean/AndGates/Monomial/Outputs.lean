import AndGates.Background.Fields
import AndGates.Circuits
import AndGates.Statements
import Shared.Algebra.Fields.Trace

/-!
# From one output to many (Lemma 3.5)

Some nonzero sum of `m` outputs does not use the last `m - 1` gates. For a power map, every such sum is a trace.
-/

namespace AndGates.Monomial

open Complexity Finset

variable {n m e : ℕ} {A : ℝ}

/-- Each wire has a coefficient for each of the last `j` gates, and two wires with the same coefficients differ by an
earlier wire. -/
theorem exists_coefficients {X : Type} {W₀ W : Submodule 𝔽₂ (X → 𝔽₂)} {j : ℕ} (last : Reaches W₀ j W) :
    ∃ coefficients : W → Vec j, ∀ v w, coefficients v = coefficients w → v.val - w.val ∈ W₀ := by
  induction last with
  | start => exact ⟨0, fun v w _ => W₀.sub_mem v.2 w.2⟩
  | @gate _ W u u' _ _ _ ih =>
    obtain ⟨coefficients, ih⟩ := ih
    choose earlier mem c eq using fun w : ↥(W ⊔ 𝔽₂ ∙ u * u') => exists_eq_add_smul w.2
    refine ⟨fun w => Fin.cons (c w) (coefficients ⟨earlier w, mem w⟩), fun v w same => ?_⟩
    rw [eq v, eq w, show c v = c w from congrFun same 0, add_sub_add_right_eq_sub]
    exact ih _ _ (congrArg Fin.tail same)

/-- **Lemma 3.5.** If every nonzero sum of the `m` outputs needs `A > 0` gates, then the map needs `A + m - 1`. -/
theorem many_outputs {f : Vec n → Vec m} (outputs : 0 < m) (pos : 0 < A) (h : ∀ c ≠ 0, A ≤ MC fun x => c ⬝ᵥ f x) :
    A + m - 1 ≤ MCMap f := by
  obtain ⟨W, circuit, wire⟩ :=
    hasAnds_pi_iff.1 (MCMap_le_iff.1 (show MCMap f ≤ MCMap f - (m - 1) + (m - 1) by omega))
  obtain ⟨W₀, first, last⟩ := circuit.split
  obtain ⟨coefficients, earlier⟩ := exists_coefficients last
  let output (c : Vec m) : W := ⟨∑ i, c i • (f · i), W.sum_mem fun i _ => W.smul_mem _ (wire i)⟩
  obtain ⟨c, c', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (coefficients ∘ output)
    (by simpa using Nat.pow_lt_pow_right one_lt_two (show m - 1 < m by omega))
  have cheap : (MC fun x => (c - c') ⬝ᵥ f x) ≤ MCMap f - (m - 1) := by
    refine MC_le_iff.2 (hasAnds_iff.2 ⟨W₀, first, ?_⟩)
    convert earlier _ _ same using 1
    exact funext fun x => by simp [output, dotProduct, Finset.sum_apply, sub_mul]
  have needed := h _ (sub_ne_zero.2 ne)
  generalize (MC fun x => (c - c') ⬝ᵥ f x) = B at cheap needed
  have : 0 < B := by exact_mod_cast pos.trans_le needed
  have : (B + m : ℝ) ≤ MCMap f + 1 := by norm_cast; omega
  linarith

/-- Every nonzero sum of the coordinates of `y` is `Tr(α y)` for some `α ≠ 0`. -/
theorem exists_trace_eq (L : BinaryField n) {c : Vec n} (hc : c ≠ 0) :
    ∃ α : L, α ≠ 0 ∧ ∀ y, c ⬝ᵥ L.ofBits.symm y = Algebra.trace 𝔽₂ L (α * y) := by
  obtain ⟨α, h⟩ := FiniteField.exists_forall_eq_trace_mul (dotProductEquiv 𝔽₂ (Fin n) c ∘ₗ L.ofBits.symm.toLinearMap)
  refine ⟨α, ?_, h⟩
  rintro rfl
  exact hc (funext fun i => by simpa using h (L.ofBits (Pi.single i 1)))

/-- A bound for all the traces of a monomial gives the bounds for its output bits and for the whole map. -/
theorem powerNeeds_of_trace (pos : 0 < A) (trace : ∀ (L : BinaryField n) (α : L), α ≠ 0 → A ≤ MC (L.traceMonomial α e)) :
    PowerNeeds n e A := by
  have sums (L : BinaryField n) (c : Vec n) (hc : c ≠ 0) : A ≤ MC fun x => c ⬝ᵥ L.power e x := by
    obtain ⟨α, hα, eq⟩ := exists_trace_eq L hc
    rw [show (fun x => c ⬝ᵥ L.power e x) = L.traceMonomial α e from funext fun x => eq _]
    exact trace L α hα
  exact ⟨trace, fun L i => by simpa using sums L (Pi.single i 1) fun h => by simpa using congrFun h i,
    fun L => many_outputs L.pos pos (sums L)⟩

end AndGates.Monomial
