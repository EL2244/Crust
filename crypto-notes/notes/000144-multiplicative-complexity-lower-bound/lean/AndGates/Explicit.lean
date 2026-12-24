import AndGates.Definitions.Construction
import AndGates.Explicit.Arithmetic

/-!
# The monomial and Construction 5.2 are explicit

Both are a few operations in large binary fields, so the work lies in constructing the fields in deterministic polynomial
time. The paper cites Shoup for this. We prove it for odd degrees (`Explicit/Shoup.lean`), and we use no others.
For `θ` the paper takes the root of the polynomial that defines the field, and we search the basis for a suitable element.
-/

noncomputable section

namespace AndGates

open Complexity Finset Shoup

/-- Functions that are computed at a decidable set of lengths extend to an explicit family. -/
private theorem exists_explicit {Y : ℕ → Type} [∀ n, Coded (Y n)] [∀ n, Zero (Y n)] {good : ℕ → Prop}
    (decidable : PDec enc good) (f : ∀ n : Subtype good, Vec n → Y n) (zero : PTime enc fun n => (0 : Y n))
    (hf : PTime (ext enc fun n : Subtype good => Vec n) fun p => f p.1 p.2) :
    ∃ g : ∀ n, Vec n → Y n, (PolyTime fun x : Σ n, Vec n => g x.1 x.2) ∧ ∀ n (h : good n), g n = f ⟨n, h⟩ := by
  classical
  refine ⟨fun n x => if h : good n then f ⟨n, h⟩ x else 0, PTime.polyTime ?_, fun n h => funext fun x => dite_eq_left h⟩
  exact .dite decidable.weaken (hf.pull (fun p : {p : Σ n, Vec n // good p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self)
    zero.weaken.restrict

/-! ## The monomial -/

/-- The rounded cube root is found by counting. -/
private theorem ceil_cbrt (n : ℕ) : ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ = #{r ∈ range n | r ^ 3 < n} := by
  refine (card_range _).symm.trans (congrArg card (Finset.ext fun r => ?_))
  rw [mem_range, Nat.lt_ceil, one_div, Real.lt_rpow_inv_iff_of_pos r.cast_nonneg n.cast_nonneg (by norm_num), mem_filter,
    mem_range, and_iff_right_of_imp (Nat.le_self_pow (by decide) r).trans_lt]
  norm_cast

/-- In a suitable basis, the monomial of Theorem 3.1(iii) is explicit. -/
theorem exists_explicit_monomial : ∃ f, Explicit f ∧
    ∀ n, Odd n → ∃ L : BinaryField n, f n = L.traceMonomial 1 (2 ^ (⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ + 1) - 1) := by
  obtain ⟨L, hL⟩ := exists_fields (e := enc) (n := fun n : {n : ℕ // Odd n} => n.1) (by polytime) (·.2)
  obtain ⟨f, explicit, eq⟩ := exists_explicit (Y := fun _ => 𝔽₂) (good := Odd) (by polytime)
    (fun n => (L n).traceMonomial 1 (2 ^ (⌈(n.1 : ℝ) ^ (1 / 3 : ℝ)⌉₊ + 1) - 1)) (.const 0) <| by
      simp only [BinaryField.traceMonomial, one_mul, ceil_cbrt]
      polytime [ptime_trace, ptime_pow_two_pow_sub_one]
  exact ⟨f, explicit, fun n odd => ⟨_, eq n odd⟩⟩

/-- So is the map with all `n` outputs. -/
theorem exists_explicit_power : ∃ f, ExplicitMap f ∧
    ∀ n, Odd n → ∃ L : BinaryField n, f n = L.power (2 ^ (⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ + 1) - 1) := by
  obtain ⟨L, hL⟩ := exists_fields (e := enc) (n := fun n : {n : ℕ // Odd n} => n.1) (by polytime) (·.2)
  obtain ⟨f, explicit, eq⟩ := exists_explicit (Y := Vec) (good := Odd) (by polytime)
    (fun n => (L n).power (2 ^ (⌈(n.1 : ℝ) ^ (1 / 3 : ℝ)⌉₊ + 1) - 1)) (by polytime) <| by
      simp only [BinaryField.power, ceil_cbrt]
      polytime [ptime_pow_two_pow_sub_one]
  exact ⟨f, explicit, fun n odd => ⟨_, eq n odd⟩⟩

/-! ## Construction 5.2 -/

@[ptime] theorem ptime_ceilDiv {α : Type} {e : α → Complexity.Tree} {m n : α → ℕ} (hm : PTime e m) (hn : PTime e n) :
    PTime e fun a => m a ⌈/⌉ n a := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  polytime

/-- The identification of `Kᵉ` with `L` that writes the bits of the `e` elements one after another. -/
private def concatenate {χ e : ℕ} (K : BinaryField χ) (L : BinaryField (e * χ)) : (Fin e → K) ≃ₗ[𝔽₂] L :=
  (LinearEquiv.piCongrRight fun _ => K.ofBits.symm) ≪≫ₗ (LinearEquiv.curry 𝔽₂ 𝔽₂ (Fin e) (Fin χ)).symm ≪≫ₗ
    .funCongrLeft 𝔽₂ 𝔽₂ finProdFinEquiv.symm ≪≫ₗ L.ofBits

private theorem concatenate_apply {χ e : ℕ} (K : BinaryField χ) (L : BinaryField (e * χ)) (v : Fin e → K) :
    concatenate K L v = L.ofBits fun k => K.ofBits.symm (v (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := rfl

/-- If the parameters are computed in polynomial time, then the choices in Construction 5.2 can be made so that its function
is explicit. -/
theorem exists_explicit_construction {q m χ e : ℕ → ℕ} (hq : PolyTime q) (hm : PolyTime m) (hχ : PolyTime χ)
    (he : PolyTime e) : ∃ f, Explicit f ∧ ∀ n, Odd (m n) → Odd (χ n) → Odd (e n) → (q n ⌈/⌉ χ n) ^ 2 < χ n →
      ∃ P : Construction (q n) (m n) (χ n) (e n), f n = P.function := by
  let good (n) := Odd (m n) ∧ Odd (χ n) ∧ Odd (e n) ∧ (q n ⌈/⌉ χ n) ^ 2 < χ n
  obtain ⟨E, hE⟩ := exists_fields (e := enc) (n := fun n : Subtype good => m n) (by polytime) (·.2.1)
  obtain ⟨K, hK⟩ := exists_fields (e := enc) (n := fun n : Subtype good => χ n) (by polytime) (·.2.2.1)
  obtain ⟨L, hL⟩ := exists_fields (e := enc) (n := fun n : Subtype good => e n * χ n) (by polytime)
    fun n => n.2.2.2.1.mul n.2.2.1
  obtain ⟨θ, hθ, order⟩ := exists_large_order hK (k := fun n : Subtype good => q n ⌈/⌉ χ n) (by polytime)
    (·.2.2.2.2)
  let P (n : Subtype good) : Construction (q n) (m n) (χ n) (e n) := ⟨E n, K n, L n, concatenate (K n) (L n), θ n, order n⟩
  obtain ⟨f, explicit, eq⟩ := exists_explicit (Y := fun _ => 𝔽₂) (good := good) (by polytime)
      (fun n => (P n).function) (.const 0) <| by
    have ⟨_, _, _, _⟩ := hE
    have ⟨_, _, _, _⟩ := hK
    dsimp only [Construction.function, Construction.output, Construction.symbol, Construction.hash, P, concatenate_apply]
    polytime [ptime_trace]
  exact ⟨f, explicit, fun n hm hχ he large => ⟨_, eq n ⟨hm, hχ, he, large⟩⟩⟩

end AndGates
