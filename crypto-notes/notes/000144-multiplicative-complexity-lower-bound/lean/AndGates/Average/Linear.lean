import AndGates.Background.Fields
import AndGates.Definitions.Construction
import Shared.Complexity.Math.F2

/-!
# The linear parts of the construction

The hash is a linear map for each key, and the symbol is a linear map for each position. Both evaluate a polynomial that
is read off the string `x`, and this polynomial determines `x`.
-/

noncomputable section

namespace AndGates

open Complexity Polynomial

variable {n q m χ e : ℕ}

theorem slice_add (x y : Vec n) (start m : ℕ) : slice (x + y) start m = slice x start m + slice y start m := by
  funext i
  by_cases h : start + i < n <;> simp [slice, h]

theorem eq_zero_of_slice_eq_zero {x : Vec n} {start : ℕ} (h : slice x start m = 0) {i : Fin n} (after : start ≤ i)
    (before : i < start + m) : x i = 0 := by
  simpa [slice, Nat.add_sub_cancel' after] using congrFun h ⟨i - start, by omega⟩

namespace BinaryField

variable (K : BinaryField m)

theorem evalBits_add (x y : Vec q) (z : K) : K.evalBits (x + y) z = K.evalBits x z + K.evalBits y z := by
  simp only [evalBits, slice_add, map_add, add_mul, Finset.sum_add_distrib]

open Classical in
/-- The polynomial whose coefficients are the consecutive pieces of a string. -/
def toPolynomial : Vec q →+ K[X] :=
  (ofFn (q ⌈/⌉ m)).toAddMonoidHom.comp <|
    .mk' (fun x j => K.ofBits (slice x (j * m) m)) fun _ _ => funext fun _ => by simp [slice_add]

theorem eval_toPolynomial (x : Vec q) (z : K) : (K.toPolynomial x).eval z = K.evalBits x z := by
  simp [toPolynomial, ofFn_eq_sum_monomial, evalBits, eval_finsetSum, Finset.sum_range]

theorem toPolynomial_ne_zero {x : Vec q} (hx : x ≠ 0) : K.toPolynomial x ≠ 0 := by
  refine fun h => hx (funext fun i => ?_)
  have piece : i / m < q ⌈/⌉ m := Nat.div_lt_of_lt_mul (i.2.trans_le (le_smul_ceilDiv K.pos))
  have zero : slice x (i / m * m) m = 0 := by simpa [toPolynomial, piece] using congrArg (coeff · (i / m)) h
  exact eq_zero_of_slice_eq_zero zero (Nat.div_mul_le_self ..) (Nat.lt_div_mul_add K.pos)

theorem natDegree_toPolynomial_lt {x : Vec q} (hx : x ≠ 0) : (K.toPolynomial x).natDegree < q ⌈/⌉ m := by
  classical exact (natDegree_lt_iff_degree_lt (K.toPolynomial_ne_zero hx)).2 (ofFn_degree_lt _)

end BinaryField

namespace Construction

variable (P : Construction q m χ e)

/-- The hash `Λ_ω`, as a linear map. -/
def hashMap (ω : P.E × P.E) : Vec q →ₗ[𝔽₂] P.K :=
  F2.linearMap (.mk' (P.hash ω) fun x y => by simp only [hash, P.E.evalBits_add, mul_add, map_add, slice_add])

/-- The symbol `Ev_z`, as a linear map. -/
def symbolMap (z : P.K) : Vec q →ₗ[𝔽₂] Fin e → P.K :=
  F2.linearMap (.mk' (P.symbol z) fun x y => funext fun _ => P.K.evalBits_add x y _)

@[simp] theorem hashMap_apply (ω : P.E × P.E) (x : Vec q) : P.hashMap ω x = P.hash ω x := rfl

@[simp] theorem symbolMap_apply (z : P.K) (x : Vec q) : P.symbolMap z x = P.symbol z x := rfl

/-- An input of the function is the same thing as a key together with a string `x`. -/
theorem exists_split : ∃ φ : ((P.E × P.E) × Vec q) ≃ₗ[𝔽₂] Vec (q + 2 * m), ∀ p, P.function (φ p) = P.output p.1 p.2 := by
  obtain ⟨split, eq⟩ : ∃ split : Vec (q + 2 * m) →ₗ[𝔽₂] (P.E × P.E) × Vec q,
      ∀ w, split w = ((P.E.ofBits (slice w q m), P.E.ofBits (slice w (q + m) m)), slice w 0 q) :=
    ⟨F2.linearMap (.mk' (fun w => ((P.E.ofBits (slice w q m), P.E.ofBits (slice w (q + m) m)), slice w 0 q))
      fun _ _ => by simp only [slice_add, map_add, Prod.mk_add_mk]), fun _ => rfl⟩
  have injective : Function.Injective split := (injective_iff_map_eq_zero _).2 fun w h => funext fun i => by
    simp only [eq, Prod.mk_eq_zero, LinearEquiv.map_eq_zero_iff] at h
    obtain hi | hi | hi : i < q ∨ q ≤ i ∧ i < q + m ∨ q + m ≤ i := by omega
    · exact eq_zero_of_slice_eq_zero h.2 (by omega) (by omega)
    · exact eq_zero_of_slice_eq_zero h.1.1 hi.1 hi.2
    · exact eq_zero_of_slice_eq_zero h.1.2 hi (by omega)
  let φ := split.linearEquivOfInjective injective (by simp [P.E.finrank_eq]; ring)
  refine ⟨φ.symm, φ.surjective.forall.2 fun w => ?_⟩
  rw [φ.symm_apply_apply, LinearMap.linearEquivOfInjective_apply, eq, function]

end Construction

end AndGates
