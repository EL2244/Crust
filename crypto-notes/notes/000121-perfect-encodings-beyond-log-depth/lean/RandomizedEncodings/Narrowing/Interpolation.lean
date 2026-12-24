import RandomizedEncodings.Calls.Depth
import Shared.Algebra.MvPolynomial.Nullstellensatz

/-! # A code whose symbols are formulas

Place many formulas of depth `h` on a grid, interpolate their leaves and the coefficients of their gates, and evaluate
the gates on the resulting polynomials. This gives one polynomial that has all the formulas among its values, and every
value of it is again one formula, applied to parities of the inputs.

The paper keeps this formula over the large field. We write it in bits, which multiplies the depth by the logarithm of
the length of a field element, so that the recursion of Section 11 deals only with Boolean formulas. -/

noncomputable section

namespace RandomizedEncodings.Narrowing

open Complexity Finset MvPolynomial

variable {Y K : Type} [Field K] {S : Set (Y → F2)} {d e j m : ℕ}

/-- The sums of members of `S`, and their complements. -/
def parities (S : Set (Y → F2)) : Submodule F2 (Y → F2) := Submodule.span F2 (insert 1 S)

theorem one_mem_parities : 1 ∈ parities S := Submodule.subset_span (Set.mem_insert _ _)

theorem mem_parities {f : Y → F2} (hf : f ∈ S) : f ∈ parities S := Submodule.subset_span (Set.mem_insert_of_mem _ hf)

theorem parities_parities : parities (parities S : Set (Y → F2)) ≤ parities S :=
  Submodule.span_le.2 (Set.insert_subset one_mem_parities subset_rfl)

theorem mem_parities_of_hasDepth_zero {f : Y → F2} (h : HasDepth S 0 f) : f ∈ parities S := by
  cases h with
  | input hf => exact mem_parities hf
  | const c =>
    rcases F2.eq_zero_or_one c with rfl | rfl
    exacts [Submodule.zero_mem _, one_mem_parities]

/-- A formula of positive depth is a polynomial in two formulas of smaller depth. -/
theorem exists_top_gate {f : Y → F2} (h : HasDepth S (d + 1) f) : ∃ (c₀ c₁ c₂ c₃ : F2) (u v : Y → F2),
    HasDepth S d u ∧ HasDepth S d v ∧ ∀ y, f y = c₀ + c₁ * u y + (c₂ + c₃ * u y) * v y := by
  cases h with
  | input hf => exact ⟨0, 1, 0, 0, f, f, .input hf, .input hf, by simp⟩
  | const c => exact ⟨c, 0, 0, 0, _, _, .const 0, .const 0, by simp⟩
  | @gate _ u v op hu hv =>
    refine ⟨op 0 0, op 0 0 + op 1 0, op 0 0 + op 0 1, op 0 0 + op 1 0 + op 0 1 + op 1 1, u, v, hu, hv, fun y => ?_⟩
    have h0 := F2.apply_eq (op · 0) (u y)
    have h1 := F2.apply_eq (op · 1) (u y)
    change op (u y) (v y) = _
    rw [F2.apply_eq (op (u y)) (v y), h0, h1]
    ring

/-- Every bit of the field element `a` has depth `d` in `S`. -/
def FieldDepth (S : Set (Y → F2)) (d : ℕ) (a : Y → K) : Prop := ∀ χ : K →+ F2, HasDepth S d fun y => χ (a y)

namespace FieldDepth
variable {a a' : Y → K}

theorem mono (h : FieldDepth S d a) (hde : d ≤ e) : FieldDepth S e a := fun χ => (h χ).mono hde

theorem const_mul (c : K) (h : FieldDepth S d a) : FieldDepth S d fun y => c * a y :=
  fun χ => h (χ.comp (AddMonoidHom.mulLeft c))

theorem add (h : FieldDepth S d a) (h' : FieldDepth S d a') : FieldDepth S (d + 1) fun y => a y + a' y :=
  fun χ => ((h χ).add (h' χ)).congr fun _ => map_add χ _ _

theorem affine (c c' : K) (h : FieldDepth S d a) : FieldDepth S (d + 1) fun y => c + c' * a y :=
  add (fun χ => .const (χ c)) (h.const_mul c')

end FieldDepth

variable [Algebra F2 K] [Fintype K]

/-- Every bit of a field element is a sum of its coordinates. -/
theorem exists_coordinates {κ : ℕ} (hK : Fintype.card K ≤ 2 ^ κ) : ∃ n ≤ κ, ∃ (basis : Fin n → K)
    (coordinate : Fin n → K →+ F2), ∀ (χ : K →+ F2) a, χ a = ∑ ι, coordinate ι a * χ (basis ι) := by
  let B := Module.finBasis F2 K
  rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, Nat.pow_le_pow_iff_right (by omega)] at hK
  refine ⟨_, hK, B, fun ι => (B.coord ι).toAddMonoidHom, fun χ a => ?_⟩
  conv_lhs => rw [← B.sum_repr a, map_sum]
  exact sum_congr rfl fun ι _ => ZMod.map_smul χ _ _

theorem FieldDepth.mul (hK : Fintype.card K ≤ 2 ^ 2 ^ j) {a a' : Y → K} (h : FieldDepth S d a)
    (h' : FieldDepth S d a') : FieldDepth S (d + 1 + j) fun y => a y * a' y := fun χ => by
  obtain ⟨n, hn, basis, coordinate, expand⟩ := exists_coordinates hK
  exact (HasDepth.sum_univ (by simpa using hn) fun ι => (h (coordinate ι)).mul (h'.const_mul (basis ι) χ)).congr
    fun y => expand (χ.comp (AddMonoidHom.mulRight (a' y))) (a y)

/-- Formulas `f x` of depth `h`, placed on the grid `Uᵐ`, are values of a polynomial `g` of degree below
`2 ^ (h + 1) |U|` in each variable, all of whose values are shallow in the parities of the inputs. -/
theorem exists_interpolation (hK : Fintype.card K ≤ 2 ^ 2 ^ j) (U : Finset K) (h : ℕ) (f : (Fin m → K) → Y → F2)
    (hf : ∀ x, HasDepth S h (f x)) : ∃ g : Y → MvPolynomial (Fin m) K,
      (∀ y i, degreeOf i (g y) + #U ≤ 2 ^ (h + 1) * #U) ∧
      (∀ y x, (∀ i, x i ∈ U) → eval x (g y) = algebraMap F2 K (f x y)) ∧
      ∀ x, FieldDepth (parities S) (h * (j + 3)) fun y => eval x (g y) := by
  classical
  let extend (c : (Fin m → K) → F2) := lowDegreeExtension (fun _ => U) fun x => algebraMap F2 K (c x)
  have degree (c i) : degreeOf i (extend c) ≤ #U := (degreeOf_lowDegreeExtension_le _ _ i).trans (Nat.sub_le _ _)
  have on_grid (c x) (hx : ∀ i, x i ∈ U) : eval x (extend c) = algebraMap F2 K (c x) :=
    eval_lowDegreeExtension_of_mem _ _ hx
  induction h generalizing f with
  | zero =>
    refine ⟨fun y => extend (f · y), fun y i => (Nat.add_le_add_right (degree _ i) _).trans (by omega),
      fun y => on_grid _, fun x χ => .input ?_⟩
    simp only [extend, eval_lowDegreeExtension, map_sum, ← Algebra.smul_def, ZMod.map_smul χ, smul_eq_mul]
    have (s : Finset (Fin m → K)) (c : (Fin m → K) → F2) : (fun y => ∑ a ∈ s, f a y * c a) = ∑ a ∈ s, c a • f a := by
      funext y
      simp [Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (mem_parities_of_hasDepth_zero (hf a))
  | succ h ih =>
    choose c₀ c₁ c₂ c₃ u v hu hv gate using fun x => exists_top_gate (hf x)
    obtain ⟨g, g_degree, g_grid, g_depth⟩ := ih u hu
    obtain ⟨g', g'_degree, g'_grid, g'_depth⟩ := ih v hv
    refine ⟨fun y => extend c₀ + extend c₁ * g y + (extend c₂ + extend c₃ * g y) * g' y, fun y i => ?_,
      fun y x hx => ?_, fun x => ?_⟩
    · have affine (c c') : degreeOf i (extend c + extend c' * g y) ≤ #U + degreeOf i (g y) :=
        (degreeOf_add_le _ _ _).trans (max_le ((degree c i).trans (Nat.le_add_right _ _))
          ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add_right (degree c' i) _)))
      have total := (degreeOf_add_le i _ _).trans (max_le ((affine c₀ c₁).trans (Nat.le_add_right _ _))
        ((degreeOf_mul_le _ _ (g' y)).trans (Nat.add_le_add_right (affine c₂ c₃) _)))
      rw [pow_succ 2 (h + 1)]
      linarith [g_degree y i, g'_degree y i]
    · simp only [map_add, map_mul, on_grid _ x hx, g_grid y x hx, g'_grid y x hx, gate]
    · simp only [map_add, map_mul]
      exact ((((g_depth x).affine _ _).mono (by omega)).add
        (((g_depth x).affine _ _).mul hK ((g'_depth x).mono (Nat.le_succ _)))).mono (by rw [Nat.succ_mul]; omega)

end RandomizedEncodings.Narrowing
