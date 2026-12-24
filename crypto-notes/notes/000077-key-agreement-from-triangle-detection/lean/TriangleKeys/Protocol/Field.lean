import TriangleKeys.Cost.Samples
import TriangleKeys.Definitions.Construction

/-!
# The field of the values

An element of `𝕂` amounts to its `κ = Õ(1)` coefficients, and the coefficients of a product are given by a short formula. So an
operation in `𝕂` costs `Õ(1)`.
-/

noncomputable section
namespace TriangleKeys
open Finset

namespace 𝕂
open Polynomial
variable {ℓ : ℕ}

instance : Algebra F2 (𝕂 ℓ) := inferInstanceAs (Algebra F2 (AdjoinRoot (modulus ℓ)))

instance : CharP (𝕂 ℓ) 2 := charP_of_injective_algebraMap' F2 2

/-- The residue of the variable. -/
def z (ℓ : ℕ) : 𝕂 ℓ := AdjoinRoot.root (modulus ℓ)

/-- The first `κ` powers of `z` are a basis. -/
def basis (ℓ : ℕ) : Module.Basis (Fin (2 * halfDegree ℓ)) F2 (𝕂 ℓ) :=
  (AdjoinRoot.powerBasis' (monic_modulus ℓ)).basis.reindex (finCongr (natDegree_trinomial (Nat.pow_pos three_pos)))

theorem basis_apply (k : Fin (2 * halfDegree ℓ)) : basis ℓ k = z ℓ ^ k.val :=
  (Module.Basis.reindex_apply (M := AdjoinRoot (modulus ℓ)) ..).trans (PowerBasis.basis_eq_pow ..)

theorem coefficients_eq : coefficients = (basis ℓ).equivFun := rfl

theorem coefficients_add (x y : 𝕂 ℓ) : (x + y).coefficients = x.coefficients + y.coefficients := by
  rw [coefficients_eq, map_add]

theorem coefficients_pow_of_lt {e : ℕ} (lt : e < 2 * halfDegree ℓ) (k : Fin (2 * halfDegree ℓ)) :
    (z ℓ ^ e).coefficients k = if k.val = e then 1 else 0 := by
  rw [← basis_apply ⟨e, lt⟩, coefficients_eq, Module.Basis.equivFun_self]
  simp only [Fin.ext_iff, eq_comm]

instance : Full (𝕂 ℓ) := .via (coefficients_eq ▸ (basis ℓ).equivFun.bijective)

instance : Linear (𝕂 ℓ) := ⟨fun x y k => (congrArg (bit · k) (coefficients_add x y)).trans (bit_add ..)⟩

theorem card : Nat.card (𝕂 ℓ) = 2 ^ (2 * halfDegree ℓ) :=
  Full.card.trans (congrArg _ (by change length (Str _) = _; simp))

theorem le_card : 2 ^ ℓ ^ 2 ≤ Nat.card (𝕂 ℓ) := by
  have : (ℓ ^ 2 + 1) / 2 ≤ halfDegree ℓ := Nat.le_pow_clog (by norm_num) _
  exact card ▸ Nat.pow_le_pow_right two_pos (by omega)

/-- Whether `z ^ k` occurs in `z ^ e`, when `z ^ (2 t) = z ^ t + 1` and hence `z ^ (3 t) = 1`. -/
abbrev Occurs (t k e : ℕ) : Prop := e = k ∨ (2 * t ≤ e ∧ e < 3 * t ∧ (e = k + t ∨ e = k + 2 * t)) ∨ e = k + 3 * t

theorem coefficients_pow {e : ℕ} (lt : e < 4 * halfDegree ℓ) (k : Fin (2 * halfDegree ℓ)) :
    (z ℓ ^ e).coefficients k = if Occurs (halfDegree ℓ) k e then 1 else 0 := by
  have relation : z ℓ ^ (2 * halfDegree ℓ) + z ℓ ^ halfDegree ℓ + 1 = 0 := by
    have zero : aeval (z ℓ) (modulus ℓ) = 0 := AdjoinRoot.eval₂_root (modulus ℓ)
    simpa [modulus] using zero
  have := k.2
  unfold Occurs
  rcases lt_or_ge e (2 * halfDegree ℓ) with low | high
  · exact (coefficients_pow_of_lt low k).trans (if_congr (by omega) rfl rfl)
  rcases lt_or_ge e (3 * halfDegree ℓ) with middle | top
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le high
    rw [show z ℓ ^ (2 * halfDegree ℓ + d) = z ℓ ^ (halfDegree ℓ + d) + z ℓ ^ d by
      linear_combination z ℓ ^ d * relation - CharTwo.add_self_eq_zero (z ℓ ^ (halfDegree ℓ + d) + z ℓ ^ d)]
    rw [coefficients_add, Pi.add_apply, coefficients_pow_of_lt (by omega), coefficients_pow_of_lt (by omega)]
    split_ifs <;> first | rfl | omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le top
    rw [show z ℓ ^ (3 * halfDegree ℓ + d) = z ℓ ^ d by linear_combination z ℓ ^ d * (z ℓ ^ halfDegree ℓ - 1) * relation]
    exact (coefficients_pow_of_lt (by omega) k).trans (if_congr (by omega) rfl rfl)

theorem coefficients_mul (x y : 𝕂 ℓ) (k : Fin (2 * halfDegree ℓ)) : (x * y).coefficients k =
    ∑ i, ∑ j, x.coefficients i * y.coefficients j * if Occurs (halfDegree ℓ) k (i.val + j.val) then 1 else 0 := by
  have expand : x * y = ∑ i, ∑ j, (x.coefficients i * y.coefficients j) • z ℓ ^ (i.val + j.val) := by
    conv_lhs => rw [← (basis ℓ).sum_equivFun x, ← (basis ℓ).sum_equivFun y]
    simp only [sum_mul_sum, smul_mul_smul_comm, basis_apply, pow_add, coefficients_eq]
  conv_lhs => rw [coefficients_eq, expand]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← coefficients_eq, coefficients_pow (by omega)]

end 𝕂

/-! ## Costs -/

variable {X : ℕ → Type} [∀ n, Written (X n)] {ℓ : ℕ → ℕ} {a b c : ℝ} {f g : ∀ n, X n → 𝕂 (ℓ n)}

instance Param.halfDegree [Width ℓ c] : Param (fun n => halfDegree (ℓ n)) 0 :=
  (Param.pow_clog (N := fun n => (ℓ n ^ 2 + 1) / 2) inferInstance (by norm_num)).mono (by exponents)

instance Sized.field [Width ℓ c] : Sized (fun n => 𝕂 (ℓ n)) 0 :=
  have coefficients : Sized (fun n => Str (2 * halfDegree (ℓ n))) 0 := Sized.table.mono (by exponents)
  ⟨coefficients.param⟩

@[locality] theorem Local.coefficients (h : Local b f) : Local b fun n x => (f n x).coefficients := h.of_write fun _ _ => rfl

theorem Local.of_coefficients (h : Local b fun n x => (f n x).coefficients) : Local b f := h.of_write fun _ _ => rfl

@[locality] theorem Local.mul_field [Width ℓ c] (hf : Local b f) (hg : Local b g) : Local b fun n x => f n x * g n x :=
  have product : Local 0 fun n (p : 𝕂 (ℓ n) × 𝕂 (ℓ n)) => p.1 * p.2 :=
    of_coefficients (.congr (by locality) fun _ p => funext (𝕂.coefficients_mul p.1 p.2))
  product.comp (hf.pair hg)

@[locality] theorem Local.one_field [Sized X a] [Width ℓ c] : Local b fun n (_ : X n) => (1 : 𝕂 (ℓ n)) :=
  of_coefficients <| .congr (f := fun _ _ k => if k.val = 0 then 1 else 0) (by locality) fun _ _ => funext fun k => by
    simpa using 𝕂.coefficients_pow_of_lt k.pos k

/-! ## The length of the lists -/

instance {ℓ : ℕ} : NeZero (listLength ℓ) := ⟨Nat.one_le_iff_ne_zero.1 (le_max_left ..)⟩

/-- `m = Õ(√L)`. -/
instance Param.listLength [Width ℓ c] : Param (fun n => listLength (ℓ n)) (c / 2) := by
  have root : Param (fun n => ⌈√((2 ^ ℓ n * (ℓ n * ℓ n) : ℕ))⌉₊ - 1 + 1) (c / 2) := Param.add.mono (by exponents)
  refine root.congr fun n => ?_
  rw [TriangleKeys.listLength, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity),
    Nat.cast_pow, Nat.cast_ofNat]
  omega

end TriangleKeys
