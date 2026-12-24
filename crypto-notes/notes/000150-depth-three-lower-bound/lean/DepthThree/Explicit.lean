import DepthThree.GreaterDepth
import Shared.Algebra.MvPolynomial.Functions
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# The explicit polynomial

The polynomial `f_{m,r}` is laid out on `n` variables, of which the last `n^0.99` hold the coefficients. The result is
cubic, can be evaluated in polynomial time, and has the same circuit size at every depth.
-/

noncomputable section

namespace DepthThree

open Complexity Filter Finset Real

variable {m r n D : ℕ}

/-- The place of a variable in the input: first `x`, and then the coefficients. -/
def position : Pair r ⊕ Fin m → ℕ := Sum.elim (m + slot ·) Fin.val

/-- `f_{m,r}` as a function of `n` variables. A variable that does not fit is read as zero. -/
def padded (m r n : ℕ) (z : Fin n → 𝔽₂) : 𝔽₂ :=
  formOfParities m r fun v => if h : position v < n then z ⟨position v, h⟩ else 0

/-- The number `m` of variables that go into the parities. -/
def mainPart (n : ℕ) : ℕ := n - ⌈(n : ℝ) ^ (0.99 : ℝ)⌉₊

/-- The polynomial `fₙ`, for a given choice `r m` of the number of groups. -/
def hardPolynomial (r : ℕ → ℕ) (n : ℕ) : (Fin n → 𝔽₂) → 𝔽₂ := padded (mainPart n) (r (mainPart n)) n

/-! ## Padding does not change the size -/

theorem position_injective : Function.Injective (position (m := m) (r := r)) := by
  rintro (e | v) (e' | v') eq <;> simp only [position, Sum.elim_inl, Sum.elim_inr] at eq
  exacts [congrArg _ (slot_injective (by omega)), by omega, by omega, congrArg _ (Fin.ext eq)]

theorem size_padded (two : 2 ≤ D) (fits : m + r * blockSize r ≤ n) :
    size D (padded m r n) = size D (formOfParities m r) := by
  have lt : ∀ v : Pair r ⊕ Fin m, position v < n
    | .inl e => (Nat.add_lt_add_left (slot_lt e) m).trans_le fits
    | .inr v => v.2.trans_le (by omega)
  let place (v : Pair r ⊕ Fin m) : Fin n := ⟨position v, lt v⟩
  have inj : Function.Injective place := fun _ _ eq => position_injective (congrArg Fin.val eq)
  rw [show padded m r n = fun z => formOfParities m r fun v => z (place v) from
    funext fun z => congrArg (formOfParities m r) (funext fun v => dite_eq_left (lt v))]
  exact size_rename two (formOfParities m r) inj

theorem mainPart_le (n : ℕ) : mainPart n ≤ n := Nat.sub_le _ _

theorem tendsto_mainPart : Tendsto mainPart atTop atTop := by
  unfold mainPart
  growth

/-- The coefficients take up a vanishing fraction of the input. -/
theorem eventually_mainPart_ge {α ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * (n * logb 2 n) ^ α ≤ (mainPart n * logb 2 (mainPart n)) ^ α := by
  have : 0 < ε * (log 2)⁻¹ ^ α := by positivity
  growth

theorem size_hardPolynomial {r : ℕ → ℕ} (two : 2 ≤ D)
    (few : ∀ᶠ m : ℕ in atTop, r m * blockSize (r m) ≤ (m : ℝ) ^ (0.99 : ℝ)) :
    ∀ᶠ n in atTop, size D (hardPolynomial r n) = size D (formOfParities (mainPart n) (r (mainPart n))) := by
  filter_upwards [tendsto_mainPart.eventually few, (by growth : ∀ᶠ n : ℕ in atTop, ⌈(n : ℝ) ^ (0.99 : ℝ)⌉₊ ≤ n)]
    with n few room
  have : r (mainPart n) * blockSize (r (mainPart n)) ≤ ⌈(n : ℝ) ^ (0.99 : ℝ)⌉₊ := by
    rify
    grw [few, mainPart_le, ← Nat.le_ceil]
  exact size_padded two ((Nat.add_le_add_left this _).trans_eq (Nat.sub_add_cancel room))

/-! ## Degree three -/

theorem degree_formOfParities (m r : ℕ) : HasDegreeLE (formOfParities m r) 3 :=
  have parity (i : Fin r) : HasDegreeLE (fun z : Pair r ⊕ Fin m → 𝔽₂ => ∑ v ∈ group m r i, z (.inr v)) 1 :=
    .sum fun _ _ => .coord _
  .sum fun e _ => ((HasDegreeLEIn.coord (Sum.inl e)).mul (parity e.1.1)).mul (parity e.1.2)

theorem degree_padded (m r n : ℕ) : HasDegreeLE (padded m r n) 3 :=
  (degree_formOfParities m r).comp (e := 1) fun v => by
    split_ifs
    exacts [.coord _, .const 0]

/-! ## Polynomial time

Each parameter is the least integer that satisfies an inequality between integers. -/

theorem polyTime_ceil_rpow (a b : ℕ) (pos : 0 < b) {γ : ℝ} (hγ : γ * b = a) : PolyTime fun n : ℕ => ⌈(n : ℝ) ^ γ⌉₊ := by
  have iff (n k : ℕ) : ⌈(n : ℝ) ^ γ⌉₊ ≤ k ↔ n ^ a ≤ k ^ b := by
    rw [Nat.ceil_le, ← pow_le_pow_iff_left₀ (by positivity) k.cast_nonneg pos.ne', ← rpow_mul_natCast n.cast_nonneg, hγ,
      rpow_natCast]
    norm_cast
  refine (PTime.of_pdec_le ?_ (PBound.of_le (PTime.pbound (n := fun n : ℕ => n ^ a) (by polytime))
    fun n => (iff n _).2 (Nat.le_self_pow pos.ne' _))).polyTime
  simp only [iff]
  polytime

theorem polyTime_ceil_root {q c : ℕ} (hq : 0 < q) (hc : 0 < c) :
    PolyTime fun m : ℕ => ⌈(m * logb 2 m) ^ (q : ℝ)⁻¹ / c⌉₊ := by
  have iff (m k : ℕ) : ⌈(m * logb 2 m) ^ (q : ℝ)⁻¹ / c⌉₊ ≤ k ↔ Nat.clog 2 (m ^ m) ≤ (k * c) ^ q := by
    rw [← natCeil_logb_natCast, Nat.ceil_le, Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.2 hc),
      rpow_inv_le_iff_of_pos (by positivity) (by positivity) (Nat.cast_pos.2 hq), rpow_natCast]
    push_cast [logb_pow]
    rfl
  have logarithm : PolyTime fun m : ℕ => Nat.clog 2 (m ^ m) := (BTime.clog (by polytime) (by polytime)).polyTime
  generalize h : (fun m : ℕ => Nat.clog 2 (m ^ m)) = L at logarithm
  simp only [show ∀ m, Nat.clog 2 (m ^ m) = L m from congrFun h] at iff
  refine (PTime.of_pdec_le ?_ (PBound.of_le logarithm.ptime.pbound
    fun m => (iff m _).2 ((Nat.le_mul_of_pos_right _ hc).trans (Nat.le_self_pow hq.ne' _)))).polyTime
  simp only [iff]
  polytime

theorem polyTime_groupCount : PolyTime groupCount := by
  have := polyTime_ceil_root (q := 2) (c := 500) two_pos (by omega)
  simp only [Nat.cast_ofNat, ← one_div, ← sqrt_eq_rpow] at this
  have scale {s : ℕ → ℕ} (hs : PolyTime s) : PolyTime fun m => 500 * (s m + 4) := by polytime
  exact scale this

theorem polyTime_deepGroupCount (d : ℕ) : PolyTime (deepGroupCount d) := by
  unfold deepGroupCount
  simpa only [Nat.cast_one, div_one] using polyTime_ceil_root (q := d + 2) (by omega) one_pos

theorem isExplicitCubic_hardPolynomial {r : ℕ → ℕ} (hr : PolyTime r) : IsExplicitCubic (hardPolynomial r) where
  degree _ := degree_padded _ _ _
  polyTime := by
    have rest {s : ℕ → ℕ} (hs : PolyTime s) : PolyTime fun n => n - s n := by polytime
    have hm : PolyTime mainPart := rest (polyTime_ceil_rpow 99 100 (by omega) (by norm_num))
    have hb : PolyTime blockSize := polyTime_ceil_rpow 9 10 (by omega) (by norm_num)
    simp only [hardPolynomial, padded, formOfParities, form, position, slot, group, Sum.elim_inl, Sum.elim_inr]
    polytime

end DepthThree
