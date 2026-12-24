import Standards.Fips203.Fast
import Standards.Fips203.Kernel
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! What FIPS 203 asserts about its definitions. -/
namespace Standards.Fips203
open Polynomial

/-! ## Numbers -/

theorem q_prime : q.Prime ∧ q = 2 ^ 8 * 13 + 1 ∧ q.size = 12 := ⟨by norm_num, rfl, by decide +kernel⟩

private instance : Fact q.Prime := ⟨q_prime.1⟩

theorem ζ_pow_128 : (ζ : ZMod q) ^ 128 = -1 := by decide +kernel

theorem ζ_primitive : IsPrimitiveRoot (ζ : ZMod q) n :=
  (IsPrimitiveRoot.iff_orderOf ..).2 (orderOf_eq_prime_pow (p := 2) (n := 7) (by decide +kernel) (by decide +kernel))

theorem card_primitiveRoots : (primitiveRoots 256 (ZMod q)).card = 128 ∧ primitiveRoots 512 (ZMod q) = ∅ := by
  refine ⟨ζ_primitive.card_primitiveRoots.trans (by decide +kernel), Finset.eq_empty_of_forall_notMem fun x hx => ?_⟩
  have h := (mem_primitiveRoots (by decide)).1 hx
  exact absurd (h.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (h.ne_zero (by decide)))) (by decide)

theorem inv_128 : (3303 : ZMod q) = 128⁻¹ := eq_inv_of_mul_eq_one_left (by decide +kernel)

/-- `round` is Mathlib's rounding to the nearest integer, and rounds halves up. -/
theorem round_eq (x : ℚ) : round x = _root_.round x ∧ ∀ y : ℤ, round (y + 1 / 2) = y + 1 := by
  refine ⟨(_root_.round_eq x).symm, fun y => ?_⟩
  rw [round, add_assoc, add_halves]; exact_mod_cast Rat.floor_intCast (y + 1)

theorem BitRev7_eq : ∀ r, BitRev7 r = (BitVec.ofFin (w := 7) r).reverse.toNat := by decide +kernel

theorem ceil_eq (x y : ℕ) [NeZero y] : ⌈(x / y : ℚ)⌉ = ((x + y - 1) / y : ℕ) := by
  have hy := NeZero.pos y
  have h := Nat.div_add_mod (x + y - 1) y
  have := Nat.mod_lt (x + y - 1) hy
  rw [Int.ceil_eq_iff, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  generalize (x + y - 1) / y = c at *
  constructor
  · have : c * y < x + y := by rw [Nat.mul_comm]; omega
    have : (c * y : ℚ) < x + y := by exact_mod_cast this
    push_cast; linarith
  · exact_mod_cast (by rw [Nat.mul_comm]; omega : x ≤ c * y)

/-- An element of `ℤ_q` in Mathlib's ring. -/
def residue (x : Z q) : ZMod q := x.val

private theorem residue_eq (x : Z q) : residue x = (show ZMod q from x) := ZMod.natCast_zmod_val (n := q) x

theorem residue_bijective : residue.Bijective := by
  rw [show residue = id from funext residue_eq]; exact Function.bijective_id

/-- Arithmetic in `Z q` is that of the ring. -/
theorem residue_ring (x y : Z q) (a : ℤ) : residue (x + y) = residue x + residue y ∧
    residue (x - y) = residue x - residue y ∧ residue (x * y) = residue x * residue y ∧ residue (a mod q) = a := by
  refine ⟨by simp only [residue_eq]; rfl, by simp only [residue_eq]; rfl, by simp only [residue_eq]; rfl, ?_⟩
  rw [residue, val_mod, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ZMod.intCast_mod]

@[simp] private theorem residue_add (x y) : residue (x + y) = residue x + residue y := (residue_ring x y 0).1
@[simp] private theorem residue_sub (x y) : residue (x - y) = residue x - residue y := (residue_ring x y 0).2.1
@[simp] private theorem residue_mul (x y) : residue (x * y) = residue x * residue y := (residue_ring x y 0).2.2.1
@[simp] private theorem residue_mod (a : ℤ) : residue (a mod q) = a := (residue_ring 0 0 a).2.2.2

/-- Equations 2.2, 2.3 and 2.11. -/
theorem getElem_arithmetic {m ℓ k : ℕ} (a : Z m) (X Y : Vector (Z m) ℓ) (u v : Vector Tq k) :
    (∀ i : Fin ℓ, (a • X)[i] = a * X[i] ∧ (X + Y)[i] = X[i] + Y[i] ∧ (X - Y)[i] = X[i] - Y[i]) ∧
      ∀ i : Fin k, (u + v)[i] = u[i] + v[i] := by
  simp

/-- 4.1: `η` gives the length of the output only. -/
theorem getElem_PRF [F : Fips202.Functions] (η η' s b) (i : ℕ) (h h') : (PRF η s b)[i]'h = (PRF η' s b)[i]'h' := by
  ext j hj
  simp only [PRF, SHAKE256, getElem_bytesOfBitsLsb, Vector.getElem_cast]
  exact (F.extend ..).2

theorem G_append (c : Bytes) : (G c).1 ++ (G c).2 = SHA3_512 c := by
  ext1 i; simp only [G, Vector.getElem_append, getElem_slice]; grind

/-! ## Compression -/

private theorem round_div (a b : ℕ) (hb : 0 < b) : round (a / b) = ((2 * a + b) / (2 * b) : ℕ) := by
  have : (a / b + 1 / 2 : ℚ) = ((2 * a + b : ℕ) : ℚ) / ((2 * b : ℕ) : ℚ) := by push_cast; field_simp
  rw [round, this]; exact Rat.floor_natCast_div_natCast ..

theorem val_Compress (d : ℕ) (x : Z q) : (Compress d x).val = (2 * (2 ^ d * x) + q) / (2 * q) % 2 ^ d := by
  have : (2 ^ d / q * x.val : ℚ) = (2 ^ d * x.val : ℕ) / q := by push_cast; ring
  rw [Compress, val_mod, this, round_div _ _ (by decide), ← Int.natCast_mod, Int.toNat_natCast]

theorem val_Decompress (d : ℕ) (y : Z (2 ^ d)) : (Decompress d y).val = (2 * (q * y) + 2 ^ d) / (2 * 2 ^ d) % q := by
  have : (q / 2 ^ d * y.val : ℚ) = (q * y.val : ℕ) / (2 ^ d : ℕ) := by push_cast; ring
  rw [Decompress, val_mod, this, round_div _ _ (by positivity), ← Int.natCast_mod, Int.toNat_natCast]

/-- The reduction modulo `q` in `Decompress`, which the text leaves implicit, changes nothing. -/
theorem Decompress_eq_round {d : ℕ} (hd : d < 12) (y : Z (2 ^ d)) : Decompress d y = round (q / 2 ^ d * y.val) := by
  have : (q / 2 ^ d * y.val : ℚ) = (q * y.val : ℕ) / (2 ^ d : ℕ) := by push_cast; ring
  rw [val_Decompress, this, round_div _ _ (by positivity), Nat.mod_eq_of_lt]
  have := y.isLt
  generalize y.val = y at *
  interval_cases d <;> simp only [q, Nat.reducePow, Nat.reduceMul] at * <;> omega

private theorem all_lt {p : ℕ → Prop} (h : ∀ a < 64, ∀ b < 64, p (64 * a + b)) {x : ℕ} (hx : x < 2 ^ 12) : p x :=
  Nat.div_add_mod x 64 ▸ h _ (by omega) _ (by omega)

theorem Compress_Decompress {d : ℕ} (hd : d < 12) (y : Z (2 ^ d)) : Compress d (Decompress d y) = y := by
  have := @all_lt (fun y => ∀ d < 12, y < 2 ^ d →
    (2 * (2 ^ d * ((2 * (q * y) + 2 ^ d) / (2 * 2 ^ d) % q)) + q) / (2 * q) % 2 ^ d = y) (by decide +kernel)
  ext; rw [val_Compress, val_Decompress]
  exact @this _ (y.isLt.trans (Nat.pow_lt_pow_right (by decide) hd)) d hd y.isLt

/-- Compression followed by decompression moves a value by at most `⌈q / 2^(d + 1)⌋`, modulo `q`. -/
theorem Decompress_Compress {d : ℕ} (hd : d < 12) (x : Z q) :
    ∃ e : ℤ, |e| ≤ round (q / 2 ^ (d + 1)) ∧ Decompress d (Compress d x) = (x + e) mod q := by
  have : (q / 2 ^ (d + 1) : ℚ) = q / (2 ^ (d + 1) : ℕ) := by push_cast; rfl
  refine ⟨(Decompress d (Compress d x) - x + 1664) % q - 1664, ?_, Fin.ext ?_⟩
  · rw [this, round_div _ _ (by positivity), val_Decompress, val_Compress]
    exact all_lt (p := fun x => ∀ d < 12, x < q → |(((2 * (q * ((2 * (2 ^ d * x) + q) / (2 * q) % 2 ^ d)) + 2 ^ d) /
      (2 * 2 ^ d) % q : ℕ) - x + 1664 : ℤ) % q - 1664| ≤ ((2 * q + 2 ^ (d + 1)) / (2 * 2 ^ (d + 1)) : ℕ))
      (by decide +kernel) (x.isLt.trans (by decide)) d hd x.isLt
  · have := (Decompress d (Compress d x)).isLt
    rw [val_mod]; simp only [q] at *; omega

/-! ## The number-theoretic transform -/

/-- Equation 2.4: the polynomial with the coefficients `f`. -/
noncomputable def poly (f : Vector (Z q) 256) : (ZMod q)[X] := ∑ j : Fin 256, C (residue f[j]) * X ^ j.val

/-- `ζ^(2 BitRev7(i) + 1)`. -/
def γ (i : Fin 128) : ZMod q := ζ ^ (2 * BitRev7 i + 1)

/-- Equation 2.6: component `i` of the tuple that `g` represents. -/
noncomputable def component (g : Tq) (i : Fin 128) : (ZMod q)[X] :=
  C (residue g[2 * i.val]) + C (residue g[2 * i.val + 1]) * X

private theorem residue_gamma (i) : residue (gamma i) = γ i := by simp [gamma, γ]

/-- Equation 4.10. -/
theorem factorization : (X ^ 256 + 1 : (ZMod q)[X]) = ∏ i, (X ^ 2 - C (γ i)) := by
  have inj : γ.Injective := fun i j => by revert i j; decide +kernel
  have root : ∀ i, γ i ^ 128 = -1 := by decide +kernel
  have monic : (X ^ 128 + 1 : (ZMod q)[X]).Monic := by monicity!
  have : (X ^ 128 + 1 : (ZMod q)[X]) = ∏ i, (X - C (γ i)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) monic
      (Finset.prod_dvd_of_coprime (fun i _ j _ h => pairwise_coprime_X_sub_C inj h) fun i _ => ?_) ?_
    · simp [dvd_iff_isRoot, root]
    · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have := congrArg (·.comp (X ^ 2)) this
  simp only [Polynomial.prod_comp, add_comp, sub_comp, pow_comp, X_comp, C_comp, one_comp, ← pow_mul, Nat.reduceMul] at this
  exact this

/-- The factors are irreducible, so that the summands of `T_q` are fields. -/
theorem irreducible_factor (i : Fin 128) : Irreducible (X ^ 2 - C (γ i)) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have : ∀ i, γ i ^ 1664 ≠ 1 ∧ γ i ≠ 0 := by decide +kernel
  refine (this i).1 ?_
  rw [← hb, ← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one fun h => (this i).2 (by simp [← hb, h])

section
variable {A : Type} [CommRing A] [Algebra (ZMod q) A] (x : A)

/-- The value at `x` of the polynomial with the `len` coefficients from `start` on. -/
private noncomputable def value (f : Vector (Z q) 256) (start len : ℕ) : A :=
  ∑ j ∈ Finset.range len, algebraMap _ A (residue (entry f (start + j))) * x ^ j

private theorem entry_layer {len lo hi f} (b r : ℕ) (hr : r < 2 * len) (h : 2 * len * b + r < 256) :
    entry (layer len lo hi f) (2 * len * b + r) =
      if r < len then lo b (entry f (2 * len * b + r)) (entry f (2 * len * b + r + len))
      else hi b (entry f (2 * len * b + r - len)) (entry f (2 * len * b + r)) := by
  rw [entry_eq _ _ h, layer, Vector.getElem_ofFn]
  simp only [Nat.mul_add_div (show 0 < 2 * len by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr,
    add_zero]

/-- A pass reduces a block modulo `X^len - zeta` into its lower half, and modulo `X^len + zeta` into its upper half. -/
private theorem value_forward (f len b e) (he : e < 2) (h : 2 * len * b + 2 * len ≤ 256)
    (hx : x ^ len = algebraMap _ A ((-1) ^ e * residue (zeta (128 / len + b)))) :
    value x (forward f len) (len * (2 * b + e)) len = value x f (2 * len * b) (2 * len) := by
  rw [value, value, two_mul len, Finset.sum_range_add, ← Finset.sum_add_distrib, ← two_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [forward, show len * (2 * b + e) + j = 2 * len * b + (len * e + j) by ring,
    entry_layer _ _ (by interval_cases e <;> omega) (by interval_cases e <;> omega), pow_add, hx]
  interval_cases e
  · simp [hj, add_assoc, add_comm j]; ring
  · simp [show ¬ len + j < len by omega, show 2 * len * b + (len + j) - len = 2 * len * b + j by omega]; ring

private theorem value_NTT (f : Rq) (i : Fin 128) (hx : x ^ 2 = algebraMap _ A (γ i)) :
    aeval x (component (NTT f) i) = aeval x (poly f) := by
  have table : ∀ s ∈ [0, 1, 2, 3, 4, 5, 6], ∀ i : Fin 128,
      γ i ^ 2 ^ s = (-1) ^ (i.val / 2 ^ s % 2) * residue (zeta (128 / (2 * 2 ^ s) + i / 2 ^ s / 2)) := by decide +kernel
  have step (s : ℕ) (hs : s ∈ [0, 1, 2, 3, 4, 5, 6]) (g) : value x (forward g (2 * 2 ^ s)) (2 * 2 ^ s * (i / 2 ^ s)) (2 * 2 ^ s) =
      value x g (2 * 2 ^ (s + 1) * (i / 2 ^ (s + 1))) (2 * 2 ^ (s + 1)) := by
    have := value_forward x g (2 * 2 ^ s) (i / 2 ^ s / 2) (i / 2 ^ s % 2) (by omega)
      (by have := i.isLt; fin_cases hs <;> omega) (by rw [pow_mul, hx, ← map_pow, table s hs])
    rw [Nat.div_add_mod] at this
    rw [this, Nat.div_div_eq_div_mul, ← pow_succ, ← pow_succ']
  have first : aeval x (component (NTT f) i) = value x (NTT f) (2 * 2 ^ 0 * (i / 2 ^ 0)) (2 * 2 ^ 0) := by
    simp [component, value, Finset.sum_range_succ, entry_eq _ _ (show 2 * i.val < 256 by omega),
      entry_eq _ _ (show 2 * i.val + 1 < 256 by omega)]
  have last : value x f (2 * 2 ^ 7 * (i / 2 ^ 7)) (2 * 2 ^ 7) = aeval x (poly f) := by
    simp [value, poly, Finset.sum_range, entry_eq, Nat.div_eq_of_lt i.isLt]
  rw [first, ← last, NTT_eq]
  exact (step 0 (by decide) _).trans <| (step 1 (by decide) _).trans <| (step 2 (by decide) _).trans <|
    (step 3 (by decide) _).trans <| (step 4 (by decide) _).trans <| (step 5 (by decide) _).trans (step 6 (by decide) _)
end

private theorem monic_factor (i) : (X ^ 2 - C (γ i)).Monic := monic_X_pow_sub_C _ (by decide)

private theorem degree_component (g i) : (component g i).degree < (X ^ 2 - C (γ i)).degree := by
  rw [degree_X_pow_sub_C (by decide), component]; compute_degree!

/-- `R_q` as a ring. -/
abbrev Rq.Ring := AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])

/-- Equation 4.11: `T_q` as a ring. -/
abbrev Tq.Ring := (i : Fin 128) → AdjoinRoot (X ^ 2 - C (γ i))

/-- The elements that arrays represent. -/
noncomputable def Rq.element (f : Rq) : Rq.Ring := .mk _ (poly f)
noncomputable def Tq.element (g : Tq) : Tq.Ring := fun i => .mk _ (component g i)

private theorem root_sq (i) : AdjoinRoot.root (X ^ 2 - C (γ i)) ^ 2 = algebraMap _ _ (γ i) := by
  have := AdjoinRoot.mk_self (f := X ^ 2 - C (γ i))
  rwa [map_sub, map_pow, sub_eq_zero] at this

private theorem element_NTT (f : Rq) (i) : (NTT f).element i = .mk _ (poly f) := by
  simpa only [AdjoinRoot.aeval_eq, Tq.element] using value_NTT _ f i (root_sq i)

private theorem mod_eq {p : (ZMod q)[X]} {g i} (h : Tq.element g i = .mk _ p) :
    p %ₘ (X ^ 2 - C (γ i)) = component g i := by
  rw [← (modByMonic_eq_self_iff (monic_factor i)).2 (degree_component g i)]
  exact modByMonic_eq_of_dvd_sub (monic_factor i) (AdjoinRoot.mk_eq_mk.1 h.symm)

/-- Equations 4.12 and 4.13. -/
theorem NTT_mod (f : Rq) (i : Fin 128) : poly f %ₘ (X ^ 2 - C (γ i)) = component (NTT f) i :=
  mod_eq (element_NTT f i)

theorem element_mul (f g : Tq) : (f ×T g).element = f.element * g.element := by
  funext i
  have h := getElem_MultiplyNTTs f g i
  simp only [BaseCaseMultiply, Prod.mk.injEq] at h
  have := root_sq i
  simp only [Tq.element, component, h, Pi.mul_apply, residue_add, residue_mul, residue_gamma, map_add, map_mul,
    AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq] at this ⊢
  rw [← this]; ring

/-- Algorithm 12 multiplies modulo `X² - γ`, for any `γ`. -/
theorem BaseCaseMultiply_dvd (a₀ a₁ b₀ b₁ γ : Z q) :
    let p (c : Z q × Z q) := C (residue c.1) + C (residue c.2) * X
    X ^ 2 - C (residue γ) ∣ p (a₀, a₁) * p (b₀, b₁) - p (BaseCaseMultiply a₀ a₁ b₀ b₁ γ) :=
  ⟨C (residue a₁ * residue b₁), by simp only [BaseCaseMultiply, residue_add, residue_mul, map_add, map_mul]; ring⟩

/-- Equation 4.14. -/
theorem MultiplyNTTs_mod (f g : Tq) (i : Fin 128) :
    (component f i * component g i) %ₘ (X ^ 2 - C (γ i)) = component (f ×T g) i :=
  mod_eq (congrFun (element_mul f g) i)

theorem element_add (f g : Vector (Z q) 256) (a : Z q) :
    Rq.element (f + g) = Rq.element f + Rq.element g ∧ Rq.element (a • f) = residue a • Rq.element f ∧
    Tq.element (f + g) = Tq.element f + Tq.element g ∧ Tq.element (a • f) = residue a • Tq.element f := by
  refine ⟨?_, ?_, funext fun i => ?_, funext fun i => ?_⟩
  · simp [Rq.element, poly, add_mul, Finset.sum_add_distrib]
  · simp [Rq.element, poly, Finset.mul_sum, mul_assoc, Algebra.smul_def]
  · simp [Tq.element, component]; ring
  · simp [Tq.element, component, Algebra.smul_def]; ring

theorem Tq.element_injective : Tq.element.Injective := fun f g h => by
  have h (i) : component f i = component g i := (mod_eq rfl).symm.trans (mod_eq (congrFun h i).symm)
  have h (i : Fin 128) : f[2 * i.val] = g[2 * i.val] ∧ f[2 * i.val + 1] = g[2 * i.val + 1] :=
    ⟨residue_bijective.1 (by simpa [component] using congrArg (coeff · 0) (h i)),
      residue_bijective.1 (by simpa [component] using congrArg (coeff · 1) (h i))⟩
  ext1 x hx
  have := h ⟨x / 2, by omega⟩
  grind

private theorem backward_forward (len : ℕ) (hl : len ∈ [2, 4, 8, 16, 32, 64, 128]) (c : Z q) (f) :
    backward (c • forward f len) len = (2 * c) • f := by
  have table : ∀ len ∈ [2, 4, 8, 16, 32, 64, 128], ∀ b < 128 / len,
      residue (zeta (256 / len - 1 - b)) * residue (zeta (128 / len + b)) = -1 := by decide +kernel
  have smul (c : Z q) (f x) : entry (c • f) x = c * entry f x := by
    by_cases h : x < 256 <;> simp [entry, h]
  ext1 x hx
  have pos : 0 < 2 * len := by fin_cases hl <;> decide
  have hr := Nat.mod_lt x pos
  have hb : 2 * len * (x / (2 * len)) + 2 * len ≤ 256 := by fin_cases hl <;> omega
  have := table len hl (x / (2 * len)) (by fin_cases hl <;> omega)
  rw [← entry_eq, ← entry_eq, ← Nat.div_add_mod x (2 * len)]
  generalize x / (2 * len) = b at *; generalize x % (2 * len) = r at *
  rw [backward, entry_layer _ _ hr (by omega)]
  refine residue_bijective.1 ?_
  have two : residue 2 = 2 := rfl
  split
  · rw [smul, smul, forward, add_assoc, entry_layer _ _ hr (by omega), entry_layer _ _ (by omega) (by omega)]
    simp [*, ← add_assoc]; ring
  · rw [smul, smul, forward, Nat.add_sub_assoc (by omega), entry_layer _ _ hr (by omega),
      entry_layer _ (r - len) (by omega) (by omega)]
    simp only [show r - len < len by omega, show 2 * len * b + (r - len) + len = 2 * len * b + r by omega,
      Nat.add_sub_assoc (show len ≤ r by omega), *, ↓reduceIte, residue_add, residue_sub, residue_mul]
    linear_combination (-2 * residue c * residue (entry f (2 * len * b + r))) * this

theorem NTTinv_NTT (f : Rq) : NTTinv (NTT f) = f := by
  have one (c : Z q) (h : c = 1) (g : Rq) : c • g = g := by subst h; ext1; simp
  rw [NTTinv_eq, NTT_eq]
  simp only [List.foldl]
  rw [← one 1 rfl (forward _ 2)]
  iterate 7 rw [backward_forward _ (by decide)]
  ext1; simp only [Vector.getElem_smul, smul_eq_mul, ← mul_assoc]
  exact (congrArg (· * _) (by decide +kernel)).trans (one_mul _)

private instance {α n} [Finite α] : Finite (Vector α n) :=
  .of_injective (fun v (i : Fin n) => v[i]) fun _ _ h => Vector.ext fun i hi => congrFun h ⟨i, hi⟩

theorem NTT_NTTinv (g : Tq) : NTT (NTTinv g) = g :=
  Function.LeftInverse.rightInverse_of_surjective NTTinv_NTT
    (Finite.surjective_of_injective (Function.LeftInverse.injective NTTinv_NTT)) g

private theorem exists_coefficients {g : (ZMod q)[X]} (monic : g.Monic) {n} (hn : g.natDegree = n + 1) (y : AdjoinRoot g) :
    ∃ a : ℕ → Z q, .mk g (∑ j ∈ Finset.range (n + 1), C (residue (a j)) * X ^ j) = y := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  choose r hr using residue_bijective.2
  have := (natDegree_modByMonic_lt p monic (by rintro rfl; simp at hn)).trans_eq hn
  refine ⟨fun j => r ((p %ₘ g).coeff j), ?_⟩
  rw [← AdjoinRoot.mk_leftInverse monic (.mk _ p), AdjoinRoot.modByMonicHom_mk]
  simp only [hr, C_mul_X_pow_eq_monomial, ← as_sum_range' _ _ this]

theorem Tq.element_bijective : Tq.element.Bijective := by
  refine ⟨Tq.element_injective, fun y => ?_⟩
  choose a ha using fun i => exists_coefficients (monic_factor i) (n := 1) natDegree_X_pow_sub_C (y i)
  refine ⟨.ofFn fun x => a ⟨x / 2, by omega⟩ (x % 2), funext fun i => ?_⟩
  rw [← ha i, Tq.element, component, Vector.getElem_ofFn, Vector.getElem_ofFn]
  simp [Finset.sum_range_succ, Nat.mul_add_div]

/-- The map from `R_q` to `T_q` that reduces modulo each factor. -/
noncomputable def reduce : Rq.Ring →+* Tq.Ring :=
  RingHom.pi fun i => AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _) (by
    rw [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero, factorization]
    exact Finset.dvd_prod_of_mem (fun i => X ^ 2 - C (γ i)) (Finset.mem_univ i))

theorem reduce_element (f : Rq) : reduce f.element = (NTT f).element := by
  funext i
  rw [element_NTT, reduce, RingHom.pi_apply, Rq.element, AdjoinRoot.lift_mk, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
    AdjoinRoot.aeval_eq]

theorem Rq.element_bijective : Rq.element.Bijective := by
  refine ⟨fun f g h => ?_, fun y => ?_⟩
  · refine Function.LeftInverse.injective NTTinv_NTT (Tq.element_injective ?_)
    rw [← reduce_element, h, reduce_element]
  · obtain ⟨a, rfl⟩ := exists_coefficients (n := 255) (by monicity!) (by compute_degree!) y
    exact ⟨.ofFn fun j => a j, by simp only [Rq.element, poly, Fin.getElem_fin, Vector.getElem_ofFn, Finset.sum_range]⟩

/-- The rings are isomorphic, and the NTT is an isomorphism between them. -/
theorem NTT_isomorphism : ∃ Φ : Rq.Ring ≃+* Tq.Ring,
    (∀ f : Rq, Φ f.element = (NTT f).element) ∧ ∀ g : Tq, Φ.symm g.element = (NTTinv g).element := by
  have : Function.Bijective reduce := by
    rw [← Function.Bijective.of_comp_iff _ Rq.element_bijective, show reduce ∘ Rq.element = Tq.element ∘ NTT from
      funext reduce_element]
    exact Tq.element_bijective.comp (Function.bijective_iff_has_inverse.2 ⟨_, NTTinv_NTT, NTT_NTTinv⟩)
  refine ⟨.ofBijective _ this, reduce_element, fun g => ?_⟩
  rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, reduce_element, NTT_NTTinv]

/-- The NTT turns products in `R_q` into `MultiplyNTTs`. -/
theorem NTT_mul (f g h : Rq) : h.element = f.element * g.element ↔ NTT h = NTT f ×T NTT g := by
  obtain ⟨Φ, hΦ, -⟩ := NTT_isomorphism
  rw [← Φ.injective.eq_iff, map_mul, hΦ, hΦ, hΦ, ← element_mul, Tq.element_injective.eq_iff]

/-- Equation 4.9. -/
theorem NTTinv_mul (f g : Rq) : f.element * g.element = (NTTinv (NTT f ×T NTT g)).element :=
  ((NTT_mul ..).2 (NTT_NTTinv _)).symm

private theorem element_sum (k : ℕ) (f : Fin k → Tq) : Tq.element (sum k f) = ∑ j, (f j).element := by
  induction k with
  | zero => funext i; simp [sum, Tq.element, component, residue]
  | succ k ih => rw [sum_succ, (element_add _ _ 0).2.2.1, ih, Fin.sum_univ_succ]

/-- Equations 2.10, 2.12, 2.13 and 2.14 are the operations of linear algebra over `T_q`. -/
theorem element_products {k : ℕ} (f : Tq) (A : Vector (Vector Tq k) k) (u v : Vector Tq k) :
    let A' : Matrix (Fin k) (Fin k) Tq.Ring := .of fun i j => A[i][j].element
    let e (u : Vector Tq k) (i : Fin k) := u[i].element
    e (scale f u) = f.element • e u ∧ e (mulVec A u) = A'.mulVec (e u) ∧
      e (transposeMulVec A u) = A'.transpose.mulVec (e u) ∧ (dot u v).element = e u ⬝ᵥ e v := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, ?_⟩ <;>
    simp [scale, mulVec, transposeMulVec, dot, element_sum, element_mul, Matrix.mulVec, dotProduct]

/-! ## Encoding and sampling -/

/-- `ByteDecode₁₂` is not one-to-one. -/
theorem ByteDecode_not_injective : ¬ (ByteDecode 12).Injective := fun h => by
  have := (ByteEncode_ByteDecode_iff (.replicate _ 255)).1 (h (ByteDecode_ByteEncode _)) 0
  simp only [segment, getElem_BytesToBits, Vector.getElem_replicate] at this
  revert this; decide +kernel

/-- The numbers `d₁` and `d₂` in Algorithm 7 are below `2^12`, and each pair of such numbers comes from exactly one
triple of bytes. -/
theorem candidates_bijective [Fips202.Functions] : ∃ d₁ d₂ : Byte × Byte × Byte → ℕ,
    Set.BijOn (fun C => (d₁ C, d₂ C)) .univ (.Iio (2 ^ 12) ×ˢ .Iio (2 ^ 12)) ∧ ∀ M t,
      let C := (stream M (3 * t), stream M (3 * t + 1), stream M (3 * t + 2))
      candidates M t = [d₁ C, d₂ C] := by
  refine ⟨fun C => C.1.toNat + 256 * (C.2.1.toNat % 16), fun C => C.2.1.toNat / 16 + 16 * C.2.2.toNat,
    ⟨fun ⟨a, b, c⟩ _ => ?_, fun ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h => ?_, fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_⟩, fun _ _ => rfl⟩
  · simp; omega
  · simp [← BitVec.toNat_inj] at h ⊢; omega
  · refine ⟨(.ofNat 8 x, .ofNat 8 (x / 256 + 16 * y), .ofNat 8 (y / 16)), trivial, ?_⟩
    simp at hx hy ⊢; omega

/-- The probability that a limit is exceeded, which by `bounded_eq` is that of fewer than 256 candidates below `q`
among `2 ⋅ limit`, for independent uniform candidates. -/
def exceeds (limit : ℕ) : ℚ :=
  ∑ i ∈ Finset.range 256, (2 * limit).choose i * (q / 2 ^ 12) ^ i * (1 - q / 2 ^ 12) ^ (2 * limit - i)

/-- Table 4: the probability of more than 280 iterations, and that of more than 279. -/
theorem table4 : (1 / 2 ^ 262 < exceeds 280 ∧ exceeds 280 < 1 / 2 ^ 261) ∧ 1 / 2 ^ 259 < exceeds 279 := by
  simp only [exceeds, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem SamplePolyCBD_range (η : ℕ) (B : 𝔹 (64 * η)) (i : Fin 256) :
    (SamplePolyCBD η B)[i].val ≤ η ∨ q - η ≤ (SamplePolyCBD η B)[i].val := by
  have le (η) (b : Fin η → Bool) : (sum η fun j => (b j).toNat) ≤ η := by
    induction η with
    | zero => rfl
    | succ η ih => have := ih fun j => b j.succ; have := (b 0).toNat_le; rw [sum_succ]; omega
  simp only [SamplePolyCBD, Fin.getElem_fin, Vector.getElem_ofFn, val_mod]
  generalize hx : (sum η _ : ℕ) = x
  generalize hy : (sum η _ : ℕ) = y
  have : x ≤ η ∧ y ≤ η := ⟨hx ▸ le .., hy ▸ le ..⟩
  simp only [q]; omega

/-- Table 3. -/
theorem table3 : ∀ row ∈ [(ML_KEM_512, [800, 1632, 768, 32]), (ML_KEM_768, [1184, 2400, 1088, 32]),
      (ML_KEM_1024, [1568, 3168, 1568, 32])],
    let _ := row.1
    ∀ d z m ek dk K c, ML_KEM.KeyGen_internal d z = some (ek, dk) → ML_KEM.Encaps_internal ek m = some (K, c) →
      [ek.size, dk.size, c.size, K.size] = row.2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-! ## ML-KEM -/

section
variable [P : ParameterSet] [F : Fips202.Functions]

omit P F in
private theorem element_NTT_ring (f g : Rq) : (NTT (f + g)).element = (NTT f).element + (NTT g).element ∧
    (NTT (f - g)).element = (NTT f).element - (NTT g).element := by
  have add (f g : Rq) : (NTT (f + g)).element = (NTT f).element + (NTT g).element := by
    simp only [← reduce_element, (element_add _ _ 0).1, map_add]
  refine ⟨add f g, eq_sub_of_add_eq ?_⟩
  rw [← add]; congr 2; ext1; simp

omit P F in
attribute [local irreducible] NTT NTTinv MultiplyNTTs Tq.element in
private theorem error_eq {k} (Â : Vector (Vector Tq k) k) (ŝ ê ŷ : Vector Tq k) (e₁ u' : Vector Rq k) (e₂ μ v' : Rq) :
    v' - NTTinv (dot ŝ (u'.map NTT)) = μ + (NTTinv (dot ê ŷ) + e₂ + (v' - (NTTinv (dot (mulVec Â ŝ + ê) ŷ) + e₂ + μ)) -
      NTTinv (dot ŝ ((e₁ + (u' - ((transposeMulVec Â ŷ).map NTTinv + e₁))).map NTT))) := by
  refine Function.LeftInverse.injective NTTinv_NTT (Tq.element_injective ?_)
  simp only [element_NTT_ring, NTT_NTTinv, dot, mulVec, transposeMulVec, element_sum, element_mul,
    (element_add _ _ 0).2.2.1, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_add,
    Vector.getElem_sub, mul_add, mul_sub, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm .., ← sub_eq_zero]
  simp only [mul_assoc]
  ring

omit P F in
private theorem bit (b : Z (2 ^ 1)) (e : Z q) (h : |(residue e).valMinAbs| < round (q / 4)) :
    Compress 1 (Decompress 1 b + e) = b := by
  rw [show round (q / 4) = 832 by decide +kernel, residue, ZMod.valMinAbs_def_pos, ZMod.val_cast_of_lt e.isLt,
    abs_lt] at h
  rw [Fin.ext_iff, val_Compress, Fin.val_add, val_Decompress]
  have := e.isLt
  obtain hb | hb : b.val = 0 ∨ b.val = 1 := by omega
  all_goals rw [hb]; simp only [q] at *; split at h <;> omega

attribute [local irreducible] NTT NTTinv MultiplyNTTs noise dot mulVec transposeMulVec Compress Decompress in
/-- Decryption undoes encryption if each coefficient of the error is less than `⌈q / 4⌋ = 832` in size. -/
theorem Decrypt_Encrypt {d m r ek dk c ρ σ Â} (hk : K_PKE.KeyGen d = some (ek, dk)) (he : K_PKE.Encrypt ek m r = some c)
    (hG : G (d ++ [BitVec.ofNat 8 k]) = (ρ, σ)) (hA : Expands ρ Â)
    (small : ∀ i : Fin 256, |(residue (error Â σ m r)[i]).valMinAbs| < round (q / 4)) : K_PKE.Decrypt dk c = m := by
  rw [← expand_eq_some] at hA
  simp only [KeyGen_eq, Encrypt_eq, hG, hA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk he
  obtain ⟨rfl, rfl⟩ := hk
  simp only [slice_append, ByteDecode_ByteEncode_vec, hA, Option.map_some, Option.some.injEq] at he
  subst he
  have parts (a : 𝔹 (32 * du * k)) (b : 𝔹 (32 * dv)) (h h₁ h₂) :
      slice ((a ++ b).cast h : 𝔹 (32 * (du * k + dv))) 0 (32 * du * k) h₁ = a ∧
      slice ((a ++ b).cast h : 𝔹 (32 * (du * k + dv))) (32 * du * k) (32 * (du * k + dv)) h₂ = b := by
    constructor <;> ext1 <;> simp [*]
  rw [K_PKE.Decrypt, (parts _ _ _ _ (by grind)).1, (parts _ _ _ (by grind) _).2, ByteDecode_ByteEncode_vec,
    ByteDecode_ByteEncode_vec, ByteDecode_ByteEncode, error_eq Â _ (.ofFn fun i => NTT (noise η₁ σ (k + i)))
    (.ofFn fun i => NTT (noise η₁ r i)) (.ofFn fun i => noise η₂ r (k + i)) _ (noise η₂ r (2 * k))
    ((ByteDecode 1 m).map (Decompress 1))]
  simp only [error, Vector.map_map, Function.comp_def, Fin.getElem_fin] at small ⊢
  refine .trans (congrArg _ ?_) (ByteEncode_ByteDecode (d := 1) m)
  ext1 i hi
  simpa only [Vector.getElem_map, Vector.getElem_add] using bit _ _ (small ⟨i, hi⟩)

/-- Equations 3.1 to 3.3: there is no decapsulation failure if each coefficient of the error is less than 832 in size. -/
theorem correctness {d z m ek dk K c K' Â} {he hd} (h₁ : ML_KEM.KeyGen (some d) (some z) = some (some (ek, dk)))
    (h₂ : ML_KEM.Encaps ek (some m) he = some (some (K, c))) (h₃ : ML_KEM.Decaps dk c hd = some K')
    (hA : Expands (G (d ++ [BitVec.ofNat 8 k])).1 Â)
    (small : ∀ i : Fin 256, |(residue (error Â (G (d ++ [BitVec.ofNat 8 k])).2 m (G (m ++ H ek)).2)[i]).valMinAbs| <
      round (q / 4)) : K' = K := by
  replace h₁ : ML_KEM.KeyGen_internal d z = some (ek, dk) := by simpa [ML_KEM.KeyGen, Option.bind_eq_some_iff] using h₁
  replace h₂ : ML_KEM.Encaps_internal ek m = some (K, c) := by simpa [ML_KEM.Encaps, Option.bind_eq_some_iff] using h₂
  refine Option.some.inj (h₃.symm.trans (Decaps_Encaps h₁ h₂ (Decrypt_Encrypt (KeyGen_internal_parts h₁) ?_ rfl hA small)))
  simp only [ML_KEM.Encaps_internal, bind_pure_comp, Option.map_eq_map, Option.map_eq_some_iff, Prod.mk.injEq] at h₂
  obtain ⟨c, h, -, rfl⟩ := h₂
  exact h
end

/-- The hypotheses of `correctness` can be met, and the key pair check can pass. -/
theorem correctness_witness : let _ := ML_KEM_512
    ∃ d z m ek dk K c Â he hd, ML_KEM.KeyGen (some d) (some z) = some (some (ek, dk)) ∧
      ML_KEM.Encaps ek (some m) he = some (some (K, c)) ∧ ML_KEM.Decaps dk c hd = some K ∧
      KeyPairCheck ek dk (some (d, z)) m = some (some (ek, dk)) ∧ Expands (G (d ++ [BitVec.ofNat 8 k])).1 Â ∧
      ∀ i : Fin 256, |(residue (error Â (G (d ++ [BitVec.ofNat 8 k])).2 m (G (m ++ H ek)).2)[i]).valMinAbs| <
        round (q / 4) := by
  intro _
  obtain ⟨d, z, m, K, _, _, ek, dk, c, Â, hk, he, -, -, hA, small⟩ : ∃ d z m K he hc, Kernel.Known d z m K he hc :=
    ⟨_, _, _, _, _, _, Kernel.mlkem512⟩
  have h₁ : ML_KEM.KeyGen (some d) (some z) = some (some (ek, dk)) := by simp [ML_KEM.KeyGen, hk]
  obtain ⟨h, -, ends⟩ := never_fails h₁
  have h₂ : ML_KEM.Encaps ek (some m) h.1 = some (some (K, c)) := by simp [ML_KEM.Encaps, he]
  obtain ⟨K', h₃⟩ := ends c
  replace small (i : Fin 256) := entry_eq _ _ i.isLt ▸ small i i.isLt
  have abs (e : Z q) (h : e.val < 832 ∨ q - 832 < e.val) : |(residue e).valMinAbs| < round (q / 4) := by
    rw [show round (q / 4) = 832 by decide +kernel, residue, ZMod.valMinAbs_def_pos, ZMod.val_cast_of_lt e.isLt, abs_lt]
    have := e.isLt
    simp only [q] at *; split <;> omega
  obtain rfl := correctness h₁ h₂ h₃ hA fun i => abs _ (small i)
  exact ⟨d, z, m, ek, dk, K', c, Â, h.1, h.2, h₁, h₂, h₃, (KeyPairCheck_eq_some ..).2
    ⟨fun _ _ e => by cases e; exact hk, h.1, h.2, K', c, he, h₃⟩, hA, fun i => abs _ (small i)⟩

end Standards.Fips203
