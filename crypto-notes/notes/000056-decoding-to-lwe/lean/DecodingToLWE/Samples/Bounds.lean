import DecodingToLWE.Preliminaries.LargeNumbers
import Shared.Cryptography.Definitions.Levels
import Shared.Cryptography.Noise.Residues
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic

/-! # One number that bounds all sizes

Each of the last reductions says that if one problem is `K ^ 50`-hard, then another is `K`-hard, where the number `K` bounds all
sizes. Such a loss does not matter when `K` ranges over the polynomials in the dimension, so no attempt is made to keep the
exponents small. -/

namespace DecodingToLWE
open Complexity Cryptography Filter Matrix

/-! ## Circuits for residues -/

/-- The number `K` bounds the dimension `n`, the number of digits of `q`, and the size of circuits for arithmetic modulo `q`. The
modulus itself may be exponentially larger. -/
structure Bounds (K q n : ℕ) [NeZero q] : Prop where
  two : 2 ≤ K
  dimension : n ≤ K
  digits : Nat.clog 2 q ≤ K
  arithmetic : RingCirc (ZMod q) K

private theorem ringCirc_mono {q a b : ℕ} [NeZero q] (h : RingCirc (ZMod q) a) (le : a ≤ b) : RingCirc (ZMod q) b :=
  ⟨h.add.mono le, h.sub.mono le, h.mul.mono le⟩

namespace Bounds
variable {X : Type} [Bits X] {K q n s t : ℕ} [NeZero q] (h : Bounds K q n) {f g : X → ZMod q}
include h

theorem pow {e : ℕ} [NeZero e] : Bounds (K ^ e) q n :=
  have le := Nat.le_self_pow (NeZero.ne e) K
  ⟨h.two.trans le, h.dimension.trans le, h.digits.trans le, ringCirc_mono h.arithmetic le⟩

theorem len_le {p : ℕ} [NeZero p] (le : p ≤ q) : len (ZMod p) ≤ K :=
  len_zmod.trans_le ((Nat.clog_mono_right 2 le).trans h.digits)

theorem add (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun x => f x + g x) (s + t + K) :=
  HasCirc.comp₂ (φ := fun a b : ZMod q => a + b) h.arithmetic.add hf hg

theorem mul_const (hf : HasCirc f s) (c : ZMod q) : HasCirc (fun x => f x * c) (s + K) :=
  HasCirc.comp₂ (φ := fun a b : ZMod q => a * b) h.arithmetic.mul hf ((IsProj.const c).hasCirc (s := 0))

theorem dot_const {k : ℕ} {f : X → Fin k → ZMod q} (hf : IsProj f) (c : Fin k → ZMod q) :
    HasCirc (fun x => f x ⬝ᵥ c) (2 * K * k) :=
  (h.arithmetic.dotProduct (hf.hasCirc (s := 0)) ((IsProj.const c).hasCirc (s := 0))).mono (by simp)

/-- A map from a small modulus is looked up in a table. -/
theorem table {Q : ℕ} [NeZero Q] (small : Q ≤ K) (T : ZMod Q → ZMod q) {f : X → ZMod Q} (hf : IsProj f) :
    HasCirc (fun x => T (f x)) (K ^ 4) := by
  have ⟨_, _, _, _⟩ := h
  have : Nat.clog 2 Q ≤ K := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans small
  exact ((HasCirc.table T).comp_proj hf).mono (by rw [len_zmod, len_zmod]; poly)

end Bounds

/-! ## All polynomial bounds -/

/-- `P n K` holds for every polynomial bound `K` beyond some fixed power of `n`, once `n` is large. -/
def ForPolynomials (P : ℕ → ℕ → Prop) : Prop := ∃ a : ℕ, ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ K, n ^ a ≤ K → K ≤ n ^ c → P n K

private theorem le_pow_ceil {x n : ℕ} {α : ℝ} (pos : 1 ≤ n) (h : x ≤ (n : ℝ) ^ α) : x ≤ n ^ ⌈α⌉₊ :=
  mod_cast h.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) (Nat.le_ceil α))

namespace ForPolynomials
variable {P Q : ℕ → ℕ → Prop}

theorem of_forall (h : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ K, 0 < K → K ≤ n ^ c → P n K) : ForPolynomials P := ⟨0, h⟩

theorem of_eventually {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ForPolynomials fun n _ => P n :=
  ⟨0, fun _ => h.mono fun _ h _ _ _ => h⟩

theorem of_negligible {δ : ℕ → ℝ} (h : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, δ n ≤ 1 / (n : ℝ) ^ c) :
    ForPolynomials fun n K => δ n ≤ 1 / K :=
  of_forall fun c => (h c).mono fun n h K pos le => h.trans (by simpa only [Nat.cast_pow] using one_div_nat_le pos le)

theorem always (h : ∀ n K, P n K) : ForPolynomials P := ⟨0, fun _ => .of_forall fun n K _ _ => h n K⟩

theorem mp (h : ForPolynomials P) (imp : ForPolynomials fun n K => P n K → Q n K) : ForPolynomials Q := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, imp⟩ := imp
  refine ⟨a + b, fun c => ?_⟩
  filter_upwards [h c, imp c, eventually_ge_atTop 2] with n h imp two K low high
  exact imp K (le_trans (by poly) low) high (h K (le_trans (by poly) low) high)

/-- Like `filter_upwards`: fixes `n` and `K`, and assumes the given facts about them. -/
macro "for_polynomials" " [" facts:term,* "]" " with" names:(ppSpace colGt rintroPat)+ : tactic => do
  let all ← facts.getElems.foldlM (fun rest fact => `(ForPolynomials.mp $fact $rest)) (← `(ForPolynomials.always ?_))
  `(tactic| (refine $all; rintro $names*))

/-- **A power of a polynomial is a polynomial.** -/
theorem pow (h : ForPolynomials P) (e : ℕ) [NeZero e] : ForPolynomials fun n K => P n (K ^ e) :=
  let ⟨a, h⟩ := h
  ⟨a, fun c => (h (c * e)).mono fun n h K low high =>
    h _ (low.trans (Nat.le_self_pow (NeZero.ne e) K)) ((Nat.pow_le_pow_left high e).trans (pow_mul n c e).ge)⟩

/-- A polynomial in `n + 1` is a polynomial in `n`. -/
theorem of_succ (h : ForPolynomials fun n K => P (n + 1) K) : ForPolynomials P := by
  obtain ⟨a, h⟩ := h
  refine ⟨a, fun c => ?_⟩
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (h (2 * c))
  filter_upwards [eventually_ge_atTop (n₀ + 3)] with n large K low high
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : n + 1 ≤ n ^ 2 := by poly
  exact h n (by omega) K ((Nat.pow_le_pow_left n.le_succ a).trans low) (high.trans (by poly))

theorem succ (h : ForPolynomials P) : ForPolynomials fun n K => P (n + 1) K := by
  obtain ⟨a, h⟩ := h
  refine ⟨2 * a, fun c => ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h c), eventually_ge_atTop 2] with n h two K low high
  have : n + 1 ≤ n ^ 2 := by poly
  exact h K (le_trans (by poly) low) (high.trans (Nat.pow_le_pow_left n.le_succ c))

/-- What is `K`-hard for all these `K` is hard. -/
theorem polynomially {Q : ℕ → ℕ → ℝ → Prop} (h : ForPolynomials fun n K => ∀ (S : ℕ) (δ : ℝ), S ≤ K → 1 / K ≤ δ → Q n S δ) :
    Polynomially Q := fun c => by
  obtain ⟨a, h⟩ := h
  filter_upwards [h (a + c), eventually_ge_atTop 2] with n h two
  have size : n ^ c ≤ n ^ (a + c) := by poly
  exact h (n ^ (a + c)) (by poly) le_rfl _ _ size (one_div_nat_le (by positivity) size)

/-! ## What `K` bounds -/

theorem pow_le (a : ℕ) : ForPolynomials fun n K => n ^ a ≤ K := ⟨a, fun _ => .of_forall fun _ _ low _ => low⟩

theorem rpow_le (α : ℝ) : ForPolynomials fun n K => ∀ x : ℕ, x ≤ (n : ℝ) ^ α → x ≤ K := by
  for_polynomials [pow_le ⌈α⌉₊, of_eventually (eventually_ge_atTop 1)] with n K le pos x h
  exact (le_pow_ceil pos h).trans le

theorem large_modulus (c : ℕ) : ForPolynomials fun n K => ∀ (q : ℕ) [NeZero q], q ≤ 2 ^ n ^ c → Bounds K q n := by
  obtain ⟨size, polynomial, circuits⟩ := ringCirc_zmod
  obtain ⟨d, degree⟩ := Shared.polyBounded_iff_le_pow.1 polynomial
  for_polynomials [pow_le ((c + 2) * d + c + 1), of_eventually (eventually_ge_atTop 2)] with n K le two q _ hq
  have digits := Nat.clog_le_of_le_pow hq
  have : Nat.clog 2 q + 2 ≤ n ^ (c + 2) := by poly
  exact ⟨le_trans (by poly) le, le_trans (by poly) le, le_trans (by poly) le,
    ringCirc_mono (circuits q) ((degree _).trans (le_trans (by poly) le))⟩

theorem small_modulus (α : ℝ) : ForPolynomials fun n K => ∀ J : ℕ, 2 ^ J ≤ (n : ℝ) ^ α → 2 ^ J ≤ K ∧ Bounds K (2 ^ J) n := by
  for_polynomials [pow_le ⌈α⌉₊, large_modulus ⌈α⌉₊, of_eventually (eventually_ge_atTop 1)] with n K le bounds pos J hJ
  have small : 2 ^ J ≤ n ^ ⌈α⌉₊ := le_pow_ceil pos (by rwa [Nat.cast_pow, Nat.cast_ofNat])
  exact ⟨small.trans le, bounds _ (small.trans Nat.lt_two_pow_self.le)⟩

end ForPolynomials
end DecodingToLWE
