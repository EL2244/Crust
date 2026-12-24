import SatTimeSpace.Background.Sizes
/-!
# Bounds up to a factor q^O(1)

Such a factor is a polynomial in the size (`Poly`), or equally 2 to the power of a multiple of `lg`.
The order `≼` compares exponents up to such a multiple.
-/
namespace SatTimeSpace

variable {α β : Type} [Enc α] [Enc β]

/-! ## Polynomial bounds -/

namespace Poly
variable {m n B : α → ℕ}

theorem const {c : ℕ} : Poly fun _ : α => c := ⟨c, fun _ => (Nat.lt_pow_self (by omega)).le⟩

protected theorem sz : Poly fun x : α => sz x := ⟨1, by simp⟩

theorem of_le (hn : Poly n) (le : ∀ x, m x ≤ n x) : Poly m :=
  hn.imp fun _ bound x => (le x).trans (bound x)

theorem mul (hm : Poly m) (hn : Poly n) : Poly fun x => m x * n x :=
  let ⟨K, first⟩ := hm
  let ⟨L, second⟩ := hn
  ⟨K + L, fun x => by rw [pow_add]; exact Nat.mul_le_mul (first x) (second x)⟩

theorem pow (hn : Poly n) (k : ℕ) : Poly fun x => n x ^ k :=
  let ⟨K, bound⟩ := hn
  ⟨K * k, fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (bound x) k⟩

theorem add (hm : Poly m) (hn : Poly n) : Poly fun x => m x + n x := by
  obtain ⟨K, first⟩ := hm
  obtain ⟨L, second⟩ := hn
  have both : Poly fun x : α => (sz x + 2) ^ (K + L) := ⟨K + L, fun _ => le_rfl⟩
  refine ((const (c := 2)).mul both).of_le fun x => ?_
  grw [two_mul, first x, second x]
  gcongr <;> omega

/-- On data of polynomial size, a polynomial bound is polynomial. -/
theorem uniformly {n : β → ℕ} (hn : Poly n) (hB : Poly B) :
    ∃ C : α → ℕ, Poly C ∧ ∀ x y, sz y ≤ B x → n y ≤ C x :=
  let ⟨K, bound⟩ := hn
  ⟨fun x => (B x + 2) ^ K, (hB.add const).pow K,
    fun x y short => (bound y).trans (Nat.pow_le_pow_left (by omega) K)⟩

end Poly

/-- The output of a polynomial-time function has polynomial size. -/
theorem PolyTime.poly {f : α → β} (hf : PolyTime f) : Poly fun x => sz (f x) :=
  let ⟨_, _, _, _, short, _⟩ := hf
  short

theorem Poly.comp {n : β → ℕ} (hn : Poly n) {α : Type} [Enc α] {g : α → β} (hg : PolyTime g) :
    Poly fun x => n (g x) :=
  let ⟨_, hC, bound⟩ := hn.uniformly hg.poly
  hC.of_le fun x => bound x _ le_rfl

/-! ## The logarithm of the size -/

theorem one_le_lg (x : α) : 1 ≤ lg x := (Nat.le_log2 (by omega)).2 (by omega)

theorem two_pow_lg_le (x : α) : 2 ^ lg x ≤ sz x + 2 := Nat.log2_self_le (by omega)

theorem lt_two_pow_lg (x : α) : sz x + 2 < 2 ^ (lg x + 1) := Nat.lt_log2_self

theorem lg_le_pair_left (a : α) (b : β) : lg a ≤ lg (a, b) :=
  (Nat.le_log2 (by omega)).2 ((two_pow_lg_le a).trans (by rw [sz_pair]; omega))

protected theorem Poly.lg {n : α → ℕ} (hn : Poly n) : ∃ K, ∀ x, n x < 2 ^ (K * lg x) := by
  obtain ⟨K, bound⟩ := hn.add (Poly.const (c := 1))
  refine ⟨K * 2, fun x => (bound x).trans ?_⟩
  have := one_le_lg x
  grw [mul_assoc, pow_mul', lt_two_pow_lg x]
  gcongr <;> omega

theorem Poly.two_pow_lg (K : ℕ) : Poly fun x : α => 2 ^ (K * lg x) :=
  ⟨K, fun x => (pow_mul' ..).trans_le (Nat.pow_le_pow_left (two_pow_lg_le x) K)⟩

/-- A datum of polynomial size has a proportional logarithm. -/
theorem Poly.lg_le {B : α → ℕ} (hB : Poly B) :
    ∃ K, ∀ (x : α) (y : β), sz y ≤ B x → lg y ≤ K * lg x :=
  let ⟨K, bound⟩ := (hB.add (Poly.const (c := 2))).lg
  ⟨K, fun x _ short => ((Nat.log2_lt (by omega)).2 (lt_of_le_of_lt (by omega) (bound x))).le⟩

theorem PolyTime.lg_le {f : α → β} (hf : PolyTime f) : ∃ K, ∀ x, lg (f x) ≤ K * lg x :=
  let ⟨K, bound⟩ := Poly.lg_le (β := β) hf.poly
  ⟨K, fun x => bound x _ le_rfl⟩

/-! ## Comparing exponents -/

namespace LogLe
variable {f g h f' g' : α → ℚ}

/-- Any rational multiple of the logarithm may be added, and any constant. -/
theorem of_rat (q r : ℚ) (le : ∀ x, f x ≤ g x + q * (lg x : ℚ) + r) : f ≼ g := by
  refine ⟨⌈q⌉₊ + ⌈r⌉₊, fun x => (le x).trans ?_⟩
  have multiple : q * lg x ≤ ⌈q⌉₊ * lg x := by grw [← Nat.le_ceil q]
  have constant : (⌈r⌉₊ : ℚ) ≤ ⌈r⌉₊ * lg x := mod_cast Nat.le_mul_of_pos_right _ (one_le_lg x)
  push_cast
  linarith [Nat.le_ceil r]

theorem of_le (le : ∀ x, f x ≤ g x) : f ≼ g := ⟨0, by simpa using le⟩

theorem refl (f : α → ℚ) : f ≼ f := of_le fun _ => le_rfl

theorem trans : f ≼ g → g ≼ h → f ≼ h := fun ⟨K, first⟩ ⟨L, second⟩ =>
  ⟨K + L, fun x => by push_cast; linarith [first x, second x]⟩

theorem add : f ≼ g → f' ≼ g' → (fun x => f x + f' x) ≼ fun x => g x + g' x :=
  fun ⟨K, first⟩ ⟨L, second⟩ => ⟨K + L, fun x => by push_cast; linarith [first x, second x]⟩

theorem smul {q : ℚ} (hq : 0 ≤ q) : f ≼ g → (fun x => q * f x) ≼ fun x => q * g x :=
  fun ⟨K, le⟩ => of_rat (q * K) 0 fun x => by linarith [mul_le_mul_of_nonneg_left (le x) hq]

theorem comp {f g : β → ℚ} (le : f ≼ g) {φ : α → β} (hφ : PolyTime φ) :
    (fun x => f (φ x)) ≼ fun x => g (φ x) := by
  obtain ⟨K, le⟩ := le
  obtain ⟨L, short⟩ := hφ.lg_le
  refine ⟨K * L, fun x => (le _).trans ?_⟩
  grw [short x]
  simp [mul_assoc]

theorem log2 {n : α → ℕ} (hn : Poly n) : (fun x => ((n x).log2 : ℚ)) ≼ fun _ => 0 := by
  obtain ⟨K, bound⟩ := hn.lg
  refine ⟨K, fun x => ?_⟩
  have := Nat.log_mono_right (b := 2) (bound x).le
  rw [Nat.log_pow one_lt_two, ← Nat.log2_eq_log_two] at this
  dsimp only
  rw [zero_add]
  exact_mod_cast this

end LogLe
end SatTimeSpace
