import LpnToLwe.Determinant.Shears

/-!
# Frobenius bases

The special matrices at which the code is evaluated. Each column is a copy of the one two places before it, moved down
by two rows and with square roots taken. There are few of them, and yet two curves of them pass through each one.
-/

noncomputable section
namespace LpnToLwe.Determinant

/-- **Definition 12.5.** A sequence of vectors that begins with a triangular basis of `K ^ (4 r)`. -/
@[ext] structure FrobeniusBasis (K : Type) [Field K] (r : ℕ) where
  vec : ℕ → Fin (4 * r) → K
  triangular : ∀ a (b : Fin (4 * r)), b.val ≤ a → vec a b = if b.val = a then 1 else 0
  shift : ∀ a (b b' : Fin (4 * r)), b'.val = b.val + 2 → vec (a + 2) b' ^ 2 = vec a b

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {r : ℕ}

instance : Nonempty (FrobeniusBasis K r) :=
  ⟨fun a b => if b.val = a then 1 else 0, fun _ _ _ => rfl, fun a b b' h => by simp [h]⟩

/-- The paper's `xₐ`, the multiplier of column `a` at the point `x` of a curve. Every two columns it is replaced by its
square root. -/
def param (r : ℕ) (x : K) (a : ℕ) : K := x ^ 2 ^ (2 * r - (a + 1) / 2)

@[simp] theorem param_zero : param r (0 : K) = fun _ => 0 := by ext; simp [param]

/-- Earlier multipliers are powers of later ones. -/
theorem param_eq_pow (x : K) {a l : ℕ} (ha : a ≤ l) (hl : l ≤ 4 * r) :
    param r x a = param r x l ^ 2 ^ ((l + 1) / 2 - (a + 1) / 2) := by
  rw [param, param, ← pow_mul, ← pow_add]
  congr 2
  omega

variable (K) in
/-- The span of the first `l` columns. -/
def flag (z : ℕ → M) (l : ℕ) : Submodule K M := .span K (z '' Set.Iio l)

theorem mem_flag (z : ℕ → M) {a l : ℕ} (h : a < l) : z a ∈ flag K z l := Submodule.subset_span ⟨a, h, rfl⟩

theorem flag_le {z : ℕ → M} {l : ℕ} {V : Submodule K M} (h : ∀ a < l, z a ∈ V) : flag K z l ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem mem_flag_succ {z : ℕ → M} {l : ℕ} {v : M} :
    v ∈ flag K z (l + 1) ↔ ∃ k : K, ∃ u ∈ flag K z l, v = k • z l + u := by
  rw [flag, ← Order.succ_eq_add_one, Order.Iio_succ_eq_insert, Set.image_insert_eq, Submodule.mem_span_insert, flag]

/-- The shear that moves column `l` keeps the span of the columns before it. -/
theorem flag_le_flag_shear (z : ℕ → M) (l : ℕ) (c : ℕ → K) : flag K z l ≤ flag K (shear l c z) l := by
  refine flag_le fun a ha => ?_
  by_cases parity : a % 2 = l % 2
  · have : z a = shear l c z a - c a • shear l c z (a + 1) := by simp [shear, parity, show (a + 1) % 2 ≠ l % 2 by omega]
    exact this ▸ sub_mem (mem_flag _ ha) (Submodule.smul_mem _ _ (mem_flag _ (by omega)))
  · exact (show shear l c z a = z a from ite_eq_right parity) ▸ mem_flag _ ha

namespace FrobeniusBasis

theorem mem_flag_top (g : FrobeniusBasis K r) (v : Fin (4 * r) → K) : v ∈ flag K g.vec (4 * r) := by
  suffices ∀ l ≤ 4 * r, ∃ u ∈ flag K g.vec l, ∀ b : Fin (4 * r), b.val < l → u b = v b by
    obtain ⟨u, hu, agree⟩ := this _ le_rfl
    exact funext (fun b => agree b b.2) ▸ hu
  intro l hl
  induction l with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ l ih =>
    obtain ⟨u, hu, agree⟩ := ih (by omega)
    refine ⟨_, mem_flag_succ.2 ⟨v ⟨l, hl⟩ - u ⟨l, hl⟩, u, hu, rfl⟩, fun b hb => ?_⟩
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hb
    · simp [g.triangular l b lt.le, lt.ne, agree b lt]
    · simp [g.triangular b b le_rfl]

variable [CharP K 2]

/-- A Frobenius basis is determined by its first two vectors. -/
theorem injective : Function.Injective fun g : FrobeniusBasis K r => (g.vec 0, g.vec 1) := fun g g' h => by
  refine FrobeniusBasis.ext (funext fun a => ?_)
  induction a using Nat.twoStepInduction with
  | zero => exact congrArg Prod.fst h
  | one => exact congrArg Prod.snd h
  | more a ih _ =>
    ext b
    by_cases top : b.val ≤ a + 2
    · rw [g.triangular _ b top, g'.triangular _ b top]
    · obtain ⟨b', hb⟩ : ∃ b' : Fin (4 * r), b.val = b'.val + 2 := ⟨⟨b - 2, by omega⟩, by dsimp only; omega⟩
      rw [← CharTwo.sq_inj, g.shift a b' b hb, g'.shift a b' b hb, ih]

instance [Fintype K] : Fintype (FrobeniusBasis K r) := .ofInjective _ injective

theorem card_le [Fintype K] : Fintype.card (FrobeniusBasis K r) ≤ Fintype.card K ^ (8 * r) :=
  (Fintype.card_le_of_injective _ injective).trans_eq (by simp; ring)

/-- The point `x` of the curve through `g` that has the parity of `p`. It is again a Frobenius basis, because squaring
is additive. -/
def curve (g : FrobeniusBasis K r) (p : ℕ) (x : K) : FrobeniusBasis K r where
  vec := shear p (param r x) g.vec
  triangular a b h := by
    have next : g.vec (a + 1) b = 0 := by rw [g.triangular _ b (by omega), ite_eq_right (by omega)]
    by_cases parity : a % 2 = p % 2 <;> simp [shear, parity, next, g.triangular a b h]
  shift a b b' h := by
    by_cases parity : a % 2 = p % 2
    · suffices param r x (a + 2) ^ 2 * g.vec (a + 1) b = param r x a * g.vec (a + 1) b by
        simp only [shear, Nat.add_mod_right, parity, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, CharTwo.add_sq,
          mul_pow, g.shift a b b' h, g.shift (a + 1) b b' h, this]
      by_cases inside : a + 2 ≤ 4 * r
      · rw [param_eq_pow x (a.le_add_right 2) inside, show (a + 2 + 1) / 2 - (a + 1) / 2 = 1 by omega, pow_one]
      · rw [g.triangular (a + 1) b (by omega), ite_eq_right (by omega), mul_zero, mul_zero]
    · simp [shear, parity, g.shift a b b' h]

end FrobeniusBasis

theorem param_injective [CharP K 2] (l : ℕ) : Function.Injective fun x : K => param r x l :=
  iterateFrobenius_inj K 2 _

end LpnToLwe.Determinant
