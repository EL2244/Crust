import RandomWiring.RandomMatrix.Cipher
import Shared.LinearAlgebra.GrowthTactic

/-!
# The assumption at every scale

Both attacks need a cipher whose columns are long enough and whose key is hard enough, at the price of a polynomially
larger block. Polynomial gaps provide one. This file also checks that one large matrix is the case of a single column.
-/

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography Filter

variable {F : Type} [Words F] (S : Equiv.Perm F) (c : ℕ)

/-- For all large `x`, some cipher on at most `x ^ C` bits has columns of at least `x` words and resists attacks of size
`2 ^ x`. -/
def HardAtAllScales (C : ℕ) : Prop :=
  ∃ x₀, ∀ x ≥ x₀, ∃ (h a : ℕ) (G : Block F a h → Equiv.Perm (Block F a h)), 0 < h ∧ x ≤ a ∧ len (Block F a h) ≤ x ^ C ∧
    (NaturalPropertiesExist → Shallow G c) ∧ EasyToInvert G c ∧ ¬Broken S G (2 ^ x)

variable {S c} {a h : ℕ}

theorem Broken.mono {G : Block F a h → Equiv.Perm (Block F a h)} {Z Z' : ℕ} (broken : Broken S G Z) (le : Z ≤ Z') :
    Broken S G Z' :=
  let ⟨attack, size, finds⟩ := broken
  ⟨attack, fun A mem => (size A mem).mono le, finds⟩

theorem len_block : len (Block F a h) = h * (a * width F) := by simp

/-- For the scale `x`, take a hard block length that is a large power of `x`. -/
theorem hardAtAllScales {s ε : ℝ} (s_pos : 0 < s) (ε_pos : 0 < ε) (gaps : HasPolynomialGaps (hardLengths S c s ε)) :
    ∃ C, HardAtAllScales S c C := by
  obtain ⟨C, gaps⟩ := gaps
  obtain ⟨y₀, gaps⟩ := eventually_atTop.1 gaps
  obtain ⟨A, A_large⟩ := exists_nat_gt (max (2 / s) (2 / ε))
  rw [max_lt_iff] at A_large
  have A_pos : 0 < A := Nat.cast_pos.1 (lt_trans (by positivity) A_large.1)
  obtain ⟨x₀, elimination⟩ : ∃ x₀, ∀ x ≥ x₀, 21 * x ^ (A * C * 6) ≤ 2 ^ x := by
    generalize A * C * 6 = k
    growth
  refine ⟨A * C, x₀ + y₀ + 2, fun x large => ?_⟩
  have x_le : x ≤ x ^ A := Nat.le_self_pow A_pos.ne' x
  obtain ⟨n, ⟨h, a, G, keys, length, wide, shallow, invert, hides⟩, lower, upper⟩ := gaps (x ^ A) (by omega)
  rw [← pow_mul] at upper
  rw [mul_assoc] at length
  have power {δ : ℝ} (pos : 0 < δ) (enough : 2 / δ < A) : ((x + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ δ :=
    calc ((x + 1 : ℕ) : ℝ) ≤ (x : ℝ) ^ ((2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast (by nlinarith : x + 1 ≤ x ^ 2)
      _ ≤ (x : ℝ) ^ (A * δ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
          (by simpa using ((div_lt_iff₀ pos).1 enough).le)
      _ = ((x ^ A : ℕ) : ℝ) ^ δ := by rw [Real.rpow_mul (Nat.cast_nonneg x), Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 lower) pos.le
  have a_large : x + 1 ≤ a := Nat.cast_le.1 ((power ε_pos A_large.2).trans wide)
  have secure : 2 ^ (x + 1) ≤ subexp s n := Nat.le_floor <| by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (power s_pos A_large.1)
  have h_pos : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; omega)
  refine ⟨h, a, G, h_pos, by omega, by rwa [len_block, ← length], shallow, invert,
    fun broken => broken.not_hidesKey keys ?_ hides⟩
  have columns : h ≤ x ^ (A * C) :=
    (Nat.le_mul_of_pos_right h (Nat.mul_pos (by omega) width_pos)).trans (length ▸ upper)
  have column : a * width F ≤ x ^ (A * C) := (Nat.le_mul_of_pos_left _ h_pos).trans (length ▸ upper)
  have cost : h * (21 * (a * width F) ^ 5) ≤ 2 ^ x :=
    calc _ ≤ x ^ (A * C) * (21 * (x ^ (A * C)) ^ 5) := by gcongr
      _ = 21 * x ^ (A * C * 6) := by rw [pow_mul x (A * C)]; generalize x ^ (A * C) = y; ring
      _ ≤ 2 ^ x := elimination x (by omega)
  omega

/-- A cipher with one large matrix is a cipher with one column. -/
theorem mem_hardLengths {G : (Fin a → F) → Equiv.Perm (Fin a → F)} {s : ℝ} (wide : width F ≤ a) (shallow : Shallow G c)
    (invert : EasyToInvert G c)
    (hides : HidesKey (matrixCipher S G) (invertibleMatrix F a) (unif _) (subexp s (a * width F))) :
    a * width F ∈ hardLengths S c s (1 / 2) := by
  let column : (Fin a → F) ≃ Block F a 1 := (Equiv.funUnique ..).symm
  have length : len (Block F a 1) = len (Fin a → F) := by simp
  refine ⟨1, a, fun k => column.permCongr (G (k 0)), law column, by rw [one_mul], ?_,
    fun _ k i => ?_, ?_, fun attack small => ?_⟩
  · rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (Nat.cast_nonneg a), sq]
    exact_mod_cast Nat.mul_le_mul_left a wide
  · rw [length]
    exact (shallow (k 0) i.2).comp_proj (IsProj.apply (δ := fun _ : Fin 1 => Fin a → F) 0)
  · rw [EasyToInvert, length]
    exact IsProj.comp_circ (g := fun (x : Fin a → F) (_ : Fin 1) => x) (by fun_prop)
      (HasCirc.comp_proj invert (f := fun p : Block F a 1 × Block F a 1 => (p.1 0, p.2 0)) (by fun_prop))
  · refine le_trans ?_ (hides _ ((IsProj.apply 0).comp_circ (small.comp_proj
      (f := fun z : BitMatrix F a × ((Fin a → F) → Fin a → F) => (fun _ => z.1, fun x _ => z.2 (x 0)))
      (.prodMk (.pi fun _ => IsProj.id.fst) (by fun_prop)))))
    rw [Law.pr_prod, Law.pr_prod, ← Law.ex_pi_apply (fun _ : Fin 1 => invertibleMatrix F a) 0]
    refine Law.ex_mono _ fun A => (unif _).pr_mono fun k finds => ?_
    rw [eq_const_of_subsingleton A 0] at finds
    exact congrFun finds 0

end RandomWiring.RandomMatrix
