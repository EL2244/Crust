import BeyondAlekhnovich.Scheme.Secure
import Shared.Probability.RandomLinear
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces
import Shared.Complexity.PolyTime.Search.Echelon

/-!
# Why the border has two arms (Section 2.3)

If the border consists of `u` rows only, then some vector `x` on the first `u + 1` coordinates removes all the noise.
With `x` and the vectors `s i • x` as unknowns, the public key gives a linear system with more equations than unknowns.
It is unlikely to have solutions of any other form, so Gaussian elimination finds `s`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {ι : Type} {J N u : ℕ} (room : u + 1 ≤ N)

/-- The linear system of an array `T`. It has `u + 1` unknowns for each row of the array, and `N` equations for each
column. -/
def linearization (T : ι → Fin J → Mat N) : Matrix (Fin J × Fin N) (ι × Fin (u + 1)) F2 :=
  .of fun e x => T x.1 e.1 (Fin.castLE room x.2) e.2

/-- For a uniform array, the equations hold independently with probability `1 / 2`. -/
theorem pr_solves_le [Fintype ι] (X : ι × Fin (u + 1) → F2) (b : Fin J × Fin N → F2) :
    ((unif (ι → Fin J → Mat N)).pr fun T => X ≠ 0 ∧ (linearization room T).mulVec X = b) ≤ 1 / 2 ^ (J * N) := by
  have uniform : law (linearization (ι := ι) (J := J) room) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (linearization room) fun _ _ => rfl) fun A =>
      ⟨fun i j => .of fun r c => Function.extend (Fin.castLE room) (fun a => A (j, c) (i, a)) 0 r,
        Matrix.ext fun e x => (Fin.castLE_injective room).extend_apply (fun a => A e (x.1, a)) 0 x.2⟩
  by_cases zero : X = 0
  · rw [Law.pr_eq_zero _ fun _ h => h.1 zero]
    positivity
  · refine (Law.pr_mono _ fun _ => And.right).trans ?_
    rw [pr_unif_comp uniform fun A => A.mulVec X = b, pr_unif_comp (law_mulVec zero) (· = b), pr_unif_eq]
    simp

/-- The unknowns `x₀, …, x_J` are of the intended form, `xᵢ = sᵢ x₀`, if this is zero. -/
def deviation (s : Str J) (X : Fin (J + 1) × Fin (u + 1) → F2) (p : Fin J × Fin (u + 1)) : F2 :=
  X (p.1.succ, p.2) + s p.1 * X (0, p.2)

/-- The vectors `x Eⱼ`: what is left of the noise after multiplication by `x`. -/
def noiseLeft (E : Fin (J + 1) → Mat N) (x : Fin (u + 1) → F2) (e : Fin J × Fin N) : F2 :=
  ∑ a, E e.1.succ (Fin.castLE room a) e.2 * x a

theorem solves_iff (T : Fin J → Fin J → Mat N) (s : Str J) (E : Fin (J + 1) → Mat N) (X : Fin (J + 1) × Fin (u + 1) → F2) :
    (linearization room (publicKey T s E)).mulVec X = 0 ↔
      (linearization room T).mulVec (deviation s X) = noiseLeft room E fun a => X (0, a) := by
  have expand : (linearization room (publicKey T s E)).mulVec X =
      (linearization room T).mulVec (deviation s X) + noiseLeft room E fun a => X (0, a) := by
    funext e
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, noiseLeft]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [linearization, publicKey, deviation, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail, combine,
      Pi.add_apply, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Matrix.sum_apply,
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, mul_left_comm _ (s _)]
    rw [Finset.sum_comm]
    ring
  rw [expand]
  exact ⟨fun h => add_right_cancel (h.trans (F2.module_add_self _).symm), fun h => h ▸ F2.module_add_self _⟩

variable (T : Fin J → Fin J → Mat N) (s : Str J) {E : Fin (J + 1) → Mat N}

/-- With one arm, the system has a nonzero solution of the intended form. -/
theorem exists_solution (h : IsBorderNoise u 0 E) : ∃ x : Fin (u + 1) → F2, x ≠ 0 ∧
    (linearization room (publicKey T s E)).mulVec (fun p => (Fin.cons 1 s : Str (J + 1)) p.1 * x p.2) = 0 := by
  obtain ⟨P, P₂, h⟩ := h
  obtain ⟨x, nonzero, orthogonal⟩ := Matrix.exists_ne_zero_mulVec_eq_zero_of_card_lt
    (Matrix.of fun k (a : Fin (u + 1)) => P (Fin.castLE room a) k) (by simp)
  have orthogonal (k : Fin u) : ∑ a, P (Fin.castLE room a) k * x a = 0 := congrFun orthogonal k
  have removed : noiseLeft room E x = 0 := funext fun e => by
    obtain ⟨Q, Q₂, eq⟩ := h e.1.succ
    simp only [noiseLeft, eq, Matrix.add_apply, Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_right_comm _ _ (x _), ← Finset.sum_mul, orthogonal, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  have intended : (deviation s fun p => (Fin.cons 1 s : Str (J + 1)) p.1 * x p.2) = 0 := funext fun p => by
    simp only [deviation, Fin.cons_zero, Fin.cons_succ, one_mul, F2.module_add_self, Pi.zero_apply]
  refine ⟨x, nonzero, (solves_iff ..).2 ?_⟩
  simp only [intended, Fin.cons_zero, one_mul, removed, Matrix.mulVec_zero]

/-- **The attack.** Find vectors that span the solutions, and guess `sᵢ = 0` if `xᵢ = 0` in all of them. -/
def recoverKey (pk : Fin (J + 1) → Fin J → Mat N) : Str J :=
  fun i => if ∀ a k, kernelProjection (linearization room pk) (i.succ, a) k = 0 then 0 else 1

/-- The attack succeeds if every solution is of the intended form. -/
theorem recoverKey_eq (h : IsBorderNoise u 0 E)
    (intended : ∀ X, (linearization room (publicKey T s E)).mulVec X = 0 → deviation s X = 0) :
    recoverKey room (publicKey T s E) = s := by
  funext i
  obtain zero | one := F2.eq_zero_or_one (s i)
  · refine (ite_eq_left fun a k => ?_).trans zero.symm
    have := intended (fun p => kernelProjection (linearization room (publicKey T s E)) p k)
      (funext fun e => congrFun₂ (mul_kernelProjection (linearization room (publicKey T s E))) e k)
    simpa only [deviation, zero, zero_mul, add_zero, Pi.zero_apply] using congrFun this (i, a)
  · obtain ⟨x, nonzero, solves⟩ := exists_solution room T s h
    refine (ite_eq_right fun vanish => nonzero (funext fun a => ?_)).trans one.symm
    simpa [Matrix.mulVec, dotProduct, vanish, one] using (congrFun (kernelProjection_mulVec _ solves) (i.succ, a)).symm

/-- A union bound over the unintended solutions, for any one secret and noise. -/
theorem pr_recoverKey_ne (h : IsBorderNoise u 0 E) :
    ((unif _).pr fun T => recoverKey room (publicKey T s E) ≠ s) ≤ 2 ^ ((J + 1) * (u + 1)) / 2 ^ (J * N) := by
  refine le_trans (Law.pr_mono _ fun T wrong => ?_) ((Law.pr_exists_le_card_mul_const _ fun X =>
    pr_solves_le room (deviation s X) (noiseLeft room E fun a => X (0, a))).trans (by simp [div_eq_mul_inv]))
  by_contra none
  exact wrong (recoverKey_eq room T s h fun X solves => not_not.1 fun ne => none ⟨X, ne, (solves_iff ..).1 solves⟩)

theorem one_arm_fails : OneArmFails := by
  intro J N u hJ hN hu
  refine ⟨fun n pk => if room : u n + 1 ≤ N n then recoverKey room pk else fun _ => 0, ?_, fun n D oneArm => ?_⟩
  · have hJ := hJ.ptime
    have hN := hN.ptime
    have hu := hu.ptime
    unfold recoverKey linearization
    efficient
  by_cases room : u n + 1 ≤ N n
  · have array_last : (scheme (J n) (N n) D).gen =
        ((unif (Str (J n))).prod D).bind fun c => (unif _).map fun T => (publicKey T c.1 c.2, c.1) :=
      Law.bind_comm (unif _) ((unif (Str (J n))).prod D) fun T c => Law.pure (publicKey T c.1 c.2, c.1)
    simp only [dite_eq_left room]
    rw [array_last, Law.pr_bind]
    exact Law.ex_le_const_support _ fun c hc => pr_recoverKey_ne room c.1 (oneArm _ (Law.mem_support_prod.1 hc).2)
  · exact (Law.pr_le_one ..).trans <| (one_le_div (by positivity)).2 <|
      pow_le_pow_right₀ one_le_two (Nat.mul_le_mul (Nat.le_succ _) (by omega))

/-- The system of a uniform array with more equations than unknowns has a nonzero solution at most half of the time. -/
theorem pr_solvable_le_half (tall : (J + 1) * (u + 1) < J * N) :
    ((unif (Fin (J + 1) → Fin J → Mat N)).pr fun pk => ∃ X, X ≠ 0 ∧ (linearization room pk).mulVec X = 0) ≤ 1 / 2 := by
  refine (Law.pr_exists_le_card_mul_const _ fun X => pr_solves_le room X 0).trans ?_
  have : (2 : ℝ) ^ ((J + 1) * (u + 1) + 1) ≤ 2 ^ (J * N) := pow_le_pow_right₀ (by norm_num) tall
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  simpa [pow_succ] using this

/-- So condition (2.2) fails as well: a circuit tests whether the system has a nonzero solution. -/
theorem one_arm_hides_nothing {J N u : ℕ → ℕ} (hJ : PolyTime J) (hN : PolyTime N) (hu : PolyTime u)
    (tall : ∀ n, (J n + 1) * (u n + 1) < J n * N n) :
    ¬Polynomially fun n => HidesSecret (uniformBorder (J n + 1) (N n) (u n) 0) (J n) := by
  intro hides
  have hJ := hJ.ptime
  have hN := hN.ptime
  have hu := hu.ptime
  have room (n : ℕ) : u n + 1 ≤ N n :=
    (Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt (tall n))).le
  have elimination : PolySize fun n (pk : Fin (J n + 1) → Fin (J n) → Mat (N n)) =>
      if (linearization (room n) pk).rank = (J n + 1) * (u n + 1) then (0 : F2) else 1 :=
    Efficient.polySize (by unfold linearization; efficient)
  have keys : Indistinguishable (fun n => (scheme _ _ (uniformBorder (J n + 1) (N n) (u n) 0)).gen.map Prod.fst)
      fun _ => unif _ :=
    hides.imp (.of_forall fun _ _ _ => publicKey_pseudorandom)
  obtain ⟨n, close, large⟩ :=
    ((Indistinguishable.map (L := Polynomially) keys elimination 1).and (eventually_ge_atTop 3)).exists
  have test (A : Matrix (Fin (J n) × Fin (N n)) (Fin (J n + 1) × Fin (u n + 1)) F2) :
      (if A.rank = (J n + 1) * (u n + 1) then (0 : F2) else 1) = 1 ↔ ∃ X, X ≠ 0 ∧ A.mulVec X = 0 := by
    have := A.rank_eq_card_width_iff
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    simp [this, and_comm]
  have close := (le_abs_self _).trans (close (fun b => b) IsProj.id.hasCirc)
  simp only [Law.pr_map, test] at close
  rw [Law.pr_eq_one_iff.2 fun key hkey => ?_] at close
  · have : (1 : ℝ) / (n ^ 1 : ℕ) ≤ 1 / (3 : ℕ) := one_div_natCast_le (by omega) (by simpa using large)
    have rare := pr_solvable_le_half (room n) (tall n)
    rw [Nat.cast_ofNat] at this
    linarith
  · simp only [scheme_gen, Law.mem_support_bind, Law.mem_support_map] at hkey
    obtain ⟨T, -, s, -, E, hE, rfl⟩ := hkey
    obtain ⟨x, nonzero, solves⟩ := exists_solution (room n) T s (isBorderNoise_of_uniformBorder hE)
    exact ⟨_, fun zero => nonzero (funext fun a => by simpa using congrFun zero (0, a)), solves⟩

end BeyondAlekhnovich
