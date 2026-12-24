import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # Linear maps on strings

Reading a string at a sample set (`pull`), keeping some of its bits (`res`) and taking an inner product (`dotForm`), as
linear maps. The proof of Lemma 17.10 also needs that the indicator of r linear equations has degree at most r
(`exists_coeff_of_linear_equations`). -/

noncomputable section
namespace Pke.LookupMatrices
open Finset Classical

/-- Reads a string at the positions `o p`, with 0 where there is no position. -/
def pull {P I : Type} (o : P → Option I) : (I → F2) →ₗ[F2] (P → F2) where
  toFun x p := (o p).elim 0 x
  map_add' x y := funext fun p => by show (o p).elim 0 (x + y) = (o p).elim 0 x + (o p).elim 0 y; cases o p <;> simp
  map_smul' a x := funext fun p => by show (o p).elim 0 (a • x) = a • (o p).elim 0 x; cases o p <;> simp

theorem pull_apply {P I : Type} (o : P → Option I) (x : I → F2) (p : P) : pull o x p = (o p).elim 0 x := rfl

/-- Keeps the bits in `T` and sets the others to 0. -/
def res {I : Type} (T : Finset I) : (I → F2) →ₗ[F2] (I → F2) := pull fun i => if i ∈ T then some i else none

theorem res_apply {I : Type} (T : Finset I) (x : I → F2) (i : I) : res T x i = if i ∈ T then x i else 0 := by
  show (if i ∈ T then some i else none).elim 0 x = _
  split_ifs <;> rfl

/-- The inner product with `c`, as a linear form. -/
def dotForm {P : Type} [Fintype P] (c : P → F2) : (P → F2) →ₗ[F2] F2 where
  toFun y := ∑ p, c p * y p
  map_add' x y := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]

/-- The indicator of `r` linear equations is a polynomial of degree at most `r`. -/
theorem exists_coeff_of_linear_equations {I : Type} [Fintype I] {r : ℕ} (H : (I → F2) →ₗ[F2] (Fin r → F2))
    (h : Fin r → F2) :
    ∃ c : Finset I → F2, (∀ E, r < #E → c E = 0) ∧ ∀ t, (if H t = h then (1 : F2) else 0) = ∑ E, c E * monom E t := by
  have d : DegLE (fun t => ∏ j, (H t j + (h j + 1))) (∑ _j : Fin r, 1) :=
    DegLE.prod univ fun j _ => (degLE_pi.1 (degLE_linearMap H) j).add (DegLE.const _)
  obtain ⟨c, a, b⟩ := (d.mono (e := r) (by simp)).exists_coeff
  refine ⟨c, a, fun t => Eq.trans ?_ (b t)⟩
  have bit (x y : F2) : (x = y → x + (y + 1) = 1) ∧ (x ≠ y → x + (y + 1) = 0) := by revert x y; decide
  split_ifs with e
  · exact (prod_eq_one fun j _ => (bit _ _).1 (congrFun e j)).symm
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 e
    exact (prod_eq_zero (mem_univ j) ((bit _ _).2 hj)).symm

end Pke.LookupMatrices
