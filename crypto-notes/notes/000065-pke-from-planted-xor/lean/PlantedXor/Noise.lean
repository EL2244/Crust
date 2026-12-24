import PlantedXor.Definitions
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Approximate
import Shared.LinearAlgebra.Rank
import Shared.Probability.Triangular

/-!
# Noise matrices

A noise matrix has low rank, a submatrix of it is a noise matrix, and the inner dimensions of independent noise matrices
add up.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

/-- The paper's law `𝒩ᵣ`: a family of `m` independent noise matrices. -/
def noiseFamily (n m r : ℕ) : Law (Fin m → Square n) := (noise n r).iid (Fin m)

section
variable {n n' m m' r J : ℕ}

theorem rank_le_of_mem_noise {E : Square n} (h : E ∈ (noise n r).support) : E.rank ≤ r := by
  obtain ⟨AB, rfl⟩ := mem_support_law.1 h
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- The inner index of the product may run over any finite set. -/
theorem law_mul_eq_noise (n : ℕ) (W : Type) [Fintype W] :
    (law fun AB : Matrix (Fin n) W F2 × Matrix W (Fin n) F2 => AB.1 * AB.2) = noise n (Fintype.card W) := by
  let φ := Fintype.equivFin W
  refine Eq.trans (law_congr fun AB => ?_)
    (law_equiv ((Matrix.reindex (Equiv.refl (Fin n)) φ).prodCongr (Matrix.reindex φ (Equiv.refl (Fin n)))) _)
  exact (Matrix.submatrix_mul_equiv AB.1 AB.2 id φ.symm id).symm

theorem noise_zero (n : ℕ) : noise n 0 = .pure 0 :=
  (law_congr fun AB => by ext; simp [Matrix.mul_apply]).trans (law_const 0)

theorem noise_add (n r r' : ℕ) : noise n (r + r') = (noise n r).bind fun E => (noise n r').map fun E' => E + E' := by
  let Factors (W : Type) := Matrix (Fin n) W F2 × Matrix W (Fin n) F2
  let split : Factors (Fin r ⊕ Fin r') ≃ Factors (Fin r) × Factors (Fin r') :=
    { toFun x := ((x.1.toCols₁, x.2.toRows₁), (x.1.toCols₂, x.2.toRows₂))
      invFun y := (.fromCols y.1.1 y.2.1, .fromRows y.1.2 y.2.2)
      left_inv x := by simp }
  have whole := law_mul_eq_noise n (Fin r ⊕ Fin r')
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at whole
  let sum (y : Factors (Fin r) × Factors (Fin r')) : Square n := y.1.1 * y.1.2 + y.2.1 * y.2.2
  refine whole.symm.trans ((law_congr fun AB => ?_).trans ((law_equiv split sum).trans (law_prod sum)))
  exact Matrix.ext fun i j => Fintype.sum_sum_type fun k => AB.1 i k * AB.2 k j

theorem noise_submatrix {φ : Fin n' → Fin n} (inj : Function.Injective φ) :
    ((noise n r).map fun E => E.submatrix φ φ) = noise n' r :=
  law_comp (law_pair_unif (law_submatrix (Ω := F2) inj (Function.injective_id (α := Fin r)))
    fun _ => law_submatrix (Ω := F2) (Function.injective_id (α := Fin r)) inj) fun AB => AB.1 * AB.2

theorem noiseFamily_zero (n m : ℕ) : noiseFamily n m 0 = .pure 0 := by
  rw [noiseFamily, noise_zero]
  exact Law.pi_pure _

theorem noiseFamily_add (n m r r' : ℕ) :
    noiseFamily n m (r + r') = (noiseFamily n m r).bind fun E => (noiseFamily n m r').map fun E' => E + E' := by
  rw [noiseFamily, noise_add]
  exact (Law.pi_bind _ _).trans (Law.bind_congr _ fun E => Law.pi_map _ fun j E' => E j + E')

theorem noiseFamily_sum {ι : Type} [Finite ι] (n m r : ℕ) (s : Finset ι) :
    (((noiseFamily n m r).iid ι).map fun E => ∑ i ∈ s, E i) = noiseFamily n m (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, Law.map_const, card_empty, zero_mul, noiseFamily_zero]
  | insert i s new ih =>
    rw [card_insert_of_notMem new, Nat.add_one_mul, noiseFamily_add, ← ih]
    refine Law.ext' fun φ => ?_
    simp only [Law.ex_bind, Law.ex_map]
    refine (Law.ex_pi_update _ i _).trans (Law.ex_congr _ fun E => Law.ex_congr _ fun E' => ?_)
    rw [sum_insert new, sum_update_of_notMem new, Function.update_self, add_comm]

/-- A noise family is the product of two uniform families. -/
theorem noiseFamily_eq_law (n m r : ℕ) : noiseFamily n m r =
    law fun (AB : (Fin m → Matrix (Fin n) (Fin r) F2) × (Fin m → Matrix (Fin r) (Fin n) F2)) j => AB.1 j * AB.2 j := by
  refine (law_pi_eq_pi fun (_ : Fin m) (AB : Matrix (Fin n) (Fin r) F2 × Matrix (Fin r) (Fin n) F2) =>
    AB.1 * AB.2).symm.trans (Eq.symm ?_)
  exact law_equiv (Equiv.arrowProdEquivProdArrow ..).symm
    fun (y : Fin m → Matrix (Fin n) (Fin r) F2 × Matrix (Fin r) (Fin n) F2) j => (y j).1 * (y j).2

/-- Some members of a noise family, cut down to some rows and columns, form a noise family. -/
theorem noiseFamily_submatrix {φ : Fin n' → Fin n} {ψ : Fin m' → Fin m} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : ((noiseFamily n m r).map fun E j => (E (ψ j)).submatrix φ φ) = noiseFamily n' m' r := by
  rw [noiseFamily, noiseFamily, ← noise_submatrix hφ]
  refine Eq.trans ?_ (Law.pi_map _ _).symm
  exact congrArg (Law.map · fun (E : Fin m' → Square n) j => (E j).submatrix φ φ) (Law.pi_map_comp (fun _ => noise n r) hψ)

theorem noisySum_eq (r : ℕ) (T : Fin J → Fin m → Square n) (z : Str J) :
    noisySum r T z = (noiseFamily n m r).map fun E => ∑ i, z i • T i + E :=
  Law.map_congr _ fun E => funext fun j => by simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]

theorem noisyRows_eq (n J m t r : ℕ) : noisyRows n J m t r = (unif (Fin J → Fin m → Square n)).bind fun T =>
    (fixedWeight J t).bind fun z => (noisySum r T z).map fun row => (T, row) := rfl

end

/-! ## Drawing noise -/

universe v
variable {α : Type v} {e : α → Tree} {n m r J : α → ℕ}

@[ptime] theorem papprox_noise (hn : PTime e n) (hr : PTime e r) : PApprox e fun a => noise (n a) (r a) := by
  unfold noise
  ptime

@[ptime] theorem papprox_noiseFamily (hn : PTime e n) (hm : PTime e m) (hr : PTime e r) :
    PApprox e fun a => noiseFamily (n a) (m a) (r a) := (papprox_noise hn hr).iid (.fin hm)

@[ptime] theorem papprox_noisySum {T : ∀ a, Fin (J a) → Fin (m a) → Square (n a)} {z : ∀ a, Str (J a)} (hn : PTime e n)
    (hm : PTime e m) (hr : PTime e r) (hT : PTime e T) (hz : PTime e z) :
    PApprox e fun a => noisySum (r a) (T a) (z a) := by
  have hJ : PTime e J := .of_listed_fin hz.listed
  have add : PAdd e fun a => Fin (m a) → Square (n a) := by ptime
  simp only [noisySum_eq]
  ptime

end PlantedXor
