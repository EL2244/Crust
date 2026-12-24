import PlantedXor.Hybrids.Basic
import PlantedXor.Scheme.Correctness
import Shared.Cryptography.Approximate.Permutations

/-! # From noisy sums to the scheme and to MinRank (Theorems 10.2 and 10.3) -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

section
variable {n J K t r : ℕ}

/-- The public key `T` and an encryption of `μ` under it. -/
def withCiphertext (r : ℕ) (secret : Law (Str J)) (μ : F2) (T : Fin (J + 1) → Fin J → Square n) :
    Law ((Fin (J + 1) → Fin J → Square n) × (Fin (J + 1) → Square n)) :=
  secret.bind fun z' => (noisySum r (fun j i => T i j) z').map fun column => (T, column + Pi.single 0 (μ • 1))

theorem scheme_view (secret : Law (Str J)) (μ : F2) : ((scheme n r secret).view fun _ => μ) =
    (unif (Fin J → Fin J → Square n)).bind fun T => secret.bind fun z => (noisySum r T z).bind fun row =>
      withCiphertext r secret μ (Fin.cons row T) := rfl

/-- Rows become columns, and the message is added. -/
def transposeAndAdd (μ : F2) : (Fin J → Fin (J + 1) → Square n) × (Fin (J + 1) → Square n) ≃
    (Fin (J + 1) → Fin J → Square n) × (Fin (J + 1) → Square n) :=
  (Equiv.piComm _).prodCongr (Equiv.addRight (Pi.single 0 (μ • 1)))

/-- Once the extra row is uniform, the ciphertext is a noisy sum of rows of the transposed array. -/
theorem withCiphertext_unif (μ : F2) :
    ((unif ((Fin J → Fin J → Square n) × (Fin J → Square n))).bind fun p =>
      withCiphertext r (fixedWeight J t) μ (Fin.cons p.2 p.1)) = (noisyRows n J (J + 1) t r).map (transposeAndAdd μ) := by
  have same : (law fun p : (Fin J → Fin J → Square n) × (Fin J → Square n) =>
      (Fin.cons p.2 p.1 : Fin (J + 1) → Fin J → Square n)) = law fun (T : Fin J → Fin (J + 1) → Square n) i j => T j i :=
    (law_bijective ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Fin J → Square n)).bijective).trans
      (law_bijective (Equiv.piComm fun (_ : Fin J) (_ : Fin (J + 1)) => Square n).bijective).symm
  exact congrArg (·.bind (withCiphertext r (fixedWeight J t) μ)) same

/-- Adding a uniform combination of the matrices to a sparse one gives a uniform one. -/
def addCombination (p : (Fin K → Fin 1 → Square n) × (Fin 1 → Square n)) : Law ((Fin K → Square n) × Square n) :=
  law fun s : Str K => (fun k => p.1 k 0, ∑ k, s k • p.1 k 0 + p.2 0)

theorem law_only_member : (law fun (T : Fin K → Fin 1 → Square n) k => T k 0) = unif (Fin K → Square n) :=
  law_bijective (Equiv.piCongrRight fun _ : Fin K => Equiv.funUnique (Fin 1) (Square n)).bijective

theorem noisyRows_addCombination : (noisyRows n K 1 t r).bind addCombination = minRank n K r := by
  refine Law.ext' fun φ => ?_
  have shifted (T : Fin K → Square n) (z : Str K) :
      (((noise n r).iid (Fin 1)).ex fun E => (unif (Str K)).ex fun s => φ (T, ∑ k, s k • T k + (∑ k, z k • T k + E 0))) =
        (unif (Str K)).ex fun s => (noise n r).ex fun E => φ (T, ∑ k, s k • T k + E) := by
    rw [Law.ex_comm]
    refine (Law.ex_congr _ fun s => ?_).trans (ex_unif_comp (law_add_right z) _)
    simp only [Pi.add_apply, add_smul, sum_add_distrib, add_assoc]
    exact Law.ex_pi_apply (fun _ : Fin 1 => noise n r) 0 fun E => φ (T, ∑ k, s k • T k + (∑ k, z k • T k + E))
  exact ((unif (Fin K → Fin 1 → Square n)).ex_congr fun T =>
    ((fixedWeight K t).ex_congr (shifted fun k => T k 0)).trans (Law.ex_const _ _)).trans
    (ex_unif_comp law_only_member fun T => (unif (Str K)).ex fun s => (noise n r).ex fun E => φ (T, ∑ k, s k • T k + E))

theorem unif_addCombination : (unif _).bind addCombination = unif ((Fin K → Square n) × Square n) := by
  have shifted (A : Square n) : (law fun row : Fin 1 → Square n => A + row 0) = unif (Square n) :=
    (law_comp (e := fun row : Fin 1 → Square n => row 0) (law_bijective (Equiv.funUnique (Fin 1) (Square n)).bijective)
      (A + ·)).trans (law_add_left A)
  have each (s : Str K) := law_pair_unif (X := fun (T : Fin K → Fin 1 → Square n) k => T k 0)
    (Y := fun T (row : Fin 1 → Square n) => ∑ k, s k • T k 0 + row 0) law_only_member fun T => shifted (∑ k, s k • T k 0)
  rw [← Law.bind_const (unif (Str K)) (unif ((Fin K → Square n) × Square n)), ← (unif (Str K)).bind_congr each]
  unfold addCombination law Law.map
  rw [Law.bind_comm]

end

variable {D : ℕ} {α : Type} [Setting D α] {n J K t r : α → ℕ}

/-- **Theorem 10.2.** Alice's extra row looks like any other row. After that, Bob's noisy sum of columns looks uniform. -/
theorem view_alike (hn : PTime code n) (hJ : PTime code J) (ht : PTime code t) (hr : PTime code r)
    (rows : (fun a => noisyRows (n a) (J a) (J a) (t a) (r a)) ≈ₕ fun _ => unif _)
    (columns : (fun a => noisyRows (n a) (J a) (J a + 1) (t a) (r a)) ≈ₕ fun _ => unif _) (μ : F2) :
    (fun a => (scheme (n a) (r a) (fixedWeight (J a) (t a))).view fun _ => μ) ≈ₕ fun _ => unif _ := by
  have alice : (fun a => (scheme (n a) (r a) (fixedWeight (J a) (t a))).view fun _ => μ) ≈ₕ
      fun a => (noisyRows (n a) (J a) (J a + 1) (t a) (r a)).map (transposeAndAdd μ) :=
    Hybrid.use rows (fun a _ p => withCiphertext (r a) (fixedWeight (J a) (t a)) μ (Fin.cons p.2 p.1))
      (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => (withCiphertext_unif μ).symm)
  exact Hybrid.trans alice <| Hybrid.use columns (fun _ _ p => .pure (fun i j => p.1 j i, p.2 + Pi.single 0 (μ • 1)))
    (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => (law_bijective (transposeAndAdd μ).bijective).symm)

/-- **Theorem 10.3.** One member of a noisy sum is an instance of MinRank. -/
theorem minRank_alike (hn : PTime code n) (hK : PTime code K)
    (rows : (fun a => noisyRows (n a) (K a) 1 (t a) (r a)) ≈ₕ fun _ => unif _) :
    (fun a => minRank (n a) (K a) (r a)) ≈ₕ fun _ => unif _ :=
  Hybrid.use rows (fun _ _ p => addCombination p) (.of_forall fun _ _ => noisyRows_addCombination.symm)
    (.of_forall fun _ _ => unif_addCombination.symm)

end PlantedXor
