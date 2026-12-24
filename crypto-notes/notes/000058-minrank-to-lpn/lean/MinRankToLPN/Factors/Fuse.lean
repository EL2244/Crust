import MinRankToLPN.Factors.Noise
import MinRankToLPN.Factors.Digits

/-!
# From bits to the field (Lemma 9.1 and Section 10.5)

The map Φ of the paper sums the index `j` of a binary tensor against the powers `ϑ ^ j` of a generator of the field. We follow each kind of
cut through it. The interesting one falls inside `j`. Then `ϑ ^ j` is a product of two powers, one for each side of the cut, so the term
still has low rank, and it is thin along `Y`.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K X X₁ A S B Y Y₁ H : Type} [Field K] [Algebra F2 K] {W r : ℕ}

/-- The first `W` powers of some element span the field. -/
theorem exists_powers_span [Finite K] (h : finrank F2 K ≤ W) : ∃ ϑ : K, ∀ x, x ∈ code fun j : Fin W => ϑ ^ (j : ℕ) := by
  let b := Field.powerBasisOfFiniteOfSeparable F2 K
  refine ⟨b.gen, fun x => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_) (b.basis.mem_span x)⟩
  rw [b.basis_eq_pow]
  exact self_mem_code (fun j : Fin W => b.gen ^ (j : ℕ)) (Fin.castLE (b.finrank ▸ h) j)

variable (ϑ : K) (x : X → H × X₁) (y : Y → H × Y₁)

/-- Φ. Each of the two modes is divided between an end of the line and its middle. -/
def fuse : (X₁ × A × S × Fin W × B × Y₁ → Matrix H H F2) →+ (X → A × S × B → Y → K) :=
  .mk' (fun E i c k => ∑ j, E ((x i).2, c.1, c.2.1, j, c.2.2, (y k).2) (x i).1 (y k).1 • ϑ ^ (j : ℕ)) fun _ _ => by
    ext; simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem fuse_apply (E : X₁ × A × S × Fin W × B × Y₁ → Matrix H H F2) (i c k) :
    fuse ϑ x y E i c k = ∑ j, E ((x i).2, c.1, c.2.1, j, c.2.2, (y k).2) (x i).1 (y k).1 • ϑ ^ (j : ℕ) := rfl

theorem fuse_surjective (spans : ∀ x, x ∈ code fun j : Fin W => ϑ ^ (j : ℕ)) (hx : x.Injective) (hy : y.Injective) :
    Function.Surjective (fuse (A := A) (S := S) (B := B) (W := W) ϑ x y) := by
  choose bits sum using fun x => mem_code.1 (spans x)
  let place (p : X × (A × S × B) × Y × Fin W) :=
    (((x p.1).2, p.2.1.1, p.2.1.2.1, p.2.2.2, p.2.1.2.2, (y p.2.2.1).2), (x p.1).1, (y p.2.2.1).1)
  have injective : place.Injective := by
    rintro ⟨i, ⟨a, ℓ, b⟩, k, j⟩ ⟨i', ⟨a', ℓ', b'⟩, k', j'⟩ h
    simp only [place, Prod.mk.injEq] at h
    obtain ⟨⟨x₂, rfl, rfl, rfl, rfl, y₂⟩, x₁, y₁⟩ := h
    rw [hx (Prod.ext x₁ x₂), hy (Prod.ext y₁ y₂)]
  intro T
  let coordinate (p : X × (A × S × B) × Y × Fin W) := bits (T p.1 p.2.1 p.2.2.1) p.2.2.2
  refine ⟨fun m a b => Function.extend place coordinate 0 (m, a, b), ?_⟩
  funext i c k
  have same (j : Fin W) : Function.extend place coordinate 0 (place (i, c, k, j)) = bits (T i c k) j := injective.extend_apply ..
  exact (congrArg (codeword fun j : Fin W => ϑ ^ (j : ℕ)) (funext same)).trans (sum (T i c k))

variable [Fintype X₁] [Fintype A] [Fintype B] [Fintype Y] [Fintype Y₁]

/-- A cut in `X` or in the first column index gives linear forms, a cut in the slice index gives products, and a later cut gives a thin term. -/
theorem IsCut.isNoise {E : X₁ × A × S × Fin W × B × Y₁ → Matrix H H F2} (cut : IsCut r E) :
    IsNoise ((card X₁ + card A) * r) r (card Y₁ * r) (card B * r) (fuse ϑ x y E) := by
  classical
  cases cut with
  | first L R h =>
    let v (k : X₁ × Fin r) (c : A × S × B) (i : Y) := ∑ j, R (k.1, c.1, c.2.1, j, c.2.2, (y i).2) k.2 (y i).1 • ϑ ^ (j : ℕ)
    refine .of_left v (by simp [add_mul]) fun i => code_le (fun ι => self_mem_code v ((x i).2, ι)) ⟨L (x i).2 (x i).1, ?_⟩
    funext c k
    simp only [codeword, v, fuse_apply, h, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, Finset.sum_smul,
      mul_smul]
    exact Finset.sum_comm
  | column L R h =>
    refine .of_left (fun (k : A × Fin r) c i => if c.1 = k.1 then ∑ j, R (c.1, c.2.1, j, c.2.2, (y i).2) k.2 (y i).1 • ϑ ^ (j : ℕ)
      else 0) (by simp [add_mul]) fun i => ⟨fun k => L (x i).2 k.1 (x i).1 k.2, ?_⟩
    funext c k
    simp only [codeword, fuse_apply, h, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type_right, smul_ite,
      smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  | slice L R h =>
    refine .of_products (fun ℓ ι b i => ∑ j, R (ℓ, j, b, (y i).2) ι (y i).1 • ϑ ^ (j : ℕ)) fun i a ℓ => ⟨L (x i).2 a ℓ (x i).1, ?_⟩
    funext b k
    simp only [codeword, fuse_apply, h, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, Finset.sum_smul,
      mul_smul]
    exact Finset.sum_comm
  | field s s' L R size h =>
    subst size
    let v (k : B × Fin r) (i : Y) := ∑ j : Fin s', R j k.1 (y i).2 k.2 (y i).1 • ϑ ^ (s * j)
    refine .of_thin ((IsThin.of_finrank (finrank_range_le_card (R := K) v)).mono (Nat.zero_le _) (by simp)) fun i c => ?_
    suffices fuse ϑ x y E i c = ∑ ι, (∑ j : Fin s, L (x i).2 c.1 c.2.1 j c.2.2 (x i).1 ι • ϑ ^ (j : ℕ)) • v (c.2.2, ι) from
      this ▸ Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    funext k
    rw [fuse_apply, ← finProdFinEquiv.sum_comp]
    simp only [h, v, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul (R := F2)]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun ι _ => ?_)
    rw [Fintype.sum_prod_type_right, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [show ((finProdFinEquiv (j', j) : Fin (s' * s)) : ℕ) = j + s * j' from rfl, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ j.pos, Nat.mod_eq_of_lt j.2, Nat.div_eq_of_lt j.2, zero_add, pow_add, smul_mul_smul_comm]
  | last L R h =>
    let U (i : Y) (k : Y₁ × Fin r) := if (y i).2 = k.1 then R k.1 k.2 (y i).1 else 0
    obtain ⟨V, hV, zeros⟩ := exists_zeros U
    refine .of_thin ((IsThin.of_codimLE hV).mono (by simp) (Nat.zero_le _)) fun i c => ?_
    convert forms_mem_vanishingOn (fun (k : Y₁ × Fin r) (c : A × S × B) =>
      ∑ j, L ((x i).2, c.1, c.2.1, j, c.2.2, k.1) (x i).1 k.2 • ϑ ^ (j : ℕ)) (P := fun k i => U i k) (V := V)
      (fun z hz k => by rw [← codeword_eq_dotProduct, ← codeword_at, zeros z hz]; rfl) c using 1
    funext k
    simp only [forms_apply, U, fuse_apply, h, Matrix.mul_apply, Fintype.sum_prod_type_right, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_smul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun ι _ => by simp only [Finset.smul_sum, smul_smul, mul_comm])

end MinRankToLPN.Factors
