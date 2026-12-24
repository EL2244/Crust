import MinRankToLPN.Factors.Pad
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.RankNormalForm

/-!
# Uniform forms (steps (4) and (5) of Section 10.6)

The linear and the bilinear forms of a pad can be made uniform and independent of the rest. For the bilinear forms this is the rule
(Masking), since `Γ` is public. For the linear forms we apply a uniform matrix to the mode `X`. The paper takes an invertible matrix.
We start from a larger mode and take a wide one, whose rows are independent: each is a uniform common zero of the old forms, plus a
linear function of new uniform coefficients.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K X X' A S B Y R : Type} [Field K] [Algebra F2 K] [Fintype X] [Fintype X'] [Fintype R] {u f n w : ℕ}

/-- A wide uniform matrix is almost always surjective. -/
theorem pr_not_surjective (V : Type) [AddCommGroup V] [Module F2 V] :
    ((unif (X → X' → F2)).pr fun G => ¬Function.Surjective fun (T : X' → V) i => codeword T (G i)) ≤
      2 ^ card X / 2 ^ card X' := by
  classical
  rw [← pr_unif_equiv (Equiv.piComm fun (_ : X') (_ : X) => F2)]
  have rare := pr_span_ne_top_le (K := F2) (V := X → F2) (ι := X')
  rw [finrank_fintype_fun_eq_card, ZMod.card, Nat.cast_ofNat] at rare
  refine le_trans ?_ rare
  refine Law.pr_mono _ fun G not_onto top => not_onto fun y => ?_
  choose c hc using fun i : X => (Submodule.mem_span_range_iff_exists_fun F2 (v := G) (x := Pi.single i 1)).1 (by simp [top])
  refine ⟨fun i' => codeword y fun i => c i i', funext fun i => ?_⟩
  refine (codeword_codeword y _ _).symm.trans (Eq.trans (congrArg _ (funext fun k => ?_)) (codeword_single y i))
  simpa [codeword, Finset.sum_apply, Pi.single_apply, mul_comm, eq_comm, Equiv.piComm, Function.swap] using congrFun (hc k) i

/-- A linear map has a right inverse on its range. -/
theorem exists_section (L : X' → Fin u → F2) :
    ∃ d : Fin u → X' → F2, ∀ x, codeword L (codeword d (codeword L x)) = codeword L x := by
  obtain ⟨d, inverse⟩ := (Matrix.of L).exists_mul_mul_eq_self
  refine ⟨d, fun x => ?_⟩
  have := congrArg (Matrix.vecMul x) inverse
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at this
  simp only [Matrix.vecMul_eq_sum] at this
  exact this

variable [Finite K] [Finite A] [Finite S] [Finite B] [Fintype Y] {𝒟 : Tests} {ε : ℝ}

variable (K X A S B Y u f R) in
/-- There is a pad that is pseudorandom with uniform forms. -/
def HasKeyedPad (n w : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (p : Ω → Pad K X A S B Y u f R) (Υ : Ω → X → A × S × R → F2), (∀ ω, (p ω).Thin n w) ∧
    𝒟.Near ε (μ.bind fun ω => (unif _).bind fun U => law fun P => (p ω).tensor U P (Υ ω)) (unif _)

/-- Any pad gives one with uniform forms, on a smaller mode `X`. -/
theorem HasSplit.keyed (h : HasSplit K X' A S B Y R u f n w 𝒟 ε) (wide : 2 ^ card X / 2 ^ card X' ≤ ε) :
    HasKeyedPad K X A S B Y R u f n w 𝒟 (ε + ε) := by
  obtain ⟨Ω, μ, p, L, φ, α, thin, pseudorandom⟩ := h
  choose d hd using fun ω => exists_section (L ω)
  let T ω := (p ω).tensor (L ω) (φ ω) (α ω)
  let zero (ω : Ω) (x : X' → F2) := x + codeword (d ω) (codeword (L ω) x)
  have isZero ω x : codeword (L ω) (zero ω x) = 0 := by rw [codeword_add, hd, F2.module_add_self]
  let p' (ω : Ω) (G : X → X' → F2) : Pad K X A S B Y u f R :=
    ⟨fun k => codeword (T ω) (d ω k), (p ω).Γ, (p ω).right, fun i => codeword (p ω).rest (zero ω (G i))⟩
  let α' (ω : Ω) (G : X → X' → F2) (i : X) := codeword (α ω) (zero ω (G i))
  let masked (ω : Ω) (G : X → X' → F2) (P : X → Fin f → Y → F2) (i : X) := codeword (T ω) (G i) + forms (p ω).Γ (P i)
  -- The new tensor is the old one, after a matrix and a mask.
  have formula ω G U P : (p' ω G).tensor U P (α' ω G) =
      masked ω (G + fun i => codeword (d ω) ((U + fun i => codeword (L ω) (G i)) i))
        (P + fun i => codeword (φ ω) (zero ω (G i))) := by
    funext i
    have row : G i + codeword (d ω) (U i + codeword (L ω) (G i)) = codeword (d ω) (U i) + zero ω (G i) := by
      rw [codeword_add, add_left_comm]
    have old : codeword (T ω) (zero ω (G i)) = _ := (p ω).codeword_tensor _ _ _ _
    simp only [masked, Pi.add_apply]
    rw [row, codeword_add, old, isZero, codeword_zero, codeword_codeword, map_add]
    simp only [Pad.tensor, p', α']
    cancel_pairs
  -- That matrix and that mask are uniform.
  have same ω : ((unif _).bind fun G => (unif _).bind fun U => law fun P => (p' ω G).tensor U P (α' ω G)) =
      (unif _).bind fun G => law (masked ω G) := calc
    _ = (unif _).bind fun G => (unif (X → Fin u → F2)).bind fun U => law (masked ω (G + fun i => codeword (d ω) (U i))) :=
      Law.bind_congr _ fun G => Eq.trans (Law.bind_congr _ fun U => (law_congr (formula ω G U)).trans
        (law_comp (law_add_right _) _)) (unif_bind_add (fun i => codeword (L ω) (G i))
          fun U => law (masked ω (G + fun i => codeword (d ω) (U i))))
    _ = _ := (Law.bind_comm ..).trans ((Law.bind_congr _ fun U => unif_bind_add _ fun G => law (masked ω G)).trans
      (Law.bind_const ..))
  have near : 𝒟.Near (ε + ε) ((unif _).bind fun G => (unif _).bind fun P => μ.map fun ω => masked ω G P) (unif _) :=
    near_bind_of_mostly _ pseudorandom.nonneg ((pr_not_surjective (A × S × B → Y → K)).trans wide) fun G onto =>
      near_bind _ fun P => (pseudorandom.mask (Y' := fun ω => masked ω G P)
        (.mk' (fun T i => codeword T (G i)) fun _ _ => funext fun _ => codeword_add_left ..) onto
        (fun ω i => forms (p ω).Γ (P i)) (fun _ => rfl) ((AffineIn.refl _).additive (fun Γ i => forms Γ (P i)) fun _ _ => by
          ext; simp only [forms_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]) (.refl _)).near_unif
  refine ⟨_, μ.prod (unif (X → X' → F2)), fun c => p' c.1 c.2, fun c => α' c.1 c.2, fun c => ?_, near.congr ?_ rfl⟩
  · obtain ⟨N, hN, mem⟩ := thin c.1
    refine ⟨N, hN, fun i a => ?_⟩
    rw [show (p' c.1 c.2).rest i a = _ from codeword_at (p c.1).rest (zero c.1 (c.2 i)) a]
    exact N.sum_mem fun i' _ => N.smul_of_tower_mem _ (mem i' a)
  · exact ((Law.bind_congr _ fun G => Law.bind_comm ..).trans (Law.bind_comm ..)).trans (μ.bind_congr same).symm

end MinRankToLPN.Factors
