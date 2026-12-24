import DecodingToLWE.Preliminaries.Problems
import DecodingToLWE.Preliminaries.Reductions.SeveralProblems

/-! # Making a matrix uniform: the hybrids (Lemma 7.8)

Suppose that a noisy codeword `f + Θ g` looks uniform. Take a subset sum whose columns are secrets `g`. Represent each of them
by a noisy codeword with that secret, and add a uniform shift to each list. A sum of one column from each list is then known up
to the errors `f`. So a subset sum in the small group `K` of secrets has become a subset sum with errors in the large group `G`.

The four hybrids of the paper appear here as the images of three maps.

| | real case | uniform case |
|-|-|-|
| `plant`, on noisy codewords | H₁ | H₀, the real case of the conclusion |
| `fromSubsetSum`, on the subset sum | H₁ | H₂ |
| `blank`, on noisy codewords | H₂ | H₃, the uniform case of the conclusion |

Everything may depend on side information `x` from `𝒞`. -/

noncomputable section
namespace DecodingToLWE
open Classical

/-! ## The three problems -/

section
variable {C G K I J : Type} [AddCommGroup G] [Finite G] [AddCommGroup K] [Finite K] [Fintype I] [Fintype J]
  (𝒞 : Law C) (Θ : C → K →+ G)

/-- Given `x`, tell a noisy codeword `f + Θ k` from a uniform vector. The errors `f` come from `φ x`. -/
def noisyCodeword (φ : C → Law G) : Decision (C × G) where
  real := do let x ← 𝒞; let f ← φ x; let k ← unif K; pure (x, f + Θ x k)
  random := do let x ← 𝒞; let y ← unif G; pure (x, y)

/-- Given `x` and uniform lists `a`, tell a target from `lab x a` from a uniform vector. -/
def givenColumns (lab : C → (I × J → G) → Law G) : Decision (C × (I × J → G) × G) where
  real := do let x ← 𝒞; let a ← unif (I × J → G); let y ← lab x a; pure (x, a, y)
  random := do let x ← 𝒞; let a ← unif (I × J → G); let y ← unif G; pure (x, a, y)

variable (K I J) in
/-- Sparse subset sum in the group of secrets, beside the side information. -/
def plainSum [Nonempty J] := givenColumns 𝒞 fun _ (g : I × J → K) => (fun s => ∑ i, g (i, s i)) <$> unif (I → J)

/-- The conclusion: sparse subset sum in `G`, with one copy of the errors for each list. -/
def noisySum (J : Type) [Fintype J] [Nonempty J] (φ : I → C → Law G) := givenColumns 𝒞 fun x (a : I × J → G) => do
  let s ← unif (I → J)
  let f ← pi fun i => φ i x
  pure (∑ i, (a (i, s i) + f i))

end

/-! ## The three maps -/

namespace ColumnHybrids
variable {C G K I J : Type} [AddCommGroup G] [Finite G] [AddCommGroup K] [Finite K] [Fintype I] [Fintype J] [Nonempty J]
  (𝒞 : Law C) (Θ : C → K →+ G) (φ : I → C → Law G)

/-- A noisy codeword with the errors of list `i`. -/
def codeword (i : I) (x : C) : Law G := do let f ← φ i x; let k ← unif K; pure (f + Θ x k)

/-- The last step of all three maps. Subtract each column from the uniform shift `σ i` of its list, and let the target be the
sum of the shifts plus a codeword. -/
def shiftLists (v : C × (I × J → G) × K) : Law (C × (I × J → G) × G) := do
  let σ ← unif (I → G)
  pure (v.1, (fun p => σ p.1 - v.2.1 p), ∑ i, σ i + Θ v.1 v.2.2)

/-- Draw a solution, and replace the columns that it selects by noisy codewords whose secrets are known. -/
def plant (v : C × (I × J → G)) : Law (C × (I × J → G) × G) := do
  let s ← unif (I → J)
  let w ← pi fun i => joint (φ i v.1) fun _ => unif K
  shiftLists Θ (v.1, (fun p => if p.2 = s p.1 then (w p.1).1 - Θ v.1 (w p.1).2 else v.2 p), ∑ i, (w i).2)

/-- Represent every column of a subset sum by a noisy codeword with that secret. -/
def fromSubsetSum (v : C × (I × J → K) × K) : Law (C × (I × J → G) × G) := do
  let f ← pi fun p : I × J => φ p.1 v.1
  shiftLists Θ (v.1, (fun p => f p - Θ v.1 (v.2.1 p)), v.2.2)

/-- Keep all columns, and use a uniform secret for the target. -/
def blank (v : C × (I × J → G)) : Law (C × (I × J → G) × G) := do
  let z ← unif K
  shiftLists Θ (v.1, v.2, z)

theorem ex_pi_joint {T α : Type} [Fintype T] (μ : T → Law α) (F : (T → α × K) → ℝ) :
    (pi fun i => joint (μ i) fun _ => unif K).ex F = (pi μ).ex fun f => (unif (T → K)).ex fun g => F fun i => (f i, g i) := by
  unfold joint
  rw [pi_bind, ex_bind]
  refine ex_congr fun f => ?_
  rw [pi_bind, ex_bind, pi_unif]
  exact ex_congr fun g => by rw [pi_pure, ex_pure]

/-- The secret is uniform, so it may as well be subtracted. -/
theorem ex_codewords (x : C) (F : (I × J → G) → ℝ) :
    (pi fun p : I × J => codeword Θ φ p.1 x).ex F =
      (pi fun p : I × J => joint (φ p.1 x) fun _ => unif K).ex fun w => F fun p => (w p).1 - Θ x (w p).2 := by
  have negated (i) : codeword Θ φ i x = (fun w : G × K => w.1 - Θ x w.2) <$> joint (φ i x) fun _ => unif K := ext_ex fun T => by
    simp only [codeword, joint, ex_bind, ex_map, ex_pure]
    refine ex_congr fun f => Eq.trans (ex_congr fun k => ?_) (ex_unif_equiv (Equiv.neg K) _)
    rw [Equiv.neg_apply, map_neg, sub_neg_eq_add]
  simp only [negated]
  rw [pi_map (fun p : I × J => joint (φ p.1 x) fun _ => unif K) fun _ w => w.1 - Θ x w.2, ex_map]

/-- The shifts make the selected columns uniform, whatever their values `u`. So these columns are independent of the errors
that they contribute to the target. -/
theorem ex_shifted (b : I → J) (u : I → G) (F : (I × J → G) → ℝ) :
    ((unif (I × J → G)).ex fun y => (unif (I → G)).ex fun σ => F fun p => σ p.1 - if p.2 = b p.1 then u p.1 else y p)
      = (unif _).ex F := by
  have := ex_unif_onto (fun (v : (I × J → G) × (I → G)) (p : I × J) => v.2 p.1 - if p.2 = b p.1 then 0 else v.1 p)
    (fun v w => funext fun p => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split <;> abel)
    (fun a => ⟨(fun p => a (p.1, b p.1) - a p, fun i => a (i, b i)), funext fun p => by
      dsimp only; split
      · next h => rw [← h, sub_zero]
      · abel⟩)
    fun a => F (a + fun p => if p.2 = b p.1 then - u p.1 else 0)
  rw [ex_unif_add _ F, ex_unif_pair] at this
  refine Eq.trans (ex_congr fun y => ex_congr fun σ => congrArg F (funext fun p => ?_)) this
  simp only [Pi.add_apply]; split <;> abel

/-! ## The four hybrids -/

/-- H₀ is the real case of the conclusion. -/
theorem plant_uniform : (joint 𝒞 fun _ => pi fun _ : I × J => unif G) >>= plant Θ φ = (noisySum 𝒞 J φ).real := by
  refine ext_ex fun T => ?_
  rw [pi_unif, joint]
  simp only [noisySum, givenColumns, plant, shiftLists, ex_bind, ex_pure, ex_pi_joint]
  refine ex_congr fun x => ?_
  rw [ex_comm, ex_comm (unif (I × J → G))]
  refine ex_congr fun s => ?_
  rw [ex_comm, ex_comm (unif (I × J → G))]
  refine ex_congr fun f => ?_
  rw [ex_comm]
  refine Eq.trans (ex_congr fun g => ?_) (ex_const _ _)
  refine Eq.trans (ex_congr fun y => ex_congr fun σ => ?_) (ex_shifted s (fun i => f i - Θ x (g i)) _)
  refine congrArg (fun z => T (x, _, z)) ?_
  simp only [ite_true, map_add, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- H₁: all columns are noisy codewords, and the target comes from the sum of the selected secrets. -/
theorem fromSubsetSum_real :
    (plainSum K I J 𝒞).real >>= fromSubsetSum Θ φ =
      (joint 𝒞 fun x => pi fun p : I × J => codeword Θ φ p.1 x) >>= plant Θ φ := by
  refine (ext_ex fun T => ?_).symm
  rw [joint]
  simp only [plainSum, givenColumns, plant, fromSubsetSum, ex_bind, ex_pure, ex_map, ex_codewords]
  refine ex_congr fun x => ?_
  rw [ex_comm, ex_comm (unif (I × J → K))]
  refine ex_congr fun s => ?_
  rw [ex_comm, ex_comm (unif (I × J → K))]
  have := ex_merge (P := fun p : I × J => p.2 = s p.1) (r := Prod.fst) (fun p q a b h => Prod.ext h (by rw [a, b, h]))
    (fun i => joint (φ i x) fun _ => unif K) (fun p => joint (φ p.1 x) fun _ => unif K)
    fun w => (shiftLists Θ (x, (fun p => (w p).1 - Θ x (w p).2), ∑ i, (w (i, s i)).2)).ex T
  simp only [ite_self, ite_true] at this
  refine Eq.trans (ex_congr fun w => ex_congr fun y => ?_) (this.trans (ex_pi_joint _ _))
  refine congrArg (fun a => (shiftLists Θ (x, a, _)).ex T) (funext fun p => ?_)
  split <;> rfl

/-- H₂: all columns are noisy codewords, and the target comes from a uniform secret. -/
theorem fromSubsetSum_random :
    (plainSum K I J 𝒞).random >>= fromSubsetSum Θ φ =
      (joint 𝒞 fun x => pi fun p : I × J => codeword Θ φ p.1 x) >>= blank Θ := by
  refine (ext_ex fun T => ?_).symm
  rw [joint]
  simp only [plainSum, givenColumns, blank, fromSubsetSum, ex_bind, ex_pure, ex_codewords, ex_pi_joint]
  refine ex_congr fun x => ?_
  rw [ex_comm]
  exact ex_congr fun g => ex_comm _ _ _

/-- H₃ is uniform, because uniform columns hide the shifts, and the shifts hide the target. -/
theorem blank_uniform [Nonempty I] :
    (joint 𝒞 fun _ => pi fun _ : I × J => unif G) >>= blank Θ = (noisySum 𝒞 J φ).random := by
  refine ext_ex fun T => ?_
  rw [pi_unif, joint]
  simp only [noisySum, givenColumns, blank, shiftLists, ex_bind, ex_pure]
  refine ex_congr fun x => ?_
  rw [ex_comm]
  refine Eq.trans (ex_congr fun z => ?_) (ex_const _ _)
  have := ex_unif_onto (fun v : (I × J → G) × (I → G) => ((fun p : I × J => v.2 p.1 - v.1 p), ∑ i, v.2 i))
    (fun v w => Prod.ext (funext fun p => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel) Finset.sum_add_distrib)
    (fun a => let σ : I → G := Pi.single (Classical.arbitrary I) a.2
      ⟨(fun p => σ p.1 - a.1 p, σ), Prod.ext (funext fun p => sub_sub_cancel _ _) (by simp [σ])⟩)
    fun a => T (x, a.1, a.2 + Θ x z)
  rw [ex_unif_pair, ex_unif_pair] at this
  exact this.trans (ex_congr fun a => ex_unif_add (Θ x z) fun y => T (x, a, y))

theorem noisyCodeword_eq (i : I) : noisyCodeword 𝒞 Θ (φ i) = ⟨joint 𝒞 (codeword Θ φ i), joint 𝒞 fun _ => unif G⟩ := by
  simp only [noisyCodeword, joint, codeword, bind_assoc, pure_bind]

end ColumnHybrids
end DecodingToLWE
