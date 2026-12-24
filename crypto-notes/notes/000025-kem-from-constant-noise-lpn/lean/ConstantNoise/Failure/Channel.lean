import ConstantNoise.Statements
import ConstantNoise.Failure.Biases
import ConstantNoise.Failure.Block

/-!
# From the scheme to six blocks

By the theorem on the compression we may take the noise E to be exact. When the recipient adds up the secret rows, the
sender's secrets cancel, and the decoder receives the codeword with the error pattern e_j = x_j E' + E_(n+j). Once E' is
fixed, these rows are independent, and so are the six blocks.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Parameters
variable {α : Type} {a b : ℕ}

theorem iid_split (μ : Law α) (a b : ℕ) :
    ((μ.iid (Fin (a + b))).map fun x => (front x, back x)) = (μ.iid (Fin a)).prod (μ.iid (Fin b)) := by
  have h := congrArg (Law.map · fun x : Fin a ⊕ Fin b → α => (fun i => x (.inl i), fun i => x (.inr i)))
    ((Law.pi_map_comp (fun _ : Fin (a + b) => μ) finSumFinEquiv.injective).trans (Law.pi_sumElim _))
  exact h

theorem ex_pr_comm {β : Type} (μ : Law α) (ν : Law β) (G : α → β → Prop) :
    (μ.ex fun a => ν.pr fun b => G a b) = ν.ex fun b => μ.pr fun a => G a b :=
  Law.ex_comm _ _ _

/-- The noise consists of the shared noise and of one fresh row for each secret set. -/
theorem ex_noiseMatrix (x : SecretSets) (f : (Fin L → Str 64) → ℝ) : (noiseMatrix.ex fun E => f (addSecretRows x E)) =
    sharedNoise.ex fun E => (noiseRow.iid (Fin L)).ex fun fresh => f fun j => fresh j + syndrome (x j) E :=
  congrArg (Law.ex · fun E : SharedNoise × (Fin L → Str 64) => f fun j => E.2 j + syndrome (x j) E.1) (iid_split noiseRow n L)

/-- The secrets cancel. -/
theorem addSecretRows_eq (A : Fin n → Str k) (x : SecretSets) (S : Secrets) (ℓ : InnerCode) (m : Message) (E : Body)
    (j : Fin L) (r : Fin 64) : addSecretRows x (parities (withSyndromes A x) S + codeword ℓ m + E) j r =
      addSecretRows x E j r + ℓ j r ⬝ᵥ symbols m j.divNat := by
  simp only [addSecretRows, front, back, syndrome, parities, withSyndromes, codeword, Pi.add_apply, Finset.sum_apply,
    Fin.append_left, Fin.append_right, Pi.zero_apply, add_zero, sum_add_distrib, sum_dotProduct]
  exact (by decide : ∀ s c e e' : F2, s + c + e + (s + e') = e + e' + c) _ _ _ _

/-- The part of a matrix that belongs to block `g`. -/
def partOf (f : Fin (a * b) → Fin 64 → α) (g : Fin a) : Fin b × Fin 64 → α := fun p => f (finProdFinEquiv (g, p.1)) p.2

theorem iid_map_partOf (μ : Law (Fin 64 → α)) :
    (μ.iid (Fin (a * b))).map partOf = ((μ.iid (Fin b)).map fun e (p : Fin b × Fin 64) => e p.1 p.2).iid (Fin a) := by
  have h := congrArg (Law.map · fun (x : Fin a × Fin b → Fin 64 → α) g (p : Fin b × Fin 64) => x (g, p.1) p.2)
    ((Law.pi_map_comp (fun _ : Fin (a * b) => μ) finProdFinEquiv.injective).trans (Law.pi_uncurry _))
  exact Eq.trans h (Law.pi_map (fun _ : Fin a => μ.iid (Fin b)) fun _ e (p : Fin b × Fin 64) => e p.1 p.2).symm

theorem unif_map_partOf [Finite α] [Nonempty α] :
    (unif (Fin (a * b) → Fin 64 → α)).map partOf = (unif (Fin b × Fin 64 → α)).iid (Fin a) := by
  rw [unif_fun, iid_map_partOf, ← unif_fun]
  exact congrArg (Law.iid · _) (law_bijective (Equiv.curry _ _ _).symm.bijective)

theorem sum_block (f : Fin (a * b) → ℤ) (g : Fin a) :
    ∑ j ∈ univ.filter (fun j : Fin (a * b) => j.divNat = g), f j = ∑ i, f (finProdFinEquiv (g, i)) := by
  have block (p : Fin a × Fin b) : (finProdFinEquiv p).divNat = p.1 := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)
  rw [sum_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [block, sum_ite_eq', mem_univ, ite_true]

/-- An error pattern and an inner code, cut into their six blocks. -/
def blocksOf (e : Fin L → Str 64) (ℓ : InnerCode) (g : Fin 6) : Block := (partOf e g, partOf ℓ g)

/-- If the message is not on the list, then the six blocks defeat the decoder. This event does not mention the message. -/
theorem defeats_of_notMem {e : Fin L → Str 64} {ℓ : InnerCode} {m : Message}
    (h : m ∉ decode ℓ fun j r => e j r + ℓ j r ⬝ᵥ symbols m j.divNat) : Defeats (blocksOf e ℓ) := by
  refine ⟨symbols m, fun candidate => h ?_⟩
  have block (g : Fin 6) (i : Fin P) : (finProdFinEquiv (g, i)).divNat = g :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (g, i))
  have scores (g u) : score ℓ (fun j r => e j r + ℓ j r ⬝ᵥ symbols m j.divNat) g u =
      signSum (partOf e g + encodeWith (partOf ℓ g) (symbols m g + u)) := by
    rw [score, sum_block, signSum, Fintype.sum_prod_type]
    simp only [block, Pi.add_apply, encodeWith_apply, partOf, dotProduct_add,
      (by decide : ∀ e v u : F2, e + (v + u) = 0 ↔ e + v = u)]
  simp only [decode, Set.mem_ofPred_eq, scores]
  exact candidate

/-- Given E', the blocks are independent. -/
theorem pr_blocksOf (E : SharedNoise) (G : (Fin 6 → Block) → Prop) :
    (uniformSets.ex fun x => (noiseRow.iid (Fin L)).ex fun fresh =>
      (unif InnerCode).pr fun ℓ => G (blocksOf (fun j => fresh j + syndrome (x j) E) ℓ)) =
    ((blockLaw (syndromeNoise E)).iid (Fin 6)).pr G := by
  have rows : (noisyRow (syndromeNoise E)).iid (Fin L) =
      uniformSets.bind fun x => (noiseRow.iid (Fin L)).map fun fresh j => fresh j + syndrome (x j) E := by
    rw [noisyRow, syndromeNoise, Law.map_bind, Law.iid, Law.pi_bind]
    exact Law.bind_congr _ fun x => Law.pi_map _ _
  have parts : (blockLaw (syndromeNoise E)).iid (Fin 6) =
      ((((noisyRow (syndromeNoise E)).iid (Fin L)).map partOf).prod ((unif InnerCode).map partOf)).map
        fun p g => (p.1 g, p.2 g) := by
    rw [iid_map_partOf, unif_map_partOf]
    exact Law.pi_prod _ _
  rw [parts, rows]
  simp only [Law.pr_map, Law.pr_prod, Law.ex_map, Law.ex_bind]
  rfl

/-- Replace the noise of the compression by exact noise. The bound depends on neither the matrix nor the message. -/
theorem failureProbability_le (compression : CompressionCoupling) (x : SecretSets) (A : Fin n → Str k) (m : Message) :
    failureProbability x A m ≤ 2 ^ (-131.4 : ℝ) +
      (unif InnerCode).ex fun ℓ => noiseMatrix.pr fun E => Defeats (blocksOf (addSecretRows x E) ℓ) := by
  rw [← (unif InnerCode).ex_const (2 ^ (-131.4 : ℝ)), ← Law.ex_add]
  refine Law.ex_mono _ fun ℓ => Law.ex_le_const _ fun S => ?_
  obtain ⟨coupling, ⟨output, noise⟩, differs⟩ := compression (parities (withSyndromes A x) S + codeword ℓ m)
  rw [← output, ← noise, Law.pr_map, Law.pr_map]
  refine (coupling.pr_le_add ?_).trans (add_le_add differs.le le_rfl)
  rintro ⟨⟨ω, result⟩, E⟩ fails
  refine imp_iff_not_or.1 fun ⟨y, returned, expands⟩ => defeats_of_notMem (m := m) fun candidate => fails ⟨y, returned, ?_⟩
  rwa [expands, funext₂ (addSecretRows_eq A x S ℓ m E)]

/-- The mean of f(x), in terms of six blocks that are independent given the shared noise. -/
theorem worstFailure_le (compression : CompressionCoupling) :
    uniformSets.ex worstFailure ≤
      2 ^ (-131.4 : ℝ) + sharedNoise.ex fun E => ((blockLaw (syndromeNoise E)).iid (Fin 6)).pr Defeats := by
  have worst (x : SecretSets) := ciSup_le fun p : (Fin n → Str k) × Message => failureProbability_le compression x p.1 p.2
  unfold worstFailure
  refine (uniformSets.ex_mono worst).trans_eq ?_
  simp only [← pr_blocksOf]
  rw [Law.ex_add, Law.ex_const, sharedNoise.ex_comm, add_right_inj]
  refine Law.ex_congr _ fun x => ?_
  rw [ex_pr_comm]
  exact ex_noiseMatrix x fun e => (unif InnerCode).pr fun ℓ => Defeats (blocksOf e ℓ)

/-- A bit of the error pattern is the sum of |x_j| + 1 noise bits. -/
theorem bias_addSecretRows (x : SecretSets) (j : Fin L) (r : Fin 64) :
    (noiseMatrix.ex fun E => bitSign (addSecretRows x E j r)) = (7 / 8) ^ (#(x j) + 1) := by
  have bit : (noiseRow.ex fun z => bitSign (z r)) = 7 / 8 :=
    (Law.ex_pi_apply (fun _ => bernoulliBit (1 / 16)) r bitSign).trans ex_noiseBit
  rw [ex_noiseMatrix x fun e => bitSign (e j r)]
  simp only [Pi.add_apply, bitSign_add, syndrome, Finset.sum_apply, bitSign_sum, Law.ex_mul_const, Law.ex_const_mul]
  rw [Law.ex_pi_apply (fun _ => noiseRow) j fun z => bitSign (z r), sharedNoise,
    Law.ex_pi_prod_finset (fun _ => noiseRow) (x j) fun _ z => bitSign (z r), bit, prod_const, pow_succ']

end ConstantNoise.Failure
