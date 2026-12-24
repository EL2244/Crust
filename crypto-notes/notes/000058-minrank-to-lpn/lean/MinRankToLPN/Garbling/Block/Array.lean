import MinRankToLPN.Garbling.Block.Duals
import MinRankToLPN.Garbling.Block.Contraction

/-!
# From a tensor to an array of pads

Suppose that a pseudorandom tensor turns into noise when it is contracted with vectors from large hidden subspaces. We make it into
an array of noisy codewords that are pseudorandom together with their public vectors (Step 4 of Proposition 11.5).

The noisy codewords `R j` are simply uniform. Each is added to the tensor along a fixed product of linear forms, and the result is
the list of public vectors. The subspaces very likely contain vectors on which these forms pick out any one `R j`.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity PlainMinRank Module

variable {k I J V Ω : Type} [Field k] [Algebra F2 k] [Fintype I] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module k V] {g : ℕ}

/-- The array of contractions of `T`, given a list of vectors for each mode. -/
def contractions (y₀ : J → I → k) (y : Fin g → J → I → F2) (T : (Fin (g + 1) → I) → V) (j : Fin (g + 1) → J) : V :=
  contract (secret (y₀ (j 0)) fun u => y u (j u.succ)) T

/-- The tensor that carries `R j` along the product of the forms with the indices `j`. -/
def plant (t₀ : J → I → k) (t : Fin g → J → I → F2) (R : (Fin (g + 1) → J) → V) (i : Fin (g + 1) → I) : V :=
  ∑ j : Fin (g + 1) → J, (∏ u, secret (t₀ (j 0)) (fun u => t u (j u.succ)) u (i u)) • R j

/-- Vectors that are dual to the forms read each `R j` back. -/
theorem contractions_plant {t₀ y₀ : J → I → k} {t y : Fin g → J → I → F2}
    (dual₀ : ∀ j j', t₀ j' ⬝ᵥ y₀ j = if j' = j then 1 else 0) (dual : ∀ u j j', t u j' ⬝ᵥ y u j = if j' = j then 1 else 0)
    (R : (Fin (g + 1) → J) → V) (j : Fin (g + 1) → J) : contractions y₀ y (plant t₀ t R) j = R j := by
  have picks (j' : Fin (g + 1) → J) : (contract (secret (y₀ (j 0)) fun u => y u (j u.succ))
      fun i => ∏ u, secret (t₀ (j' 0)) (fun u => t u (j' u.succ)) u (i u)) = if j' = j then 1 else 0 := by
    have split : (if j' = j then 1 else 0 : k) = ∏ u, if j' u = j u then 1 else 0 := by
      simp only [Fintype.prod_boole, ← funext_iff]
    rw [contract_prod, split]
    refine Finset.prod_congr rfl fun u _ => Fin.cases ?_ (fun u => ?_) u
    · simpa only [secret_zero, dotProduct, smul_eq_mul, mul_comm] using dual₀ (j 0) (j' 0)
    · simpa only [secret_succ, dotProduct, smul_eq_mul, map_sum, map_mul, apply_ite (algebraMap F2 k), map_one, map_zero, mul_comm]
        using congrArg (algebraMap F2 k) (dual u (j u.succ) (j' u.succ))
  simp only [contract, smul_eq_mul] at picks
  simp only [contractions, contract, plant, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, picks]
  simp

variable [Fintype k] [Module F2 V] [Finite V] {𝒟 : Tests} {ε : ℝ} {n size : ℕ}

/-- If all arrays of contractions with vectors from the hidden subspaces lie in the set `noise`, then there is an array of pads with
such noise. -/
theorem exists_array (μ : Law Ω) (T : Ω → (Fin (g + 1) → I) → V) (near : 𝒟.Near ε (μ.map T) (unif _))
    (noise : Set ((Fin (g + 1) → J) → V)) (zero : 0 ∈ noise) (card : Fintype.card I ^ (g + 1) = size)
    (hidden : ∀ ω ∈ μ.support, ∃ (W₀ : Submodule k (I → k)) (W : Fin g → Submodule F2 (I → F2)),
      Fintype.card J + n ≤ finrank k W₀ ∧ (∀ u, Fintype.card J + n ≤ finrank F2 (W u)) ∧
      ∀ y₀ y, (∀ j, y₀ j ∈ W₀) → (∀ u j, y u j ∈ W u) → contractions y₀ y (T ω) ∈ noise) :
    ∃ ν : Law ((Fin size → V) × ((Fin (g + 1) → J) → V)), 𝒟.Near ((g + 1) * (1 / 2 ^ n) + ε) ν (unif _) ∧
      ∀ p ∈ ν.support, ∃ E ∈ noise, ∀ j, p.2 j + E j ∈ Submodule.span k (Set.range p.1) := by
  classical
  choose! W₀ W large₀ large contracts using hidden
  obtain ⟨t₀, fails₀⟩ := exists_takeAllValues J μ W₀ large₀
  choose t fails using fun u => exists_takeAllValues J μ (W · u) fun ω h => large ω h u
  let e : Fin size ≃ (Fin (g + 1) → I) := Fintype.equivOfCardEq (by simp [← card])
  let pads (R : (Fin (g + 1) → J) → V) (T : (Fin (g + 1) → I) → V) := (fun i => T (e i) + plant t₀ t R (e i), R)
  let Good (p : (Fin size → V) × ((Fin (g + 1) → J) → V)) := ∃ E ∈ noise, ∀ j, p.2 j + E j ∈ Submodule.span k (Set.range p.1)
  let ν := (unif _).bind fun R => (μ.map T).map (pads R)
  have pseudorandom : 𝒟.Near ε ν (unif _) := by
    refine (near.process (unif _) pads fun R => ?_).congr rfl (Eq.trans ?_ (law_prod' fun p => p).symm)
    · exact .pair (.pi fun i => ((AffineIn.refl _).additive (fun T : (Fin (g + 1) → I) → V => T (e i)) fun _ _ => rfl).add
        (.const _)) (.const R)
    · exact Law.bind_congr _ fun R => law_comp ((law_comp (law_add_right (plant t₀ t R)) fun T i => T (e i)).trans
        (law_restrict e.injective)) fun Θ => (Θ, R)
  have good (R) {ω} (h : ω ∈ μ.support) (all₀ : TakeAllValues t₀ (W₀ ω)) (all : ∀ u, TakeAllValues (t u) (W ω u)) :
      Good (pads R (T ω)) := by
    choose y₀ mem₀ dual₀ using fun j : J => all₀ fun j' => if j' = j then 1 else 0
    choose y mem dual using fun u (j : J) => all u fun j' => if j' = j then 1 else 0
    refine ⟨_, contracts ω h y₀ y mem₀ mem, fun j => ?_⟩
    have : R j + contractions y₀ y (T ω) j = contractions y₀ y (fun i => T ω i + plant t₀ t R i) j := by
      rw [add_comm, ← contractions_plant dual₀ dual R j]
      exact (contract_add ..).symm
    rw [show (pads R (T ω)).2 = R from rfl, this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.symm i, by simp [pads]⟩)
  have rare : (ν.pr fun p => ¬Good p) ≤ (g + 1) * (1 / 2 ^ n) := by
    refine Law.ex_le_const (unif _) fun R => ?_
    calc (μ.pr fun ω => ¬Good (pads R (T ω)))
        ≤ μ.pr fun ω => ¬TakeAllValues t₀ (W₀ ω) ∨ ∃ u, ¬TakeAllValues (t u) (W ω u) :=
          μ.pr_mono_support fun ω h bad => by
            by_contra all
            simp only [not_or, not_exists, not_not] at all
            exact bad (good R h all.1 all.2)
      _ ≤ _ := (μ.pr_or_le _ _).trans (add_le_add fails₀ (μ.pr_exists_le_card_mul_const fails))
      _ = _ := by rw [Fintype.card_fin]; ring
  -- On the rare event, all the vectors are set to zero.
  refine ⟨ν.map fun p => if Good p then p else 0, .trans (.of_agree (Y := fun p => p) ?_) pseudorandom, fun p hp => ?_⟩
  · exact (ν.pr_mono fun p ne good => ne (ite_eq_left good)).trans rare
  · obtain ⟨p, -, rfl⟩ := Law.mem_support_map.1 hp
    split_ifs with h
    exacts [h, ⟨0, zero, fun j => by simp⟩]

end MinRankToLPN.Pads
