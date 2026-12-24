import PlainMinRank.Rules.Pads
import Shared.LinearAlgebra.Rank
import Shared.Algebra.Counting.RandomMatrix

/-!
# MinRank in syndrome form

The paper passes to the dual code (Lemma 13.2). Here the secret is kept beside the noise instead. Random linear functions of the
noisy codeword are random linear functions of the pair of the secret and the noise, so this reduction is affine too.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Matrix

variable {ι I : Type} [Fintype ι] [Fintype I] {𝒟 : Tests} {ε δ : ℝ} {n K r : ℕ}

/-- Coins can be fixed, and a few of their values ignored. -/
theorem Tests.Near.bind_of_rare {Ω V : Type} [AddCommGroup V] (coins : Law Ω) {μ ν : Ω → Law V} {bad : Ω → Prop} (hε : 0 ≤ ε)
    (rare : coins.pr bad ≤ δ) (h : ∀ ω, ¬bad ω → 𝒟.Near ε (μ ω) (ν ω)) : 𝒟.Near (ε + δ) (coins.bind μ) (coins.bind ν) := by
  intro D hD a ha
  have bounded (μ : Law V) : 0 ≤ (μ.ex fun x => D (a x)) ∧ (μ.ex fun x => D (a x)) ≤ 1 :=
    ⟨μ.const_le_ex fun _ => (𝒟.bounded D hD _).1, μ.ex_le_const fun _ => (𝒟.bounded D hD _).2⟩
  rw [Law.ex_bind, Law.ex_bind, ← Law.ex_sub]
  refine (coins.abs_ex_le _).trans ((coins.ex_le_add_pr hε (fun ω => ?_) fun ω good => h ω good D hD a ha).trans (by gcongr))
  exact abs_sub_le_of_nonneg_of_le (bounded _).1 (bounded _).2 (bounded _).1 (bounded _).2

/-- Uniform linear functions, with their values at a random vector. -/
def syndromes (ι : Type) [Fintype ι] (ν : Law (I → F2)) : Law (Matrix ι I F2 × (ι → F2)) :=
  ν.bind fun z => law fun H => (H, H *ᵥ z)

/-- The secret and the entries of the noise, as one vector. -/
def solution (x : Str K × Mat n r × Mat r n) : Fin K ⊕ Fin n × Fin n → F2 := Sum.elim x.1 fun p => (x.2.1 * x.2.2) p.1 p.2

/-- If MinRank is hard, then almost `n²` linear functions of its solution look uniform. -/
theorem Tests.Near.syndromes (hard : 𝒟.Near ε (minRank n n K r) (unif _)) (few : Fintype.card ι + r ≤ n * n) :
    𝒟.Near (ε + 1 / 2 ^ r) (syndromes ι (law (solution (n := n) (K := K) (r := r)))) (unif _) := by
  have rare : (unif (Matrix ι (Fin n × Fin n) F2)).pr (·.rank ≠ Fintype.card ι) ≤ 1 / 2 ^ r :=
    pr_rank_ne_card_height_le.trans <| by
      simp only [ZMod.card, Nat.cast_ofNat, Fintype.card_prod, Fintype.card_fin]
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ one_le_two few
  have blocks : (law fun x : Matrix ι (Fin n × Fin n) F2 × Matrix ι (Fin K) F2 => x.2.fromCols x.1) = unif _ :=
    law_of_surjective (.mk' _ fun _ _ => by ext _ (_ | _) <;> rfl) fun H => ⟨(H.toCols₂, H.toCols₁), H.fromCols_toCols⟩
  rw [PlainMinRank.syndromes, ← unif_prod_unif]
  simp only [law, ← blocks]
  refine (bind_of_rare _ hard.nonneg rare
    (μ := fun G => (unif (Matrix ι (Fin K) F2)).bind fun H => law fun x : Str K × Mat n r × Mat r n =>
      (H.fromCols G, H.fromCols G *ᵥ solution x))
    (ν := fun G => (unif (Matrix ι (Fin K) F2)).bind fun H => (unif (ι → F2)).map fun y => (H.fromCols G, y))
    fun G full => ?_).congr (by same_law) (by same_law)
  let φ : Mat n n →+ ι → F2 := .mk' (fun E => G *ᵥ fun p => E p.1 p.2) fun _ _ => mulVec_add G _ _
  have onto : Function.Surjective φ := fun y =>
    (rank_eq_card_height_iff_surjective.1 (not_not.1 full) y).elim fun z hz => ⟨.of fun a b => z (a, b), hz⟩
  let Φ : (Fin K → Mat n n) →+ Matrix ι (Fin K) F2 := .mk' (fun A => .of fun i k => φ (A k) i) fun _ _ => by ext; simp
  have onto' : Function.Surjective Φ := fun H =>
    ⟨fun k => (onto (Hᵀ k)).choose, by ext i k; exact congrFun (onto _).choose_spec i⟩
  rw [← law_of_surjective Φ onto', ← law_of_surjective φ onto]
  refine (hard.map fun x => ((Φ x.1).fromCols G, φ x.2)).congr ?_ (by same_law)
  unfold minRank
  same_law A s L R
  rw [solution, fromCols_mulVec_sumElim, map_add, map_codeword]
  refine Prod.ext rfl (congrArg (· + φ (L * R)) (funext fun i => ?_))
  simp [codeword, Finset.sum_apply, mulVec, dotProduct, Φ, mul_comm]

end PlainMinRank
