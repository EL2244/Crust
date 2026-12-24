import PermutedCodes.Puzzles.Classes
import PermutedCodes.HeavyNoise.ManyBlocks
import PermutedCodes.FewEntries

/-!
# What the rows look like (step 3 of Corollary 10.2)

The two forms of the puzzle differ only in the word that a sample reveals: a uniform codeword, in which the second form
replaces the hinted symbol. We treat them together, with a random hint that may be absent. For the code of all words, the
rows made from the samples are uniform. For any code they are noisy codewords, whose errors are the hinted and the
unrevealed positions.
-/

noncomputable section

namespace PermutedCodes.Puzzles

open Finset Equiv HeavyNoise

/-! ## Splitting independent draws in two -/

section Halves
variable {A : Type} {Q : ℕ}

/-- The first half of a list of draws. -/
def firstHalf (Y : Fin Q → A) : Fin (Q / 2) → A := fun t => Y ⟨t, by omega⟩

/-- The second half, without the last draw if their number is odd. -/
def secondHalf (Y : Fin Q → A) : Fin (Q / 2) → A := fun t => Y ⟨Q / 2 + t, by omega⟩

theorem map_halves (μ : Law A) (Q : ℕ) :
    (μ.iid (Fin Q)).map (fun Y => (firstHalf Y, secondHalf Y)) = (μ.iid (Fin (Q / 2))).prod (μ.iid (Fin (Q / 2))) := by
  have inj : Function.Injective (Sum.elim (firstHalf id) (secondHalf id) : _ → Fin Q) := by
    rintro (s | s) (t | t) <;> simp [firstHalf, secondHalf, Fin.ext_iff] <;> omega
  exact congrArg (·.map fun x => (x ∘ .inl, x ∘ .inr)) ((Law.pi_map_comp (fun _ => μ) inj).trans (Law.pi_sumElim _))

end Halves

/-! ## The revealed word -/

variable {K : Type} [Field K] {N w Q k : ℕ} {C : LinearCode K (Fin N)} {hint : Law (Option (Fin N))} {δ : ℝ}

/-- A codeword in which the symbol at the hinted position, if there is one, is replaced by another. -/
def altered (C : LinearCode K (Fin N)) (i₀ : Option (Fin N)) : C × K →+ (Fin N → K) where
  toFun x i := if i₀ = some i then x.2 else x.1.1 i
  map_zero' := by ext; simp
  map_add' _ _ := by ext i; by_cases h : i₀ = some i <;> simp [h]

theorem altered_apply (i₀ : Option (Fin N)) (x : C × K) :
    altered C i₀ x = fun i => if i₀ = some i then x.2 else x.1.1 i := rfl

variable [Fintype K]

/-- The law of the word that a sample reveals. -/
def words (C : LinearCode K (Fin N)) (hint : Law (Option (Fin N))) : Law (Fin N → K) :=
  hint.bind fun i₀ => law (altered C i₀)

theorem words_top : words (⊤ : LinearCode K (Fin N)) hint = unif (Fin N → K) := by
  have onto (i₀) : law (altered (⊤ : LinearCode K (Fin N)) i₀) = unif _ := law_of_surjective _ fun c =>
    ⟨(⟨c, trivial⟩, i₀.elim 0 c), funext fun i => by by_cases h : i₀ = some i <;> simp [altered_apply, h]⟩
  simp [words, onto]

theorem pairwiseUniform_words (dual : 2 < dualDistance C) : PairwiseUniform (words C hint) := by
  intro i i' ne a a'
  have onto (i₀) : (law fun x => (altered C i₀ x i, altered C i₀ x i')) = unif (K × K) := by
    refine law_of_surjective (.mk' (fun x => (altered C i₀ x i, altered C i₀ x i')) (by simp)) fun (b, b') => ?_
    obtain ⟨c, hc, agree⟩ := (lt_dualDistance_iff (d := 2)).1 dual {i, i'} card_le_two fun j => if j = i then b else b'
    have same (j) : altered C i₀ (⟨c, hc⟩, i₀.elim 0 c) j = c j := by by_cases h : i₀ = some j <;> simp [altered_apply, h]
    exact ⟨(⟨c, hc⟩, i₀.elim 0 c), by simp [same, agree, ne.symm]⟩
  have each (i₀) := pr_eq_of_unif (onto i₀) (a, a')
  simp only [Prod.mk.injEq] at each
  simp [words, pr_law, each, sq]

/-! ## The revealed positions -/

variable [NeZero N]

/-- Half of a sample, with at least `δ N / 3` draws, reveals a given position with probability at least
`1 - e ^ (-δ / 3) ≥ δ / 6`. -/
theorem le_pr_revealed (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hw : δ * N ≤ 3 * w) (i : Fin N) :
    δ / 6 ≤ ((unif (Fin N)).iid (Fin w)).pr fun I => ∃ u, I u = i := by
  have draws : δ / 3 ≤ w * (1 / N) := by rw [mul_one_div, le_div_iff₀ (mod_cast i.pos)]; linarith
  have missed := Real.one_sub_pow_le_exp_neg_mul ((unif (Fin N)).pr_le_one (· = i)) (Fintype.card (Fin w))
  rw [← Law.pr_not, ← Law.pr_iid_forall] at missed
  simp only [← not_exists, Law.pr_not, pr_unif_eq, Fintype.card_fin] at missed
  linarith [Real.exp_le_exp.2 (neg_le_neg draws),
    Real.exp_neg_le_one_sub_half (x := δ / 3) (by linarith [hδ.1]) (by linarith [hδ.2])]

/-- Two given positions are both revealed if each is revealed by its own half of the sample. -/
theorem le_pr_both_revealed (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (two : 2 ≤ w) (hw : δ * N ≤ w) (i i' : Fin N) :
    δ / 6 * (δ / 6) ≤ (unif (Fin w → Fin N)).pr fun I => (∃ u, I u = i) ∧ ∃ u, I u = i' := by
  have half := le_pr_revealed (w := w / 2) hδ (hw.trans (mod_cast (by omega : w ≤ 3 * (w / 2))))
  refine (mul_le_mul (half i) (half i') (by linarith [hδ.1]) (Law.pr_nonneg ..)).trans ?_
  rw [← Law.pr_prod_and, ← map_halves, unif_fun, Law.pr_map]
  exact Law.pr_mono _ fun _ ⟨⟨_, h⟩, _, h'⟩ => ⟨⟨_, h⟩, _, h'⟩

/-! ## The rows -/

/-- The law of the row made from a sample of `ν`, with its gaps filled uniformly. -/
def rows (S : Classes K N) [DecidableEq K] (ν : Law (Fin w → Fin N × K)) : Law (Fin N → K) :=
  ν.bind fun s => ((unif K).iid (Fin N)).map (toRow S s)

variable [DecidableEq K]

/-- **A uniform word gives a uniform row.** -/
theorem rows_unif (π : Perm (Fin N × K)) :
    rows (trueClasses π) ((unif (Fin N → K)).bind (reveal π w)) = unif (Fin N → K) := by
  obtain ⟨σ, ρ, key⟩ := exists_key (w := w) π
  have each (I : Fin w → Fin N) : ((unif (Fin N → K)).bind fun c =>
      ((unif K).iid (Fin N)).map (toRow (trueClasses π) fun u => π (I u, c (I u)))) = unif _ := by
    have disguised : (law fun (c : Fin N → K) i => ρ i (c (σ i))) = Law.pi fun _ => unif K :=
      (law_bijective ((σ.symm.arrowCongr (.refl K)).trans (piCongrRight ρ)).bijective).trans (unif_fun ..)
    refine Eq.trans ?_ ((Law.pi_resample (fun _ => unif K) fun i => ¬ ∃ u, I u = σ i).trans (unif_fun ..).symm)
    conv_rhs => arg 1; rw [← disguised]
    simp only [law_bind, ite_not, fun c => funext (key c I)]
  refine (Law.bind_comm (unif (Fin N → K)) (unif (Fin w → Fin N)) fun c I =>
    ((unif K).iid (Fin N)).map (toRow (trueClasses π) fun u => π (I u, c (I u)))).trans ?_
  simp only [each, Law.bind_const]

/-- **A codeword gives a noisy codeword.** Two given positions are revealed and not hinted with probability at least
`δ ^ 2 / 72`. -/
theorem isNoisyWord_rows (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hk : 72 / δ ^ 2 ≤ k) (hN : 4 ≤ N) (two : 2 ≤ w) (hw : δ * N ≤ w)
    (spread : ∀ i, hint.pr (· = some i) ≤ 1 / N) (π : Perm (Fin N × K)) :
    IsNoisyWord k (1 / k) C (rows (trueClasses π) ((words C hint).bind (reveal π w))) := by
  obtain ⟨σ, ρ, key⟩ := exists_key (w := w) π
  -- The coins are the hint, the word, the revealed positions and the filling.
  let Coins := Option (Fin N) × (C × K) × (Fin w → Fin N) × (Fin N → K)
  let ν : Law Coins := hint.prod ((unif _).prod ((unif _).prod ((unif K).iid _)))
  let U (ω : Coins) : Finset (Fin N) := {i | ¬ (ω.1 ≠ some (σ i) ∧ ∃ u, ω.2.2.1 u = σ i)}
  have both (i i') : 1 / k ≤ ν.pr fun ω => i ∉ U ω ∧ i' ∉ U ω := by
    have unhinted : 1 / 2 ≤ hint.pr fun o => ¬ (o = some (σ i) ∨ o = some (σ i')) := by
      have : (1 / N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast hN)
      rw [Law.pr_not]
      linarith [hint.pr_or_le (· = some (σ i)) (· = some (σ i')), spread (σ i), spread (σ i')]
    have := hδ.1
    calc (1 / k : ℝ) ≤ 1 / (72 / δ ^ 2) := one_div_le_one_div_of_le (by positivity) hk
      _ = 1 / 2 * (δ / 6 * (δ / 6)) := by rw [one_div_div]; ring
      _ ≤ _ := mul_le_mul unhinted (le_pr_both_revealed hδ two hw (σ i) (σ i')) (by positivity) (Law.pr_nonneg ..)
      _ = _ := by
        have marginal : hint.prod (unif (Fin w → Fin N)) = ν.map fun ω => (ω.1, ω.2.2.1) :=
          Law.ext' fun φ => by simp [ν, Coins, Law.ex_prod]
        rw [← Law.pr_prod_and, marginal, Law.pr_map]
        exact Law.pr_congr _ fun ω => by simp only [U, mem_filter, mem_univ, true_and, not_not]; tauto
  refine ⟨σ, ρ, Coins, ν, fun ω => toRow (trueClasses π) (fun u => π (ω.2.2.1 u, altered C ω.1 ω.2.1 (ω.2.2.1 u))) ω.2.2.2,
    U, rfl, fun ω => ⟨ω.2.1.1, ω.2.1.1.2, fun i hi => ?_⟩, fun i => by simpa only [and_self] using both i i,
    fun i i' => (div_le_div_of_nonneg_right (Law.pr_le_one ..) k.cast_nonneg).trans (both i i')⟩
  simp only [U, mem_filter, mem_univ, true_and, not_not] at hi
  exact (congrFun (key ..) i).trans (by simp [altered_apply, hi.1, hi.2])

end PermutedCodes.Puzzles
