import SearchToDecision.Labels.Solver

/-!
# An algorithm of exponential size (Lemma 7.1)

If the advantage is exponentially small, the solver may ignore the distinguisher. The paper has a direct algorithm for this
case. We reuse the linear algebra of Lemma 8.1(a): color the columns of the first code with a constant number of colors, and
guess the colors of the columns of the second.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

/-- In some coloring, few pairs have the same color. -/
theorem exists_even_coloring (ι τ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype τ] [Nonempty τ] :
    ∃ color : ι → τ, ℙ[x : ι × ι, color x.1 = color x.2] ≤ 1 / card τ + 1 / card ι := by
  obtain ⟨color, average⟩ := (unif (ι → τ)).exists_le_ex fun color => ℙ[x : ι × ι, color x.1 = color x.2]
  have distinct (x : ι × ι) (ne : ¬x.2 = x.1) : ℙ[color : ι → τ, color x.1 = color x.2] ≤ 1 / card τ := by
    rw [unif_fun, Law.pr_pi_update _ x.1]
    simp only [Function.update_self, Function.update_of_ne ne, pr_unif_eq, Law.ex_const, le_refl]
  refine ⟨color, average.trans ?_⟩
  calc 𝔼 color : ι → τ, ℙ[x : ι × ι, color x.1 = color x.2]
      = 𝔼 x : ι × ι, ℙ[color : ι → τ, color x.1 = color x.2] := Law.ex_comm ..
    _ ≤ 1 / card τ + ℙ[x : ι × ι, x.2 = x.1] := Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) distinct
    _ = 1 / card τ + 1 / card ι := by simp only [pr_unif_prod, pr_unif_eq, Law.ex_const]

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- **Lemma 7.1.** Without any help, a circuit finds the permutation with probability `2^(-O(N))`. -/
theorem finds_by_guessing :
    ∃ c : ℕ, ∀ᶠ X in large F A, X.Finds X.Row X.Col (X.N ^ c) (1 / 2 ^ (c * X.N)) (1 / 8) := by
  obtain ⟨δ, pos, finds⟩ := finds_of_shortlists F A
  obtain ⟨c, colors⟩ := pow_unbounded_of_one_lt (1 / (δ / 2)) (one_lt_two (α := ℝ))
  refine ⟨c, ?_⟩
  filter_upwards [finds, large_le_length F A (1 / (δ / 2)), large_le_length F A 1] with X finds long one
  obtain ⟨color, even⟩ := exists_even_coloring X.Col (Fin c → Bool)
  have rare : ℙ[x : X.Col × X.Col, color x.1 = color x.2] ≤ δ := by
    have many : 1 / (2 : ℝ) ^ c ≤ δ / 2 := (one_div_le (by positivity) (by positivity)).1 colors.le
    have diagonal : 1 / (X.N : ℝ) ≤ δ / 2 := (one_div_le (by positivity) (by linarith)).1 long
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at even
    linarith only [even, many, diagonal]
  let candidates (guess : X.Col → Fin c → Bool) (i j : X.Col) : Bool := color i = guess j
  have lists : X.Shortlists X.Row X.Col δ 0 (1 / 2 ^ (c * X.N)) := by
    refine ⟨fun _ => law candidates, .mix (unif _) fun guess => (Machine.Computes.const (candidates guess)).samples, ?_⟩
    refine le_of_le_of_eq (b := 1) (by norm_num) (Law.pr_eq_one _ fun Y g _ _ _ _ => ?_).symm
    calc (1 : ℝ) / 2 ^ (c * X.N)
        = ℙ[guess : X.Col → Fin c → Bool, guess = color ∘ g.perm] := by rw [pr_unif_eq]; simp [pow_mul]
      _ ≤ ℙ[guess, IsShortlist δ g.perm (candidates guess)] := Law.pr_mono _ <| by
        rintro _ rfl
        exact .of_relation (color · = color ·) rare (fun _ => decide_eq_true rfl)
          fun _ _ _ first second => (of_decide_eq_true first).symm.trans (of_decide_eq_true second)
  rw [← sub_add_cancel ((X.N : ℝ) ^ c) 1]
  exact finds _ _ (lists.mono (sub_nonneg.2 (one_le_pow₀ one)) le_rfl)

end SearchToDecision
