import AlekhnovichSize.Size.ManyVectors.ParityCheck

/-!
# Sampling a matrix orthogonal to a given code (Lemma A.11, Steps 2 and 3)

The rows of a matrix `L` are independent, and each is a uniform point of a random flat. Given a random code `G` of small
dimension, we draw every row as a parity check of `G` instead. This hardly changes the law of `L`. But now
`L (G s + f) = L f`, so if noisy codewords look like random words, then `L f` looks like a random string.

The paper starts from a parity-check matrix of the code. We start from a generator matrix, which is what LPN provides.
-/

noncomputable section
namespace AlekhnovichSize.Planting
open Complexity Cryptography Cryptography.Noise Finset Matrix
open Fintype (card)

variable {ι : Type} [Fintype ι] {n t d S T : ℕ} {δ ε : ℝ} (κ : ι → Law (Flat n t))

/-- The true law of `L`. -/
def rows : Law (ι → Str n) := Law.pi fun i => Flat.sample (κ i)

/-- A row that is drawn as a parity check of `G`. -/
def row (i : ι) (G : Matrix (Fin n) (Fin d) F2) : Law (Str n) := ((κ i).prod (unif _)).map fun w => w.1.check w.2 G

/-- A random code `G`, and a matrix `L` whose rows are drawn in that way. -/
def planted (d : ℕ) : Law (Matrix (Fin n) (Fin d) F2 × (ι → Str n)) :=
  (unif _).bind fun G => (Law.pi fun i => row κ i G).map fun L => (G, L)

/-- The sampler does not abort: the rows are independent parity checks. -/
def Succeeds (p : Matrix (Fin n) (Fin d) F2 × (ι → Str n)) : Prop := of p.2 * p.1 = 0 ∧ LinearIndependent F2 p.2

omit [Fintype ι] in
theorem pr_row_le (i : ι) (G : Matrix (Fin n) (Fin d) F2) (E : Str n → Prop) :
    (row κ i G).pr E ≤ 2 ^ d * (Flat.sample (κ i)).pr E :=
  ((κ i).ex_mono fun F => F.pr_check_le G E).trans_eq (Law.ex_const_mul ..)

/-- The sampler outputs each `L` with at most its true probability. Each row gains a factor `2^d`, and loses it again because
only that fraction of the codes is orthogonal to it. -/
theorem pr_succeeds_and_le (E : (ι → Str n) → Prop) : ((planted κ d).pr fun p => Succeeds p ∧ E p.2) ≤ (rows κ).pr E := by
  classical
  rw [Law.pr_eq_sum_fiber _ _ Prod.snd, Law.pr_eq_sum (rows κ), sum_filter]
  refine sum_le_sum fun L _ => ?_
  by_cases possible : LinearIndependent F2 L ∧ E L
  swap
  · refine (Law.pr_eq_zero _ ?_).trans_le (by split_ifs; exacts [Law.mass_nonneg .., le_rfl])
    rintro p ⟨rfl, succeeds, holds⟩
    exact possible ⟨succeeds.2, holds⟩
  have count : (card (Matrix ι (Fin d) F2) : ℝ) = (2 ^ d) ^ card ι := by rw [← Fintype.card_congr of]; simp
  calc _ ≤ (unif (Matrix (Fin n) (Fin d) F2)).ex fun G => if of L * G = 0 then (2 ^ d) ^ card ι * (rows κ).mass L else 0 := by
        rw [planted, Law.pr_bind]
        refine Law.ex_mono _ fun G => ?_
        rw [Law.pr_map]
        split_ifs with orthogonal
        · refine (Law.pr_mono _ (E' := (· = L)) fun _ h => h.1).trans ?_
          rw [← Law.mass_def, rows, Law.mass_pi, Law.mass_pi, ← card_univ, ← prod_const, ← prod_mul_distrib]
          exact prod_le_prod₀ (fun _ _ => Law.mass_nonneg ..) fun i _ => pr_row_le κ i G _
        · exact (Law.pr_eq_zero _ (by rintro _ ⟨rfl, succeeds, -⟩; exact orthogonal succeeds.1)).le
    _ = _ := by
        rw [Law.ex_ite, pr_eq_of_unif (law_mul_of_independent possible.1 d), count, ite_eq_left possible.2]
        field_simp
        ring

/-- The sampler seldom aborts, if a true row has a chance of at most `ε` to lie in the span of the earlier ones. -/
theorem pr_aborts_le (time : ι → ℕ) (avoids : ∀ i (V : Submodule F2 (Str n)), Module.finrank F2 V ≤ #{j | time j ≤ time i} →
    (Flat.sample (κ i)).pr (· ∈ V) ≤ ε) : (planted κ d).pr (¬Succeeds ·) ≤ card ι * (2 ^ d / 2 ^ t + 2 ^ d * ε) := by
  rw [mul_add]
  refine (Law.pr_le_add _ (F := fun p => ∃ i, p.2 i ᵥ* p.1 ≠ 0) (G := fun p => ¬LinearIndependent F2 p.2)
    fun p aborts => ?_).trans (add_le_add (Law.pr_exists_le_card_mul_const _ fun i => ?_) ?_)
  · contrapose! aborts
    exact ⟨funext aborts.1, aborts.2⟩
  · calc _ = (unif _).ex fun G => (row κ i G).pr (· ᵥ* G ≠ 0) :=
          (unif _).ex_congr fun G => Law.pr_pi_apply (fun i => row κ i G) i (· ᵥ* G ≠ 0)
      _ = ((κ i).prod (unif _)).ex fun w => (unif _).pr fun G => w.1.check w.2 G ᵥ* G ≠ (0 : Str d) :=
          Law.ex_comm (unif _) ((κ i).prod (unif _)) _
      _ ≤ _ := Law.ex_le_const _ fun w => w.1.pr_check_fails_le w.2
  · exact (unif _).ex_le_const fun G => pr_dependent_le (μ := fun i => row κ i G) time fun i V small =>
      (pr_row_le κ i G _).trans (mul_le_mul_of_nonneg_left (avoids i V small) (by positivity))

variable {κ} (aborts : (planted κ d).pr (¬Succeeds ·) ≤ δ)
include aborts

/-- **Step 2.** The sampled matrix is distributed almost exactly like a true one. -/
theorem close_rows : Close δ ((planted κ d).map Prod.snd) (rows κ) :=
  close_of_pr_le fun E => ((planted κ d).pr_le_add (E := fun p => E p.2) fun _ _ => by tauto).trans
    (add_le_add (pr_succeeds_and_le κ E) aborts)

/-- **Step 3.** If a codeword of a random code plus an error `f` looks like a random word, then `L f` looks like a random
string. -/
theorem pseudorandom {χ : Law (Str n)} (hard : NoisyEquations.DecisionHard ⟨unif _, unif (Str d), χ⟩ T ε)
    (ht : t ≤ n) (hd : d ≤ n) (size : S + card ι * (40 * n ^ 5 + 2 * n) ≤ T) :
    ((rows κ).bind fun L => χ.map fun f => (L, of L *ᵥ f)) ≈[S, ε + 4 * δ] (rows κ).prod (unif _) := by
  classical
  let coins := Law.pi fun i => (κ i).prod (unif (Str t))
  let matrix (ω : ι → Flat n t × Str t) (G : Matrix (Fin n) (Fin d) F2) (i : ι) := (ω i).1.check (ω i).2 G
  let reduce ω (p : Matrix (Fin n) (Fin d) F2 × Str n) := (matrix ω p.1, of (matrix ω p.1) *ᵥ p.2)
  have small (ω) : HasCirc (reduce ω) (card ι * (40 * n ^ 5 + 2 * n)) := by
    have p := IsProj.id (α := (ι → Str n) × Str n)
    have apply := (p.fst.hasCirc (s := 0)).prodMk
      (ringCirc_F2.mulVec ((isProj_of.comp p.fst).hasCirc (s := 0)) (p.snd.hasCirc (s := 0)))
    exact (apply.comp ((HasCirc.pi_const fun i => ((ω i).1.hasCirc_check ht hd (ω i).2).comp_proj IsProj.id.fst).prodMk
      (IsProj.id.snd.hasCirc (s := 0)))).mono (le_of_eq (by rw [Fintype.card_fin]; ring))
  -- Let a word be drawn from `word G`, and let its image have the law `image L` whenever the sampler succeeds.
  have transfer (word : Matrix (Fin n) (Fin d) F2 → Law (Str n)) (image : (ι → Str n) → Law (ι → F2))
      (h : ∀ p, Succeeds p → (word p.1).map (of p.2 *ᵥ ·) = image p.2) :
      Close (δ + δ) (coins.bind fun ω => ((unif _).bind fun G => (word G).map (G, ·)).map (reduce ω))
        ((rows κ).bind fun L => (image L).map (L, ·)) := by
    have sampled : (coins.bind fun ω => ((unif _).bind fun G => (word G).map (G, ·)).map (reduce ω)) =
        (planted κ d).bind fun p => ((word p.1).map (of p.2 *ᵥ ·)).map (p.2, ·) := by
      simp only [planted, row, Law.pi_map]
      exact Law.bind_comm coins (unif _) fun ω G => (word G).map fun v => reduce ω (G, v)
    rw [sampled]
    exact ((Close.of_bad (planted κ d) (g := fun p => (image p.2).map (p.2, ·)) fun p good => by
      rw [h p (not_not.1 good)]).mono aborts).trans ((close_rows aborts).bind_left fun L => (image L).map (L, ·))
  have real := transfer (fun G => (unif (Str d)).bind fun s => χ.map (G *ᵥ s + ·)) (fun L => χ.map (of L *ᵥ ·)) fun p h => by
    simp only [Law.bind_map, Law.map_map, mulVec_add, mulVec_mulVec, h.1, zero_mulVec, zero_add, Law.bind_const]
  have ideal := transfer (fun _ => unif _) (fun _ => unif _) fun p h => by
    obtain ⟨M, inverse⟩ := exists_rightInverse_of_independent h.2
    exact law_additive (mulVec_add _) fun u => ⟨M *ᵥ u, by simp only [mulVec_mulVec, inverse, one_mulVec]⟩
  exact (((real.symm.indist (s := S)).trans (Indist.bind coins fun ω => Indist.map hard (small ω) size)).trans ideal.indist).mono
    le_rfl (by linarith)

end AlekhnovichSize.Planting
