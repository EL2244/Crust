import WalkingOut.Oracle.Forest.Revealing
import Shared.Probability.Concentration.Martingale
import Shared.Probability.Concentration.SubGaussian

/-!
# From an average oracle to almost every oracle (Lemma 10.4)

Suppose that a process scores badly on average over the oracle, even when a few cells are fixed. Run it `M` times in
turn, revealing after each run. An oracle on which it always scores well would make all `M` runs exceed their
conditional means, and that is exponentially unlikely.

The paper uses the Azuma–Hoeffding inequality twice. We follow the proof of that inequality, one run at a time, which
takes care of both uses at once and gives a slightly better bound.
-/

noncomputable section
namespace WalkingOut.Oracle
open Cryptography Real
open scoped Finset
variable {Ω Ξ S : Type} {β η : ℝ}

/-- **One run.** A score in `[-1, 1]` has mean at most `β`, but at every outcome in `G` its mean over the coins is at
least `β + η`. If `G` has probability at most `p` given what the run shows, which includes the score, then it has
probability at most `p e^(-η²/2)`. -/
theorem pr_le_of_high_score {μ : Law Ω} {coins : Law Ξ} {f : Ξ → Ω → ℝ} {G : Ω → Prop} {p : ℝ} (view : Ξ → Ω → S)
    (η_nonneg : 0 ≤ η) (p_nonneg : 0 ≤ p) (bounded : ∀ ξ x, |f ξ x| ≤ 1)
    (mean : (μ.ex fun x => coins.ex (f · x)) ≤ β) (high : ∀ x ∈ μ.support, G x → β + η ≤ coins.ex (f · x))
    (shown : ∀ ξ, (f ξ).FactorsThrough (view ξ))
    (later : ∀ ξ, ∀ x ∈ μ.support, (μ.cond (view ξ · = view ξ x)).pr G ≤ p) : μ.pr G ≤ p * exp (-(η ^ 2 / 2)) := by
  classical
  let weight (ξ : Ξ) (x : Ω) : ℝ := exp (η * (f ξ x - (β + η)))
  have heavy (x) (possible : x ∈ μ.support) (good : G x) : 1 ≤ coins.ex (weight · x) := by
    refine le_trans ?_ (coins.ex_mono fun ξ => add_one_le_exp (η * (f ξ x - (β + η))))
    simpa [Law.ex_add, Law.ex_const_mul, Law.ex_sub] using mul_nonneg η_nonneg (sub_nonneg.2 (high x possible good))
  -- Hoeffding's lemma.
  have light : (μ.ex fun x => coins.ex (weight · x)) ≤ exp (-(η ^ 2 / 2)) :=
    calc _ ≤ (μ.prod coins).ex fun ω => exp (η * (f ω.2 ω.1 - μ.ex fun x => coins.ex (f · x))) * exp (-η ^ 2) :=
          (μ.prod coins).ex_mono (φ := fun ω => weight ω.2 ω.1) fun ω => by
            rw [← exp_add]
            exact exp_le_exp.2 (by nlinarith)
      _ ≤ exp (1 ^ 2 * η ^ 2 / 2) * exp (-η ^ 2) := by
          rw [Law.ex_mul_const]
          gcongr ?_ * _
          exact Law.subGaussian_of_abs_le (μ := μ.prod coins) (fun ω _ => bounded ω.2 ω.1) η
      _ = exp (-(η ^ 2 / 2)) := by rw [← exp_add]; ring_nf
  -- The view determines the weight, so `G` may be replaced by its probability given the view.
  have given_coins (ξ : Ξ) : (μ.ex fun x => if G x then weight ξ x else 0) ≤ p * μ.ex (weight ξ) :=
    calc _ = μ.ex fun x => weight ξ x * if G x then 1 else 0 := by simp
      _ = μ.ex fun x => weight ξ x * (μ.cond (view ξ · = view ξ x)).pr G :=
          (μ.ex_mul_condEx (g := weight ξ) (Y := view ξ) (fun _ _ same => by simp only [weight, shown ξ same]) _).symm
      _ ≤ μ.ex fun x => weight ξ x * p :=
          μ.ex_mono_support fun x possible => mul_le_mul_of_nonneg_left (later ξ x possible) (exp_nonneg _)
      _ = p * μ.ex (weight ξ) := by rw [Law.ex_mul_const, mul_comm]
  calc μ.pr G ≤ μ.ex fun x => coins.ex fun ξ => if G x then weight ξ x else 0 :=
        μ.ex_mono_support fun x possible => by by_cases good : G x <;> simp [good, heavy x possible]
    _ ≤ p * μ.ex fun x => coins.ex (weight · x) := by
        rw [μ.ex_comm, μ.ex_comm, ← Law.ex_const_mul]
        exact coins.ex_mono given_coins
    _ ≤ p * exp (-(η ^ 2 / 2)) := mul_le_mul_of_nonneg_left light p_nonneg

namespace Forest
variable {W : Forest} {B M N : ℕ} {σ : ℝ}

section
variable (A : QueryAlg W.Query W.Answer ℝ) (L : List W.Query) {x₀ x x' : W.Config}

/-- What is revealed after the queries `L` and then a run of `A`. -/
def revealAfter (x : W.Config) : W.Restriction := reveal (L ++ A.asked (answer x)) x

variable {A L}

theorem same_answers (holds : (revealAfter A L x).Holds x') : ∀ q ∈ A.asked (answer x), answer x' q = answer x q :=
  fun _ asked => answer_eq_of_holds holds (List.mem_append_right _ asked)

theorem revealAfter_eq_iff : revealAfter A L x' = revealAfter A L x ↔ (revealAfter A L x).Holds x' :=
  ⟨fun same => same ▸ holds_reveal _ x', fun holds => by
    rw [revealAfter, QueryAlg.asked_congr (same_answers holds)]
    exact reveal_eq_iff.2 holds⟩

/-- Conditioning `P_ρ` on what the next run reveals gives `P_ρ'`, for the new restriction `ρ'`. -/
theorem cond_revealAfter (holds : (reveal L x₀).Holds x) :
    (reveal L x₀).law.cond (revealAfter A L · = revealAfter A L x) = (revealAfter A L x).law := by
  refine (Law.cond_cond (pr_unif_pos ?possible)).trans (congrArg _ (funext fun x' => propext ?_))
  case possible => exact ⟨x, holds, rfl⟩
  rw [← reveal_eq_iff.2 holds, revealAfter_eq_iff]
  exact and_iff_right_of_imp fun holds' => reveal_eq_iff.1 (reveal_eq_of_holds holds' (List.subset_append_left ..))

end

/-- **Lemma 10.4 (advice).** For each clean restriction `ρ` of size at most `B`, let a randomized process make at most
`N` queries and output a score in `[-1, 1]` whose mean under `P_ρ` is at most `β`. The collision-free configurations on
which the mean is at least `β + η`, for all their restrictions, have probability at most `e^(-Mη²/2)`. The paper has
`2e^(-Mη²/8)`. -/
theorem advice_lemma (coins : Law Ξ) (f : W.Restriction → Ξ → (W.Query → W.Answer) → ℝ)
    (queries : ∀ ρ ξ, HasQueries (f ρ ξ) N) (bounded : ∀ ρ ξ O, |f ρ ξ O| ≤ 1)
    (mean : ∀ ρ : W.Restriction, ρ.size ≤ B → ρ.Clean → (ρ.law.ex fun x => coins.ex (f ρ · (answer x))) ≤ β)
    (nonneg : 0 ≤ η) (room : M * N * (W.T + 1) ≤ B) :
    ((unif W.Config).pr fun x => CollisionFree x ∧
      ∀ ρ : W.Restriction, ρ.size ≤ B → ρ.Holds x → β + η ≤ coins.ex (f ρ · (answer x))) ≤ exp (-(M * η ^ 2 / 2)) := by
  choose A few computes using queries
  set Good := fun x : W.Config => CollisionFree x ∧
    ∀ ρ : W.Restriction, ρ.size ≤ B → ρ.Holds x → β + η ≤ coins.ex (f ρ · (answer x))
  -- The claim after the queries `L`, with `i` runs to go.
  have claim (i : ℕ) (L : List W.Query) (x₀ : W.Config) (left : L.length + i * N ≤ M * N) :
      (reveal L x₀).law.pr Good ≤ exp (-(η ^ 2 / 2)) ^ i := by
    induction i generalizing L x₀ with
    | zero => simpa using Law.pr_le_one _ _
    | succ i ih =>
      set ρ := reveal L x₀
      have holds {x} (possible : x ∈ ρ.law.support) : ρ.Holds x :=
        ((Law.mem_support_cond (pr_unif_pos ⟨x₀, holds_reveal L x₀⟩)).1 possible).2
      obtain collides | clean := em' ρ.Clean
      · rw [Law.pr_eq_zero_iff.2 fun x possible good => collides ⟨x, good.1, holds possible⟩]
        positivity
      have small : ρ.size ≤ B :=
        let ⟨x, distinct, holds⟩ := clean
        calc ρ.size = (reveal L x).size := by rw [reveal_eq_iff.2 holds]
          _ ≤ L.length * (W.T + 1) := size_reveal_le distinct L
          _ ≤ B := (Nat.mul_le_mul_right _ (by omega)).trans room
      refine pr_le_of_high_score (f := fun ξ x => f ρ ξ (answer x)) (fun ξ => revealAfter (A ρ ξ) L) nonneg
        (pow_nonneg (exp_nonneg _) i) (fun _ _ => bounded ..) (mean ρ small clean)
        (fun x possible good => good.2 ρ small (holds possible)) (fun ξ x x' same => ?shown) fun ξ x possible => ?later
      case shown => simpa only [computes] using QueryAlg.run_congr (same_answers (revealAfter_eq_iff.1 same))
      case later =>
        rw [cond_revealAfter (holds possible)]
        exact ih _ x (by rw [List.length_append]; linarith [(few ρ ξ).length_le (answer x)])
  -- Before the first run, only the cells outside the random part are revealed.
  refine (Law.ex_condEx _ _ (reveal [])).ge.trans (Law.ex_le_const _ fun x₀ => ?_)
  simp only [Law.condEx, reveal_eq_iff]
  exact (claim M [] x₀ (by simp)).trans_eq (by rw [← exp_nat_mul]; ring_nf)

/-- The form in which both halves of the theorem use the lemma. The process is given the fixed cells with their values,
and its mean is bounded with the other cells drawn uniformly. Passing from there to `P_ρ` costs `2Bσ`. -/
theorem advice_of_redrawing (sparse : W.Sparse B σ) (coins : Law Ξ)
    (f : Finset W.Cell × W.Config → Ξ → (W.Query → W.Answer) → ℝ)
    (queries : ∀ advice ξ, HasQueries (f advice ξ) N) (bounded : ∀ advice ξ O, |f advice ξ O| ≤ 1)
    (mean : ∀ U x₀, #U ≤ B → ((unif W.Config).ex fun y => coins.ex (f (U, x₀) · (answer (patch U x₀ y)))) ≤ β)
    (nonneg : 0 ≤ η) (room : M * N * (W.T + 1) ≤ B) :
    ((unif W.Config).pr fun x => CollisionFree x ∧
      ∀ U, #U ≤ B → β + 2 * B * σ + η ≤ coins.ex (f (U, patch U x W.blank) · (answer x))) ≤ exp (-(M * η ^ 2 / 2)) := by
  let g (ρ : W.Restriction) := f (ρ.cells, patch ρ.cells ρ.values W.blank)
  refine le_trans (Law.pr_mono _ fun x ⟨distinct, high⟩ => ⟨distinct, fun ρ small holds => ?high⟩)
    (advice_lemma (β := β + 2 * B * σ) coins g (fun _ => queries _) (fun _ => bounded _)
      (fun ρ small ⟨_, _, holds⟩ => ?mean) nonneg room)
  case high =>
    have same : patch ρ.cells x W.blank = patch ρ.cells ρ.values W.blank := mix_congr holds.agrees _
    simpa only [same] using high ρ.cells (le_of_max_le_left small)
  case mean =>
    have range (x : W.Config) := abs_le.1 (coins.abs_ex_le_const (φ := (g ρ · (answer x))) fun _ => bounded ..)
    have close := (ρ.close_law sparse holds).abs_ex_sub_le_mul (fun x => (range x).1) fun x => (range x).2
    have redrawn := mean ρ.cells (patch ρ.cells ρ.values W.blank) (le_of_max_le_left small)
    have few : (#ρ.labels : ℝ) * σ ≤ B * σ := by gcongr; exacts [sparse.nonneg, le_of_max_le_right small]
    simp only [patch_patch, ex_law] at redrawn close
    linarith [(abs_le.1 close).1]

end Forest
end WalkingOut.Oracle
