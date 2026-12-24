import RefutingSat.Circuits.Sampling
import Shared.Probability.Duality.Minimax

/-!
# The forger (Lemma 8.3)

A forger submits a good input with probability `1 - p`, and any input with probability `p`. An inspector picks a small
circuit to tell his inputs from random ones. If a mixture of circuits caught every forger, then a vote among them would
reject all good inputs and accept a share `p` of the random ones. So if there is no such test, the minimax theorem gives
one forger who fools all small circuits.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

variable {X : Type} [Bits X]

/-- Tests can be negated, so it is enough to bound the advantage on one side. -/
theorem indist_of_one_side {μ ν : Law X} {S : ℕ} {ε : ℝ}
    (h : ∀ D : X → F2, HasCirc D (S + 1) → ν.pr (D · = 1) - μ.pr (D · = 1) ≤ ε) : μ ≈[S, ε] ν := by
  intro D circ
  have negated := h (fun x => D x + 1) (circ.op (· + ·) ((IsProj.const 1).hasCirc (s := 0)))
  have flip : ∀ b : F2, b + 1 = 1 ↔ ¬b = 1 := by decide
  simp only [flip, Law.pr_not] at negated
  exact abs_le.2 ⟨by linarith [h D (circ.mono S.le_succ)], by linarith⟩

/-- **The forger exists.** Suppose that every small circuit that rejects all good inputs accepts less than a share `p`
of `μ`. Then some distribution looks like `μ` although a share `1 - p` of it is good. -/
theorem exists_forger [Faithful X] (μ : Law X) (Good : X → Prop) {N : ℕ} (short : len X ≤ N) (pos : 0 < N) {p : ℝ}
    (p_nonneg : 0 ≤ p) (p_le : p ≤ 1) (hard : ∀ A : X → Prop, Easy N 7 A → (∀ x, Good x → ¬A x) → μ.pr A < p) :
    ∃ forged : Law X, 1 - p ≤ forged.pr Good ∧ forged ≈[N, 1 / N] μ := by
  classical
  have : Finite X := Finite.of_injective _ Faithful.inj
  let := Fintype.ofFinite X
  obtain ⟨x₀, good₀⟩ : ∃ x, Good x := by
    by_contra none
    have := hard (fun _ => True) (.const _) fun x good _ => none ⟨x, good⟩
    linarith [μ.pr_true]
  let accepts (D : X → F2) (x : X) : ℝ := if D x = 1 then 1 else 0
  rcases minimax_on (Finset.univ.filter fun move : X × X => Good move.1) ⟨(x₀, x₀), by simpa⟩ (HasCirc · (N + 1))
    (fun move (D : X → F2) => μ.ex (accepts D) - (1 - p) * accepts D move.1 - p * accepts D move.2) (1 / N)
    with ⟨forger, legal, fools⟩ | ⟨inspector, small, catches⟩
  · obtain ⟨forged, mix⟩ := (forger.map Prod.fst).exists_mixture (forger.map Prod.snd) (sub_nonneg.2 p_le) p_nonneg (by ring)
    refine ⟨forged, ?_, indist_of_one_side fun D circ => ?_⟩
    · have first : (forger.map Prod.fst).pr Good = 1 := by
        rw [Law.pr_map]
        exact Law.pr_eq_one_iff.2 fun move h => by simpa using legal h
      rw [Law.pr_eq, mix, ← Law.pr_eq, ← Law.pr_eq, first]
      nlinarith [(forger.map Prod.snd).pr_nonneg Good]
    · have := fools D circ
      simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_const] at this
      simp only [Law.pr_eq, mix, Law.ex_map]
      linarith
  · -- Compare the share of votes with its maximum on good inputs, at `x₁`, and on all inputs, at `x₂`.
    let votes (x : X) : ℝ := inspector.ex (accepts · x)
    obtain ⟨x₁, good₁, max₁⟩ := (Finset.univ.filter Good).exists_max_image votes ⟨x₀, by simpa⟩
    obtain ⟨x₂, -, max₂⟩ := Finset.univ.exists_max_image votes ⟨x₀, Finset.mem_univ _⟩
    have sampled : Sampled (Easy N 1) fun x => inspector.map (· x = 1) :=
      .coins inspector (k := fun D x => Law.pure (D x = 1)) fun D h =>
        .pure ((Cheap.easy ((small D h).mono (le_budget (by omega)))).map (· = 1))
    obtain ⟨A, easy, separates⟩ := sampled.exists_separator short pos (votes x₁)
    have eq (x) : (inspector.map (· x = 1)).pr id = votes x := by rw [Law.pr_map]; exact inspector.pr_eq (· x = 1)
    simp only [eq] at separates
    have rare := hard A easy fun x good accept => ((separates x).2 accept).not_ge (max₁ x (by simpa))
    have mean : μ.ex votes ≤ μ.ex fun x => votes x₁ + 1 / N + (votes x₂ - votes x₁) * if A x then 1 else 0 := by
      refine μ.ex_mono fun x => ?_
      have : (0 : ℝ) ≤ 1 / N := by positivity
      split_ifs with h
      · linarith [max₂ x (Finset.mem_univ _)]
      · linarith [not_le.1 (mt (separates x).1 h)]
    have wins := catches (x₁, x₂) (by simpa using good₁)
    simp only [Law.ex_sub, Law.ex_add, Law.ex_const_mul, Law.ex_const] at wins mean
    rw [inspector.ex_comm] at wins
    rw [← Law.pr_eq] at mean
    change _ < μ.ex votes - _ * votes x₁ - _ * votes x₂ at wins
    exfalso
    nlinarith [max₂ x₁ (Finset.mem_univ _)]

end RefutingSat
