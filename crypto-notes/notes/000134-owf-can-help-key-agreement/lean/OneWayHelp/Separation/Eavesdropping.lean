import OneWayHelp.Definitions.Standard
import Shared.Probability.Uniform

/-!
# An unbounded eavesdropper does as well as Alice

The coins that produce a given transcript form a rectangle. So, given the transcript, Alice's coins tell her nothing
more about Bob's key, and the best guess from the transcript alone is as good as hers. This is the fact about protocols
that Lemma 13.1(b) uses.
-/

noncomputable section
namespace OneWayHelp

/-- Two probabilities may be compared for each value of a random variable separately. -/
theorem pr_le_of_fibers {α β : Type} (μ : Law α) (X : α → β) {E F : α → Prop}
    (h : ∀ y, (μ.pr fun a => X a = y ∧ E a) ≤ μ.pr fun a => X a = y ∧ F a) : μ.pr E ≤ μ.pr F := by
  classical
  have split (E : α → Prop) : μ.pr E = ∑ y ∈ μ.support.image X, μ.pr fun a => X a = y ∧ E a := by
    simp only [Law.pr]
    rw [← μ.ex_sum]
    refine μ.ex_congr_support fun a ha => ?_
    rw [Finset.sum_eq_single_of_mem (X a) (Finset.mem_image_of_mem X ha) fun y _ ne => by simp [ne.symm]]
    simp
  rw [split E, split F]
  exact Finset.sum_le_sum fun y _ => h y

namespace Exchange
variable (P : Exchange)

/-- If two executions have the same messages, then so does Alice of the first with Bob of the second. -/
theorem history_rectangle {a b a' b' : List Bool} {i : ℕ} (h : P.history a b i = P.history a' b' i) :
    P.history a b' i = P.history a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨before, last⟩ := List.append_inj' h rfl
    rw [← before] at last
    simp only [history, ih before]
    split_ifs at last ⊢
    · rw [last]
    · rfl

/-- Some function of the transcript finds Bob's key as often as Alice does. -/
theorem exists_agreement_le_guessed : ∃ E, P.agreement ≤ P.guessed E := by
  let Coins := Fin P.size → Bool
  let t (a b : Coins) : Transcript := P.history (List.ofFn a) (List.ofFn b) P.messages
  let right (a : Coins) (y : Transcript) (b : Coins) : Prop := P.alice.key (List.ofFn a, y) = P.bob.key (List.ofFn b, y)
  choose best hbest using fun y =>
    Finite.exists_max fun a : Coins => (unif Coins).pr fun b => (∃ a', t a' b = y) ∧ right a y b
  refine ⟨fun y => P.alice.key (List.ofFn (best y), y), ?_⟩
  rw [agreement, guessed, execution, pr_law, pr_law, pr_unif_prod, pr_unif_prod]
  refine Law.ex_mono _ fun a => pr_le_of_fibers (unif Coins) (t a) (E := fun b => right a (t a b) b)
    (F := fun b => right (best (t a b)) (t a b) b) fun y => ?_
  by_cases occurs : ∃ b, t a b = y
  · obtain ⟨b₀, rfl⟩ := occurs
    refine le_trans (Law.pr_mono _ fun b h => ⟨⟨a, h.1⟩, h.1 ▸ h.2⟩) ((hbest (t a b₀) a).trans (Law.pr_mono _ ?_))
    rintro b ⟨⟨a', same⟩, guess⟩
    have rectangle : t a b = t a b₀ := P.history_rectangle same.symm
    exact ⟨rectangle, rectangle ▸ guess⟩
  · exact (Law.pr_eq_zero _ fun b h => occurs ⟨b, h.1⟩).trans_le (Law.pr_nonneg _ _)

end Exchange
end OneWayHelp
