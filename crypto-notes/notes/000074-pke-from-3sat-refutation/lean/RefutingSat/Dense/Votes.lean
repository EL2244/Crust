import RefutingSat.Dense.Votes.Round
import RefutingSat.Circuits.Bitwise

/-!
# From most variables to all (Section 4.5 and Lemma 10.11)

After a constant number of rounds of voting, *every* variable has a ballot that forces a value, and nearly all these values
are right. The paper shows that the share of wrong ballots falls (`Votes.Falling`). Ours starts smaller, so we can let it grow.
Only three random equations of a variable vote, so each ballot reads only a constant number of variables.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Ballot

/-- The variables that a ballot reads after `s` rounds are indexed by the leaves of a tree. -/
def Leaves : ℕ → Type
  | 0 => Unit
  | s + 1 => (Leaves s ⊕ Leaves s) ⊕ (Leaves s ⊕ Leaves s) ⊕ (Leaves s ⊕ Leaves s)

instance Leaves.fintype : ∀ s, Fintype (Leaves s)
  | 0 => inferInstanceAs (Fintype Unit)
  | s + 1 => letI := Leaves.fintype s
    inferInstanceAs (Fintype ((Leaves s ⊕ Leaves s) ⊕ (Leaves s ⊕ Leaves s) ⊕ (Leaves s ⊕ Leaves s)))

/-- The random ballot of a variable after `s` rounds. -/
def System.ballot {V I : Type} (H : System V I) : ∀ s, V → Law (Ballot V (Leaves s))
  | 0 => fun a => .pure (Ballot.read a)
  | s + 1 => H.round (H.ballot s)

/-- The system is quasirandom, and all but a share `θ` of the equations and of the variables can be trusted. -/
structure System.FewErrors {V I : Type} [Fintype V] [Nonempty V] [Fintype I] (H : System V I) (Λ : ℕ)
    (reliable : V → Prop) (x : V → F2) (θ : ℝ) : Prop where
  tests : H.Quasirandom Λ
  pos : 0 < θ
  le_one : θ ≤ 1
  tolerant : tolerance Λ ≤ θ
  equations : H.error x ≤ θ
  unreliable : (unif V).pr (¬reliable ·) ≤ θ

/-- Few ballots are wrong after any fixed number of rounds, and each round multiplies the mean square of the probability
of being undecided by at most a constant times `θ`. -/
theorem ballots_converge (s : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I} {Λ reliable x θ}, H.FewErrors Λ reliable x θ →
      ((unif V).ex fun a => wrong reliable x (H.ballot s a) (x a)) ≤ C * θ ∧
        ((unif V).ex fun a => undecided reliable x (H.ballot s a) ^ 2) ≤ C * θ ^ s := by
  classical
  induction s with
  | zero =>
    refine ⟨1, le_rfl, fun {V I _ _ _ H Λ reliable x θ} few => ⟨?_, Law.ex_le_const _ fun a => ?_⟩⟩
    · refine le_trans ?_ (few.unreliable.trans (one_mul θ).ge)
      exact Law.pr_mono (unif V) (E := fun a => ¬Forces reliable x (Ballot.read a) (x a))
        fun a h good => h fun w hw => hw () good
    · rw [pow_zero, one_mul]
      exact pow_le_one₀ (Law.pr_nonneg ..) (Law.pr_le_one ..)
  | succ s ih =>
    obtain ⟨C, large, ih⟩ := ih
    refine ⟨1728 * C ^ 2, by nlinarith, fun {V I _ _ _ H Λ reliable x θ} few => ?_⟩
    have pos := few.pos
    have more : θ ≤ C * θ := by nlinarith
    obtain ⟨right, decided⟩ := few.tests.round (H.ballot s) reliable x (few.tolerant.trans more)
      (few.tolerant.trans few.le_one) (few.equations.trans more) (ih few).1
    exact ⟨right.trans (by nlinarith),
      decided.trans ((mul_le_mul_of_nonneg_left (ih few).2 (by linarith)).trans_eq (by ring))⟩

/-- **The final vote.** With probability one half, the ballots force an assignment, which is close to `x`. -/
theorem ballots_force (s : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I} {Λ reliable x θ}, H.FewErrors Λ reliable x θ →
      Fintype.card V ^ 2 * (C * θ ^ s) ≤ 1 →
      1 / 2 ≤ (Law.pi (H.ballot s)).pr fun β =>
        ∃ z : V → F2, (∀ a, Forces reliable x (β a) (z a)) ∧ ((unif V).pr fun a => z a ≠ x a) ≤ C * θ := by
  obtain ⟨C, large, converge⟩ := ballots_converge s
  refine ⟨16 * C, by linarith, fun {V I _ _ _ H Λ reliable x θ} few enough => ?_⟩
  obtain ⟨right, decided⟩ := converge few
  have pos : 0 < C * θ := mul_pos (by linarith) few.pos
  have some_undecided : ((Law.pi (H.ballot s)).pr fun β => ∃ a, ¬∃ b, Forces reliable x (β a) b) ≤ 1 / 4 := by
    refine (Law.pr_exists_le _ _).trans ((Finset.sum_congr rfl fun a _ =>
      Law.pr_pi_apply (H.ballot s) a fun β => ¬∃ b, Forces reliable x β b).trans_le ?_)
    have := mul_le_mul_of_nonneg_left (((unif V).ex_sq_le _).trans decided) (sq_nonneg (Fintype.card V : ℝ))
    change ∑ a, undecided reliable x (H.ballot s a) ≤ _
    rw [sum_eq_card_mul_ex_unif]
    nlinarith [sq_nonneg (Fintype.card V * ((unif V).ex fun a => undecided reliable x (H.ballot s a)) - 1 / 4)]
  have many_wrong : ((Law.pi (H.ballot s)).pr fun β =>
      4 * (C * θ) < (unif V).pr fun a => ¬Forces reliable x (β a) (x a)) ≤ 1 / 4 := by
    refine (Law.pr_gt_le _ (fun _ => Law.pr_nonneg ..) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
    refine le_trans (((Law.pi (H.ballot s)).ex_comm _ _).trans_le (Law.ex_mono _ fun a => ?_)) (right.trans (by linarith))
    exact (Law.pr_pi_apply (H.ballot s) a fun β => ¬Forces reliable x β (x a)).le
  have := (Law.pi (H.ballot s)).pr_le_add
    (E := fun β => ¬∃ z : V → F2, (∀ a, Forces reliable x (β a) (z a)) ∧ ((unif V).pr fun a => z a ≠ x a) ≤ 16 * C * θ)
    (F := fun β => ∃ a, ¬∃ b, Forces reliable x (β a) b)
    (G := fun β => 4 * (C * θ) < (unif V).pr fun a => ¬Forces reliable x (β a) (x a)) fun β none => by
      refine or_iff_not_imp_left.2 fun all => not_le.1 fun rare => none ?_
      choose z forces using not_exists_not.1 all
      exact ⟨z, forces, (Law.pr_mono _ fun a ne f =>
        ne ((forces a _ fun _ _ => rfl).symm.trans (f _ fun _ _ => rfl))).trans (rare.trans (by linarith))⟩
  rw [Law.pr_not] at this
  linarith

/-- A small circuit with coins draws the ballots. -/
theorem sampled_ballot {X V I : Type} [Bits X] [Finite V] {N d : ℕ} {H : X → System V I}
    (equation : ∀ a, Sampled (Easy N d) fun Φ => (H Φ).equation a) (s : ℕ) (a : V) :
    Sampled (Easy N (d + 5 * s)) fun Φ => (H Φ).ballot s a := by
  induction s generalizing a with
  | zero => exact Sampled.pure (.const _)
  | succ s ih =>
    have ballot {b : X → V} (easy : Easy N d b) : Sampled (Easy N (d + 5 * s + 1)) fun Φ => (H Φ).ballot s (b Φ) :=
      .select (k := fun a Φ => (H Φ).ballot s a) ih b fun _ => easy.mono.bind
    have vote : Sampled (Easy N (d + 5 * s + 3)) fun Φ => (H Φ).vote ((H Φ).ballot s) a :=
      (equation a).bind fun e he => ((ballot (he.map (·.1))).pair (ballot (he.map (·.2.1)))).map
        (g := fun Φ => Ballot.vote (e Φ).2.2) fun _ hβ => he.mono.map₂ hβ fun e => Ballot.vote e.2.2
    exact ((vote.mono fun _ h => h.mono).pair (vote.pair vote)).map (g := fun _ => majority) fun _ h => h.map majority

end RefutingSat.Dense
