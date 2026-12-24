import SecretSBoxes.Mac.Equations
import SecretSBoxes.Statements

/-!
# The samples determine the S-box (Lemma 8.4)

Two S-boxes give a message the same tag only if their equations agree at its point. If their sum is not constant, then
for each value of the rest of the point, some first word makes the equations disagree. So a sample refutes the wrong
S-box with probability at least `1 / N`, and `N ^ 3` samples refute all of them.
-/

noncomputable section
namespace SecretSBoxes.Mac
open Complexity
variable {n w : ℕ}

/-- Two S-boxes whose sum is not constant give different tags to at least one message in `N`. -/
theorem pr_same_tag_le (S T : SBox w) (far : ¬∃ d, ∀ v, T v = S v + d) :
    ((unif (Message (n + 2) w)).pr fun x => tag T x = tag S x) ≤ 1 - 1 / N w := calc
  _ ≤ (unif (Word w × Message (n + 1) w)).pr fun p => T p.1 = S p.1 + (tag S.symm p.2 + tag T.symm p.2) := by
    rw [← point_uniform S, pr_law]
    refine Law.pr_mono _ fun x same => ?_
    rw [← add_assoc, ← (tag_eq_iff S x _).1 rfl, (tag_eq_iff T x _).1 same, add_add_cancel_right]
  _ ≤ 1 - 1 / N w := by
    rw [← unif_prod_unif, Law.pr_prod']
    refine Law.ex_le_const _ fun u => ?_
    obtain ⟨e, differs⟩ := not_forall.1 (not_exists.1 far (tag S.symm u + tag T.symm u))
    have := (unif (Word w)).mass_le_pr (E := fun v => ¬T v = S v + (tag S.symm u + tag T.symm u)) differs
    rw [Law.pr_not, mass_unif, card_word] at this
    linarith

/-- There are at most `2 ^ (w N)` S-boxes. -/
theorem card_sbox_le (w : ℕ) : Fintype.card (SBox w) ≤ 2 ^ (w * N w) := by
  rw [Fintype.card_perm, card_word, pow_mul]
  exact Nat.factorial_le_pow _

end Mac
open Mac

theorem samples_determine_the_sbox : SamplesDetermineTheSBox := by
  intro r two_le w M S enough
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' two_le
  let Survives (T : SBox w) (x : Fin M → Message (n + 2) w) : Prop :=
    (¬∃ d, ∀ v, T v = S v + d) ∧ ∀ i, tag T (x i) = tag S (x i)
  have each (T : SBox w) : (unif _).pr (Survives T) ≤ 1 / 2 ^ (w * N w + N w) := by
    by_cases far : ∃ d, ∀ v, T v = S v + d
    · rw [Law.pr_eq_zero _ fun _ h => h.1 far]
      positivity
    have count : (w * N w + N w) * N w ≤ M := calc
      _ = (w + 1) * N w ^ 2 := by ring
      _ ≤ N w * N w ^ 2 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ ≤ M := by rwa [← pow_succ']
    refine (Law.pr_mono _ fun _ h => h.2).trans (le_trans ?_ (never_happens_le (N_pos w) count))
    rw [pr_unif_forall fun x => tag T x = tag S x, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) (pr_same_tag_le S T far) M
  have all : ((unif _).pr fun x => ∃ T, Survives T x) ≤ 1 / 2 ^ N w := calc
    _ ≤ Fintype.card (SBox w) * (1 / 2 ^ (w * N w + N w) : ℝ) := Law.pr_exists_le_card_mul_const _ each
    _ ≤ 2 ^ (w * N w) * (1 / 2 ^ (w * N w + N w) : ℝ) := by gcongr; exact_mod_cast card_sbox_le w
    _ = _ := by rw [pow_add]; field_simp
  refine le_trans (by rw [Law.pr_not]; linarith : _ ≤ (unif _).pr fun x => ¬∃ T, Survives T x) ?_
  rw [pr_samples]
  exact Law.pr_mono _ fun x none T fits => by_contra fun far => none ⟨Equiv.ofBijective T fits.1, far, fits.2⟩

/-- So to fit the tags is to find the S-box itself, up to a constant word. -/
theorem Mac.success_le {r w M : ℕ} (two_le : 2 ≤ r) (enough : N w ^ 3 ≤ M) (A : Data r w M → Table w) (S : SBox w) :
    success A S ≤ ((samples (tag S) M).pr fun data => ∃ d, ∀ v, A data v = S v + d) + 1 / 2 ^ N w := by
  refine (Law.pr_le_add _ (G := fun data => ¬∀ T, Consistent T data → ∃ d, ∀ v, T v = S v + d) fun data fits =>
    or_iff_not_imp_right.2 fun unique => not_not.1 unique _ fits).trans ?_
  rw [Law.pr_not]
  linarith [samples_determine_the_sbox r two_le w M S enough]

end SecretSBoxes
