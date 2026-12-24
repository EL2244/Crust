import Shared.Probability.Entropy.Mixtures
import ThreeQueryLCC.Definitions

/-!
# The potential (Section 6.2)

Let `S` be a sum of random columns. We add one last column `w B`, show the total to an observer, and ask for `B`. The
*potential* of `S` is the observer's uncertainty, which one can think of as the logarithm of the number of candidates.

A further summand raises the potential by the entropy of the choice whether to trade `B` for a partner, less the
confusion between the two partners that was there already (Lemma 6.4). Such confusion means that `S` is blurred in the
direction from one partner to the other (Lemma 6.5).
-/

noncomputable section

namespace ThreeQueryLCC.Linear

open Fintype (card)

variable {F V V' κ α Ω : Type} [AddCommGroup V] [AddCommGroup V'] (w : κ → V) (S : Law V)

/-- The law of `S + w I`, where `I` has the law `π` and is independent of `S`. -/
def addColumn (π : Law κ) : Law V := (S.prod π).map fun p => p.1 + w p.2

/-- `H(B | S + w B)`, where `B` has the law `β` and is independent of `S`. -/
def confusion (β : Law κ) : ℝ := (S.prod β).condEntropy Prod.snd fun p => p.1 + w p.2

/-- The potential `Φ(S) = H(B | S + w B)`, for a uniform `B`. -/
def potential [Fintype κ] [Nonempty κ] : ℝ := confusion w S (unif κ)

variable (F) in
/-- `H(S | S mod d)`, the entropy that is lost in the quotient by `d`. -/
def blur [Field F] [Module F V] (d : V) : ℝ := S.condEntropy id (Submodule.span F {d}).mkQ

theorem entropy_addColumn_le (π : Law κ) : (addColumn w S π).entropy ≤ S.entropy + π.entropy :=
  (Law.entropy_map_le _ _).trans_eq (S.entropy_prod π)

theorem confusion_eq (β : Law κ) : confusion w S β = S.entropy + β.entropy - (addColumn w S β).entropy := by
  rw [confusion, Law.condEntropy, Law.entropy_map_of_injective _ fun p q h => by grind, Law.entropy_prod, addColumn]

theorem confusion_le {β : Law κ} {s : Finset κ} (h : β.support ⊆ s) : confusion w S β ≤ log₂ s.card :=
  (Law.condEntropy_le_entropy _ _ _).trans (by simpa using β.entropy_le_logb_card_of_subset h)

theorem potential_nonneg [Fintype κ] [Nonempty κ] : 0 ≤ potential w S := Law.condEntropy_nonneg _ _ _

/-- There cannot be more candidates than positions. -/
theorem potential_le [Fintype κ] [Nonempty κ] : potential w S ≤ log₂ (card κ) :=
  confusion_le w S (Finset.subset_univ _)

/-- A quotient only withholds information from the observer. -/
theorem potential_le_map [Field F] [Module F V] [Module F V'] [Fintype κ] [Nonempty κ] (f : V →ₗ[F] V') :
    potential w S ≤ potential (fun k => f (w k)) (S.map f) := by
  refine (Law.condEntropy_le_given_comp _ _ _ f).trans_eq ?_
  simp only [map_add]
  rfl

theorem blur_eq [Field F] [Module F V] (d : V) :
    blur F S d = S.entropy - (S.map (Submodule.span F {d}).mkQ).entropy := by
  rw [blur, Law.condEntropy, Law.entropy_map_of_injective _ fun _ _ h => congrArg Prod.fst h]

/-- **Lemma 6.5.** If two different columns are confused, then `S` is blurred along their difference. -/
theorem confusion_le_blur [Field F] [Module F V] [DecidableEq κ] {β : Law κ} {a b : κ} (h : β.support ⊆ {a, b})
    (ne : w a ≠ w b) : confusion w S β ≤ blur F S (w a - w b) := by
  let f := (Submodule.span F {w a - w b}).mkQ
  have same : f (w a) = f (w b) := (Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton_self _)
  conv_rhs => rw [← S.prod_map_fst β]
  -- The total determines `S mod d`, and together with `S` it determines `B`.
  refine (S.prod β).condEntropy_mono _ _ Prod.fst (fun p => f p.1) fun p hp q hq total => ?_
  have hp := h (Law.mem_support_prod.1 hp).2
  have hq := h (Law.mem_support_prod.1 hq).2
  have image : f p.1 + f (w p.2) = f q.1 + f (w q.2) := by simpa only [map_add] using congrArg f total
  rw [show f (w p.2) = f (w q.2) by grind] at image
  exact ⟨add_right_cancel image, by grind⟩

/-- If the observer is also told `Z`, then the uncertainty is the confusion between the columns that `Z` leaves. -/
theorem condEntropy_eq_ex_confusion (ν : Law Ω) (B : Ω → κ) (Z : Ω → α) :
    ((S.prod ν).condEntropy (fun p => B p.2) fun p => (p.1 + w (B p.2), Z p.2)) =
      ν.ex fun ω => confusion w S ((ν.cond (Z · = Z ω)).map B) := by
  rw [Law.condEntropy_given_pair_eq_ex, Law.ex_map, Law.ex_prod']
  refine ν.ex_congr_support fun ω hω => ?_
  have split := Law.prod_cond (μ := S) (ν := ν) (E := fun _ => True) (G := (Z · = Z ω)) (by simp)
    (Law.pr_pos_iff.2 ⟨ω, hω, rfl⟩)
  simp only [true_and, Law.cond_true] at split
  simp only [split, Law.ex_const]
  rfl

/-- **Lemma 6.4.** Let the new summand `u I` be independent of `B`, and suppose that trading `B` for `A` does not change
the law of the summand. Then the summand raises the potential by at least `H(A | I, B) - H(B | I, A, S + w B)`. -/
theorem le_potential_addColumn [Fintype κ] [Nonempty κ] {ν : Law Ω} {π : Law α} (u : α → V) (I : Ω → α) (A B : Ω → κ)
    (independent : (ν.map fun ω => (I ω, B ω)) = π.prod (unif κ))
    (stationary : (ν.map fun ω => u (I ω) + w (B ω) - w (A ω)) = π.map u) :
    potential w S + (ν.condEntropy A fun ω => (I ω, B ω)) -
        (ν.ex fun ω => confusion w S ((ν.cond fun ω' => (I ω', A ω') = (I ω, A ω)).map B)) ≤
      potential w (addColumn u S π) := by
  let H {β : Type} (f : V → Ω → β) : ℝ := ((S.prod ν).map fun p => f p.1 p.2).entropy
  let X (s : V) (ω : Ω) : V := s + u (I ω) + w (B ω)
  have law_of {β : Type} (f : V → α → κ → β) : ((S.prod ν).map fun p => f p.1 (I p.2) (B p.2)) =
      (S.prod (π.prod (unif κ))).map fun p => f p.1 p.2.1 p.2.2 := independent ▸ rfl
  -- Since `X - w A` has the law of the new sum, `A` is no harder to guess from `X` than `B` is.
  have traded : H (fun s ω => (A ω, X s ω)) ≤ log₂ (card κ) + (addColumn u S π).entropy := calc
    _ ≤ H fun s ω => (A ω, s + (u (I ω) + w (B ω) - w (A ω))) :=
      Law.entropy_map_mono _ _ _ (by simp only [Prod.mk.injEq]; grind)
    _ ≤ _ := (Law.entropy_pair_le _ _ _).trans (add_le_add (Law.entropy_le_logb_card _)
      (congrArg (fun μ => (addColumn id S μ).entropy) stationary).le)
  -- Telling the observer `I` makes it easier still.
  have told : H X + H (fun s ω => (s + w (B ω), I ω, A ω)) ≤
      H (fun s ω => (A ω, X s ω)) + H fun s ω => (I ω, s + w (B ω)) :=
    Law.entropy_add_entropy_le _ _ _ _ _ (by grind) (by grind) (by grind)
  have old : H (fun s ω => (I ω, s + w (B ω))) ≤ π.entropy + (addColumn w S (unif κ)).entropy := by
    refine (Law.entropy_pair_le _ _ _).trans_eq ?_
    rw [law_of fun _ i _ => i, law_of fun s _ b => s + w b]
    congr 2 <;> ext φ <;> simp [addColumn, Law.ex_prod]
  have new : H X = (addColumn w (addColumn u S π) (unif κ)).entropy :=
    congrArg Law.entropy (law_of fun s i b => s + u i + w b)
  have whole : H (fun s ω => (B ω, s + w (B ω), I ω, A ω)) = S.entropy + (ν.map fun ω => (A ω, I ω, B ω)).entropy :=
    ((S.prod ν).entropy_map_congr _ (fun p => (p.1, A p.2, I p.2, B p.2)) (by grind)).trans
      (S.entropy_prod (ν.map fun ω => (A ω, I ω, B ω)))
  rw [← condEntropy_eq_ex_confusion w S ν B fun ω => (I ω, A ω)]
  simp only [potential, confusion_eq, Law.condEntropy, independent, Law.entropy_prod, Law.entropy_unif]
  simp only [H] at traded told old new whole
  linarith

end ThreeQueryLCC.Linear
