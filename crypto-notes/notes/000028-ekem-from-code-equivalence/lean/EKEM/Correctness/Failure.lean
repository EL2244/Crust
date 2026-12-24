import EKEM.Correctness.Aborts
import EKEM.Correctness.Counting

/-! # The probability of failure (Proposition 10.3)

Undo the mask and the secret map, so that the two public codes are the same. Almost always the halves are balanced, the
code passes the test of key generation, and its small subcodes have few zeros. Then nothing aborts, and the message is a
candidate unless the code contains four independent words with prescribed zeros. The expected number of these is about
`16 * (37 + 3) * 37 ^ (99 - 172)`. -/

noncomputable section
namespace EKEM
open Matrix Finset

variable {C : Submodule F Word} {T : Matrix (Fin R) (Fin R) F} {g : Mask n} {J I : Finset (Fin n)}

/-- The positions that the mask takes into `J`. -/
def unmasked (g : Mask n) (J : Finset (Fin n)) : Finset (Fin n) := J.map g.perm.symm.toEmbedding

/-- Alice's equations are those of the ciphertext in which the two codes are the same. -/
theorem makeSpaces_unmask (θ : Word) (a : Isometries Block) (K : Message)
    (regular : Regular (withPad C θ) (unmasked g J) (withPad C θ) I ∧
      Regular (withPad C θ) (unmasked g J) (withPad C θ) (unmasked g J)ᶜ) :
    ∃ S, makeSpaces (withPad C θ) (move g id a (withPad C θ)) J I K = some S ∧
      S.candidates a = (plainSpaces C θ (unmasked g J) I K).candidates id := by
  have hJ (i) : g.perm i ∈ J ↔ i ∈ unmasked g J := by simp [unmasked, Equiv.symm_apply_eq]
  generalize unmasked g J = J' at *
  have hJ' (i) : g.perm i ∈ Jᶜ ↔ i ∈ J'ᶜ := by simp [hJ]
  have across {A B A' X X'} (h : ∀ i, g.perm i ∈ B ↔ i ∈ A) (y y' τ) :
      ((a y, y'), τ) ∈ join (move g id a X) B X' A' ↔ ((y, y'), τ) ∈ join X A X' A' := by
    conv_lhs => rw [← move_one X']
    exact mem_join_move (g' := 1) 1 a 1 h fun _ => .rfl
  have within {X} (y y' τ) :
      ((a y, a y'), τ) ∈ join (move g id a X) J (move g id a X) Jᶜ ↔ ((y, y'), τ) ∈ join X J' X J'ᶜ :=
    mem_join_move 1 a a hJ hJ'
  have first : Regular (move g id a (withPad C θ)) J (move 1 id id (withPad C θ)) I :=
    (regular_move (g' := 1) 1 a 1 hJ fun _ => .rfl).2 regular.1
  rw [move_one] at first
  refine ⟨_, ite_eq_left ⟨first, (regular_move 1 a a hJ hJ').2 regular.2⟩, ?_⟩
  suffices same : ∀ K' j, Spaces.Solves ⟨join (move g id a (withPad C θ)) J (withMessage K (withPad C θ)) I,
      join (move g id a (withPad C θ)) Jᶜ (withMessage K (withPad C θ)) Iᶜ,
      join (move g id a (withPad C θ)) J (move g id a (withPad C θ)) Jᶜ⟩ a K' j ↔
      (plainSpaces C θ J' I K).Solves id K' j by
    simp only [Spaces.candidates, same]
  intro K' j
  match j with
  | 0 | 2 => simp only [Spaces.Solves, plainSpaces, sent, across hJ, across hJ', id]
  | 1 | 3 =>
    refine a.bijective.2.forall.trans ?_
    simp only [within]
    simp only [Spaces.Solves, plainSpaces, sent, across hJ, across hJ', id]

/-- The typical case, in which nothing aborts. -/
def Typical (T : Matrix (Fin R) (Fin R) F) (g : Mask n) (J I : Finset (Fin n)) : Prop :=
  (∀ t, Keyable (move g id id (graph T t))) ∧ Spread J I (matrixCode T) ∧ Spread J Jᶜ (matrixCode T)

theorem pr_not_typical : (uniformMatrix.pr fun T => ¬ Typical T g J I) ≤ 16 / 37 ^ 200 :=
  (Law.pr_le_add _ fun _ => not_and_or.1).trans <| (add_le_add (pr_not_keyable g) <|
    (Law.pr_le_add _ fun _ => not_and_or.1).trans (add_le_add (pr_not_spread _ _) (pr_not_spread _ _))).trans
      (by norm_num)

theorem Typical.completes (h : Typical T g (unmasked g J) I) (skew : Tᵀ = -T) (balanced : Balanced (unmasked g J) I) :
    Completes T g J I fun sk K S => K ∉ S.candidates sk.a → HasQuadruple (unmasked g J) I (matrixCode T) := by
  intro seed t K length
  have hC := selfDual_matrixCode skew
  obtain ⟨sk, key⟩ := Option.isSome_iff_exists.1 ((makeKey_isSome (isSelfDual_graph skew t) length).2 (h.1 t))
  obtain ⟨valid, -, second⟩ := makeKey_spec key
  obtain ⟨S, spaces, same⟩ := makeSpaces_unmask (parts.symm (0, t)) valid.toIsometry K
    (regular_of_spread hC balanced h.2.1 h.2.2)
  refine ⟨sk, S, key, by rw [second, graph_eq_withPad]; exact spaces, fun fail => ?_⟩
  exact hasQuadruple_of_failure (θ := parts.symm (0, t)) (K := K) hC (same ▸ fail)

theorem Completes.mono {P Q} (h : Completes T g J I P) (imp : ∀ sk K S, P sk K S → Q sk K S) : Completes T g J I Q :=
  fun seed t K length => let ⟨sk, S, key, spaces, h⟩ := h seed t K length; ⟨sk, S, key, spaces, imp _ _ _ h⟩

/-- It is enough to bound a probability for balanced halves. -/
theorem pr_le_of_balanced (g : Mask n) {E : Matrix (Fin R) (Fin R) F → Finset (Fin n) → Finset (Fin n) → Prop} {ε : ℝ}
    (pos : 0 ≤ ε) (h : ∀ J I, Balanced (unmasked g J) I → uniformMatrix.pr (E · J I) ≤ ε) :
    (uniformMatrix.ex fun T => (uniformHalf.prod uniformHalf).pr fun p => E T p.1 p.2) ≤ ε + 2 * (1 / 2 ^ 1100) := by
  refine (Law.ex_comm ..).trans_le ((Law.ex_prod ..).trans_le (Law.ex_le_const_support _ fun J hJ => ?_))
  exact (Law.ex_le_add_pr _ pos (fun I => Law.pr_le_one _ (E · J I)) fun I good => h J I (not_not.1 good)).trans
    (add_le_add le_rfl (pr_not_balanced ((card_map _).trans (mem_support_uniformHalf.1 hJ))))

set_option exponentiation.threshold 1100

/-- **Proposition 10.3**, the aborts. -/
theorem pr_aborts (g : Mask n) :
    (uniformMatrix.ex fun T => (uniformHalf.prod uniformHalf).pr fun p => Aborts T g p.1 p.2) ≤ 1 / 2 ^ 1000 := by
  refine (pr_le_of_balanced g (E := (Aborts · g)) (ε := 16 / 37 ^ 200) (by positivity) fun J I balanced => ?_).trans
    (by norm_num)
  refine (Law.pr_mono_support _ fun T hT => mt fun typical : Typical T g (unmasked g J) I => ?_).trans pr_not_typical
  exact (typical.completes (mem_support_uniformMatrix.1 hT).1 balanced).mono fun _ _ _ _ => trivial

/-- **Proposition 10.3.** The bound is below `2 ^ (-370.9)`. -/
theorem pr_fails (g : Mask n) :
    (uniformMatrix.ex fun T => (uniformHalf.prod uniformHalf).pr fun p => Fails T g p.1 p.2) ≤ 0.535 / 2 ^ 370 := by
  refine (pr_le_of_balanced g (E := (Fails · g)) (ε := 16 / 37 ^ 200 + 16 * 40.3 / 37 ^ 73) (by positivity)
    fun J I balanced => ?_).trans (by norm_num)
  refine le_trans (Law.pr_mono_support _ fun T hT fails => ?_)
    ((Law.pr_or_le _ _ _).trans
      (add_le_add (pr_not_typical (g := g) (J := unmasked g J) (I := I)) (pr_hasQuadruple balanced)))
  refine imp_iff_not_or.1 fun typical => ⟨typical.2.1, by_contra fun none => fails ?_⟩
  exact (typical.completes (mem_support_uniformMatrix.1 hT).1 balanced).mono fun _ _ _ h => by_contra (none ∘ h)

end EKEM
