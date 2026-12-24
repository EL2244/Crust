import Garbling.Blind.Decoupling.Decoys
import Garbling.Blind.Potentials

/-!
# The aborts at the end of a decoupling step (D4)

After the learning, only evaluations that are not programmed can be heavy. There are few of them, because a view that
held many would hold a doubleton (Lemma A.10(c)). We abort the views that would have to run a circuit twice, which is
rule (iii). In the place of rules (i) and (ii), we abort all views in the rare case that the learning has failed.
-/

noncomputable section
namespace Garbling.Blind
open Classical

variable {σ : Setting}

/-- The view holds the doubleton `{e, e'}`. -/
def Board.Doubleton (B : Board σ) (w : View σ) (e e' : GarbledPair) : Prop := e ≠ e' ∧ ∃ z, B.Owns w z e ∧ B.Owns w z e'

namespace State
variable (S : State σ) (ε₁ ε₂ ρ : ℝ)

/-- The learning has done what it should: plain queries and doubletons have weight at most `ε₁`, and no query has weight
above `ρ`, apart from the deferred ones. -/
structure Learned : Prop where
  plain : ∀ p, ∀ q ∉ S.board.deferred, S.board.Plain q → S.weight p q ≤ ε₁
  doubletons : ∀ p e e', (S.law p).pr (S.board.Doubleton · e e') ≤ ε₁
  light : ∀ p, S.Light p ρ

/-- The set `W` of evaluations that are to be programmed. It is empty if the learning has failed. -/
def pending : Finset GarbledPair :=
  ((queriesUpTo σ.n).preimage .eval (Set.injOn_of_injective fun _ _ => Query.eval.inj)).filter fun e =>
    S.Learned ε₁ ρ ∧ e ∉ S.board.prog ∧ .eval e ∉ S.board.deferred ∧ ∃ p, ε₂ < S.weight p (.eval e)

/-- The state after the aborts. -/
def cleanup : State σ := S.abortIf fun _ w => ¬S.Learned ε₁ ρ ∨ S.board.RunsTwice w (S.pending ε₁ ε₂ ρ)

/-- The law of the state after a whole decoupling step. -/
def decoupled (S : State σ) (P : Seating) (ε₂ ρ : ℝ) : Law (State σ) :=
  (S.crowd P).runs.map fun r => (S.learn P r.final).cleanup P.threshold ε₂ ρ

variable {S ε₁ ε₂ ρ} {e : GarbledPair} {h k : ℕ}

theorem mem_pending : e ∈ S.pending ε₁ ε₂ ρ ↔ (Query.eval e).length ≤ σ.n ∧
    S.Learned ε₁ ρ ∧ e ∉ S.board.prog ∧ .eval e ∉ S.board.deferred ∧ ∃ p, ε₂ < S.weight p (.eval e) := by
  simp only [pending, Finset.mem_filter, Finset.mem_preimage, mem_queriesUpTo]

/-- A given evaluation rarely shares a private circuit with another that is, or is about to be, programmed. -/
theorem Learned.pr_partner_le (learned : S.Learned ε₁ ρ) (few : S.board.prog.card ≤ k) {W : Finset GarbledPair}
    (small : W.card ≤ h) (p : Party) (e : GarbledPair) :
    ((S.law p).pr fun w => ∃ e' ∈ W ∪ S.board.prog, S.board.Doubleton w e e') ≤ (h + k) * ε₁ :=
  ((S.law p).pr_exists_mem_le_card_mul _ fun e' _ => learned.doubletons p e e').trans (mul_le_mul_of_nonneg_right
    (mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add small few))
    ((Law.pr_nonneg _ _).trans (learned.doubletons p e e)))

/-- The weights of `h` evaluations add up to little more than `n`, since a view holds at most `n` that have no
partner. -/
theorem Learned.sum_weight_le (learned : S.Learned ε₁ ρ) (proper : S.Proper) (few : S.board.prog.card ≤ k)
    {W : Finset GarbledPair} (card : W.card = h) (free : ∀ e ∈ W, .eval e ∉ S.board.deferred) (p : Party) :
    ∑ e ∈ W, S.weight p (.eval e) ≤ σ.n + h * ((h + k) * ε₁) := by
  let Paired (e : GarbledPair) (w : View σ) := ∃ e' ∈ W ∪ S.board.prog, S.board.Doubleton w e e'
  have single : ∑ e ∈ W, (S.law p).pr (fun w => ¬Paired e w ∧ S.board.Holds w (.eval e)) ≤ σ.n := by
    rw [← (S.law p).ex_card_filter W fun e w => ¬Paired e w ∧ S.board.Holds w (.eval e)]
    refine Law.ex_le_const_support _ fun w mem => Nat.cast_le.2 (le_trans (Finset.card_le_card fun e he => ?_)
      ((proper.views p w mem).card_held_le (W := W.filter (¬Paired · w)) ?_
        fun e he => free e (Finset.mem_filter.1 he).1))
    · simpa only [Finset.mem_filter, and_assoc] using he
    · rintro ⟨z, e, he, e', he', ne, owns⟩
      exact (Finset.mem_filter.1 he).2
        ⟨e', Finset.mem_union.2 ((Finset.mem_union.1 he').imp_left fun h => (Finset.mem_filter.1 h).1), ne, z, owns⟩
  have paired := Finset.sum_le_sum fun e (_ : e ∈ W) => learned.pr_partner_le few card.le p e
  rw [Finset.sum_const, card, nsmul_eq_mul] at paired
  refine le_trans ?_ (add_le_add single paired)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => Law.pr_le_add _ fun w holds =>
    (Classical.em (Paired e w)).symm.imp_left (⟨·, holds⟩)

/-- **The set `W` is small** (Lemma A.10(c)). If it had `h` members, their weights would add up to `h ε₂`. -/
theorem Proper.card_pending_le (proper : S.Proper) (few : S.board.prog.card ≤ k)
    (room : 2 * (σ.n + h * ((h + k) * ε₁)) < h * ε₂) : (S.pending ε₁ ε₂ ρ).card ≤ h := by
  by_contra many
  obtain ⟨e₀, mem⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt (not_le.1 many))
  obtain ⟨W, sub, card⟩ := Finset.exists_subset_card_eq (not_le.1 many).le
  have each := (mem_pending.1 mem).2.1.sum_weight_le proper few card fun e he => (mem_pending.1 (sub he)).2.2.2.1
  have heavy := Finset.sum_le_sum (s := W) (f := fun _ => ε₂)
    (g := fun e => S.weight .alice (.eval e) + S.weight .bob (.eval e)) fun e he => by
      obtain ⟨p, lt⟩ := (mem_pending.1 (sub he)).2.2.2.2
      cases p <;> linarith [S.weight_nonneg .alice (.eval e), S.weight_nonneg .bob (.eval e)]
  rw [Finset.sum_const, card, nsmul_eq_mul, Finset.sum_add_distrib] at heavy
  linarith [each .alice, each .bob]

/-- If the learning has succeeded, few views are aborted. -/
theorem Learned.pr_runsTwice_le (learned : S.Learned ε₁ ρ) (few : S.board.prog.card ≤ k) {W : Finset GarbledPair}
    (small : W.card ≤ h) (p : Party) : (S.law p).pr (S.board.RunsTwice · W) ≤ W.card * ((h + k) * ε₁) :=
  le_trans (Law.pr_mono _ fun _ ⟨z, e, he, e', he', ne, owns⟩ => ⟨e, he, e', he', ne, z, owns⟩)
    ((S.law p).pr_exists_mem_le_card_mul W fun e _ => learned.pr_partner_le few small p e)

/-- After the aborts, a bound on a weight holds whether or not the learning has succeeded. -/
theorem weight_cleanup_le {p : Party} {q : Query} {ε : ℝ} (nonneg : 0 ≤ ε) (le : S.Learned ε₁ ρ → S.weight p q ≤ ε) :
    (S.cleanup ε₁ ε₂ ρ).weight p q ≤ ε := by
  by_cases learned : S.Learned ε₁ ρ
  · exact weight_abortIf_le.trans (le learned)
  · exact (weight_abortIf.trans (Law.pr_eq_zero _ fun _ h => h.1 (.inl learned))).trans_le nonneg

/-- **Lemma A.10(c).** After the aborts, all that is still heavy is in `W`, and no view would run a circuit twice. -/
theorem Proper.decoupled (proper : S.Proper) (h₁ : 0 ≤ ε₁) (le : ε₁ ≤ ε₂) :
    (S.cleanup ε₁ ε₂ ρ).Decoupled (S.pending ε₁ ε₂ ρ) ε₁ ε₂ where
  fresh e mem := by
    obtain ⟨short, -, prog, -, p, lt⟩ := mem_pending.1 mem
    exact ⟨prog, (proper.of_weight_pos ((h₁.trans le).trans_lt lt)).1, short⟩
  plain p q deferred plain := weight_cleanup_le h₁ fun learned => learned.plain p q deferred plain
  rest p e out deferred := weight_cleanup_le (h₁.trans le) fun learned => not_lt.1 fun lt => out <| mem_pending.2
    ⟨(proper.of_weight_pos ((h₁.trans le).trans_lt lt)).2, learned,
      fun prog => ((learned.plain p _ deferred (Board.plain_eval.2 prog)).trans le).not_gt lt, deferred, p, lt⟩
  once p w mem := by
    obtain ⟨w, -, rfl⟩ := Law.mem_support_map.1 mem
    unfold View.abortIf
    split_ifs with bad
    · exact fun ⟨_, _, _, _, _, _, owns, _⟩ => Board.not_owns_abort owns
    · exact fun twice => bad (.inr twice)

end State
end Garbling.Blind
