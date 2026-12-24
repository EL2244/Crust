import OTCombiners.Conversation.Pasting
import OTCombiners.Background.Fibers
/-!
# The run stays typical

This is the adaptive union bound in Lemma 6.2. Whatever has happened so far depends only on the values that have been
seen, so each new item brings an accident with probability at most `δ`.
-/
noncomputable section
namespace OTCombiners
open Cryptography

variable {Item Val Msg Ann A B X : Type} {Typical : (Item → Val) → Set Item → Prop} {δ : ℝ}

theorem Keeps.final {I : Set Item → Prop} {ω : Item → Val} {K : Set Item} {alg : QueryAlg Item Val X}
    (h : Keeps I ω K alg) (start : I K) : I (K ∪ items (alg.trace ω)) := by
  induction alg generalizing K with
  | ret _ => simpa using start
  | ask x k ih => simpa [Set.insert_union] using ih _ h.2 h.1

/-- An algorithm with `n` queries spoils a typical run with probability at most `n δ`, given any event about the
past. -/
theorem Stable.pr_not_keeps_le {μ : Law (Item → Val)} (stable : Stable μ δ Typical) (independent : IndependentValues μ)
    (nonneg : 0 ≤ δ) {alg : QueryAlg Item Val X} {n : ℕ} (few : alg.AtMost n) {K : Set Item} {E : (Item → Val) → Prop}
    (past : DependsOn E K) : (μ.pr fun ω => E ω ∧ Typical ω K ∧ ¬ Keeps (Typical ω) ω K alg) ≤ n * δ * μ.pr E := by
  induction alg generalizing n K E with
  | ret _ => simpa [Keeps] using mul_nonneg (mul_nonneg n.cast_nonneg nonneg) (μ.pr_nonneg E)
  | ask x k ih =>
    obtain _ | n := n
    · exact few.elim
    obtain ⟨Accident, unseen, rare, harmless⟩ := stable.insert K x
    have now : (μ.pr fun ω => E ω ∧ Accident ω) ≤ μ.pr E * δ :=
      (independent K _ _ past unseen).trans_le (mul_le_mul_of_nonneg_left rare (μ.pr_nonneg E))
    have later : (μ.pr fun ω => E ω ∧ Typical ω (Insert.insert x K) ∧
        ¬ Keeps (Typical ω) ω (Insert.insert x K) (k (ω x))) ≤ n * δ * μ.pr E := by
      refine pr_le_mul_of_fibers μ (· x) (mul_nonneg n.cast_nonneg nonneg) fun ω₀ _ => ?_
      refine le_trans (μ.pr_mono fun ω ⟨value, e, typical, fails⟩ => ⟨⟨value, e⟩, typical, value ▸ fails⟩)
        (ih (ω₀ x) (few _) (K := Insert.insert x K) (E := fun ω => ω x = ω₀ x ∧ E ω) ?_)
      exact fun ω ω' same => congrArg₂ (· = ω₀ x ∧ ·) (same x (.inl rfl)) (past fun y hy => same y (.inr hy))
    refine (μ.pr_le_add ?_).trans ((add_le_add now later).trans_eq (by push_cast; ring))
    rintro ω ⟨e, typical, fails⟩
    exact (em (Accident ω)).imp (⟨e, ·⟩) fun none =>
      ⟨e, harmless ω typical none, fun h => fails ⟨harmless ω typical none, h⟩⟩

namespace Conversation
variable (C : Conversation Item Val Msg Ann A B)

/-- The items that have been seen by time `i`. -/
abbrev seenAt (i : ℕ) (w : Run Item Val A B) : Set Item := seen (C.state i w).history.published (C.state i w).memory

variable (Typical) in
/-- The run is typical at time `i`, but the next move or the next step spoils it. -/
def Spoiled (i : ℕ) (w : Run Item Val A B) : Prop :=
  Typical w.2 (C.seenAt i w) ∧
    ¬ (Keeps (Typical w.2) w.2 (C.seenAt i w) (C.nextMove (C.state i w) w.1) ∧ Typical w.2 (C.seenAt (i + 1) w))

theorem seen_afterMove (P : Memory Item Val) (st : State Item Val Msg Ann) (w : Run Item Val A B) :
    seen P (C.afterMove st w) = seen P st.memory ∪ items ((C.nextMove st w.1).trace w.2) := by
  ext x
  simp only [seen, afterMove, Party.exists_iff, Set.mem_ofPred_eq, Set.mem_union]
  cases C.mover st.history <;> simp <;> tauto

variable {C}

/-- The bound for an algorithm that is chosen according to the present state. -/
theorem Admissible.pr_not_keeps_le (hC : C.Admissible) (stable : Stable C.values δ Typical) (nonneg : 0 ≤ δ) (i : ℕ)
    (alg : State Item Val Msg Ann → A × B → QueryAlg Item Val X) {n : ℕ} (few : ∀ st s, (alg st s).AtMost n) :
    (C.runs.pr fun w =>
      Typical w.2 (C.seenAt i w) ∧ ¬ Keeps (Typical w.2) w.2 (C.seenAt i w) (alg (C.state i w) w.1)) ≤ n * δ := by
  rw [runs, Law.pr_prod]
  refine Law.ex_le_const _ fun s => le_of_le_of_eq (b := n * δ * C.values.pr fun _ => True) ?_ (by simp)
  refine pr_le_mul_of_fibers _ (fun ω => C.state i (s, ω)) (mul_nonneg n.cast_nonneg nonneg) fun ω₀ _ => ?_
  simp only [and_true]
  refine le_trans (Law.pr_mono _ fun ω ⟨same, h⟩ => ⟨same, ?_⟩) (stable.pr_not_keeps_le hC.independent nonneg
    (few (C.state i (s, ω₀)) s) (hC.dependsOn_state i s (C.state i (s, ω₀))))
  rwa [← same]

/-- A move touches at most `t` items, and a public step one. -/
theorem Admissible.pr_spoiled_le (hC : C.Admissible) (stable : Stable C.values δ Typical) (nonneg : 0 ≤ δ) (i : ℕ) :
    C.runs.pr (C.Spoiled Typical i) ≤ (C.t + 1) * δ := by
  let publication : Step Item → QueryAlg Item Val Unit
    | .publish x => .ask x fun _ => .ret ()
    | _ => .ret ()
  have moving := hC.pr_not_keeps_le stable nonneg i C.nextMove fun _ _ => hC.touches _ _ _ _
  have publishing := hC.pr_not_keeps_le stable nonneg i (fun st _ => publication (C.rule (C.state i) st.history))
    (n := 1) fun st _ => by cases C.rule (C.state i) st.history <;> simp [publication]
  refine (Law.pr_le_add _ fun w ⟨typical, spoiled⟩ => ?_).trans
    ((add_le_add moving publishing).trans_eq (by push_cast; ring))
  simp only [typical, true_and, ← not_and_or]
  rintro ⟨move, publish : Keeps _ _ _ (publication (C.step i w))⟩
  refine spoiled ⟨move, ?_⟩
  rw [seenAt, state_succ]
  cases step : C.step i w with
  | publish x =>
    rw [step] at publish
    refine (congrArg (Typical w.2) ?_).mp publish.1
    ext y
    simp [advance, seen, History.published, or_assoc]
  | move => exact (congrArg (Typical w.2) (C.seen_afterMove _ _ w)).mpr (move.final typical)
  | wait => exact typical

end Conversation
end OTCombiners
