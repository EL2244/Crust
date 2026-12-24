import CostOfPrivacy.Definitions
import Shared.Probability.Basic

/-!
# Pieces of different executions fit together (Lemma 6.4)

We use the rectangle property in its cut-and-paste form. Take each party from an execution of its own. If every two
of them agree about the channel between them, then together they form an execution, in which none notices a change.
The product form follows, and is `Protocol.rectangle` in `Transcript`.
-/

namespace CostOfPrivacy

/-- If `V` has the same distribution in two experiments, so does anything that `V` determines. -/
theorem map_eq_of_determined {Ω α β : Type} {μ ν : Law Ω} {V : Ω → α} (same : μ.map V = ν.map V) (W : Ω → β)
    (determined : W.FactorsThrough V) : μ.map W = ν.map W := by
  have := μ.nonempty.map W
  obtain ⟨g, rfl⟩ := (Function.factorsThrough_iff W).1 determined
  exact congrArg (Law.map · g) same

theorem pr_eq_of_determined {Ω α : Type} {μ ν : Law Ω} {V : Ω → α} (same : μ.map V = ν.map V) (E : Ω → Prop)
    (determined : ∀ a b, V a = V b → E a → E b) : μ.pr E = ν.pr E :=
  congrArg (Law.pr · id) <| map_eq_of_determined same E fun a b h => propext ⟨determined a b h, determined b a h.symm⟩

/-- A function that ignores each single coordinate outside `s` ignores them all: change them one at a time. -/
theorem dependsOn_of_forall_compl {ι α β : Type} [Fintype ι] [DecidableEq ι] {F : (ι → α) → β} {s : Set ι}
    (ignores : ∀ j ∉ s, DependsOn F {j}ᶜ) : DependsOn F s := by
  intro x x' same
  suffices ∀ T : Finset ι, F x = F (T.piecewise x' x) by simpa using this .univ
  intro T
  induction T using Finset.induction with
  | empty => simp
  | insert j T new ih =>
    rw [ih, Finset.piecewise_insert]
    by_cases inside : j ∈ s
    · rw [← same j inside, ← T.piecewise_eq_of_notMem x' x new, Function.update_eq_self]
    · exact ignores j inside fun i hi => (Function.update_of_ne hi _ _).symm

namespace Protocol

variable {k n t : ℕ} {R M : Type} {π : Protocol k n R M} {e e' : π.Execution} {i j : Fin k}

theorem run_eq (D : Correlation k R) (x : Inputs k n) :
    π.run D x = D.bind fun r => (Law.pi π.coins).map fun c j => ⟨x j, r j, c j⟩ := rfl

theorem mem_support_run {D : Correlation k R} {x : Inputs k n} : e ∈ (π.run D x).support ↔
    (∀ j, (e j).input = x j) ∧ (fun j => (e j).dealt) ∈ D.support ∧ ∀ j, (e j).coins ∈ (π.coins j).support := by
  simp only [run_eq, Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi]
  constructor
  · rintro ⟨r, hr, c, hc, rfl⟩
    exact ⟨fun _ => rfl, hr, hc⟩
  · rintro ⟨hx, hr, hc⟩
    exact ⟨_, hr, _, hc, funext fun j => Start.ext (hx j).symm rfl rfl⟩

/-- The empty set of parties sees nothing. -/
theorem viewOf_empty (D : Correlation k R) (x x' : Inputs k n) : π.viewOf D ∅ x = π.viewOf D ∅ x' :=
  have nothing (x) : π.viewOf D ∅ x = Law.pure isEmptyElim :=
    (Law.map_congr _ fun _ => Subsingleton.elim _ _).trans (Law.map_const _ _)
  (nothing x).trans (nothing x').symm

theorem received_succ : π.received e (t + 1) j = (fun i => π.message e t i j) :: π.received e t j := rfl

theorem received_eq_iff :
    π.received e t j = π.received e' t j ↔ ∀ s < t, ∀ i, π.message e s i j = π.message e' s i j := by
  induction t with
  | zero => simp [received]
  | succ t ih => rw [received_succ, received_succ, List.cons.injEq, ih, funext_iff, Nat.forall_lt_succ_right, and_comm]

theorem traffic_eq_iff : π.traffic e t i j = π.traffic e' t i j ↔
    ∀ s < t, π.message e s i j = π.message e' s i j ∧ π.message e s j i = π.message e' s j i := by
  simp [traffic]

theorem channel_eq_comm (h : π.channel e i j = π.channel e' i j) : π.channel e j i = π.channel e' j i :=
  traffic_eq_iff.2 fun s hs => (traffic_eq_iff.1 h s hs).symm

/-- A view amounts to what the party started with and the transcripts of its channels. -/
theorem view_eq_iff : π.view e j = π.view e' j ↔ e j = e' j ∧ ∀ i ≠ j, π.channel e i j = π.channel e' i j := by
  rw [view, view, View.mk.injEq, received_eq_iff]
  refine and_congr_right fun start => ?_
  have sent {s} (h : ∀ r < s, ∀ i, π.message e r i j = π.message e' r i j) (i) :
      π.message e s j i = π.message e' s j i := by
    rw [message, message, start, received_eq_iff.2 h]
  refine ⟨fun h i _ => traffic_eq_iff.2 fun s hs => ⟨h s hs i, sent (fun r hr => h r (hr.trans hs)) i⟩, fun h s => ?_⟩
  induction s using Nat.strong_induction_on with | _ s ih =>
  intro hs i
  by_cases self : i = j
  · rw [self]; exact sent (fun r hr => ih r hr (hr.trans hs)) j
  · exact (traffic_eq_iff.1 (h i self) s hs).1

/-- **Cut and paste.** -/
theorem view_paste (e : Fin k → π.Execution) (agree : ∀ i j, i ≠ j → π.channel (e i) i j = π.channel (e j) i j)
    (j : Fin k) : π.view (fun j => e j j) j = π.view (e j) j := by
  suffices ∀ t ≤ π.rounds, ∀ j, π.received (fun j => e j j) t j = π.received (e j) t j from
    View.ext rfl (this _ le_rfl j)
  intro t
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    intro ht j
    rw [received_succ, received_succ, ih (by omega) j]
    refine congrArg (· :: _) (funext fun i => ?_)
    have : π.message (fun j => e j j) t i j = π.message (e i) t i j := by rw [message, message, ih (by omega) i]
    by_cases self : i = j
    · rw [this, self]
    · exact this.trans (traffic_eq_iff.1 (agree i j self) t ht).1

end Protocol

end CostOfPrivacy
