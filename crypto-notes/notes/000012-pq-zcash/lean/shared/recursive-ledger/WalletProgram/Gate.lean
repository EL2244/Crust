import WalletProgram.ProgramRuns
import WalletProgram.ShellFront
/-! What the shell calls is a chain of steps of a run, so Run.safe and Run.consent speak of each of its outputs. Inserted drops add no word. -/
namespace LedgerRules.ConsentProgram
variable {E : Env} {T : E.I → Option (HostCore.Ch E.sys)} {c : Ctx E}
/-- o is an output of a step from a state of a run whose words lie in W, on a drop, a look or i -/
def From (T : E.I → Option (HostCore.Ch E.sys)) (c : Ctx E) (W : List (E.I × E.I × E.P)) (i : In E) (o : Out E) : Prop :=
  ∃ s W' j, Run T s W' ∧ W' ⊆ W ∧ (j = i ∨ j = .user .look ∨ ∃ r, j = .user (.drop r)) ∧ o ∈ (step c s j).2
theorem words_drop {s : State E} {r W} : words c s (.user (.drop r)) W ⊆ W := fun p m => by
  rcases List.mem_append.1 m with m | m; exact nomatch (List.mem_filter.1 m).2
  split at m; cases m; exact (List.mem_filter.1 m).1
theorem drops {W i} (l : List E.Q) : ∀ (r : R E) W', Run T r.1 W' → W' ⊆ W → (∀ o ∈ r.2, From T c W i o) →
    let x := l.foldl (fun r q => r.then fun s => step c s (.user (.drop q.rid))) r; (∃ V, Run T x.1 V ∧ V ⊆ W) ∧ ∀ o ∈ x.2, From T c W i o := by
  induction l with
  | nil => exact fun r W' a b d => ⟨⟨_, a, b⟩, d⟩
  | cons q l ih => exact fun r W' a b d => ih _ _ (a.step c _ nofun) (words_drop.trans b) fun o m => (List.mem_append.1 m).elim (d o) fun m => ⟨_, _, _, a, b, .inr (.inr ⟨_, rfl⟩), m⟩
/-- d.1: the state after the drops; its words V lie in W; then one step on i or look, whose words are the new ones -/
theorem gate_run {s W t i} (r : Run T s W) (ok : i.chain = true → ∀ s, InOk T (X0 E) c (wk c s) [] i) :
    let d := each (waived c s t i ++ (hit s fun _ => true).filter (!·.stop)) s fun q s => step c s (.user (.drop q.rid))
    ∃ V j, Run T d.1 V ∧ V ⊆ W ∧ (j = i ∨ j = .user .look) ∧ (gate c s t i).1 = (step c d.1 j).1 ∧ Run T (gate c s t i).1 (words c d.1 j V) ∧
      ∀ o ∈ (gate c s t i).2, (o ∈ d.2 ∧ From T c W (.user .look) o) ∨ o ∈ (step c d.1 j).2 ∨ o = .note "look-again" := by
  intro d
  obtain ⟨⟨V, a, b⟩, z⟩ := drops (c := c) (i := .user .look) (waived c s t i ++ (hit s fun _ => true).filter (!·.stop)) (s, []) W r (fun _ => id) nofun
  obtain ⟨j, e, u, v⟩ := front_step c d.1 t i
  refine ⟨V, j, a, b, u, e, (show (gate c s t i).1 = _ from e) ▸ a.step c j (by rcases u with rfl | rfl; exact fun h => ok h _; nofun), fun o m => ?_⟩
  exact (List.mem_append.1 m).imp (fun m => ⟨m, z o m⟩) (v o)
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.gate_run
