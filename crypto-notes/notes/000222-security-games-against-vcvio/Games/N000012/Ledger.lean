import Join.RealCalls
import Games.N000012.LedgerTrees
/-! Note 000012, logged ledger: the attacker's type, its lazily sampled oracle and its budget against the layer. -/
open Sylvanite ENNReal LoggedLedger TapeTheorems
open scoped Classical
namespace Games.N000012.Ledger
variable {W A O Ω : Type}

/-- An attacker of the note as a program. -/
noncomputable def up : Wp W A O → Comp W (fun _ => A) O
  | .done o => .pure o
  | .coin _ ν k => .sample (law ν) fun i => up (k i)
  | .ask w k => .query w fun a => up (k a)

/-- A program with dice as an attacker of the note. -/
noncomputable def back : Dice W (fun _ => A) O → Wp W A O
  | .pure o => .done o
  | .unif n k => .coin (n + 1) (Law.uniform _) fun i => back (k i)
  | .query w k => .ask w fun a => back (k a)

theorem up_back (d : Dice W (fun _ => A) O) : up (back d) = dice d := by
  induction d <;> simp_all [up, back, dice, law_uniform]

/-- The budget: `n` queries, of weight `m` in all. -/
theorem costs_iff (c : W → ℕ) (p : Wp W A O) (n m : ℕ) : p.Costs c n m ↔ (up p).QBound n ∧ (up p).Cost c m := by
  induction p generalizing n m with
  | done o => exact ⟨fun _ => ⟨.pure _ _, .pure _ _⟩, fun _ => trivial⟩
  | coin k ν nx ih => simp only [Wp.Costs, up, cost_sample, ih, forall_and]
  | ask w nx ih => simp only [Wp.Costs, up, cost_query, ih, forall_and, Nat.lt_iff_add_one_le]; tauto

variable [Fintype A]

theorem val_nonneg (μ : W → Law A) {k} (h : ∀ tr o, 0 ≤ k tr o) (p : Wp W A O) (tr) : 0 ≤ p.val μ k tr := by
  have E : ∀ {Ω} [Fintype Ω] (L : Law Ω) {g : Ω → ℝ}, (∀ ω, 0 ≤ g ω) → 0 ≤ L.E g := fun L _ h =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (L.nonneg ω) (h ω)
  induction p generalizing tr with
  | done o => exact h ..
  | coin _ ν _ ih => exact E _ fun _ => ih ..
  | ask w nx ih => rw [Wp.val]; cases tr w; exacts [E _ fun _ => ih .., ih ..]

/-- `val` is the mean over a run against the lazily sampled oracle. -/
theorem val_eq (μ : W → Law A) {k} (h : ∀ tr o, 0 ≤ k tr o) (p : Wp W A O) (L : Sylvanite.Log W fun _ => A) :
    ENNReal.ofReal (p.val μ k L.get) = Ex ((up p).run (ro fun w => law (μ w)) L) fun r => ENNReal.ofReal (k r.2.get r.1) := by
  induction p generalizing L with
  | done o => simp [Wp.val, up, Comp.run, Ex_pure]
  | coin _ ν nx ih => simp only [Wp.val, up, Comp.run, Ex_bind, ofReal_E _ fun _ => val_nonneg μ h .., ih]
  | ask w nx ih =>
    simp only [Wp.val, up, Comp.run, Ex_bind, ro]
    cases e : L.get w with
    | some a => simp only [Option.elim_some, Ex_pure, ih]
    | none =>
      simp only [Option.elim_none, ofReal_E _ fun _ => val_nonneg μ h .., Ex_map, ← ih]
      congr; funext a; congr; funext x
      by_cases e : x = w
      · subst e; simp [Log.get]
      · rw [Function.update_of_ne e]; exact (List.dlookup_cons_ne L ⟨w, a⟩ e).symm

/-- The chance of an event of the oracle's table and the output. -/
noncomputable def chance (μ : Law A) (c : Comp W (fun _ => A) O) (E : (W → Option A) → O → Prop) : ℝ≥0∞ :=
  Pr (c.run (ro fun _ => law μ) []) fun r => E r.2.get r.1

/-- The quantity that the ledger's theorems bound is that chance. -/
theorem val_ind (μ : Law A) (p : Wp W A O) (E) :
    ENNReal.ofReal (p.val (fun _ => μ) (fun tr o => ind (E tr o)) fun _ => none) = chance μ (up p) E := by
  rw [chance, Pr_eq_Ex]
  refine (val_eq _ (fun _ _ => ind_nonneg _) p []).trans (congrArg _ (funext fun r => ?_))
  unfold ind; split <;> simp

theorem chance_le {μ : Law A} {p : Wp W A O} {E} {a b : ℝ}
    (h : p.val (fun _ => μ) (fun tr o => ind (E tr o)) (fun _ => none) + a ≤ b) : chance μ (up p) E ≤ ENNReal.ofReal (b - a) := by
  rw [← val_ind]; exact ofReal_le_ofReal (by linarith)

end Games.N000012.Ledger
