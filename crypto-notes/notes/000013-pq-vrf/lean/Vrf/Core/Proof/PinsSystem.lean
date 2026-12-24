import Vrf.Core.Proof.PinsBase
import Common.Tools.OracleTable
/-! # Pins on tables and systems -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
open scoped ENNReal
variable {Q Q' Ω α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem toy_run (l : List toy.Ask) (a : α) (s : toy.State) : ∃ s', (makes (l.map .inr) a).serve toy.host s = pure (a, s') ∧
    (∀ e, (∃ r, ⟨.output e, r⟩ ∈ s'.2.2) ↔ .output e ∈ l ∨ ∃ r, ⟨.output e, r⟩ ∈ s.2.2) ∧
    ∀ e, toy.Opened (System.acts s'.2.2) e ↔ (.act e ∈ l ∧ e ≠ 9) ∨ toy.Opened (System.acts s.2.2) e := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, by simp, by simp⟩
  | cons c l ih =>
    rcases c with x | x | x
    · obtain ⟨s', h, o, b⟩ := ih (s.1, s.2.1, ⟨.output x, if x = 0 then none else some x⟩ :: s.2.2)
      refine ⟨s', h, fun e => (o e).trans ?_, fun e => (b e).trans (by simp [System.acts])⟩
      by_cases u : e = x <;> simp [u]
    · obtain ⟨s', h, o, b⟩ := ih (s.1, s.2.1 + 1, ⟨.act x, x != 9⟩ :: s.2.2)
      refine ⟨s', h, fun e => (o e).trans (by simp), fun e => (b e).trans ?_⟩
      simp [System.acts, System.Opened, List.suffix_cons_iff, -List.mem_filterMap]
      by_cases u : e = x <;> simp [u, eq_comm (a := x)]; tauto
    · obtain ⟨s', h, o, b⟩ := ih s
      exact ⟨s', h, fun e => (o e).trans (by simp), fun e => (b e).trans (by simp)⟩
theorem predicts : Predicts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n l g => ?_⟩
  iterate 12 play []
  obtain ⟨s, h, o, a⟩ := toy_run l g ((), 0, [])
  simp only [System.chance, System.game, Code.run, asks, map_pure, pure_bind, h, System.predicts, anyOf_pure]
  refine sure _ ⟨fun ⟨⟨e, y⟩, m, f, v⟩ => ?_, fun ⟨e, m, z, u, v⟩ => ⟨_, m, ⟨fun w => ?_, fun r w => u ?_⟩, (if_neg z).symm ▸ rfl⟩⟩
  · have z : e ≠ 0 := fun z => by simp [z] at v
    obtain rfl : e = y := by simpa [z] using v
    exact ⟨e, m, z, fun w => ((o e).2 (.inl w)).elim f.2, or_iff_not_imp_left.2 fun n w => f.1 ((a e).2 (.inl ⟨w, n⟩))⟩
  · simpa [System.Opened, System.acts, not_and_or.2 (v.symm.imp id not_not.2)] using (a e).1 w
  · simpa using (o e).1 ⟨r, w⟩
theorem foretells : Foretells := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> play [System.foretells]
theorem serves : Serves := by
  refine ⟨?_, ?_, ?_⟩ <;> play []
theorem tests : Tests := by
  refine ⟨?_, ?_, fun b => ?_, fun b => ?_, ?_, ?_, ?_, ?_⟩
  all_goals try cases b
  all_goals play [System.pseudorandom, System.test, System.tested, tester, twice, pr_point, pr_pure, pr_mapped, pr_bit, ← bind_pure_comp]
theorem outer_at : Outer := by
  refine ⟨fun J V Y g j v => by cases v <;> rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [System.chance, Env.Pr, Env.law_fixed, ← mean_ind_true] <;>
    simp [System.game, Code.run, System.host, asks, System.predicts, anyOf, System.Fresh, System.acts, System.Opened, outer, left, right,
      List.suffix_cons_iff, -List.mem_filterMap, ← bind_pure_comp]
  all_goals simp [← Prog.ask_eq, Prog.pure_eq, fixed, ind, List.suffix_cons_iff, -List.mem_filterMap]
theorem sharesKey : SharesKey := by
  refine ⟨?_, ?_, fun f => ?_⟩ <;> simp only [Verifier.hits, Verifier.wrong, Env.Pr, Env.law_random, ← mean_ind_true] <;>
    simp [anyOf, ← bind_pure_comp]
  all_goals simp [← Prog.ask_eq, Prog.pure_eq, Prog.ask_seq, Prog.ret_seq, lazy, mean_unif, ind]
  cases f true <;> cases f false <;> simp [ENNReal.toReal_div]
  norm_num

/-- On a table, a run is a run on fixed functions. -/
theorem law_table (ω : PMF Ω) (g : Ω → (x : Q) → R x) (p : Prog Q R α) : (table ω g).law p = ω.bind fun w => fixed (g w) p := by
  refine congrArg ω.bind (funext fun w => ?_)
  induction p with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, fixed, table, PMF.pure_bind] at *; exact ih _
theorem pr_table {_ : Fintype Ω} {_ : Nonempty Ω} (g : Ω → (x : Q) → R x) (p : Prog Q R Prop) (P : Ω → Prop)
    (h : ∀ w, fixed (g w) p = .pure (P w)) : (table (unif Ω) g).Pr p = Nat.card {w // P w} / Nat.card Ω := by
  have : (table (unif Ω) g).Pr p = Env.closed.Pr (sample (unif Ω) >>= fun w => pure (P w)) := by
    simp only [Env.Pr, law_table, h, Env.law_sample_seq, Env.law_pure]
  simp only [this, pr_unif, pr_pure, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem tables : Tables := by
  refine ⟨?_, ?_, ?_, fun X _ x x' h => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [pr_table _ _ (fun w => w = w) fun _ => rfl]; simp
  · rw [pr_table _ _ (fun w => w = true) fun _ => rfl]; simp
  · simp [Env.pr_eq_mean, beside, table, lawWith_seq, lawWith_call, mean_unif, ind, mean_lawWith_map]
    norm_num [ENNReal.toReal_div, ENNReal.inv_two_add_inv_two]
  · refine (pr_table _ _ (fun w => w.symm (w x) = x) fun _ => rfl).trans ?_; simp
  · refine (pr_table _ _ (fun w => w x = w x') fun _ => rfl).trans ?_; simp [h]
  · refine (pr_table _ _ (fun w => w true = true) fun _ => rfl).trans ?_
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, (by decide : Fintype.card {w : Equiv.Perm Bool // w true = true} = 1)]
    simp [Fintype.card_perm]
  · refine (pr_table _ _ (fun w => w false true = w true true) fun _ => rfl).trans ?_
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      (by decide : Fintype.card {w : Bool → Equiv.Perm Bool // w false true = w true true} = 2)]
    simp [Fintype.card_perm]; norm_num
  · refine (pr_table _ _ (fun w => (w true).symm (w true true) = true) fun _ => rfl).trans ?_; simp [Fintype.card_perm]
theorem shares : Shares := by
  refine ⟨?_, ?_⟩ <;> simp only [System.chance, Env.Pr, Env.law_random, ← mean_ind_true] <;>
    simp [System.game, Code.run, System.host, asks, System.predicts, anyOf, System.Fresh, System.acts, System.Opened, ← bind_pure_comp]
  all_goals simp [← Prog.ask_eq, Prog.pure_eq, lazy, mean_unif, ind]
end Vrf.Core.Pins
