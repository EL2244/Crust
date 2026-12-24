import Vrf.Transparency.Main.Salted
import Vrf.Nizk.Proof.Basic
/-! # Witnesses for the privacy of pointers -/
noncomputable section
namespace Vrf.Transparency.Salted.Small
open Classical Common Function
open scoped ENNReal
variable {Salt : Type} [Fintype Salt]
abbrev F := Fin 16
abbrev One (Salt : Type) := Prog (Call Bool Salt Unit (Bool × Unit)) (Reply F F id)
abbrev Both (Salt : Type) := Prog (Call Bool Salt Unit ((Bool × Unit) × Bool × Unit)) (Reply F F Option)
/-- Two names, no snapshot, and labels and records from 16 values. -/
abbrev play [Nonempty Salt] (A : One Salt Prop) := real (fun _ => none) (unif F) (unif F) A
abbrev duel [Nonempty Salt] (b) (A : Both Salt Prop) := game (fun _ => none) (unif F) (unif F) b A
theorem value [Nonempty Salt] (A : One Salt Prop) : play A =
    (mean (lawWith (ro (laws (fun _ => none) (unif F) (unif F))) (A.serve server fun _ => []) fun _ => none) fun r => ind r.1.1).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans (mean_lawWith_map ..)))
theorem agree (y : F) : mean (unif F) (fun y' => ind (y' = y)) = 16⁻¹ := (mean_ind_eq ..).trans (by simp)
theorem agree' (y : F) : mean (unif F) (fun y' => ind (y = y')) = 16⁻¹ := by simp only [eq_comm (a := y), agree]

/-- Look up `false`, update `x`, and compare the labels. -/
def again (x : Bool) : One Salt Prop := do
  let r : F × _ ← call (Call.lookup false); let u : F × F ← call (Call.put (x, ())); pure (u.1 = r.1)
/-- **The leak is real.** With no call of a hash, the first update after a lookup is recognised. The game refuses that pair, and
lookups of barred names, and it answers other lookups. -/
theorem leak [Nonempty Salt] : play (Salt := Salt) (again false) = 1 ∧ play (Salt := Salt) (again true) = 1 / 16 ∧
    ∀ b, duel (Salt := Salt) b (do
      let _ ← call (Call.lookup false); let r ← call (Call.put ((false, ()), true, ())); let l ← call (Call.lookup true)
      pure (r = none ∧ l ≠ none) : Both Salt Prop) = 1 ∧ duel (Salt := Salt) b (do
      let r ← call (Call.put ((false, ()), true, ())); let l ← call (Call.lookup true); pure (r ≠ none ∧ l = none) : Both Salt Prop) = 1 := by
  refine ⟨?_, ?_, fun b => ⟨Nizk.pr_one _ (Nizk.leaves_map_iff.2 (Nizk.leaves_served ?_ ..)), Nizk.pr_one _
    (Nizk.leaves_map_iff.2 (Nizk.leaves_served ?_ ..))⟩⟩
  · simp [value, again, server, label, mean_lawWith_seq, mean_lawWith_map, lawWith_call, mean_lawWith_sample, ro_put, laws,
      ro_some _ (put_self ..), ind]
  · simp [value, again, server, label, mean_lawWith_seq, mean_lawWith_map, lawWith_call, mean_lawWith_sample, ro_put, laws, put_ne, agree]
  · simp [picks, Prog.serve, call, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves, Prog.pure_eq]
  · simp [picks, Prog.serve, call, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves, Prog.pure_eq]
/-- Choose between two names, and test the record with the salt `a`. -/
def tries (a : Salt) : Both Salt Prop := do
  let r : Option (F × F) ← call (Call.put ((false, ()), true, ())); let d : F ← call (Call.hash (.inl (a, false, 0, ())))
  pure (r.map (·.2) = some d)
/-- **The bound is met up to a factor of about 2.** One call gains 15/16 over the number of salts, and so 15/16 with no salt. -/
theorem salt [Nonempty Salt] (a : Salt) : Law.Calls (· matches .hash _) (tries a) 1 ∧
    duel false (tries a) - duel true (tries a) = 15 / 16 / Fintype.card Salt := by
  refine ⟨⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  have e (b) : (Prod.fst <$> (tries a).serve (picks b) ({x | (none : Option F) ≠ none}, ∅) : One Salt Prop) = (do
      let r : F × F ← call (Call.put (b, ())); let d : F ← call (Call.hash (.inl (a, false, 0, ()))); pure (r.2 = d)) := by
    cases b <;> simp [tries, picks, Prod.ext_iff]
  have hit (s : Salt) (y d : F) : mean (ro (laws (fun _ => none) (unif F) (unif F)) (.inl (.inl (a, false, 0, ())))
      (put (put (fun _ => none) (.inr false) y) (.inl (.inl (s, false, 0, ()))) d)) (fun r => ind (d = r.1)) =
      16⁻¹ + ind (s = a) * (15 / 16) := by
    by_cases h : s = a
    · rw [h, ro_some _ (put_self ..), mean_pure, ind_pos rfl, ind_pos rfl, one_mul, ← one_div, ← ENNReal.add_div]
      norm_num; rw [ENNReal.div_self] <;> simp
    · rw [ro_put _ (by simp [put_ne, Ne.symm h]), mean_map, ind_neg h]; simp [laws, agree']
  simp only [duel, game, e]
  simp [value, server, label, mean_lawWith_seq, mean_lawWith_map, lawWith_call, mean_lawWith_sample, ro_put, laws, put_ne, agree', hit,
    mean_add, mean_mul_const, mean_ind_eq, ENNReal.toReal_add, ENNReal.mul_ne_top, ENNReal.div_eq_top]
  ring
/-- **A snapshot.** The first record sits at the public position, so the game refuses two names and answers one. -/
theorem snapshot [Nonempty Salt] (b) : game (fun x => some (if x then 1 else 0)) (unif F) (unif F) b (do
    let r ← call (Call.put ((false, ()), true, ())); let u : Option (F × F) ← call (Call.put ((true, ()), true, ()))
    pure (r = none ∧ u.map (·.1) = some 1) : Both Salt Prop) = 1 := by
  rw [game, real, Env.pr_eq_mean]
  cases b <;> simp [picks, Env.random, server, label, mean_lawWith_seq, mean_lawWith_map, lawWith_call, mean_lawWith_sample, laws,
    PMF.pure_map, ind]
end Vrf.Transparency.Salted.Small
