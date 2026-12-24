import PrunedLedger.DevicesAcceptPlans
import PrunedLedger.PrivacyPlanJob
/-! The records of authority that Release makes without checking are true (any H) -/
namespace PrunedLedger
open M
variable {U : Nat} {P : Rows} {S : Setup} {ω : Hide.K Tag Nat → Nat} {T : Table} {r : Row}
theorem job_eff {a : Fin U} {q z} (ne : r.file ≠ .Eo) (m : Match P S T r q.ext)
    (k : (jobOf S ω r ⟨a, q, z, id⟩).Fit T (envR (U := U) S ω).H S) :
    (jobOf S ω r ⟨a, q, z, id⟩).eff T (envR (U := U) S ω).H = released P S ω ⟨a, q, z, id⟩ := by
  obtain ⟨m1, m2, m3⟩ := m
  have l : (S.sg a (q.text.getD 0 0)).length = (S.acct a).thr := by simpa [jobOf] using k.sg.1
  have t : 1 ≤ (S.acct a).thr := k.thr.1
  have nr : _ → (S.acct a).thr ≤ r.lam := k.narrow
  have kk : (jobOf S ω r ⟨a, q, z, id⟩).A.keys (envR (U := U) S ω).H = { (envR S ω).K a with bd := fun _ => none } := by
    simp only [jobOf, Roster.keys, Roster.avk, Roster.pol, Pol.avk, Roster.leaves, List.map_map]; rfl
  have bd : ∀ i, (jobOf S ω r ⟨a, q, z, id⟩).bd i =
      (S.sg a (q.text.getD 0 0)).getD (r.lam * i + r.lam - 1) ((S.sg a (q.text.getD 0 0)).getLastD 0) := fun i => by
    rw [Job.bd, show (jobOf S ω r ⟨a, q, z, id⟩).r = r from rfl]; generalize r.lam * i + r.lam - 1 = n
    simp only [Job.who, jobOf]; generalize S.sg a _ = g at *
    by_cases c : n < g.length
    · rw [min_eq_left (by omega)]; simp [List.getD, c]
    · rw [List.getD_eq_getElem?_getD (l := g), List.getElem?_eq_none (by omega), Option.getD_none]
      rw [min_eq_right (by omega), ← l]
      simp [List.getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, show g.length - 1 < g.length by omega]
  have co : (jobOf S ω r ⟨a, q, z, id⟩).coins (envR (U := U) S ω).H = fun l i => if l = 6 then
      zeta (envR (U := U) S ω).H ((envR S ω).K a) q z i else PrunedLedger.coin (envR (U := U) S ω).H ((envR S ω).K a) q z l i := by
    funext l i
    rw [Job.coins, bd]
    by_cases c : l = 6
    swap; · simp only [c, false_and, if_false]; rfl
    have e : ((envR S ω).K a).bd (q.text.getD 0 0 :: q.ext) = if r.lam < (S.acct a).thr then some (r.lam, S.sg a (q.text.getD 0 0)) else none := by
      simp only [envR, Setup.env, List.getD_cons_succ, List.getD_cons_zero, ← m2, ← m3]; congr 1
      exact propext ⟨And.right, fun h => ⟨by simp only [jobOf] at nr; cases f : r.file <;> simp [f] at nr ne ⊢ <;> omega, h⟩⟩
    simp only [c, true_and, if_true, zeta, e]
    by_cases w : r.lam < (S.acct a).thr
    · rw [if_pos w, if_pos (by exact w)]; rfl
    · rw [if_neg w, if_neg (by exact w)]; rfl
  have cc : Entry.ots P (envR S ω) (⟨a, q, z, id⟩ : Entry U Nat) = [] := by
    have e : (envR (U := U) S ω).eo q.ext = decide (r.file = .Eo) := by rw [m2]; rfl
    simp [Entry.ots, e, ne]
  rw [released, cc, Job.eff, Job.plan, kk, co, show T.par (jobOf S ω r ⟨a, q, z, id⟩).r = _ from m1]
  simp only [ccCalls, List.map_nil, List.append_nil]; rfl
end PrunedLedger
