import WalletProgram.PrimitiveMoves
/-! HUSH, for any program. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
theorem hush_ring {g ok} : .hush ∈ (w.ring g ok).alarm ↔ .hush ∈ w.alarm ∨ g = .hush ∧ ok = false := by unfold World.ring; split <;> simp_all [or_comm, eq_comm]
theorem hush_close {i co h old tok os} (x : .hush ∈ (close E w i co h old tok os).alarm) : .hush ∈ w.alarm := by
  have F (l : List _) : ∀ w : World P, .hush ∈ (l.foldl (emit E i co) w).alarm → .hush ∈ w.alarm := by
    induction l with | nil => exact fun _ => id | cons o _ j => ?_
    intro w x; have x := j _ x; revert x; unfold emit; split; exact id; dsimp only; split
    case h_2 => unfold onAsk; dsimp only; split <;> simp only [World.at, hush_ring, reduceCtorEq, false_and, or_false, imp_self]
    all_goals simp only [onSend, onShow, World.at, hush_ring, reduceCtorEq, false_and, or_false, imp_self]
  simpa only [hush_ring, reduceCtorEq, false_and, or_false] using F _ _ x
theorem hush (H : LawH U E) (f : E.wf = true) (p : Play U E w) : .hush ∉ w.alarm := by
  refine p.ind (I := (.hush ∉ ·.alarm)) f nofun fun w v z j i q l n x => j ?_
  have u := n.ins.le (q.le.trans l); clear l; cases q with
  | soft s => exact (s.alarm _ x).resolve_right nofun
  | feed a => unfold feed at x; rw [a] at x; exact hush_close x
  | boot b => simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at b; obtain ⟨_, _, rfl⟩ := b; exact hush_close (w := put ..) x
  | mine => simpa only [mine, hush_ring, reduceCtorEq, false_and, or_false] using x
  | answer c =>
    revert x; unfold answer; split; exact id; split; exact id; rename_i r a _ p b; extract_lets d y sd out use w0 w2 w1 hs; intro x
    simp only [w1, w2, w0, hush_ring, reduceCtorEq, false_and, or_false, true_and] at x; refine x.resolve_right (Bool.not_eq_false _ ▸ ?_)
    cases hy : y with | none => simp [out, hy] | some z => ?_
    obtain ⟨D, -⟩ := i.drew (u.rq r (mem_of_getElem? a) p (Option.filter_eq_some_iff.1 b).1) c (Option.filter_eq_some_iff.1 hy).1; obtain ⟨-, s, e, -⟩ := id D.1
    have es : sd = s := by simp [sd, Option.mem_def.1 e]
    have H := H D e; obtain ⟨sc, z⟩ := z; rw [ring_def]
    simp only [out, use, hy, es, Option.all_some, Option.any_some, Bool.and_eq_true, Bool.or_eq_true, all_eq_true, contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true, mem_flatMap]
    exact ⟨fun x m => Decidable.or_iff_not_imp_right.2 fun n => (H x (Decidable.not_not.1 n)).resolve_right (·.1 m), Decidable.or_iff_not_imp_left.2 fun u x ⟨k, mk, m⟩ =>
      Decidable.or_iff_not_imp_right.2 fun n => (H x (Decidable.not_not.1 n)).resolve_right (·.2 (by revert u; cases sc <;> simp) _ (i.hon mk) m)⟩
theorem meets_hush {calls} (b : ∀ E ms w, E.wf → ms.length < 2 ^ 32 → run E ms = some w → w.now < 2 ^ 32 → ¬N.clash (calls E ms) → LawH (P := P) (.of E ms) E) : Meets P calls .hush :=
  meets_of (Law := fun E U => LawH U E) (fun _ _ _ f H => hush H f) b
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.meets_hush
