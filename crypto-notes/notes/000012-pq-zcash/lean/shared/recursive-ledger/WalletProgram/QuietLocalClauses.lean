import WalletProgram.QuietCounted
/-! QUIET, the local clauses alone: no law on shapes, coins or salts. -/
namespace LedgerRules.HushGames
open List Classical
variable {N : Net} {P : Prog N} {E : Env N} {w v Z : World P} {h : Host P} {c : Chain N} {i : Nat} {co : N.I}
/-- forms that break a pair clause (shape, coins, salts) against an earlier form -/
noncomputable def nForm (w : World P) : Nat := bads (fun a b => a.1 ≠ none ∧ b.1 = a.1 ∧ N.shape b.2 ≠ N.shape a.2 ∨ (N.txid (N.tx b.2) ≠ N.txid (N.tx a.2) ∧ ∃ x ∈ N.coins a.2, x ∈ N.coins b.2) ∨
  ∃ x ∈ N.salt a.2, ∃ y ∈ N.salt b.2, x.1 = y.1 ∧ x.2 ≠ y.2) w.forms
theorem send_cntU {s f} (l : Loc E w h c (.send s f)) : let v := onSend E w i h c f; v.alarm.count .quiet + nForm w ≤ w.alarm.count .quiet + nForm v := by
  unfold onSend; extract_lets x p key w1 fee n v; have e : v.forms = (key, f) :: w.forms := by simp only [v, w1, World.at, ring_def]
  unfold nForm; rw [e, show v.alarm = w1.alarm from rfl, bads]; clear e; clear_value key; simp only [w1, ring_cnt, reduceCtorEq, false_and, if_false, Nat.add_zero, true_and]
  split; rotate_left; omega
  rename_i u; rw [if_pos]; omega
  refine byContradiction fun n => Bool.eq_false_iff.1 u ?_
  simp only [l.1, l.2.1, Bool.and_eq_true, true_and, Option.all_eq_true, isPerm_iff, all_eq_true, Bool.or_eq_true, bne_iff_ne, Option.isNone_iff_eq_none, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not]
  exact ⟨l.2.2, fun g u => ⟨⟨byContradiction fun k => n ⟨g, u, .inl (by grind)⟩, Decidable.or_iff_not_imp_left.2 fun k y m t => n ⟨g, u, .inr (.inl ⟨k, y, m, t⟩)⟩⟩,
    fun y m t o => byContradiction fun k => n ⟨g, u, .inr (.inr ⟨y, m, t, o, by grind⟩)⟩⟩⟩
theorem emit_cntU {o} (a : w.hosts[i]? = some h) (l : Loc E w h ((w.chain (P.tip h.st)).getD []) o) : let v := emit E i co w o; PicksD Z v →
    w.alarm.count .quiet ≤ nPick Z w + nForm w → v.alarm.count .quiet ≤ nPick Z v + nForm v := by
  intro v p j; have n : nPick Z w ≤ nPick Z v := (emit_fm ..).le.nPick; unfold v emit at *; rw [a] at p n ⊢; cases o <;> dsimp only at p n ⊢
  case ask => obtain ⟨x, y⟩ := ask_cnt (i := i) (co := co) l p; unfold nForm at *; rw [x]; omega
  case send => have := send_cntU (i := i) l; omega
  case serv => exact l.elim
  case job =>
    rw [ring_cnt, ring_cnt, if_neg (nomatch ·.1), if_neg fun u => Bool.eq_false_iff.1 u.2 (by simpa only [Loc, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, Option.any_eq_true, and_assoc, Option.mem_def] using l)]
    exact Nat.le_trans j (Nat.add_le_add n (by simp [nForm, ring_def]))
  all_goals exact Nat.le_trans (by simpa [onShow, ring_cnt] using j) (Nat.add_le_add n (Nat.le_of_eq (by simp [nForm, onShow, ring_def, World.at])))
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open LedgerRules.HushGames List
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {Z : World L.prog}
theorem quiet_dead (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (Q : LawQ L S U G) (Vl : LawV L S U G fun _ => True) (qu : LawQuo L S U G) (B : LawB L)
    (Ρ : LawPk S U G) (en : LawE U G) (nj : ¬LaneJob U) (f : G.wf = true) (a : Play U G Z) : Z.alarm.count .quiet ≤ nPick Z Z + nForm Z :=
  have eq {w v : World L.prog} (x : Le w v) (e : v.forms = w.forms) (c : v.alarm.count .quiet = w.alarm.count .quiet) (j : _ → w.alarm.count .quiet ≤ nPick Z w + nForm w) (t) : v.alarm.count .quiet ≤ nPick Z v + nForm v := by
    have := j (PicksD.le (Z := Z) x t); have := x.nPick (Z := Z); unfold nForm at *; rw [e]; omega
  BesideN.play Λ (p := plugO (A := False) Λ Sg O Nm (plugB Λ) nofun) (B := False) (I := fun w => PicksD Z w → w.alarm.count .quiet ≤ nPick Z w + nForm w)
    ⟨fun _ => Nat.zero_le _, fun x e _ q => eq x e (q.resolve_right id), fun x e => eq x.le (congrArg (·.1) e) (congrArg (·.2) e), fun a _ le f ac g k j t =>
      emit_cntU a.at' (loc Λ O Q Vl qu a le f ac g.2 k.2.1 k.2.2 k.1.1.1 k.1.1.2 (k.1.2 mem_cons_self) (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ p m e r u =>
        nj ⟨_, _, _, _, _, _, _, a.j.u, (a.fin.ins.le a.le).act _ _ u, p, m, e ▸ k.1.2 mem_cons_self, r⟩) t (j (t.le (emit_fm ..).le))⟩
    f (fun s l => let ⟨⟨_, o⟩, u⟩ := s.up (blind B); nomatch l.symm.trans (((blind B).once o).1 (u rfl))) a (· (twins_game Λ Sg B f a).1)
    (picks_game Λ Sg O Nm Ρ en f a)
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.quiet_dead
