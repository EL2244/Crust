import WalletProgram.QuietUpToPicks
/-! QUIET, counted: each ring is paid by its own request or form; one loss buys no later silence. -/
namespace LedgerRules.HushGames
open List Classical
variable {N : Net} {P : Prog N} {E : Env N} {w v Z : World P} {h : Host P} {c : Chain N} {i : Nat} {co : N.I}
/-- items (newest first) that are bad against an older one -/
noncomputable def bads {α} (B : α → α → Prop) : List α → Nat | [] => 0 | a :: l => bads B l + if ∃ b ∈ l, B a b then 1 else 0
theorem bads_sfx {α} {B : α → α → Prop} {a} : ∀ l, bads B a ≤ bads B (l ++ a) | [] => Nat.le_refl _ | _ :: l => Nat.le_trans (bads_sfx l) (Nat.le_add_right ..)
/-- each earlier request is mined, or all requests of its act have ended -/
def Done (z : World P) (kn : List (Nat × N.I)) (c : Chain N) : Prop := ∀ y ∈ kn, y.2 ∈ mined c ∨ ∀ x ∈ kn, x.1 = y.1 → Ended z c.length x.2
def PicksD (z w : World P) : Prop := ∀ s ∈ w.recs, ∀ r ∈ w.recs, s.use = true → s.key ≠ none → r.key = s.key → r.id = s.id → r.know = s.know → Done z s.know s.seen → (P.ins r.q).Perm (P.ins s.q)
def Rec.pk (r : Rec P) := (r.use, r.key, r.id, r.know, r.q, r.seen)
/-- LOST: requests that pick other inputs than an equal copy did, an earlier request of the line being open -/
noncomputable def nPick (z w : World P) : Nat := bads (fun s r => s.1 = true ∧ s.2.1 ≠ none ∧ r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1 ∧ r.2.2.2.1 = s.2.2.2.1 ∧ ¬Done z s.2.2.2.1 s.2.2.2.2.2 ∧ ¬(P.ins r.2.2.2.2.1).Perm (P.ins s.2.2.2.2.1)) (w.recs.map (·.pk)).reverse
/-- OPEN: forms that share a word with an earlier form of another txid -/
noncomputable def nCoin (w : World P) : Nat := bads (fun a b => N.txid (N.tx a.2) ≠ N.txid (N.tx b.2) ∧ ∃ x ∈ N.coins a.2, x ∈ N.coins b.2) w.forms
def Salts (w : World P) : Prop := ∀ a ∈ w.forms, ∀ b ∈ w.forms, ∀ x ∈ N.salt a.2, ∀ y ∈ N.salt b.2, x.1 = y.1 → x.2 = y.2
theorem Le.pk (x : Le w v) : w.recs.map (·.pk) <+: v.recs.map (·.pk) := prefix_iff_getElem?.2 fun j l => by
  obtain ⟨r, a, b⟩ := x.recs j _ (getElem?_eq_getElem (by simpa using l)); simp only [getElem?_map, a, Option.map_some, getElem_map]; exact congrArg some (congrArg Rec.pk b.1 :)
theorem Le.nPick (x : Le w v) : nPick Z w ≤ nPick Z v := by obtain ⟨l, e⟩ := x.pk; unfold HushGames.nPick; rw [← e, reverse_append]; exact bads_sfx _
theorem PicksD.le (x : Le w v) (p : PicksD Z v) : PicksD Z w := fun s m r n => by
  obtain ⟨s', a, b⟩ := x.mem m; obtain ⟨r', d, e⟩ := x.mem n; have := p s' a r' d; have b : s'.pk = s.pk := (congrArg Rec.pk b.1 :); have e : r'.pk = r.pk := (congrArg Rec.pk e.1 :)
  simp only [Rec.pk, Prod.mk.injEq] at b e; simpa only [b, e] using this
theorem ring_cnt {g ok} : (w.ring g ok).alarm.count .quiet = w.alarm.count .quiet + if g = .quiet ∧ ok = false then 1 else 0 := by cases ok <;> simp [ring_def, count_cons]
theorem ask_cnt {m id q} (l : Loc E w h c (.ask m id q)) : let v := onAsk E w i h c co m id q; PicksD Z v → v.forms = w.forms ∧ v.alarm.count .quiet + nPick Z w ≤ w.alarm.count .quiet + nPick Z v := by
  unfold onAsk; extract_lets who s arm x ks a new key w1 w2 w3 w4 w0 w5 owe w6 v; intro p
  have e5 : w5.recs = w.recs ∧ Host.fresh w5 = Host.fresh w ∧ held E w5 = held E w ∧ w5.first = w.first ∧ w5.forms = w.forms := by simp only [w5, w0, w4, w3, w2, w1, ring_def]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a5 : w5.alarm.count .quiet = w.alarm.count .quiet := by simp only [w5, w0, w4, w3, w2, w1, ring_cnt, at_al, reduceCtorEq, false_and, if_false, Nat.add_zero]
  dsimp only [Loc] at l; rw [show actOf E w h m id q = a from rfl, show scr E w h m q = s from rfl] at l
  simp only [v, w6, PicksD, nPick, map_append, reverse_append, map_cons, map_nil, reverse_cons, reverse_nil, nil_append, singleton_append, bads] at p ⊢
  generalize w5 = t at p e5 a5 ⊢; generalize a = b at p l ⊢; generalize key = ky at p ⊢; generalize s = s at p l ⊢
  rcases b with _ | _ | _ | _ <;> try (dsimp only; rw [e5.1, a5]; exact ⟨e5.2.2.2.2, by omega⟩)
  obtain ⟨l1, l2, l3, l4, l5⟩ := l _ _ _ _ rfl; dsimp only at p ⊢; rw [at_al, ring_cnt, a5]; simp only [World.at, ring_def, e5] at p ⊢; refine ⟨trivial, ?_⟩
  have p := fun r u => p _ (mem_append_right _ mem_cons_self) r (mem_append_left _ u) rfl
  have z {a b x y : Nat} {A B : Prop} [Decidable A] [Decidable B] (h : ¬B → ¬A) : (a + if A then 1 else 0) + b ≤ a + (b + if B then 1 else 0) := by by_cases A <;> by_cases B <;> simp_all <;> omega
  refine z (x := 0) (y := 0) fun n u => Bool.eq_false_iff.1 u.2 ?_
  simp only [l1, l2, l3, Bool.and_eq_true, decide_true, true_and, Option.all_eq_true, isPerm_iff, all_eq_true, Bool.or_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at p ⊢
  refine ⟨⟨l4, ?_⟩, fun r u => byContradiction fun t => ?_⟩
  · refine Decidable.or_iff_not_imp_left.2 fun n => ?_; split; exact decide_eq_true (l5 (by grind) (by grind) _ _ rfl); rfl
  simp only [not_or, Decidable.not_not] at t; obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
  exact t5 (p r u t1 t2 t3 t4 (byContradiction fun k => n ⟨_, mem_reverse.2 (mem_map_of_mem u), rfl, t1, t2, t3, t4, k, t5⟩))
theorem send_cnt {s f} (l : Loc E w h c (.send s f)) : let v := onSend E w i h c f; Shape v → Salts v → v.alarm.count .quiet + nCoin w ≤ w.alarm.count .quiet + nCoin v := by
  unfold onSend; extract_lets x p key w1 fee n v; intro a b; have e : v.forms = (key, f) :: w.forms := by simp only [v, w1, World.at, ring_def]
  unfold Shape Salts nCoin at *; rw [e] at a b ⊢; rw [show v.alarm = w1.alarm from rfl, bads]; clear e; clear_value key; simp only [w1, ring_cnt, reduceCtorEq, false_and, if_false, Nat.add_zero, true_and]
  split; rotate_left; omega
  rename_i u; rw [if_pos]; omega
  refine byContradiction fun n => Bool.eq_false_iff.1 u ?_
  simp only [l.1, l.2.1, Bool.and_eq_true, true_and, Option.all_eq_true, isPerm_iff, all_eq_true, Bool.or_eq_true, bne_iff_ne, Option.isNone_iff_eq_none, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨l.2.2, fun g u => ?_⟩; have a := a _ mem_cons_self g (mem_cons_of_mem _ u); have b := b _ mem_cons_self g (mem_cons_of_mem _ u); dsimp only at a b
  exact ⟨⟨by grind, Decidable.or_iff_not_imp_left.2 fun k y m t => n ⟨g, u, Ne.symm k, y, m, t⟩⟩, fun y m t n => Decidable.or_iff_not_imp_left.2 fun k => b y m t n (Decidable.not_not.1 k)⟩
theorem emit_cnt {o} (a : w.hosts[i]? = some h) (l : Loc E w h ((w.chain (P.tip h.st)).getD []) o) : let v := emit E i co w o; Shape v ∧ Salts v ∧ PicksD Z v →
    w.alarm.count .quiet ≤ nPick Z w + nCoin w → v.alarm.count .quiet ≤ nPick Z v + nCoin v := by
  intro v p j; have n : nPick Z w ≤ nPick Z v := (emit_fm ..).le.nPick; unfold v emit at *; rw [a] at p n ⊢; cases o <;> dsimp only at p n ⊢
  case ask => obtain ⟨x, y⟩ := ask_cnt (i := i) (co := co) l p.2.2; unfold nCoin at *; rw [x]; omega
  case send => have := send_cnt (i := i) l p.1 p.2.1; omega
  case serv => exact l.elim
  case job =>
    rw [ring_cnt, ring_cnt, if_neg (nomatch ·.1), if_neg fun u => Bool.eq_false_iff.1 u.2 (by simpa only [Loc, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, Option.any_eq_true, and_assoc, Option.mem_def] using l)]
    exact Nat.le_trans j (Nat.add_le_add n (by simp [nCoin, ring_def]))
  all_goals exact Nat.le_trans (by simpa [onShow, ring_cnt] using j) (Nat.add_le_add n (Nat.le_of_eq (by simp [nCoin, onShow, ring_def, World.at])))
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open LedgerRules.HushGames List
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {Z : World L.prog} {Φ : LawF E}
variable (U) in
/-- a host of the run put a job for a file of an act on lane coins -/
def LaneJob : Prop := ∃ s d j t i a b, U.st s ∧ U.act i (.pay a true b (some d)) ∧ ∃ p ∈ s.2.s.sig.pl, .job d (j, t, E.txid p.2.2) ∈ s.2.out ∧ p.2.1 = L.aid i
theorem quiet_count (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (Q : LawQ L S U G) (Vl : LawV L S U G fun _ => True) (qu : LawQuo L S U G) (B : LawB L) (Y : LawY S U Φ) (X : LawZ L Φ) (C : LawSalt S U G)
    (Ρ : LawPk S U G) (en : LawE U G) (nj : ¬LaneJob U) (f : G.wf = true) (a : Play U G Z) : Z.alarm.count .quiet ≤ nPick Z Z + nCoin Z := (play_fin a).elim (· ▸ Nat.zero_le _) fun n =>
  have l := left Λ (plugO (A := False) Λ Sg O Nm (plugB Λ) nofun) (fun k => ⟨k.1.1.2, k.2.2, k.1.2⟩) f a
  have mono {w v : World L.prog} (x : Le w v) (s : w.forms ⊆ v.forms) (t : Shape v ∧ Salts v ∧ PicksD Z v) : Shape w ∧ Salts w ∧ PicksD Z w := ⟨fun a m b n => t.1 a (s m) b (s n), fun a m b n => t.2.1 a (s m) b (s n), t.2.2.le x⟩
  have eq {w v : World L.prog} (x : Le w v) (e : v.forms = w.forms) (c : v.alarm.count .quiet = w.alarm.count .quiet) (j : _ → w.alarm.count .quiet ≤ nPick Z w + nCoin w) (t) : v.alarm.count .quiet ≤ nPick Z v + nCoin v := by
    have := j (mono x (e ▸ fun _ => id) t); have := x.nPick (Z := Z); unfold nCoin at *; rw [e]; omega
  BesideN.play Λ (p := plugO (A := False) Λ Sg O Nm (plugB Λ) nofun) (B := False) (I := fun w => Shape w ∧ Salts w ∧ PicksD Z w → w.alarm.count .quiet ≤ nPick Z w + nCoin w)
    ⟨fun _ => Nat.zero_le _, fun x e _ q => eq x e (q.resolve_right id), fun x e => eq x.le (congrArg (·.1) e) (congrArg (·.2) e), fun a _ le f ac g k j t =>
      emit_cnt a.at' (loc Λ O Q Vl qu a le f ac g.2 k.2.1 k.2.2 k.1.1.1 k.1.1.2 (k.1.2 mem_cons_self) (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ p m e r u =>
        nj ⟨_, _, _, _, _, _, _, a.j.u, (a.fin.ins.le a.le).act _ _ u, p, m, e ▸ k.1.2 mem_cons_self, r⟩) t (j (mono (emit_fm ..).le emit_forms.1 t))⟩
    f (fun s l => let ⟨⟨_, o⟩, u⟩ := s.up (blind B); nomatch l.symm.trans (((blind B).once o).1 (u rfl))) a (· (twins_game Λ Sg B f a).1)
    ⟨shape_game Λ Sg O Nm Y B X f n, fun x m y u => C (l x m) (l y u), picks_game Λ Sg O Nm Ρ en f a⟩
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.quiet_count
