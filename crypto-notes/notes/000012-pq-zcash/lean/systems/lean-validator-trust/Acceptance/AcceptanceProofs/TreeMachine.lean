import Acceptance.AcceptanceProofs.Goes
import Authority.AuthorityProofs.ApprovalRounds
import Validator.ValidatorProofs.Glue
/-! Trees: runs, closers that know part of the log, prefixes, the machine. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core Q
variable {α β γ : Type} {S : Pt → Prop} {g h : Log}
theorem Q.bind_assoc (f : α → Q β) (e : β → Q γ) : ∀ t : Q α, (t.bind f).bind e = t.bind fun a => (f a).bind e
  | .done _ => rfl
  | .ask _ _ k => congrArg _ (funext fun a => bind_assoc f e (k a))
theorem Q.Goes.ran {Φ : α → Log → List Mark → Prop} : ∀ {t n g ms ε}, Goes S Φ t n g ms ε → Goes S (fun x h m => Φ x h m ∧ t.run h = some x) t n g ms ε
  | .done _, _, _, _, _, x => (ind_mono (mt (.imp_right fun y => ⟨y, rfl⟩))).trans x
  | .ask .., 0, _, _, _, x => x
  | .ask p _ _, _ + 1, g, _, _, x => x.imp_right (.imp_right (.imp fun _ => .imp_right fun w a => (ran (w a)).mono (fun _ => id) fun _ _ _ l _ y =>
      ⟨y.1, by rw [Q.run, l.1 _ _ (put_get g p a)]; exact y.2⟩))
/-- No call bears a mark. -/
def Q.Bare : Q α → Prop
  | .done _ => True
  | .ask _ m k => m = none ∧ ∀ a, (k a).Bare
theorem Q.Bare.chain {a} {e : Ans → Q α} (x : ∀ y, (e y).Bare) : ∀ k i f r c p d, (chainQ a none e k i f r c p d).Bare
  | 0, _, _, _, _, _, _ => ⟨rfl, x⟩
  | k + 1, _, _, _, _, _, _ => ⟨rfl, fun _ => chain x k _ _ _ _ _ _⟩
theorem Q.Bare.pg : ∀ {t : Q α}, t.Bare → ∃ B : Pg 0 α, ∀ e : α → Q β, B.play (·.u.elim0) e = t.bind e
  | .done a, _ => ⟨.out a, fun _ => rfl⟩
  | .ask p _ _, ⟨rfl, x⟩ => ⟨.ask p fun a => (pg (x a)).choose, fun e => congrArg _ (funext fun a => (pg (x a)).choose_spec e)⟩
/-- A tree for all logs that hold g and agree with it on S. -/
theorem Reach.tree [Inhabited α] {P : α → Log → Prop} : ∀ {n g ε}, Reach S (fun h => ∃ o, P o h) n g ε → ∃ t : Q α, t.Bare ∧
    ∀ h ms, Grow (¬ S ·) g h → t.Goes S (fun o h' _ => ∃ k, P o k ∧ k.Le h') n h ms ε := by
  have z : ∀ {n g ε}, ind (¬ ∃ o, P o g) ≤ ε → ∃ t : Q α, t.Bare ∧ ∀ h ms, Grow (¬ S ·) g h → t.Goes S (fun o h' _ => ∃ k, P o k ∧ k.Le h') n h ms ε :=
    fun {_ g _} x => ⟨.done (epsilon (P · g)), trivial, fun _ _ l => (ind_mono (mt fun y => .inr ⟨g, epsilon_spec y, l.1⟩)).trans x⟩
  intro n
  induction n with
  | zero => exact z
  | succ n ih =>
    rintro g ε (x | ⟨p, s, u, e, v, w⟩)
    · exact z x
    choose B b t using fun a => ih (w a)
    refine ⟨.ask p none B, ⟨rfl, b⟩, fun h ms l => have d := (l.2 p (not_not.2 s)).trans u; .new s d e v fun a => t a _ _ ⟨fun q y x => ?_, fun q x => ?_⟩⟩
    · by_cases c : p = q
      · subst c; rw [Log.put_self u] at x; exact (Log.put_self d a).trans x
      · rw [Log.put_ne c] at x ⊢; exact l.1 q y x
    · rw [Log.put, Log.put, l.2 q x]
/-- The coins of an approval, asked again. -/
def acQ (aty : Str) (x : Stmt) (e : Str → Q α) : Q α := callQ 4 "q a" (aq aty x (zero 32) 0) none fun a => callQ 4 "q a" (aq aty x (lnk a) 1) none fun b =>
  callQ 4 "q a" (aq aty x (lnk b) 2) none fun c => e (acoin 0 a ++ (acoin 1 b ++ (acoin 2 c ++ [])))
theorem acQ_bare {aty x} {e : Str → Q α} (u : ∀ y, (e y).Bare) : (acQ aty x e).Bare :=
  .chain (fun _ => .chain (fun _ => .chain (fun _ => u _) ..) ..) ..
theorem acQ_goes {Φ aty x n ms ε} {e : Str → Q α} (w : CallFormat.Wf aty x) (t : ∀ h ac, Grow (Let 4) g h → acOf h aty x = some ac → (e ac).Goes (fun _ => True) Φ n h ms ε) :
    (acQ aty x e).Goes (fun _ => True) Φ (n + 11) g ms ε := by
  refine (Goes.whole (n := n + 8) (fun _ _ => trivial) fun g1 z1 a l1 u1 v1 => (Goes.whole (n := n + 4) (fun _ _ => trivial) fun g2 z2 b l2 u2 v2 =>
    (Goes.whole (n := n) (fun _ _ => trivial) fun g3 z3 c l3 u3 v3 => ?_).le ?_ le_rfl).le ?_ le_rfl).le ?_ le_rfl
  · simp only [Option.toList_none, List.append_nil ms]
    refine t _ _ (l1.trans (l2.trans l3)) ?_
    have m := l2.1.trans l3.1
    simp only [ac_apx, apx, arnds, rQa, Option.bind_some, (Sq.gb' _ _ _).mono m u1, m _ _ v1, (Sq.gb' _ _ _).mono l3.1 u2, l3.1 _ _ v2, u3, v3, Option.map_some]; rfl
  all_goals rw [CallFormat.aq_len w (by first | exact CallFormat.lnk_len _ | rfl) (by decide)]
variable {Φ : α → Log → Prop}
def Won (Φ : α → Log → Prop) (s : Ms α) : Prop := Stl (s.ms.map (·.2)) ∨ ∃ o h, s.t = .done o ∧ Φ o h ∧ h.Le s.g
theorem step_g (s : Ms α) (a) : (s.step a).g = s.g.put s.t.hd.1 a := funext fun q => by
  simp only [Ms.step, Log.put, eq_comm (a := q)]
  split_ifs with e
  · rw [← e]; cases s.g _ <;> rfl
  · exact Option.or_none.symm
theorem Won.run : ∀ (l : List Ans) {s : Ms α}, Won Φ s → Won Φ (l.foldl Ms.step s)
  | [], _, h => h
  | a :: l, s, h => run l (h.imp (.mono (List.map_subset _ (List.subset_append_left _ _))) fun ⟨o, g, x, y, z⟩ =>
      ⟨o, g, congrArg (Q.nx · _) x, y, step_g s a ▸ z.trans (Log.le_put _ _ _)⟩)
theorem P_cons {n} (E : Tape (n + 1) → Prop) : (U _).P E = (U Ans).E fun a => (U (Tape n)).P fun ω => E (Fin.cons a ω) := by
  rw [Law.P, ← E_equiv (Fin.consEquiv fun _ => Ans), E_pair]; rfl
theorem Q.Goes.won : ∀ {n} {s : Ms α} {ε}, Goes S (fun o h _ => Φ o h) s.t n s.g (s.ms.map (·.2)) ε → (U (Tape n)).P (fun ω => ¬ Won Φ ((List.ofFn ω).foldl Ms.step s)) ≤ ε
  | _, ⟨.done _, g, _⟩, _, h => Law.E_le _ fun _ => (ind_mono (mt fun x => Won.run _ (x.imp_right fun y => ⟨_, g, rfl, y, .refl g⟩))).trans h
  | 0, ⟨.ask .., _, _⟩, _, h => Law.E_le _ fun _ => (ind_mono (mt fun x => Won.run _ (.inl x))).trans h
  | n + 1, ⟨.ask p m k, g, ms⟩, _, h => by
    rcases h with h | ⟨-, e, v, w⟩
    · exact Law.E_le _ fun _ => (ind_mono (mt fun x => Won.run _ (.inl x))).trans h
    simp only [P_cons, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons]
    refine le_trans (Law.E_mono _ fun a => won ?_) v
    rw [step_g, show (Ms.step ⟨.ask p m k, g, ms⟩ a).ms.map (·.2) = ms.map (·.2) ++ m.toList by cases m <;> simp [Ms.step, Q.hd]]
    exact w a
/-- The same after given calls g0. -/
theorem Q.Goes.after {t : Q α} {n ε} : ∀ (g0 : List (Pt × Ans)) {T} (g : Log), T = n + g0.length → Goes S (fun o h _ => Φ o h) t n (fun p => (g p).or (g0.lookup p)) [] ε →
    (U (Tape T)).P (fun ω => ¬ Won Φ ((List.ofFn fun j : Fin T => (g0[j.1]?).elim (ω j) (·.2)).foldl Ms.step ⟨g0.foldr (fun y t => .ask y.1 none fun _ => t) t, g, []⟩)) ≤ ε
  | [], _, g, rfl, x => won (s := ⟨t, g, []⟩) (by simpa using x)
  | y :: g0, _ + 1, g, e, x => by
    simp only [P_cons, List.ofFn_succ, Fin.cons_succ, List.foldl_cons, Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some,
      List.foldr_cons, Ms.step, Q.hd, Q.nx, Option.map_none, Option.toList_none, List.append_nil]
    refine Law.E_le _ fun _ => after g0 _ (Nat.succ.inj e) ((congrArg (Goes S _ t n · [] ε) (funext fun p => ?_)).mp x)
    rw [List.lookup_cons]
    by_cases c : p = y.1
    · subst c; cases g y.1 <;> simp
    · rw [beq_false_of_ne c]; exact congrArg (Option.or · _) (if_neg c).symm
end ByteValidator
