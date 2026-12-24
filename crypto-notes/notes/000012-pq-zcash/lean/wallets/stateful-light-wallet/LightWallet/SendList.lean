import LightWallet.PlaysOnce
namespace LightWalletModel
/-! The list rule, intact host, all accounts in one state. Plans are numbered as filed. -/
inductive Vd | fin | mined | live | stopped deriving DecidableEq
/-- unmarked: the clause on unmarked lines; flag: verdicts that mark; anyReq: non-paying lists mark too;
    fresh: a request files only if no plan was filed since its list; sticky: the user keeps what was read finally mined
    (else: the LAST verdict read); stable: a final verdict never falls; falls: the mark falls with the verdict;
    ans: marks wait for the answer, paying requests file only answered; cur: an answer counts only if no mark fell -/
structure Rule where (unmarked : Bool) (flag : Vd → Bool) (anyReq fresh sticky stable falls ans cur : Bool)
structure Scr where (n : Nat) (l m : Nat → Bool) (pay ans : Bool)
structure LS where (n : Nat) (line : Nat → Bool) (vd : Nat → Vd) (told mem : Nat → Bool) (scr sc : Nat → Scr)
inductive Evt
  | view (v : Nat → Vd)   -- session, fork, sleep, cancel, refusal: any new verdicts
  | shrink (k : Nat)      -- file to line, at ANY time (final verdict, or erased)
  | list (c : Nat) (pay : Bool) (to : Nat → Bool)  -- request c makes its list, unread; to = plans to its fp (any set)
  | peek (l : Nat → Bool) -- the user reads present verdicts of any plans, on any screen
  | answer (c : Nat)      -- the user reads c's list (present verdicts) and answers
  | file (c : Nat)        -- request c files the next plan (a request may also never file)
def LS.lists (R : Rule) (s : LS) (to : Nat → Bool) (k : Nat) : Bool :=
  decide (k < s.n) && (!s.line k || to k || (R.unmarked && !s.told k))
def LS.memo (R : Rule) (s : LS) (l : Nat → Bool) (k : Nat) : Bool :=
  if l k then (if R.sticky then s.mem k || s.vd k == .fin else s.vd k == .fin || s.vd k == .mined) else s.mem k
def LS.step (R : Rule) (s : LS) : Evt → LS
  | .view v => {s with vd := v, told := fun k => s.told k && (!R.falls || v k == .fin)}
  | .shrink k => {s with line := fun a => s.line a || a == k}
  | .list c pay to => {s with
      told := fun k => s.told k || ((if pay then !R.ans else R.anyReq) && s.lists R to k && R.flag (s.vd k)),
      scr := fun a => if a = c then ⟨s.n, s.lists R to, s.mem, pay, false⟩ else s.scr a}
  | .peek l => {s with mem := s.memo R l}
  | .answer c => {s with
      told := fun k => s.told k || ((s.scr c).pay && (s.scr c).l k && R.flag (s.vd k)),
      mem := s.memo R (s.scr c).l,
      scr := fun a => if a = c then {s.scr c with m := s.memo R (s.scr c).l, ans := true} else s.scr a}
  | .file c => {s with n := s.n + 1, sc := fun a => if a = s.n then s.scr c else s.sc a}
def LS.ok (R : Rule) (Fin : Nat → Prop) (s : LS) : Evt → Prop
  | .view v => ∀ k, (v k = .fin → Fin k) ∧ (R.stable = true → s.vd k = .fin → v k = .fin)
  | .answer c => R.cur = true → ∀ k, k < (s.scr c).n → (s.scr c).l k = true ∨ s.told k = true
  | .file c => (R.fresh = true → (s.scr c).n = s.n) ∧ (R.ans = true → (s.scr c).pay = true → (s.scr c).ans = true)
  | _ => True
def sc0 : Scr := ⟨0, fun _ => false, fun _ => false, true, false⟩
def ls0 : LS := ⟨0, fun _ => false, fun _ => .live, fun _ => false, fun _ => false, fun _ => sc0, fun _ => sc0⟩
inductive LRun (R : Rule) (Fin : Nat → Prop) : LS → Prop
  | nil : LRun R Fin ls0
  | cons {s} (e) : LRun R Fin s → s.ok R Fin e → LRun R Fin (s.step R e)
/-- the list rule with marks, its clauses as parameters -/
def markRule (fresh sticky stable falls : Bool) (ans := true) (cur := true) : Rule :=
  ⟨true, (· == .fin), false, fresh, sticky, stable, falls, ans, cur⟩
def Scr.full (Fin : Nat → Prop) (x : Scr) : Prop := ∀ k, k < x.n → x.l k = true ∨ (x.m k = true ∧ Fin k)
structure LInv (fr st : Bool) (Fin : Nat → Prop) (s : LS) : Prop where
  vd : ∀ k, s.vd k = .fin → Fin k
  told : ∀ k, s.told k = true → s.mem k = true ∧ Fin k ∧ (st = true ∨ s.vd k = .fin)
  scr : ∀ c, (s.scr c).full Fin
  sc : ∀ k, k < s.n → (s.sc k).full Fin ∧ (fr = true → (s.sc k).n = k)
  ans : ∀ k, k < s.n → (s.sc k).pay = true → (s.sc k).ans = true
theorem linv {fr st sb fa Fin s} (hm : st = true ∨ sb = true ∨ fa = true) (r : LRun (markRule fr st sb fa) Fin s) :
    LInv fr st Fin s := by
  induction r with
  | nil => exact ⟨by simp [ls0], by simp [ls0], by simp [ls0, sc0, Scr.full], by simp [ls0], by simp [ls0]⟩
  | @cons s e _ ok I =>
    have keep : ∀ l k, s.told k = true → s.memo (markRule fr st sb fa) l k = true := fun l k h => by
      obtain ⟨a, _, c⟩ := I.told k h
      unfold LS.memo; split
      · rcases c with c | c
        · simp [markRule, c, a]
        · split <;> simp [c]
      · exact a
    cases e with
    | view v =>
      refine ⟨fun k => (ok k).1, fun k h => ?_, I.scr, I.sc, I.ans⟩
      simp [LS.step, markRule] at h
      obtain ⟨a, b, c⟩ := I.told k h.1
      refine ⟨a, b, ?_⟩
      rcases c with c | c
      · exact .inl c
      · rcases hm with m | m | m
        · exact .inl m
        · exact .inr ((ok k).2 m c)
        · exact .inr (h.2.resolve_left (by simp [m]))
    | shrink k => exact ⟨I.vd, I.told, I.scr, I.sc, I.ans⟩
    | peek l => exact ⟨I.vd, fun k h => ⟨keep l k h, (I.told k h).2⟩, I.scr, I.sc, I.ans⟩
    | list c pay to =>
      refine ⟨I.vd, fun k h => I.told k (by simpa [LS.step, markRule] using h), fun a => ?_, I.sc, I.ans⟩
      simp only [LS.step]; split
      · intro k hk
        cases ht : s.told k with
        | true => exact .inr ⟨(I.told k ht).1, (I.told k ht).2.1⟩
        | false => exact .inl (by have : k < s.n := hk; simp [LS.lists, markRule, ht, this])
      · exact I.scr a
    | answer c =>
      refine ⟨I.vd, fun k h => ?_, fun a => ?_, I.sc, I.ans⟩
      · simp only [LS.step, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | ⟨⟨_, h2⟩, h3⟩
        · exact ⟨keep _ k h, (I.told k h).2⟩
        · have h3 : s.vd k = .fin := by simpa [markRule] using h3
          refine ⟨?_, I.vd k h3, .inr h3⟩
          show s.memo _ _ k = true
          unfold LS.memo; rw [h2]; simp [h3]
      · simp only [LS.step]; split
        · exact fun k hk => (ok rfl k hk).imp id fun ht => ⟨keep _ k ht, (I.told k ht).2.1⟩
        · exact I.scr a
    | file c =>
      refine ⟨I.vd, I.told, I.scr, fun k hk => ?_, fun k hk => ?_⟩ <;> simp only [LS.step] at hk ⊢ <;> split
      · rename_i e; exact ⟨I.scr c, fun h => e ▸ ok.1 h⟩
      · exact I.sc k (by omega)
      · exact ok.2 rfl
      · exact I.ans k (by omega)
variable (P : Prim)
/-- final: the fee note has a path in a fin-deep block of an agreed view -/
def FinM (p : Par) (Ag : Chain → Prop) (y : Keys) (r : Req) : Prop :=
  ∃ V φ j, Ag V ∧ j + p.fin < V.length ∧ (build P y r).feeCm φ ∈ (blk V j).leaves
/-- what is agreed and fin deep is C's -/
def PremV (p : Par) (Ag : Chain → Prop) (C : Chain) : Prop := ∀ V j, Ag V → j + p.fin < V.length → blk C j = blk V j
theorem fin_paid {p Ag y Pr C r} (hA : Auth P y Pr C) (hV : PremV p Ag C) : FinM P p Ag y r → Paid P y C r := by
  rintro ⟨V, φ, j, a, b, c⟩
  obtain ⟨f, _, hm, _, _, tw, _⟩ := fee_leaf P hA (hV V j a b ▸ c)
  exact ⟨j, f, hm, twin_eq P hA hm tw.2⟩
/-- under PremV: each earlier plan is on the list behind plan k, or is remembered AND paid on C -/
theorem list_full {p Ag C st sb fa s} {y : Nat → Keys} {Pr : Nat → Req → Prop} {plan : Nat → Req}
    (hA : ∀ k, Auth P (y k) (Pr k) C) (hV : PremV p Ag C) (hm : st = true ∨ sb = true ∨ fa = true)
    (r : LRun (markRule true st sb fa) (fun k => FinM P p Ag (y k) (plan k)) s) {k k'} (hk : k < s.n) (h : k' < k) :
    ((s.sc k).pay = true → (s.sc k).ans = true) ∧
    ((s.sc k).l k' = true ∨ ((s.sc k).m k' = true ∧ Paid P (y k') C (plan k'))) := by
  refine ⟨(linv hm r).ans k hk, ?_⟩
  obtain ⟨a, b⟩ := (linv hm r).sc k hk
  exact (a k' (by rw [b rfl]; exact h)).imp id fun ⟨x, z⟩ => ⟨x, fin_paid P (hA k') hV z⟩
/-- kin that the user counts at plan k: listed and not named, or unlisted and remembered -/
def counted (s : LS) (kin : Nat → Bool) (named : Nat → Nat → Bool) (k : Nat) : List Nat :=
  (List.range k).filter fun k' => kin k' && (if (s.sc k).l k' then !named k k' else (s.sc k).m k')
/-- once_count with its list hypothesis discharged; only LISTED plans can be named. PremV is not used. -/
theorem once_listed {p C st sb fa Fin s} {y : Nat → Keys} {Pr : Nat → Req → Prop} (L : ∀ k, Led P p (y k) (Pr k) C)
    (plan : Nat → Req) (hm : st = true ∨ sb = true ∨ fa = true) (r : LRun (markRule true st sb fa) Fin s)
    (kin : Nat → Bool) (named : Nat → Nat → Bool) (debts : Nat) (filed : ∀ k, kin k = true → k < s.n)
    (bar : ∀ k i f k', Mined C i f → f.b = build P (y k) (plan k) → (s.sc k).l k' = true → named k k' = true →
      ∃ t, Env p t C i f ∧ Dead P p (y k') t f.b (plan k'))
    (pays : ∀ k, kin k = true → (s.sc k).pay = true)
    (user : ∀ k, kin k = true → (s.sc k).ans = true → Paid P (y k) C (plan k) → (counted s kin named k).length < debts)
    (S : List Nat) (hS : S.Pairwise (· > ·)) (hk : ∀ k ∈ S, kin k = true ∧ Paid P (y k) C (plan k)) : S.length ≤ debts := by
  refine once_count P L plan (kin · = true) (counted s kin named) debts (fun k i f a b c k' d e => ?_)
    (fun k a => user k a ((linv hm r).ans k (filed k a) (pays k a))) S hS hk
  obtain ⟨x, z⟩ := (linv hm r).sc k (filed k a)
  have := x k' (by rw [z rfl]; exact d)
  cases hl : (s.sc k).l k' with
  | false => exact .inl (by simp [hl] at this; simp [counted, d, e, hl, this.1])
  | true =>
    cases hn : named k k' with
    | false => exact .inl (by simp [counted, d, e, hl, hn])
    | true => exact .inr (bar k i f k' b c hl hn)
/-- no marks: ALL files and lines are listed; a paying request files only on an answered list, no plan filed since -/
def fullList (fresh := true) : Rule := ⟨true, fun _ => false, false, fresh, false, false, false, true, false⟩
theorem list_all {Fin s} (r : LRun fullList Fin s) : (∀ k, s.told k = false) ∧ (∀ c k, k < (s.scr c).n → (s.scr c).l k = true) ∧
    ∀ k, k < s.n → ((s.sc k).pay = true → (s.sc k).ans = true) ∧ ∀ k', k' < k → (s.sc k).l k' = true := by
  induction r with
  | nil => simp [ls0, sc0]
  | @cons s e _ ok I =>
    obtain ⟨a, b, d⟩ := I
    cases e with
    | view v => exact ⟨by simp [LS.step, a], b, d⟩
    | shrink | peek => exact ⟨a, b, d⟩
    | list c pay to =>
      refine ⟨by simp [LS.step, a, fullList], fun x k => ?_, d⟩
      simp only [LS.step]; split
      · intro h; have : k < s.n := h; simp [LS.lists, fullList, a, this]
      · exact b x k
    | answer c =>
      refine ⟨by simp [LS.step, a, fullList], fun x k => ?_, d⟩
      simp only [LS.step]; split
      · exact b c k
      · exact b x k
    | file c =>
      refine ⟨a, b, fun k hk => ?_⟩
      simp only [LS.step] at hk ⊢; split
      · rename_i e; exact ⟨ok.2 rfl, fun k' h => b c k' (by rw [ok.1 rfl]; omega)⟩
      · exact d k (by omega)
/-- Paying once on the full list: no memory of verdicts, no PremV for the list; the user counts only what the answered list shows -/
theorem once_all {p C Fin s} {y : Nat → Keys} {Pr : Nat → Req → Prop} (L : ∀ k, Led P p (y k) (Pr k) C)
    (plan : Nat → Req) (r : LRun fullList Fin s) (kin : Nat → Bool) (named : Nat → Nat → Bool) (debts : Nat)
    (filed : ∀ k, kin k = true → k < s.n ∧ (s.sc k).pay = true)
    (bar : ∀ k i f k', Mined C i f → f.b = build P (y k) (plan k) → (s.sc k).l k' = true → named k k' = true →
      ∃ t, Env p t C i f ∧ Dead P p (y k') t f.b (plan k'))
    (user : ∀ k, kin k = true → (s.sc k).ans = true → Paid P (y k) C (plan k) →
      ((List.range k).filter fun k' => kin k' && (s.sc k).l k' && !named k k').length < debts)
    (S : List Nat) (hS : S.Pairwise (· > ·)) (hk : ∀ k ∈ S, kin k = true ∧ Paid P (y k) C (plan k)) : S.length ≤ debts := by
  refine once_count P L plan (kin · = true) _ debts (fun k i f a b c k' d e => ?_)
    (fun k a => user k a (((list_all r).2.2 k (filed k a).1).1 (filed k a).2)) S hS hk
  have hl := ((list_all r).2.2 k (filed k a).1).2 k' d
  cases hn : named k k' with
  | false => exact .inl (by simp [d, e, hl, hn])
  | true => exact .inr (bar k i f k' b c hl hn)
/-! plays. Plan 0 = r0; plan 1 = rn, same debt, new string, other note -/
def rn : Req := ⟨[], ⟨[.spend (nt 2) (.n 24), .pay (addr P0 q 1) 0 0 ((nt 2).cm y.avk) (.n 24) 10 (.n 7)], .n 24⟩, 90, 9, [], .nil⟩
def Vn := [B0, bk f0, nb, nb]
def Cn := Vn ++ [bk (fm rn Vn 1)]
theorem both_paid : LB [r0, rn] Cn ∧ Paid P0 y Cn r0 ∧ Paid P0 y Cn rn ∧ FinM P0 p0 (· = Vn) y r0 ∧ PremV p0 (· = Vn) Cn :=
  ⟨by decide +kernel, ⟨1, f0, by decide +kernel, rfl⟩, ⟨4, fm rn Vn 1, by decide +kernel, rfl⟩,
   ⟨Vn, 1, 1, rfl, by decide, by decide +kernel⟩, fun V j a b => by
    subst a
    have : j = 0 ∨ j = 1 ∨ j = 2 := by simp [p0, Vn] at b; omega
    rcases this with rfl | rfl | rfl <;> rfl⟩
def vw (x : Vd) : Evt := .view fun k => if k = 0 then x else .live
theorem nf_m (k : Nat) : ¬(if k = 0 then Vd.mined else Vd.live) = Vd.fin := by split <;> simp
def nw (c : Nat) : Evt := .list c true fun _ => false
def okL (R : Rule) : LS → List Evt → Prop | _, [] => True | s, e :: l => s.ok R (· = 0) e ∧ okL R (s.step R e) l
theorem runL {R} : ∀ {l s}, LRun R (· = 0) s → okL R s l → LRun R (· = 0) (l.foldl (LS.step R) s)
  | [], _, r, _ => r
  | e :: l, s, r, h => runL (l := l) (s := s.step R e) (.cons e r h.1) h.2
/-- a legal run files two kin plans and the user counts c at the second; c = [] with both_paid: one debt paid twice -/
def Ends (R : Rule) (l : List Evt) (c : List Nat) (n := 1) : Prop := let s := l.foldl (LS.step R) ls0
  LRun R (· = 0) s ∧ s.n = n + 1 ∧ (s.sc n).ans = true ∧ counted s (fun k => k == 0 || k == n) (fun _ _ => false) n = c
macro "play" : tactic => `(tactic| exact ⟨runL .nil (by simp [okL, LS.ok, LS.step, vw, nw, ls0, sc0, LS.lists, markRule, fullList, nf_m] <;> omega), rfl, rfl, by decide⟩)
/-- without the clause on unmarked lines, marking final verdicts: final asleep, new string -/
theorem no_unmarked_clause (st) : Ends ⟨false, (· == .fin), false, true, st, true, false, true, false⟩ [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 1, .answer 1, .file 1] [] := by
  cases st <;> play
/-- marking mined and final verdicts: listed mined, forked out (and so shown), remined, final asleep, new string -/
theorem mined_marks (st) : Ends ⟨true, fun v => v == .fin || v == .mined, false, true, st, true, false, true, true⟩
    [nw 0, .answer 0, .file 0, vw .mined, nw 5, .answer 5, vw .live, nw 6, .answer 6, vw .fin, .shrink 0, nw 1, .answer 1, .file 1] [] := by cases st <;> play
/-- when non-paying lists mark too (anyReq): an unread post's list marks it -/
theorem no_paying (st) : Ends ⟨true, (· == .fin), true, true, st, true, false, true, true⟩
    [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, .list 5 false fun _ => false, nw 1, .answer 1, .file 1] [] := by cases st <;> play
/-- without fresh, the list shown once: request 1 lists, waits unfiled, request 0 files; same fp too -/
theorem stale_list (st) : Ends (markRule false st true true) [.list 1 true fun _ => true, .answer 1, nw 0, .answer 0, .file 0, .file 1] [] := by
  cases st <;> play
/-- the list rule with last-shown memory: a final verdict falls on a short view and is shown so -/
theorem fallen : Ends (markRule true false false false)
    [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 5, .answer 5, vw .live, .peek (· == 0), nw 1, .answer 1, .file 1] [] := by play
/-- the same runs under the list rule (the last with the mark falling): plan 0 is counted -/
theorem play_list (st) : Ends (markRule true st true false) [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 1, .answer 1, .file 1] [0] ∧
    Ends (markRule true st true false) [nw 0, .answer 0, .file 0, vw .mined, nw 5, .answer 5, vw .live, nw 6, .answer 6, vw .fin, .shrink 0, nw 1, .answer 1, .file 1] [0] ∧
    Ends (markRule true st true false) [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 5, .answer 5, nw 1, .answer 1, .file 1] [0] ∧
    Ends (markRule true st false true)
      [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 5, .answer 5, vw .live, .peek (· == 0), nw 1, .answer 1, .file 1] [0] := by
  cases st <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> play
/-- plan 0 is r0, plan 1 the retry r3; the state after r0 is filed, stopped and closed, and r3 is listed, answered and filed -/
def plO (k : Nat) : Req := if k = 0 then r0 else r3
def retry (R : Rule) : LS := [nw 0, .answer 0, .file 0, .view fun _ => .stopped, .shrink 0, nw 1, .answer 1, .file 1].foldl (LS.step R) ls0
theorem bar_void (k i f k') (hm : Mined CVoid i f) (hb : f.b = build P0 y (plO k)) (hn : (k == 1 && k' == 0) = true) :
    ∃ t, Env p0 t CVoid i f ∧ Dead P0 p0 y t f.b (plO k') := by
  obtain ⟨rfl, rfl⟩ : k = 1 ∧ k' = 0 := by simpa using hn
  obtain ⟨rfl, rfl⟩ := one_effect ledVoidRetry.led.valid hm envVoid.1 (by rw [hb]; rfl)
  exact ⟨tVoid, envVoid.2, deadVoid⟩
/-- play for once_listed with the falling mark: r0 stopped, erased, listed, named; r3 paid -/
theorem play_listed : let s := retry (markRule true false false true)
    (Led P0 p0 y (· ∈ [r0, vo, r3]) CVoid ∧ LRun (markRule true false false true) (· = 0) s ∧
      (∀ k, k < 2 → k < s.n ∧ (s.sc k).pay = true ∧ (counted s (· < 2) (fun k k' => k == 1 && k' == 0) k).length < 1) ∧
      ∀ k i f k', Mined CVoid i f → f.b = build P0 y (plO k) → (k == 1 && k' == 0) = true →
        ∃ t, Env p0 t CVoid i f ∧ Dead P0 p0 y t f.b (plO k')) ∧
    (s.sc 1).l 0 = true ∧ Paid P0 y CVoid (plO 1) ∧
    ∀ S : List Nat, S.Pairwise (· > ·) → (∀ k ∈ S, decide (k < 2) = true ∧ Paid P0 y CVoid (plO k)) → S.length ≤ 1 := by
  intro s
  have r : Ends (markRule true false false true) [nw 0, .answer 0, .file 0, .view fun _ => .stopped, .shrink 0, nw 1, .answer 1, .file 1] [0] := by play
  have a : ∀ k, k < 2 → k < s.n ∧ (s.sc k).pay = true ∧ (counted s (· < 2) (fun k k' => k == 1 && k' == 0) k).length < 1 := by decide
  exact ⟨⟨ledVoidRetry.led, r.1, a, bar_void⟩, by decide, ⟨2, _, envVoid.1, rfl⟩,
    once_listed P0 (fun _ => ledVoidRetry.led) plO (.inr (.inr rfl)) r.1 (· < 2) (fun k k' => k == 1 && k' == 0) 1
      (fun k h => (a k (of_decide_eq_true h)).1) (fun k i f k' hm hb _ hn => bar_void k i f k' hm hb hn)
      (fun k h => (a k (of_decide_eq_true h)).2.1) (fun k h _ _ => (a k (of_decide_eq_true h)).2.2)⟩
/-- another debt's request relists and files unread, which marks plan 0 -/
theorem unread_mark (st) : Ends (markRule true st true true false)
    [nw 5, .answer 5, nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 5, .file 5, nw 1, .answer 1, .file 1] [] 2 := by
  cases st <;> play
/-- a list made before the mark fell is answered after -/
theorem late_answer : Ends (markRule true false false true true false)
    [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 5, .answer 5, nw 1, vw .live, .peek (· == 0), .answer 1, .file 1] [] := by play
/-- full list: the run of no_unmarked_clause, and one with a fork, an unread list, a fall and a late answer, count plan 0; without fresh it is missed -/
theorem play_all : Ends fullList [nw 0, .answer 0, .file 0, vw .fin, .shrink 0, nw 1, .answer 1, .file 1] [0] ∧
    Ends fullList [nw 0, .answer 0, .file 0, vw .mined, nw 5, .answer 5, vw .live, vw .fin, .shrink 0, nw 6, nw 1, vw .live,
      .peek (· == 0), .answer 1, .file 1] [0] ∧
    Ends (fullList false) [nw 1, .answer 1, nw 0, .answer 0, .file 0, .file 1] [] := by refine ⟨?_, ?_, ?_⟩ <;> play
/-- play for once_all -/
theorem play_once_all : let s := retry fullList
    (Led P0 p0 y (· ∈ [r0, vo, r3]) CVoid ∧ LRun fullList (· = 0) s ∧
      (∀ k, k < 2 → (k < s.n ∧ (s.sc k).pay = true) ∧
        ((List.range k).filter fun k' => decide (k' < 2) && (s.sc k).l k' && !(k == 1 && k' == 0)).length < 1) ∧
      ∀ k i f k', Mined CVoid i f → f.b = build P0 y (plO k) → (k == 1 && k' == 0) = true →
        ∃ t, Env p0 t CVoid i f ∧ Dead P0 p0 y t f.b (plO k')) ∧
    (s.sc 1).l 0 = true ∧ Paid P0 y CVoid (plO 1) ∧
    ∀ S : List Nat, S.Pairwise (· > ·) → (∀ k ∈ S, decide (k < 2) = true ∧ Paid P0 y CVoid (plO k)) → S.length ≤ 1 := by
  intro s
  have r : Ends fullList [nw 0, .answer 0, .file 0, .view fun _ => .stopped, .shrink 0, nw 1, .answer 1, .file 1] [0] := by play
  have a : ∀ k, k < 2 → (k < s.n ∧ (s.sc k).pay = true) ∧
      ((List.range k).filter fun k' => decide (k' < 2) && (s.sc k).l k' && !(k == 1 && k' == 0)).length < 1 := by decide
  exact ⟨⟨ledVoidRetry.led, r.1, a, bar_void⟩, by decide, ⟨2, _, envVoid.1, rfl⟩,
    once_all P0 (fun _ => ledVoidRetry.led) plO r.1 (· < 2) (fun k k' => k == 1 && k' == 0) 1
      (fun k h => (a k (of_decide_eq_true h)).1) (fun k i f k' hm hb _ hn => bar_void k i f k' hm hb hn)
      (fun k h _ _ => (a k (of_decide_eq_true h)).2)⟩
/-- Led.lo (read by dead_sound's 'absent') from the same two premises as dead_trigger; in the recursive design lag = 511, fin = 100 -/
theorem lo_first {p C j f e0} (hV : Valid p C) (hm : Mined C j f)
    (he : e0 ≤ f.e ∨ ∃ l0, e0 = (l0 - 1 - p.lag) / p.E ∧ l0 ≤ j + p.fin ∧ p.fin ≤ p.lag + 1) : e0 ≤ j / p.E := by
  rcases he with h | ⟨l0, rfl, b, c⟩
  · obtain ⟨_, h2, h3⟩ := hV.life j f hm
    have hE : 0 < p.E := by rcases Nat.eq_zero_or_pos p.E with h | h; · simp [h] at h3
                            · exact h
    exact Nat.le_trans h ((Nat.le_div_iff_mul_le hE).2 h2)
  · exact Nat.div_le_div_right (by omega)
/-! a plan dead by absence -/
theorem epoch_range {p C j f} (hV : Valid p C) (hm : Mined C j f) : f.e ≤ f.b.emax ∧ f.e ≤ j / p.E ∧ j / p.E ≤ f.e + 1 := by
  obtain ⟨h1, h2, h3⟩ := hV.life j f hm
  have hE : 0 < p.E := by rcases Nat.eq_zero_or_pos p.E with h | h; · simp [h] at h3
                          · exact h
  have := (Nat.div_lt_iff_lt_mul hE).2 h3
  exact ⟨h1, (Nat.le_div_iff_mul_le hE).2 h2, by omega⟩
/-- Dead by absence: an input absent from the first request's e0 to file emax + 1. A mined form has e ≥ e0, or
    (a copy lent, under PremV) e0 is the epoch of an anchor l0 in the request's view and the form lies outside that view's final blocks; needs fin ≤ lag + 1 -/
theorem dead_trigger {p C i t a e0 j f'} {x : Note} (hV : Valid p C) (hl : t.lent = false) (hL : Link p t C i)
    (hx : f'.b.emax + 1 < (t.anc p).hist.length)
    (ha : ∀ e, e0 ≤ e → e ≤ f'.b.emax + 1 → x.nf a e ∉ (t.anc p).hist.getD e []) (hz : (a, Act.spend x) ∈ f'.b.acts)
    (he : e0 ≤ f'.e ∨ ∃ l0, e0 = (l0 - 1 - p.lag) / p.E ∧ l0 ≤ j + p.fin ∧ p.fin ≤ p.lag + 1) : ¬ Mined C j f' := fun hm => by
  obtain ⟨h1, w, h2, h3⟩ := word_filed hV hm hm hz
  have k := epoch_range hV hm
  obtain ⟨l, _, e⟩ := hL hl
  rw [e] at hx ha
  cases List.mem_singleton.1 h2
  refine ha (j / p.E) ?_ (by omega) (by rwa [hist_get (by omega)])
  rcases he with h | ⟨l0, rfl, b, c⟩
  · omega
  · exact Nat.div_le_div_right (by omega)
/-- the skip hides a number mined above a seen one eight higher (without RuleP's order clause) -/
theorem miss_skip : Miss 9 fun n j => n = 0 ∧ j = 0 ∨ n = 9 ∧ j = 1 ∨ n = 1 ∧ j = 5 :=
  ⟨_, 1, 5, .cons (.cons (.cons .nil
    (.read (n := 0) (j := 0) (c := 0) (intro' := fun _ => True) (up' := fun _ => 0)
      (by simp [st0]) (by simp) (by simp) (by simp) (by simp [st0]) (by simp)))
    (.read (n := 9) (j := 1) (c := 0) (intro' := fun _ => True) (up' := fun _ => 0)
      (by simp [st0]) (by simp) (by simp) (by simp) (by simp) (by simp)))
    (.pass (up' := fun _ => 9) (by simp) (by
      rintro n j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _ _
      · exact .inl (by simp)
      · exact .inl (by simp)
      · exact .inr ⟨9, 1, by simp, .inr (by decide), by decide⟩)),
    by simp, by simp [st0], by decide, by simp [st0]⟩
end LightWalletModel
