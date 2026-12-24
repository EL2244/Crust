import Validator.StepUnits
/-! Lists of messages are short, and so are their messages. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.DerivationTables
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits.Cfg List
@[simp] def Sh (a : LedgerRules.Safe.Call W4) : Prop := (0 < a.2.length ∧ a.2.length ≤ 30) ∧ (a.1 < 64 ∨ 66 < a.1)
def Bd (n : ℕ) (l : Cs W4) : Prop := l.length ≤ n ∧ ∀ a ∈ l, Sh a
attribute [local simp] tls tsn DomainTagNumber.an DomainTagNumber.kl DomainTagNumber.it DomainTagNumber.as DomainTagNumber.mk DomainTagNumber.k DomainTagNumber.pk DomainTagNumber.nk DomainTagNumber.ao DomainTagNumber.pad DomainTagNumber.cm DomainTagNumber.DV DomainTagNumber.r DomainTagNumber.f DomainTagNumber.B DomainTagNumber.rk DomainTagNumber.A DomainTagNumber.L DomainTagNumber.DS DomainTagNumber.msg DomainTagNumber.ow DomainTagNumber.au DomainTagNumber.nf
variable {n m : ℕ} {l r : Cs W4} {o : LedgerRules.Ops W4} {P : Par} {v : Vars W4 U Bool}
theorem Bd.nil : Bd 0 [] := ⟨le_rfl, nofun⟩
theorem Bd.le (h : Bd n l) (e : n ≤ m) : Bd m l := ⟨h.1.trans e, h.2⟩
theorem Bd.cons {a : LedgerRules.Safe.Call W4} (h : Bd n l) (e : Sh a) : Bd (n + 1) (a :: l) := ⟨Nat.succ_le_succ h.1, forall_mem_cons.2 ⟨e, h.2⟩⟩
theorem Bd.app (h : Bd n l) (k : Bd m r) : Bd (n + m) (l ++ r) := ⟨length_append.trans_le (Nat.add_le_add h.1 k.1), forall_mem_append.2 ⟨h.2, k.2⟩⟩
theorem Bd.ite {p : Prop} [Decidable p] (h : Bd n l) (k : Bd m r) : Bd (n + m) (if p then l else r) := by split; exacts [h.le (by omega), k.le (by omega)]
theorem Bd.flat {α} {f : α → Cs W4} : ∀ {s : List α}, (∀ x ∈ s, Bd n (f x)) → Bd (s.length * n) (s.flatMap f)
  | [], _ => Bd.nil.le (Nat.zero_le _)
  | _ :: _, h => ((h _ (.head _)).app (Bd.flat (forall_mem_cons.1 h).2)).le (by simp [Nat.succ_mul, Nat.add_comm])
theorem Bd.map {α} {f : α → LedgerRules.Safe.Call W4} {s : List α} (h : ∀ x, Sh (f x)) : Bd s.length (s.map f) := ⟨(length_map _).le, forall_mem_map.2 fun x _ => h x⟩
theorem tr_len {f : W4 → W4 → W4} : ∀ x p, (LedgerRules.AppendTrees.calls f x p).length = p.length | _, [] => rfl | _, _ :: p => congrArg (· + 1) (tr_len _ p)
theorem climb_bd {t x p} (h : t < 64 ∨ 66 < t := by decide) : Bd p.length (climbCalls o t x p) := tr_len x p ▸ Bd.map fun _ => by simpa
theorem ev_bd : ∀ {x p}, Bd p.length (evL o x p) | _, [] => .nil | _, _ :: _ => ev_bd.cons (by unfold st; split <;> simp [ca])
theorem evp_bd {x a} : Bd n (evL o x (pth v a n)) := ev_bd.le (by simp [pth])
theorem ups_bd : ∀ {x p}, Bd p.length (ups o x p).2 | _, [] => .nil | _, _ :: _ => ups_bd.cons (by unfold pair tg; split <;> split <;> simp)
theorem chain_bd : ∀ {x p}, Bd p.length (LedgerRules.RecursiveRows.chain o x p).2 | _, [] => .nil | _, _ :: _ => chain_bd.cons (by simp)
theorem full_bd {g} : ∀ {k i}, Bd (3 ^ k) (fullL o g k i) | 0, _ => Bd.nil.le (by simp) | k + 1, _ => ((full_bd.app full_bd).cons (by simp [ca])).le (by have := Nat.pow_pos (n := k) (by decide : 0 < 3); omega)
theorem level_bd : ∀ (s : List W4) j, Bd s.length (level o false false s j).2.2 ∧ (level o false false s j).1.length ≤ s.length
  | [], _ | [_], _ => ⟨Bd.nil.le (Nat.zero_le _), le_rfl⟩
  | _ :: _ :: s, j => ⟨((level_bd s j.tail).1.cons (by simp)).le (by simp), Nat.succ_le_succ ((level_bd s j.tail).2.trans (Nat.le_succ _))⟩
theorem tree_bd : ∀ {k s j}, Bd (k * s.length) (tree o false false k s j).2
  | 0, _, _ | _ + 1, [], _ | _ + 1, [_], _ => Bd.nil.le (Nat.zero_le _)
  | k + 1, a :: b :: s, j => have y := level_bd (o := o) (a :: b :: s) j; (y.1.app tree_bd).le (by have := Nat.mul_le_mul_left k y.2; rw [Nat.succ_mul]; omega)
theorem copies_bd {k} : ∀ {f s u}, Bd s.length (LedgerRules.RecursiveRows.copies o k f s u).2.2 | [], _, _ => Bd.nil.le (Nat.zero_le _) | _ :: _, _, _ => (chain_bd.app copies_bd).le (by simp; omega)
theorem lift_bd {s : List (LWit W4 U Bool)} (h : ∀ x ∈ s, x.path.length ≤ 14) : Bd (s.length * 15) (liftC o s) := .flat fun x m => ((climb_bd).le (h x m)).cons (by simp [LedgerRules.ChainCircuits.ancC])
theorem lf_bd (e : P.lgE = 12) {a} : ∀ k, Bd (k * 15) (liftC o (lfL P o v a k))
  | 0 => .nil
  | k + 1 => by unfold lfL; split; exacts [(((climb_bd).cons (by simp [LedgerRules.ChainCircuits.ancC])).app (lf_bd e k)).le (by simp [lw, pth, e]; omega), (lf_bd e k).le (by omega)]
theorem ln_bd {E k} : ∀ i, Bd ((i + 1) * k) (lnL o P E v k i)
  | 0 => (Bd.map fun _ => by simp [CachedHistory.dg]).le (by simp)
  | i + 1 => ((ln_bd i).app (Bd.map fun _ => by simp [CachedHistory.dg])).le (by simp [Nat.succ_mul])
theorem row_bd {s : List (Row W4 U Bool)} (h : ∀ x ∈ s, x.ws.length = 2 ∧ x.path.length ≤ 4) : Bd (s.length * 5) (LedgerRules.Safe.rowC o s) := .flat fun x m => ((climb_bd).le (h x m).2).cons (by simp [h x m])
/-- splits a list; leaves the side goals -/
macro "bd" : tactic => `(tactic| (apply Bd.le; focus repeat' with_reducible first
  | assumption | exact Bd.nil | exact evp_bd | exact ups_bd | exact chain_bd | exact full_bd | exact tree_bd | exact copies_bd | exact ln_bd _ | exact lf_bd ‹_› _
  | apply Bd.app | apply Bd.cons | apply Bd.ite | apply Bd.map | (apply Bd.flat; intro _ _; try dsimp only)))
theorem wit_bd {g : LedgerRules.RecursiveRows.Cfg} {w : LedgerRules.RecursiveRows.Wit W4} (u : g.un = 0 ∧ g.k ≤ 32 ∧ w.kids.length ≤ g.k) (k : ∀ q ∈ w.kids, q.un = [] ∧ q.p.length ≤ 14) (s : ∀ x ∈ w.slots, x.p.length ≤ 17) {rs} :
    Bd (2 + 49 * g.k + 19 * w.slots.length + 2 * w.walk.length) (w.calls o g ++ liftC o (lifts [.n g rs w])) := by
  have a : Bd (w.kids.length * 1) (w.kids.flatMap (·.calls o g)) := .flat fun q m => by simp [Kid.calls, Kid.val, u, k q m, Bd]
  have b : Bd (w.slots.length * 17) (w.slots.flatMap fun s => (ups o s.v s.p).2) := .flat fun x m => ups_bd.le (s x m)
  have c := lift_bd (o := o) (s := lifts [.n g rs w]) (by simpa [lifts, Wit.lw] using fun q m => (k q m).2)
  have d : Bd (33 * g.k) (w.top o g).2 := by
    have : Bd (32 * g.k) (if 0 < g.walk ∧ g.slots = 0 then (w.out, []) else tree o false false g.k (w.ts o g) w.join).2 := by split; exact Bd.nil.le (Nat.zero_le _); exact tree_bd.le (by simp only [Wit.ts, length_map]; nlinarith)
    unfold Wit.top; dsimp only; split; exacts [(this.app chain_bd).le (by simp [Wit.ts]; omega), this.le (by omega)]
  unfold Wit.calls Wit.B Wit.cp walkC; dsimp only; bd
  all_goals simp [anC, lifts, Wit.sv]
  omega
variable {Hs : Hist} {N : LedgerRules.Safe.SC o P Hs}
theorem v_bd {x w} (g : x.g.length = 4) (p : w.pos.length = 4 ∧ ∀ q ∈ w.pos, q.path.length = 57) (t : P.vt.on = false) (n : ∀ k j, Bd 1 (N.nfC k j)) : Bd 300 ((Step.v x w).calls o ++ (laneC N.core (.v x, .v [] w) ++ [])) := by
  have a : Bd (w.pos.length * 70) (w.pos.flatMap fun p => LedgerRules.Safe.posC o P w.rho p ++ N.nfC (p.key (val o) P w.e).2.1 w.e ++ N.nfC (p.key (val o) P w.e).2.1 (w.e + 1) ++
      climbC o DomainTagNumber.nd (p.leaf (val o) P w.rho w.e).2 p.path ++ if p.isV (val o) P then N.aC p.o p.row ++ N.gC p.o w.e p.row else []) := .flat fun q m => by
    have := n (q.key (val o) P w.e).2.1 w.e; have := n (q.key (val o) P w.e).2.1 (w.e + 1); have : Bd 57 (climbC o DomainTagNumber.nd (q.leaf (val o) P w.rho w.e).2 q.path) := p.2 q m ▸ climb_bd
    rw [if_neg (by simp [Pos.isV, t, val])]; unfold LedgerRules.Safe.posC; bd; all_goals simp [cmC]
  have l : (x.words (val o) 0).length = 14 := by simp [VPub.words, g]
  unfold Step.calls LedgerRules.Safe.laneC factC witC callsV LedgerRules.Safe.linkC SC.core liftC; dsimp only; rw [flatMap_nil]; bd
  all_goals simp [dvC, anC, LedgerRules.Safe.ancC, descs, feeC, cmC, VPub.on, l, p, g]
theorem s_bd {x w} (g : w.blinds.length = 4) : Bd 10 ((Step.s x w).calls o ++ (laneC N (.s x, .s { w with auth := [] }) ++ [])) := by
  unfold Step.calls LedgerRules.Safe.laneC factC witC callsS; dsimp only; bd
  all_goals simp [dsC, g]
theorem core_bd {k x} {os : List ℕ} : Bd (2 + os.length * 5) (coreC o 4 1 (gw v 4 k x os)) := by
  have := row_bd (o := o) (s := (gw v 4 k x os).rs.map (·.2.1)) (by simp [gw, LedgerRules.RecursiveRows.rowW, pth]); unfold coreC; bd; all_goals simp [okC, polC, gw]
  omega
theorem cac_bd {E s k} (x : P.lgE = 12) : Bd 200 (upL o v) ∧ Bd 1100 (bdL o P E v 116) ∧ Bd 100 (valL o P v) ∧ Bd (k * 15 + 50) (hsL o P v s k) := by
  unfold upL bdL valL hsL pageL; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> bd
  all_goals simp [cr, ca, CachedHistory.Un.c, pws, LedgerRules.ChainCircuits.ancC]
  all_goals intros; split <;> simp
variable [S : Shp] {c : CompiledCircuits.Cfg} {I : Inst} {i : ℕ} {w : Asg}
theorem calC_bd {e T} (x : c.P.lgE = 12) (s : S.lv = 116 ∧ S.lh = 65 ∧ S.lb = 116) (n : i ≠ 1) : Bd 4000 (calC c e I T i w) := by
  have : nlift i ≤ 116 := by unfold nlift; split <;> omega
  obtain ⟨_, _, _, _⟩ := cac_bd (o := I.x.o) (v := wit (e.g i).2 decW w) (E := cE c) (s := i = 3) (k := nlift i) x; have := (cac_bd (o := I.o) (v := wit (e.g i).2 decW w) (E := cE c) (s := true) (k := 0) x).2.2.1
  have t : 66 < tagC i := by unfold tagC; split_ifs <;> decide
  unfold calC; dsimp only; rw [if_neg n, s.2.2]; bd
  all_goals simp [opnL, oL, pws, wordsQuad, gq, Function.comp_def, t]
  all_goals first | omega | split <;> simp
end CompiledCircuits.DerivationTables
