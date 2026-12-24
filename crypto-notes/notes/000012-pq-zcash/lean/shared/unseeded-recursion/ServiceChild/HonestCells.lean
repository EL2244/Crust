import ServiceChild.HonestLogTest
import RecursiveGate.ChildLog
import ServiceChild.UniqueRun
import RecursiveGate.HonestTreeOpens
/-! The honest log of the service child: real cells at the listed calls; openings by look-ups; every accepted run is a listed chain. -/
set_option linter.deprecated false
namespace CompiledCircuits.ServiceLog
open TowerField TowerProofs TowerProofs.CellExtract CompiledCircuits.IndexedVerifierText RecursiveGate LedgerRules.ChainCircuits List Classical
open Rows (In D Out)
open CompiledCircuits.HiddenVerifierText (Bd cv On)
def out (u : Cx) : Out := ⟨cv (encW u.lo), cv (encW (cmp2 u.t u.lf u.k u.p u.q).2)⟩
/-- G is a function; on the slice it holds the listed calls and no other, with real outputs; cl = their cells -/
def Lst (E : Array Cx) (find : UInt64 → ℕ) (G : Log In Cell) (cl : In → Cell) : Prop := (∀ z c, G (z, c) → c = cl z) ∧ (∀ u, inH E find u = true → G (zc u, cl (zc u)) ∧ BlakeCipher.outp (zc u).cv (cl (zc u) 0) = out u) ∧ ∀ e, G e → Sl e.1 → ∃ u, inH E find u = true ∧ e.1 = zc u
variable {E : Array Cx} {find : UInt64 → ℕ} {N : HF} {u : Cx} {G : Log In Cell} {cl : In → Cell}
theorem sp_in (h : inH E find u = true) : E[find u.lo.a]? = some u ∧ u.lf = 0x1b00000040 ∧ kd u.t.toBitVec ≠ 2 := (of_decide_eq_true h).imp_left fun a => of_decide_eq_true (Bool.and_eq_true_iff.1 a).2
theorem own0 {z : In} (h : kd z.ct.c ≠ 2) : own z = (z, 0) := if_neg fun e => h ((congrArg (fun c : D => kd c.c) e).trans (ix_tq (x := tx z.ct.c) (k := 2) (b := jx z.ct.c) (i := ix z.ct.c) (by unfold TowerProofs.ChildLayoutSteps.ix TowerProofs.ChildLayoutSteps.jx TowerProofs.ChildLayoutSteps.tx; omega)).2.2)
theorem zi_cu (h : u.lf = 0x1b00000040) : CipherLift.zi u.cu = zc u := by unfold Cx.cu; rw [h]; rfl
theorem out_eq : oc u.cu = out u := by
  have e := cmp2_eq u.t u.lf u.k u.p u.q; have l := ByteBridge.cmp_eq u.t u.lf u.k u.p u.q; rw [out, Cx.lo, l, show encW _ = _ from congrArg (·.2) e]; rfl
attribute [local irreducible] Cx.lo oc out in
/-- the child's view of the one list of calls -/
theorem lst_of {F D} (h : Same (Calls F E find) D) (s : slB E find = true) : ∃ cl, Lst E find (· ∈ D) cl := by
  have f : ∀ z c, (z, c) ∈ D → c = epsilon fun c => (z, c) ∈ D := fun z c m => h.2.1 _ _ _ m (epsilon_spec (p := fun c => (z, c) ∈ D) ⟨c, m⟩)
  refine ⟨_, f, fun u i => ?_, fun e m l => ?_⟩
  · obtain ⟨c, a, b⟩ := SameO.prim h (inE_ok (of_decide_eq_true i).1); rw [zi_cu (sp_in i).2.1, own0 (sp_in i).2.2] at a b; rw [← f _ _ a]; exact ⟨a, b.trans out_eq⟩
  obtain ⟨v, a, b⟩ := (h.1 _).1 ⟨_, m⟩; rw [← cu_of v] at a b; generalize ofCu v = u at a b
  have y : u.lf = 0x1b00000040 ∧ u.t.toNat / 281474976710656 = rung(0x332, 0x334) := by
    rw [b] at l; unfold TowerProofs.ChildLayoutSteps.own at l; split at l <;> rename_i c
    exacts [⟨congrArg (fun d : Rows.D => (⟨d.d⟩ : UInt64)) c, (ix_tq (x := tx (CipherLift.zi u.cu).ct.c) (k := 1) (b := 0) (by unfold TowerProofs.ChildLayoutSteps.ix TowerProofs.ChildLayoutSteps.tx; omega)).2.1.symm.trans l.2⟩, ⟨congrArg (fun d : Rows.D => (⟨d.d⟩ : UInt64)) l.1, l.2⟩]
  refine ⟨_, of_decide_eq_true (Array.all_eq_true_iff_forall_mem.1 s u ?_) y, ?_⟩
  · rw [Calls, of_cu] at a; unfold RecursiveGate.cf at a; split at a; exact Array.mem_of_getElem? a
    have : ∀ k m j, (chX k m j).t = 0 := fun k m j => by cases j <;> rfl
    rw [← Option.some.inj a, this] at y; cases y.2
  · rw [b, zi_cu y.1]; unfold TowerProofs.ChildLayoutSteps.own base; dsimp only; split <;> rename_i c
    exacts [by erw [if_pos (congrArg (·.c) c)]; rfl, by erw [if_neg fun e => c (congrArg cT e)]]
variable (cl) in
def ent (u : Cx) : In × Cell := (zc u, cl (zc u))
variable (H : Lst E find G cl)
include H
theorem low_eq (h : inH E find u = true) : BlakeCipher.low (cl (zc u) 0) = cv (encW u.lo) := congrArg Out.lo (H.2.1 u h).2
theorem fn (z c c') (a : G (z, c)) (b : G (z, c')) : c = c' := (H.1 _ _ a).trans (H.1 _ _ b).symm
attribute [local irreducible] Cx.lo zc inH in
theorem nc : ¬ N.sig.Col G := fun ⟨⟨z, _⟩, ⟨y, _⟩, p, q, x, c, d⟩ => by
  cases H.1 _ _ p; cases H.1 _ _ q; refine x (congrArg (fun z => (z, cl z)) ?_)
  dsimp only at c; split_ifs at c with i j; swap; exact Sum.inr.inj c
  obtain ⟨u, a, rfl⟩ := H.2.2 _ p i; obtain ⟨v, b, rfl⟩ := H.2.2 _ q j
  have : u.lo.a = v.lo.a := congrArg (fun y : D => (⟨y.a⟩ : UInt64)) ((low_eq H a).symm.trans (Eq.trans d (low_eq H b)))
  exact congrArg _ (Option.some.inj ((sp_in a).1.symm.trans (this ▸ (sp_in b).1)))
theorem paX_ok : ∀ r d w, paX E find N r d = some w → N.Pa (fst G) r w d
  | t :: r, d, w, g => by
    obtain ⟨u, a, h⟩ := Option.bind_eq_some_iff.1 g; clear g; dsimp only at h; split at h; swap; cases h
    obtain ⟨rfl, f, b, c, s, k⟩ := ‹_ ∧ _›
    have m : fst G (zc u, out u) := ⟨_, H.2.1 u (decide_eq_true ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true f, decide_eq_true a⟩, b, c ▸ k⟩)⟩; have i : Is (zc u) t.1 := ⟨congrArg cT c, s⟩
    cases r with
    | nil => cases h; exact .first i k m
    | cons c r =>
      simp only [head?_cons, Option.elim] at h; split at h; swap; cases h
      obtain ⟨v, y, rfl⟩ := Option.map_eq_some_iff.1 h; exact .next i k ‹_› m (paX_ok _ _ _ y)
theorem opnX_ok {l r i s} (h : opnX E find N l r i = some s) : N.fmt.tab G () l r i = some s := (N.fmt.tab_iff (nc H)).2 (by
  obtain ⟨z, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨c, b, h⟩ := Option.bind_eq_some_iff.1 h; split at h; swap; cases h
  obtain ⟨w, y, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨z, a, c, b, ‹_›, w, paX_ok H _ _ _ y, rfl⟩)
theorem chB_ok : ∀ L, chB E find N L = true → (∀ u ∈ L, inH E find u = true) ∧ ∀ u K, L = u :: K → N.Tx G (K.map (ent cl)) (zc u)
  | [], _ => ⟨nofun, nofun⟩
  | u :: L, h => by
    simp only [chB, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨a, b⟩, c, d, e⟩ := h; obtain ⟨p, q⟩ := chB_ok L a
    have s : HF.St (zc u) L.length := ⟨⟨congrArg cT c, (ix_tg (by omega)).2.2.2⟩, d⟩
    refine ⟨forall_mem_cons.2 ⟨b, p⟩, ?_⟩; rintro _ _ ⟨⟩; cases L with
    | nil => exact .start s e
    | cons v L => exact .more (e := ent cl v) (q _ _ rfl) (H.2.1 v (p v (.head _))).1 (by rwa [length_map]) (e.trans (low_eq H (p v (.head _))).symm)
omit H in
theorem rts_eq : ∀ L : List Cx, roots (N.past (L.map (ent cl))) = rts N (L.map zc)
  | [] => rfl
  | u :: L => by simp only [map_cons, HF.past, roots_append, roots, HF.rroot, append_nil, rts, rts_eq L, map_map]; rfl
def bnd : List IndexedVerifierText.Sp → List (In × Cell) → Bd
  | s :: l, u :: r => (range' (256 * s.b + 168) 8).zip (pad 8 (w8 u.1)) ++ (if s.hi then (range' (256 * s.b + 180) 4).zip (BlakeCipher.outp u.1.cv (u.2 0)).hi.l else []) ++ bnd l r
  | _, _ => []
theorem bnd_eq : ∀ l (L : List Cx), (∀ u ∈ L, inH E find u = true) → bnd l (L.map (ent cl)) = bndX l L
  | [], _, _ => by simp only [bnd, bndX]
  | _ :: _, [], _ => rfl
  | _ :: l, u :: L, h => by rw [map_cons, bnd, bndX, bnd_eq l L fun v m => h v (.tail _ m)]; erw [(H.2.1 u (h u (.head _))).2]; rfl
omit H
variable {C : Log In Cell} {t : Text} {A : (ℕ → K) → Prop}
/-- step_acc with the high half -/
theorem step2 {s l μ a v pre suf o} (h : N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A (s :: l) μ a) v) pre suf o) : ∃ (z : In) (r : List (List In)) (y : In) (c : Cell), ∃ f μ' a' v', suf = .msg z :: (r.map .root ++ .coin c :: f) ∧
    N.fmt.Chain C () (pre ++ [.msg z] ++ r.map .root) y ∧ C (y, c) ∧ bnd [s] [(z, c)] ⊆ a' ∧ N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A l μ' a') v') (pre ++ [.msg z] ++ r.map .root ++ [.coin c]) f o := by
  rw [IndexedVerifierText.go, TowerProofs.CellExtract.norm] at h; cases h with | @send _ _ _ z _ _ h => ?_
  dsimp only at h; split at h
  · rw [TowerProofs.CellExtract.norm] at h; cases h with | coin x y h => ?_
    obtain ⟨a', u, h⟩ := reads_acc (ite_acc h)
    exact ⟨z, [], _, _, _, _, a', _, rfl, by simpa using x, y, fun _ m => u (mem_append_left _ (by rw [append_assoc]; exact mem_append_right _ ((mem_append.1 m).resolve_right nofun))), by simpa using h⟩
  · rw [TowerProofs.CellExtract.norm] at h; cases h with | @commit _ _ _ r _ _ h => ?_
    rw [TowerProofs.CellExtract.norm] at h; cases h with | coin x y h => ?_
    obtain ⟨a', u, h⟩ := reads_acc (ite_acc h)
    exact ⟨z, [r], _, _, _, _, a', _, rfl, x, y, fun _ m => u (mem_append_left _ (by rw [append_assoc]; exact mem_append_right _ ((mem_append.1 m).resolve_right nofun))), h⟩
/-- an accepted run is a chain of as many steps as the text has, and binds their words -/
theorem go_run : ∀ {l μ a v L suf o}, N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A l μ a) v) (N.past L) suf o → (∀ e K, L = e :: K → N.Tx C K e.1 ∧ C e) →
    ∃ M : List (In × Cell), M.length = l.length ∧ N.past L ++ suf = N.past (M.reverse ++ L) ∧ bnd l M ⊆ o ∧ ∀ e K, M.reverse ++ L = e :: K → N.Tx C K e.1 ∧ C e
  | [], _, _, _, _, _, _, h, k => ⟨[], rfl, by rw [(nil_acc h).1]; exact append_nil _, nofun, k⟩
  | s :: l, μ, a, v, L, suf, o, h, _ => by
    obtain ⟨z, r, y, c, f, μ', a', v', rfl, ⟨K, x, e⟩, m, u, h⟩ := step2 h
    obtain ⟨rfl, rfl, q⟩ := spl' e; cases past_inj q
    obtain ⟨M, p1, p2, p3, p4⟩ := go_run (L := (z, c) :: L) h (by rintro _ _ ⟨⟩; exact ⟨x, m⟩)
    refine ⟨(z, c) :: M, congrArg (· + 1) p1, ?_, append_subset.2 ⟨fun _ n => go_sub h (u (mem_append_left _ n)), p3⟩, by rwa [reverse_cons, append_assoc]⟩
    rw [reverse_cons, append_assoc, singleton_append, ← p2]; simp [HF.past]
include H in
/-- every accepted run is one of the listed chains -/
theorem run_listed {P : List Pf} (n : t.sp ≠ []) (k : ∀ u ∈ E, u.t.toBitVec = tg 1 0 0 (t.sp.length - 1) → ∃ p ∈ P, p.c.head? = some u) (c : ∀ p ∈ P, chB E find N p.c = true) {tr o}
    (h : N.fmt.Acc G () (TowerProofs.CellExtract.norm (go t A t.sp 0 []) default) [] tr o) : ∃ p ∈ P, roots tr = rts N (p.c.map zc) ∧ bndX t.sp p.c.reverse ⊆ o := by
  obtain ⟨M, p1, rfl, p3, p4⟩ := go_run (L := []) h nofun
  rw [append_nil] at p4 ⊢; rw [← reverse_reverse M] at p1 p3; generalize M.reverse = L at *; rw [length_reverse] at p1
  obtain _ | ⟨⟨z, y⟩, K⟩ := L; exact (n (length_eq_zero_iff.1 p1.symm)).elim
  obtain ⟨x, m⟩ := p4 _ _ rfl; cases H.1 _ _ m; obtain ⟨u, i, rfl⟩ := H.2.2 _ m x.is.1.1.sl
  obtain ⟨p, a, b⟩ := k u (Array.mem_of_getElem? (sp_in i).1) (by rw [← p1]; exact x.is.1.1.c)
  obtain ⟨J, b⟩ := head?_eq_some_iff.1 b; obtain ⟨f, g⟩ := chB_ok H _ (c p a); cases x.uniq (nc H) (g _ _ b)
  rw [show (zc u, cl (zc u)) = ent cl u from rfl, ← map_cons, ← b] at p3 ⊢; exact ⟨p, a, rts_eq _, by rwa [← map_reverse, bnd_eq H _ _ fun v m => f v (mem_reverse.1 m)] at p3⟩
#print axioms run_listed
#print axioms lst_of
end CompiledCircuits.ServiceLog
