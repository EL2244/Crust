import PrunedLedger.HonestCodeMaps
import Ledger.LazySampling
import Ledger.ProveEvidence
import Ledger.FinderTransfer
/-! The play on terms, evaluated, agrees with the real game piece by piece: the term steps denote the real checks, and anchors, keys and well-formed entries evaluate to the real ones. -/
namespace PrunedLedger
open Hide
variable {P : Params} {S : Scheme Nat} {U : Nat} {ω : K Tag Nat → Nat}

def Den (ω : K Tag Nat → Nat) {α} (m : M α) (a : α) : Prop := ∀ k, (m k).run ω = (k a).run ω
theorem Den.pure {α} {a b : α} (h : a = b) : Den ω (pure a : M α) b := fun _ => h ▸ rfl
theorem Den.bind {α β} {m : M α} {f : α → M β} {a b} (h : Den ω m a) (h' : Den ω (f a) b) : Den ω (m >>= f) b :=
  fun k => (h _).trans (h' k)
theorem Den.eq {α} {m : M α} {a b} (h : Den ω m a) (e : a = b) : Den ω m b := e ▸ h
theorem Den.each {α β} {f : α → M β} (g : α → β) : ∀ l : List α, (∀ a ∈ l, Den ω (f a) (g a)) → Den ω (each f l) (l.map g)
  | [], _ => .pure rfl
  | a :: l, h => (h a (by simp)).bind ((Den.each g l fun a ha => h a (by simp [ha])).bind (.pure rfl))
theorem Den.shw (x) : Den ω (shw x) (x.ev ω) := fun _ => rfl
theorem Den.dec (x) : Den ω (dec x) (x.ev ω) := fun _ => rfl
theorem Den.eqT (x y) : Den ω (eqT x y) (decide (x.ev ω = y.ev ω)) := fun _ => rfl
theorem Den.memT (x l) : Den ω (memT x l) (decide (x.ev ω ∈ l.map (Tm.ev ω))) :=
  (Den.each _ l fun a _ => .eqT x a).bind (.pure (by
    rw [Bool.eq_iff_iff]; simp only [List.any_map, List.any_eq_true, decide_eq_true_eq, List.mem_map, Function.comp, id]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩, fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩))
theorem ev_w (l : List Nat) : (l.map Tm.w).map (Tm.ev ω) = l := by simp [Function.comp_def, Tm.ev]
theorem Den.memW (x) (l : List Nat) : Den ω (PrunedLedger.memT x (l.map .w)) (decide (x.ev ω ∈ l)) :=
  (Den.memT x _).eq (by simp only [ev_w])
theorem Den.nodupT : ∀ l, Den ω (nodupT l) (decide (l.map (Tm.ev ω)).Nodup)
  | [] => .pure (by simp)
  | x :: l => (Den.memT x l).bind ((Den.nodupT l).bind (.pure (by rw [Bool.eq_iff_iff]; simp)))
abbrev Hω (ω : K Tag Nat → Nat) : Hash Nat := fun t a => ω (.call t a)
theorem homω : Hom (Tm.ev ω) Tm.h (Hω ω) := ⟨fun t a => by simp only [Tm.ev, Tm.evs_eq], fun _ => rfl⟩
theorem Den.askAll (D) : ∃ H', Den ω (askAll D) H' ∧ Agree (Hω ω) H' D := by
  refine ⟨_, (Den.each (f := fun c : Call => (Play.ask c.1 c.2 : M Nat)) (fun c : Call => ω (.call c.1 c.2)) D fun _ _ _ => rfl).bind (.pure rfl), ?_⟩
  intro c hc
  induction D with
  | nil => cases hc
  | cons x D ih =>
    by_cases e : c = x
    · subst e; simp
    · have : (c == x) = false := by simpa using e
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, this]
      exact ih (by simpa [e] using hc)
theorem ev_tree (t) : ∀ d (l : List T), (treeT t d l).ev ω = tree (Hω ω t) d (l.map (Tm.ev ω))
  | _, [] => by simp [treeT, tree, Tm.ev]
  | 0, x :: _ => by simp [treeT, tree]
  | d + 1, x :: l => by
    rw [treeT, homω.h, List.map_cons, List.map_cons, ev_tree, ev_tree, List.map_take, List.map_drop, List.map_cons, tree]; rfl
theorem ev_anchor (ch) : (anchorT P ch).ev ω = anchor P (Hω ω) ch := by
  simp [anchorT, anchor, homω.h, forestT, ev_tree, rt, hist, forest, files, file, Function.comp_def, Tm.ev, Tm.evs]

theorem Den.okT (K : Keys T) (q : Req T) :
    Den ω (okT P K q) (decide ((q.map (Tm.ev ω)).Ok P (Hω ω) (K.map (Tm.ev ω)))) :=
  (Den.nodupT _).bind ((Den.each _ _ fun a _ => .eqT _ _).bind (.pure (by
    rw [decide_eq_decide]
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, id, decide_eq_true_eq]
    simp only [Req.Ok, Req.n_map, homω.pk, homω.full, List.map_map, Function.comp_def, homω.cm, homω.tri]
    simp only [Req.map, List.forall_mem_map, List.map_map, Function.comp_def, ne_eq, List.map_eq_nil_iff]
    rfl)))
theorem Den.acceptT (K : Keys T) (ch k N) : Den ω (acceptT P K ch k N)
    (decide (Accept P (Hω ω) (K.map (Tm.ev ω)) ch k (N.map (Tm.ev ω)))) :=
  (Den.eqT _ _).bind ((Den.memW _ _).bind ((Den.each _ _ fun a _ => .eqT _ _).bind (.pure (by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_map, List.any_eq_false, Function.comp_apply, id]
    simp only [homω.pk, homω.full, homω.fcm, homω.nf, Tm.ev]
    simp [Accept, Credited, Leaf, Note.map, and_assoc]))))
def evidOk (P : Params) (H : Hash Nat) (c : Chain) (N : Full Nat) : Prop :=
  born c (N.cm H) < c.length ∧ ∀ f ∈ List.range' (born c (N.cm H) / P.E) (ep P c.length - born c (N.cm H) / P.E),
    N.nf H f ∉ 0 :: F P c f
instance (H c N) : Decidable (evidOk P H c N) := by unfold evidOk; infer_instance
theorem Den.evidT (ch N) : Den ω (evidT P ch N) (decide (evidOk P (Hω ω) ch (N.map (Tm.ev ω))),
    ep P ch.length - born ch ((N.map (Tm.ev ω)).cm (Hω ω)) / P.E) :=
  (Den.each _ _ fun a _ => .memW _ _).bind ((Den.each _ _ fun a _ => .memW _ _).bind (.pure (by
    simp only [List.findIdx_map, homω.fcm, homω.nf, Function.comp_def, id, evidOk, born, Prod.mk.injEq, and_true]
    rw [Bool.eq_iff_iff]; simp)))

def rsOf (ω : K Tag Nat → Nat) (U : Nat) : List Nat := (List.range U).map fun a => (sigKey .h (.atom (2 * a)) : T).ev ω
theorem rs_get (a : Fin U) : (rsOf ω U).getD a 0 = sigKey (Hω ω) (ω (.atom (2 * a))) := by
  simp [rsOf, sigKey, homω.h, Tm.ev, homω.n]
theorem K_map (a : Fin U) : ((envT S (rsOf ω U)).K a).map (Tm.ev ω) = (envR S ω).K a := by
  simp only [envT, envR, keys, Keys.map, homω.h, rs_get, List.map_cons, List.map_nil, homω.n]; rfl
def Entry.ev (ω : K Tag Nat → Nat) (e : Entry U T) : Entry U Nat := ⟨e.a, e.q.map (Tm.ev ω), e.z.ev ω, id⟩
def Hon.ev (ω : K Tag Nat → Nat) (h : Hon U T) : Hon U Nat := ⟨h.plans.map (Entry.ev ω), h.corrupt, h.chosen⟩
local notation "ET" => envT S (rsOf ω U)
local notation "ER" => envR (U := U) S ω
def EOk (P : Params) (S : Scheme Nat) (ω : K Tag Nat → Nat) (e : Entry U T) : Prop :=
  DecEq (Tm.ev ω) .h (Hω ω) ((envT S (rsOf ω U)).K e.a) e.q e.z e.dec id ∧ (e.q.map (Tm.ev ω)).Ok P (Hω ω) ((envR S ω).K e.a)
section
variable {e : Entry U T} (ok : EOk P S ω e)
theorem co_ev (e : Entry U T) (r i) : (e.co ET r i).ev ω = (e.ev ω).co ER r i := by
  simp only [Entry.co, Entry.ev, ← K_map]; exact homω.coin ..
include ok
theorem EOk.eff : (e.eff P ET).map (Tm.ev ω) = (e.ev ω).eff P ER := by
  simp only [Entry.eff, Entry.plan, Entry.ev, ← K_map]; exact homω.eff ok.1 _
theorem EOk.cells : (e.plan P ET).cells.map (Cell.map (Tm.ev ω)) = ((e.ev ω).plan P ER).cells := by
  simp only [Entry.plan, Entry.ev, ← K_map]; exact homω.cells ok.1 _
theorem EOk.cell (j) : (e.cell P ET j).map (Tm.ev ω) = (e.ev ω).cell P ER j := by
  simp only [Entry.cell, Entry.ev, ← K_map]; exact homω.pcell ok.1 _
theorem EOk.msg : ((e.plan P ET).run.msg .h).ev ω = ((e.ev ω).plan P ER).run.msg (Hω ω) := by
  simp only [Entry.plan, Entry.ev, ← K_map]; exact homω.msg ok.1 _
theorem EOk.change (fee) : (e.change P ET fee).map (Tm.ev ω) = (e.ev ω).change P ER fee := by
  simp only [Entry.change, Note.map, homω.a, ok.eff, co_ev]; simp [Entry.ev, Req.map, Req.c, Req.n]
theorem EOk.out (i) : (e.out ET i).map (Note.map (Tm.ev ω)) = (e.ev ω).out ER i := by
  have : (rho Tm.h ((ET).K e.a) e.q e.z e.dec).ev ω = rho (ER).H ((ER).K e.a) (e.ev ω).q (e.ev ω).z id := by
    simp only [Entry.ev, ← K_map]; exact homω.rho ok.1
  simp only [Entry.out, Option.map_map, Function.comp_def, Note.map, show (ET).H = Tm.h from rfl, homω.h, co_ev,
    List.map_cons, List.map_nil, this]
  simp [Entry.ev, Req.map, Function.comp_def]; rfl
theorem EOk.pairs (ep) : (e.pairs P ET ep).map (fun p => (p.1.ev ω, p.2.ev ω)) = (e.ev ω).pairs P ER ep := by
  simp only [Entry.pairs, ← ok.cells, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    show (ET).H = Tm.h from rfl, homω.pair, Cell.map]; rfl
theorem EOk.job (j) : (e.job P ET j).map (Tm.ev ω) = (e.ev ω).job P ER j := by
  simp only [Entry.job, List.map_append, List.map_cons, List.map_nil, homω.n, homω.cser, homω.a, ok.eff, ← ok.cell,
    show (ET).H = Tm.h from rfl, show (ER).H = Hω ω from rfl, ← homω.outs, List.map_flatMap, List.flatMap_map, homω.cm,
    show (e.ev ω).q.c P = e.q.c P from Req.c_map _]
  rfl
theorem EOk.jobS (j) : (e.jobS P ET j).map (Tm.ev ω) = (e.ev ω).jobS P ER j := by
  have h1 := homω.popen (P := P) ok.1 j
  have h2 := congrArg DCell.β (homω.dcell (P := P) ok.1 j)
  rw [K_map] at h1 h2
  simp only [Entry.jobS, List.map_append, List.map_cons, List.map_nil, homω.n, homω.a, ok.eff, ← ok.cell,
    show (ET).H = Tm.h from rfl, show (ER).H = Hω ω from rfl, homω.tx, homω.rest, h1, sigKey, homω.h,
    show (e.ev ω).q.c P = e.q.c P from Req.c_map _]
  simp only [Entry.ev, ← h2]; simp only [← K_map]; rfl
theorem EOk.steal : (e.steal P ET).map (Tm.ev ω) = (e.ev ω).steal P ER := by
  have h : (e.plan P ET).run.cells.map (DCell.map (Tm.ev ω)) = ((e.ev ω).plan P ER).run.cells := by
    simp only [Entry.plan, Entry.ev, ← K_map]; exact homω.dcells ok.1 _
  simp only [Entry.steal, List.map_append, homω.nats, ← h, ← ok.cells, ← ok.eff, homω.eargs, List.map_flatMap,
    List.flatMap_map, homω.cser, dser_map]
  simp [Entry.ev, Req.map, Function.comp_def]
end
end PrunedLedger
