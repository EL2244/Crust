import PrunedLedger.HonestCodeMaps
import Ledger.LazySampling
import PrunedLedger.EvidenceBlockBounds
import Ledger.FinderTransfer
/-! The play on terms, evaluated, agrees with the real game piece by piece: the term steps denote the real checks, and anchors, keys and well-formed entries evaluate to the real ones. -/
namespace PrunedLedger
open Hide
variable {P : Rows} {S : Setup} {U : Nat} {ω : K Tag Nat → Nat}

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
theorem half_map {α β} (f : α → β) (as : List α) (p : Nat → Bool) : ((as.zipIdx.filter fun a => p a.2).map (·.1)).map f =
    ((as.map f).zipIdx.filter fun a => p a.2).map (·.1) := by
  simp [List.zipIdx_map, List.filter_map, Function.comp_def]
theorem ev_an4 (ℓ c as) : (an4 P ℓ c as).ev ω =
    Hω ω .an [ep P ℓ, rt P (Hω ω) c, hist P (Hω ω) c, M.span (tab P) (Hω ω) (as.map (Tm.ev ω))] := by
  rw [an4, homω.h]; congr 1
  simp only [List.map_cons, List.map_nil]; congr 2
  · simp [forestT, ev_tree, rt, forest, Function.comp_def, Tm.ev]
  congr 1
  · simp [forestT, ev_tree, hist, forest, files, file, Function.comp_def, Tm.ev, Tm.evs]
  congr 1
  simp only [M.span, M.spanArgs, M.ofEp, tab, List.map_eq_nil_iff, List.length_eq_zero_iff, List.length_map]
  split; · rfl
  rw [homω.h]; simp only [List.map_cons, List.map_nil, apply_ite (Tm.ev ω), ev_tree,
    half_map (Tm.ev ω) as fun i => decide (ep P i = ep P as.length),
    half_map (Tm.ev ω) as fun i => decide (ep P i = ep P as.length - 1)]; rfl
theorem ev_ancs (ch) : ∀ ℓ, (ancsT P ch ℓ).map (Tm.ev ω) = M.ancs (tab P) (Hω ω) ch ℓ
  | 0 => rfl
  | ℓ + 1 => by simp only [ancsT, M.ancs, List.map_append, List.map_cons, List.map_nil, ev_an4, ev_ancs ch ℓ]; rfl
theorem ev_anchor (ch ℓ) : (anchorT P ch ℓ).ev ω = M.an (tab P) (Hω ω) ch ℓ := by
  rw [anchorT, ev_an4, ev_ancs]; rfl

theorem Den.okT (K : Keys T) (q : Req T) :
    Den ω (okT P K q) (decide ((q.map (Tm.ev ω)).Ok (P.of q.ext) (Hω ω) (K.map (Tm.ev ω)))) :=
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
def evidOk (P : Rows) (H : Hash Nat) (c : Chain) (N : Full Nat) : Prop :=
  born c (N.cm H) < c.length ∧ ∀ f ∈ List.range' (born c (N.cm H) / P.E) (ep P c.length - born c (N.cm H) / P.E),
    N.nf H f ∉ 0 :: F P c f
instance (H c N) : Decidable (evidOk P H c N) := by unfold evidOk; infer_instance
theorem Den.evidT (ch N) : Den ω (evidT P ch N) (decide (evidOk P (Hω ω) ch (N.map (Tm.ev ω))),
    ep P ch.length - born ch ((N.map (Tm.ev ω)).cm (Hω ω)) / P.E) :=
  (Den.each _ _ fun a _ => .memW _ _).bind ((Den.each _ _ fun a _ => .memW _ _).bind (.pure (by
    simp only [List.findIdx_map, homω.fcm, homω.nf, Function.comp_def, id, evidOk, born, Prod.mk.injEq, and_true]
    rw [Bool.eq_iff_iff]; simp)))

def rsOf (S : Setup) (ω : K Tag Nat → Nat) : List Nat := (List.range S.nk).map fun i => (sigKey .h (S.sk .h .atom i) : T).ev ω
theorem rs_get' {i} (h : i < S.nk) : (rsOf S ω).getD i 0 = sigKey (Hω ω) (S.sk (Hω ω) (fun i => ω (.atom i)) i) := by
  simp only [rsOf, List.getD, List.getElem?_map, List.getElem?_range h]; rfl
theorem rs_get (a : Fin U) : (rsOf S ω).getD ((S.acct a).mem.headD 0) 0 = sigKey (Hω ω) ((envR S ω).sk a) :=
  rs_get' (S.lt a _ (by cases S.acct a <;> exact .head _))
theorem leaves_ev (a) : (S.leaves .h .atom (fun i => .w (S.pub ((rsOf S ω).getD i 0))) (S.acct a)).map (Tm.ev ω) = S.leaves (Hω ω)
    (fun i => ω (.atom i)) (fun i => S.pub (sigKey (Hω ω) (S.sk (Hω ω) (fun i => ω (.atom i)) i))) (S.acct a) := by
  rw [Setup.leaves, List.map_map]; exact List.map_congr_left fun i m => by simp only [← rs_get' (S.lt a i m)]; rfl
theorem vr_ev (a) : (S.vr Tm.h .atom (fun i => .w (S.pub ((rsOf S ω).getD i 0))) (S.acct a)).ev ω = S.vr (Hω ω)
    (fun i => ω (.atom i)) (fun i => S.pub (sigKey (Hω ω) (S.sk (Hω ω) (fun i => ω (.atom i)) i))) (S.acct a) := by
  have := leaves_ev (S := S) (ω := ω) a
  generalize S.acct a = x at *
  cases x; · rfl
  simp only [Setup.vr, homω.h, List.map_cons, List.map_map, Function.comp_def, this]; rfl
theorem K_map (a : Fin U) : ((envT S (rsOf S ω)).K a).map (Tm.ev ω) = (envR S ω).K a := by
  simp only [envT, envR, Setup.env, Keys.map, homω.h, List.map_cons, List.map_nil, homω.n, vr_ev, ev_tree, leaves_ev]
theorem ros_ev (a : Fin U) : ((envT S (rsOf S ω)).ros a).map (Tm.ev ω) = (envR S ω).ros a := by
  simp only [envT, envR, Setup.env, List.map_append, List.map_flatMap, homω.h, List.map_cons, List.map_nil, vr_ev]; rfl
theorem seeds_ev (a : Fin U) : ((envT S (rsOf S ω)).seeds a).map (Tm.ev ω) = (envR S ω).seeds a := by
  simp only [envT, envR, Setup.env, List.map_map]; rfl
def Entry.ev (ω : K Tag Nat → Nat) (e : Entry U T) : Entry U Nat := ⟨e.a, e.q.map (Tm.ev ω), e.z.ev ω, id⟩
def Hon.ev (ω : K Tag Nat → Nat) (h : Hon U T) : Hon U Nat := ⟨h.plans.map (Entry.ev ω), h.corrupt, h.chosen⟩
local notation "ET" => envT S (rsOf S ω)
local notation "ER" => envR (U := U) S ω
def EOk (P : Rows) (S : Setup) (ω : K Tag Nat → Nat) (e : Entry U T) : Prop :=
  DecEq (Tm.ev ω) .h (Hω ω) ((envT S (rsOf S ω)).K e.a) e.q e.z e.dec id ∧ (e.q.map (Tm.ev ω)).Ok (P.of e.q.ext) (Hω ω) ((envR S ω).K e.a)
section
variable {e : Entry U T} (ok : EOk P S ω e)
theorem co_ev (e : Entry U T) (r i) : (e.co ET r i).ev ω = (e.ev ω).co ER r i := by
  simp only [Entry.co, Entry.ev, ← K_map]; exact homω.coin ..
theorem slot_ev (e : Entry U T) (ok : DecEq (Tm.ev ω) .h (Hω ω) ((ET).K e.a) e.q e.z e.dec id) (i) : (e.slot P ET i).map (Tm.ev ω) = (e.ev ω).slot P ER i := by
  simp only [Entry.slot, List.map_cons, List.map_nil, ← co_ev, show (ET).H = Tm.h from rfl, homω.h, homω.desc, homω.popen ok, K_map]
  refine congrArg (_ :: · :: []) ?_
  simp only [envT, envR, Setup.env, List.getD, List.getElem?_map, Entry.ev]; simp only [Req.map]; cases (S.sg e.a _)[i]? <;> rfl
theorem ots_ev (e : Entry U T) (ok : DecEq (Tm.ev ω) .h (Hω ω) ((ET).K e.a) e.q e.z e.dec id) : (e.ots P ET).map (Tm.ev ω) = (e.ev ω).ots P ER := by
  simp only [Entry.ots, List.map_map, Function.comp_def, show (ET).H = Tm.h from rfl, homω.h, slot_ev e ok,
    show (e.ev ω).q.c (P.of (e.ev ω).q.ext) = e.q.c (P.of e.q.ext) from Req.c_map _]; rfl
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
    show (e.ev ω).q.c (P.of (e.ev ω).q.ext) = e.q.c (P.of e.q.ext) from Req.c_map _]
  rfl
theorem EOk.jobS (j) : (e.jobS P ET j).map (Tm.ev ω) = (e.ev ω).jobS P ER j := by
  have h1 := homω.popen (P := P.of e.q.ext) ok.1
  have h2 := fun j => congrArg DCell.β (homω.dcell (P := P.of e.q.ext) ok.1 j)
  rw [K_map] at h1 h2
  simp only [Entry.jobS, List.map_append, List.map_cons, List.map_nil, homω.n, homω.a, ok.eff, ← ok.cell,
    show (ET).H = Tm.h from rfl, show (ER).H = Hω ω from rfl, homω.tx, homω.rest, h1, ros_ev, List.map_flatMap, slot_ev e ok.1, co_ev, apply_ite (List.map (Tm.ev ω)),
    show (e.ev ω).q.c (P.of (e.ev ω).q.ext) = e.q.c (P.of e.q.ext) from Req.c_map _]
  simp only [Entry.ev, show (e.q.map (Tm.ev ω)).ext = e.q.ext from rfl, ← h2]; simp only [← K_map]; rfl
theorem EOk.steal : (e.steal P ET).map (Tm.ev ω) = (e.ev ω).steal P ER := by
  have h : (e.plan P ET).run.cells.map (DCell.map (Tm.ev ω)) = ((e.ev ω).plan P ER).run.cells := by
    simp only [Entry.plan, Entry.ev, ← K_map]; exact homω.dcells ok.1 _
  simp only [Entry.steal, List.map_append, homω.nats, ← h, ← ok.cells, ← ok.eff, homω.eargs, List.map_flatMap,
    List.flatMap_map, homω.cser, dser_map, List.map_cons, List.map_map, Function.comp_def, co_ev, show (e.ev ω).q.c (P.of (e.ev ω).q.ext) = e.q.c (P.of e.q.ext) from Req.c_map _]
  simp [Entry.ev, Req.map, Function.comp_def]
end
end PrunedLedger
