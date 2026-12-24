import Counters.SchemeLocality
import Mathlib.Topology.LocallyConstant.Basic
/-! # The finder wins with probability at most E[q²] / N, q the number of points read -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {ω ω' : K Tag Nat → Nat} {b : Bool} {C : Pub (sig U)}
  {σ : Priv (sig U)} {L : Chain} {X : Pub (sig U) → Query (sig U) → Bool}
local notation "G" => sig U
local notation "E₀" => envR (U := U) S ω
local notation "E₁" => envR (U := U) S ω'
local notation "H₀" => Env.H (envR (U := U) S ω)
local notation "H₁" => Env.H (envR (U := U) S ω')
local notation "Ag" => Agree (Env.H (envR (U := U) S ω)) (Env.H (envR (U := U) S ω'))
local notation "SC" => scheme (U := U) P S R
/-- kept plans read coins as they are and have an action -/
def Kept (σ : Priv G) : Prop := ∀ w, ∀ e ∈ (cur σ w).plans, e.2.dec = id ∧ 1 ≤ e.2.q.n
def held (σ : Priv G) (w : Fin U) := (cur σ w, (σ.took.filter (·.2.1 = w)).map (·.2.2))
theorem run_loc {α ws} {m : Alg G α} (h : m ω' C.t C.L (ws.map (held σ)) σ.box = m ω C.t C.L (ws.map (held σ)) σ.box) :
    σ.run SC ω' C ws m = σ.run SC ω C ws m := congrArg (fun r : Option α × List (Wal U) × MBox => ((r.1, { σ with
      box := r.2.2, wal := fun w => if w ∈ ws then ((ws.zip r.2.1).lookup w).getD (cur σ w) else σ.wal w }) : _ × Priv G)) h
theorem run_cur {α ws} {m : Alg G α} (w) : cur (σ.run SC ω C ws m).2 w = cur σ w ∨
    cur (σ.run SC ω C ws m).2 w ∈ (m ω C.t C.L (ws.map (held σ)) σ.box).2.1 := by
  simp only [cur, Priv.run]; split; swap; exact .inl rfl
  cases c : (ws.zip _).lookup w; exact .inl rfl
  exact .inr (List.of_mem_zip (look_mem c)).2
theorem Kept.run {α ws} {m : Alg G α} (k : Kept σ) (h : ∀ x ∈ (m ω C.t C.L (ws.map (held σ)) σ.box).2.1,
    ∀ e ∈ x.plans, e.2.dec = id ∧ 1 ≤ e.2.q.n) : Kept (σ.run SC ω C ws m).2 :=
  fun w => (run_cur w).elim (fun e => by rw [e]; exact k w) (h _)
theorem take_cur (x w y) : cur (σ.take SC ω C x w y).2 = cur σ := funext fun w' =>
  (run_cur (ws := [w]) (m := (SC).take y) w').resolve_right nofun
theorem Kept.exec (k : Kept σ) (i) : Kept (σ.exec SC ω b C i).2 := by
  simp only [Priv.exec]
  cases c : σ.alg SC C i; exact k
  refine k.run ?_
  generalize (C.K b).who i = l
  rcases i with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;>
    simp only [Priv.alg, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at c
  · subst c; nofun
  · obtain ⟨_, -, _, -, rfl⟩ := c
    cases l; nofun
    simp only [scheme, List.map_cons, List.head?_cons, Option.elim]; split; swap; nofun
    rename_i c
    exact List.forall_mem_singleton.2 (List.forall_mem_append.2 ⟨k _, List.forall_mem_singleton.2 ⟨rfl, c.2.1.1⟩⟩)
  · subst c; nofun
  · obtain ⟨_, -, rfl⟩ := c; cases l; exacts [nofun, List.forall_mem_singleton.2 (k _)]
  · subst c; cases l; exacts [nofun, List.forall_mem_singleton.2 (k _)]
theorem Kept.answer (k : Kept σ) (q) : Kept (answer P.E SC ω b C σ q).2 := by
  have ad := fun w => k.run (P := P) (S := S) (R := R) (ω := ω) (C := C) (ws := [w]) (m := (SC).addr)
    (List.forall_mem_singleton.2 (k _))
  have sh : ∀ {σ : Priv G} {K y r}, Kept σ → Kept (σ.show SC K y r).2 := fun {_ _ _ r} k => by rcases r with _ | ⟨_, _⟩ <;> exact k
  have tk : ∀ {σ : Priv G} {C x w y}, Kept σ → Kept (σ.take SC ω C x w y).2 := fun k => by rw [Kept, take_cur]; exact k
  cases q <;> simp only [PrivacyGame.answer]
  · split; exacts [ad _, sh (k.exec _)]
  · split; exact k
    split; exacts [ad _, k.exec _, List.foldlRecOn _ _ (k.exec _) fun σ k z _ => (k.run (P := P) (S := S) (R := R) (ω := ω)
      (C := C) (ws := []) (m := (SC).serve z) nofun).run nofun]
  · exact sh (k.run nofun)
  · cases List.mapM σ.find _; exact k
    simp only [Option.elim]; split <;> exact k
  · cases (C.K b).adr.lookup _; exacts [k, tk k]
  · split; swap; exact k
    refine List.foldlRecOn _ _ k fun σ k z _ => ?_
    unfold land; cases C.pays.lookup z.1.u; exact k
    refine List.foldlRecOn _ _ (tk k) fun σ k o _ => ?_
    cases (C.K b).adr.lookup o.1.2.2.1; exact k
    cases σ.res o.1.2.2.1; exacts [k, tk k]
theorem plans_cur (w : Fin U) : (σ.wal w).toList.flatMap (fun x : Wal U => x.plans) = (cur σ w).plans := by unfold cur; cases σ.wal w <;> simp
theorem cpos' (hP : P.Ok) {q : Req Nat} (h : 1 ≤ q.n) : 0 < q.c P := Nat.div_pos (by omega) hP.C
theorem vals_loc {D : List Call} (h : Ag D) : D.map (·.val H₁) = D.map (·.val H₀) := List.map_congr_left h
theorem tx_loc {l : List Form} (h : Ag (txs l)) {Y} (m : Y ∈ l) : Y.eff.tx H₁ = Y.eff.tx H₀ := (ag_cons.1 (ag_flat.1 h Y m)).1
theorem call_loc {c B} (a : Ag (anchors P H₀ (fullChain P L))) (h : Ag (onCall c)) : (SC).call c ω' L B = (SC).call c ω L B := by
  cases c <;> simp only [scheme, onCall] at h ⊢
  · exact congrArg (fun v => ((v, B), B)) (h _ (.head _))
  · rw [addV_eq h]
  · rw [addS_eq h]
  · simp only [((anchors_loc a).1 _).an]
  · rw [vals_loc h]
variable (hP : P.Ok) (sk : ∀ a : Fin U, ω' (.atom (2 * a)) = ω (.atom (2 * a))) (k : Kept σ)
include hP sk k
theorem provers_loc {y} (h : Ag (provers P S E₀ σ L y)) (a : Ag (anchors P H₀ (fullChain P L))) :
    provers P S E₁ σ L y = provers P S E₀ σ L y ∧ proved P S ω' σ L y = proved P S ω σ L y ∧
    ∀ w e, (cur σ w).plans.lookup y.u = some e → release P S E₁ e y L = release P S E₀ e y L := by
  have := fun w e (m : e ∈ ((σ.wal w).toList.flatMap fun x : Wal U => x.plans).filter (·.1 = y.u)) =>
    let g := k w e (plans_cur w ▸ (List.mem_filter.1 m).1)
    prover_loc sk g.1 (cpos' hP g.2) (ag_flat.1 (ag_flat.1 h w (List.mem_finRange w)) e m) a
  exact ⟨List.flatMap_congr fun w _ => List.flatMap_congr fun e m => (this w e m).2.1, List.flatMap_congr fun w _ =>
    List.flatMap_congr fun e m => (this w e m).2.2, fun w e g => (this w (_, e) (List.mem_filter.2 ⟨plans_cur w ▸ look_mem g, by simp⟩)).1⟩
variable (z : ω' (.atom (2 * C.t + 1)) = ω (.atom (2 * C.t + 1))) (a : Agree (Env.H (envR (U := U) S ω))
  (Env.H (envR (U := U) S ω')) (anchors P (Env.H (envR (U := U) S ω)) (fullChain P C.L)))
include z a
theorem ins_loc {i} (h : Ag (onIns P S R E₀ b C σ i)) : σ.exec SC ω' b C i = σ.exec SC ω b C i ∧
    (∀ w, i = .addr w → σ.run SC ω' C [w] (SC).addr = σ.run SC ω C [w] (SC).addr) ∧
    onIns P S R E₁ b C σ i = onIns P S R E₀ b C σ i := by
  rcases i with w | w | ⟨u, p, r, f⟩ | ⟨u, r, f⟩ | ⟨lo, hi, x | ⟨w, d⟩ | _⟩
  · refine ⟨rfl, ?_, (keys_loc sk h).2.1⟩
    rintro _ ⟨⟩; exact run_loc (congrArg (fun v => (some v, _, _)) ((keys_loc sk h).2.2 _ le_rfl).1)
  · exact ⟨rfl, nofun, rfl⟩
  · simp only [Priv.exec, Priv.alg, onIns] at h ⊢
    cases e1 : p.ins.mapM fun h => (σ.took.lookup h).map (·.2); exact ⟨rfl, nofun, rfl⟩
    cases e2 : p.outs.mapM fun o => (σ.res o.2.2.1).map (·, o.2.2.2); exact ⟨rfl, nofun, rfl⟩
    simp only [e1, e2, Option.toList_some, List.flatMap_singleton, ag_append] at h ⊢
    rename_i i o
    generalize hc : cur σ (((C.K b).owners p.ins).headD p.w) = c at h
    obtain ⟨-, w1, w2⟩ := keys_loc sk h.1.1; obtain ⟨c1, c2, c3⟩ := keys_loc sk h.1.2
    have pe : planned P R E₁ C (cur σ p.w) c ⟨i, o, p.v, p.info, p.memo⟩ = planned P R E₀ C (cur σ p.w) c ⟨i, o, p.v, p.info, p.memo⟩ := by
      simp only [planned, c1, (w2 0 (by omega)).1, show (E₁).z C.t = (E₀).z C.t from z]
    have pay : ∀ ω, (SC).pay ⟨C.t, u, r, f⟩ ⟨i, o, p.v, p.info, p.memo⟩ ω C.t C.L ((p.w :: (C.K b).owners p.ins).map (held σ)) σ.box =
        let E := envR S ω; let e := planned P R E C (cur σ p.w) c ⟨i, o, p.v, p.info, p.memo⟩
        if R.pay p.v p.info p.memo ∧ Ok' P E.H (E.K e.a) e.q ∧ (release P S E e ⟨C.t, u, r, f⟩ C.L).isSome then
          (release P S E e ⟨C.t, u, r, f⟩ C.L, [{ cur σ p.w with plans := (cur σ p.w).plans ++ [(u, e)] }], σ.box)
        else (none, [], σ.box) := fun ω => by subst hc; cases (C.K b).owners p.ins <;> rfl
    rw [w1, c2, pe]
    by_cases n : 1 ≤ i.length + o.length
    · simp only [if_pos n] at h ⊢
      obtain ⟨r1, r2, -⟩ := prover_loc sk rfl (cpos' hP (by simpa [planned, Req.n] using n)) h.2 a
      refine ⟨run_loc ?_, nofun, by rw [r2]⟩
      have hi := (ag_append.1 (ag_append.1 (ag_append.1 (ag_append.1 h.2).2).1).1).2
      simp only [Book.who, pay, pe, r1]
      refine if_congr (and_congr_right' (and_congr_left' ?_)) rfl rfl
      iterate 8 refine and_congr_right' ?_
      refine and_congr_left' (forall₂_congr fun x m => ?_)
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
      obtain ⟨f, l, -⟩ := (c3 _ (idx_le' c y.1)).2 _ _ (ag_flat.1 hi _ m)
      erw [f, l.pk]; rfl
    · simp only [if_neg n]
      refine ⟨run_loc ?_, nofun, trivial⟩
      simp only [Book.who, pay]
      rw [if_neg fun g => n (by simpa [planned, Req.n] using g.2.1.1), if_neg fun g => n (by simpa [planned, Req.n] using g.2.1.1)]
  · obtain ⟨e, -, g⟩ := provers_loc hP sk k h a
    refine ⟨run_loc (congrArg (·, _) ?_), nofun, e⟩
    cases (C.K b).who _; rfl
    simp only [List.map_cons, List.head?_cons, Option.bind_some, held]
    cases c : List.lookup u (cur σ _).plans; exacts [rfl, g _ _ c]
  · simp only [Priv.exec, Priv.alg, onIns, Book.who] at h ⊢
    cases e : σ.took.lookup x; exact ⟨rfl, nofun, rfl⟩
    simp only [e, Option.toList_some, List.flatMap_singleton] at h ⊢
    have := fun w m => let g := ag_append.1 (ag_flat.1 h w m)
      And.intro (keys_loc sk g.1) (((keys_loc sk g.1).2.2 _ (idx_le' _ _)).2 _ _ g.2)
    refine ⟨run_loc ?_, nofun, List.flatMap_congr fun w m => by rw [(this w m).1.1, (this w m).1.2.1, (this w m).2.2.2.2]⟩
    generalize (C.K b).owners [x] = l at this
    cases l; rfl
    obtain ⟨⟨g, -⟩, f, l, -⟩ := this _ (.head _)
    simp only [scheme, List.map_cons, List.head?_cons, Option.elim, held, Sum.elim_inl, g, f]
    rw [List.map_congr_left fun f m => by rw [l.nf f m]]
  · obtain ⟨-, e, g⟩ := keys_loc sk (ag_append.1 h).1
    obtain ⟨f, l, -, c⟩ := (g 0 (by omega)).2 _ _ (ag_append.1 h).2
    refine ⟨run_loc ?_, nofun, by rw [onIns, e, c]; rfl⟩
    simp only [scheme, Book.who, List.map_cons, List.head?_cons, Option.elim, held, Sum.elim_inr, f]
    rw [List.map_congr_left fun f m => by rw [l.nf f m]]
  · exact ⟨rfl, nofun, rfl⟩
theorem query_loc {q} (h : Ag (onQuery P S R E₀ b C σ q)) : answer P.E SC ω' b C σ q = answer P.E SC ω b C σ q ∧
    onQuery P S R E₁ b C σ q = onQuery P S R E₀ b C σ q := by
  have tk : ∀ {σ' : Priv G} {C x w y}, cur σ' = cur σ → Ag (taker P E₀ C.L (cur σ w) y) →
      σ'.take SC ω' C x w y = σ'.take SC ω C x w y := fun e g => by
    simp only [Priv.take]; rw [run_loc (take_loc sk (e ▸ g)).1]
  cases q with
  | seen i β =>
    obtain ⟨e1, e2, e3⟩ := ins_loc hP sk k z a h
    refine ⟨?_, e3⟩; simp only [answer]; split; exacts [by rw [e2 _ ‹_›], by rw [e1]]
  | unseen d i =>
    obtain ⟨e1, e2, e3⟩ := ins_loc hP sk k z a h
    refine ⟨?_, e3⟩; simp only [answer]; split; rfl
    split; exacts [by rw [e2 _ rfl], by rw [e1], by rw [e1]; rfl]
  | hear s y => exact ⟨by simp only [answer]; rw [run_loc (ω := ω) (by simp only [scheme]; rw [vals_loc (D := y.1) h])], rfl⟩
  | build c x β =>
    refine ⟨?_, rfl⟩
    simp only [answer]
    cases e : (x b).mapM σ.find; rfl
    simp only [Option.elim]; split; rfl
    rename_i l _
    rw [run_loc]
    have f := fun z (m : z ∈ l) => rel_mem (mapM_rel e) m
    have t1 : ∀ Z ∈ others c C.L ((l.map (·.map id (·.2.up))).filterMap (·.getLeft?)), Z.eff.tx H₁ = Z.eff.tx H₀ := fun Z m =>
      tx_loc h (List.mem_append_left _ (List.mem_append.2 ((List.mem_append.1 m).imp (fun m => by
        simp only [List.mem_filterMap, List.mem_map] at m ⊢
        obtain ⟨_, ⟨z, m, rfl⟩, g⟩ := m; obtain ⟨y, c, d⟩ := f z m
        cases z <;> cases g
        cases y; exacts [by cases d; exact ⟨_, c, rfl⟩, by simp [Priv.find] at d]) fun m => by split at m; exacts [m, nomatch m])))
    have t2 : ∀ Y ∈ ((l.map (·.map id (·.2.up))).filterMap (·.getRight?)).map (·.1), Y.eff.tx H₁ = Y.eff.tx H₀ := fun Y m =>
      tx_loc h (List.mem_append_right _ (by
        simp only [List.mem_filterMap, List.mem_map] at m ⊢
        obtain ⟨_, ⟨_, ⟨z, m, rfl⟩, g⟩, rfl⟩ := m; obtain ⟨y, c, d⟩ := f z m
        cases z <;> cases g
        cases y; cases d
        obtain ⟨_, d, ⟨⟩⟩ := Option.map_eq_some_iff.1 d; exact ⟨_, List.mem_of_find?_eq_some d, rfl⟩))
    simp only [scheme, ((anchors_loc a).1 _).an]
    rw [List.map_congr_left fun Z m => by rw [t1 Z m], List.map_congr_left (f := fun Y => (blank Y, _)) fun Y m => by rw [t2 Y m]]
    exact if_congr (and_congr_right' (and_congr_left' (forall₂_congr fun Z m => by rw [N5, t1 Z m]))) rfl rfl
  | give v x =>
    simp only [answer, onQuery] at h ⊢
    cases e : (C.K b).adr.lookup (.inl v); exact ⟨rfl, rfl⟩
    simp only [e, Option.toList_some, List.flatMap_singleton, Option.elim] at h ⊢
    exact ⟨by rw [tk rfl h], (take_loc (R := R) (t := 0) (tk := []) (B := 0) sk h).2⟩
  | block B =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := (ag_append.1 h).imp_left ag_append.1
    have te := fun {w x} (g : Ag (taker P E₀ (C.L ++ [B]) w x)) => (take_loc (R := R) (t := 0) (tk := []) (B := 0) sk g).2
    refine ⟨?_, by
      rw [onQuery, (anchors_loc h1).2, flat_eq h3 fun x _ g => flat_eq g fun p _ g => by
        rw [te (ag_append.1 g).1, flat_eq (ag_append.1 g).2 fun _ _ g => flat_eq g fun _ _ g => flat_eq g fun _ _ => te]]; rfl⟩
    have t : ∀ x ∈ forms (fullChain P (C.L ++ [B])), x.2.eff.tx H₁ = x.2.eff.tx H₀ := fun x m => tx_loc h2 (by
      obtain ⟨c, d, e⟩ := mem_forms.1 m
      exact fullChain_flat (P := P) _ ▸ List.mem_flatten.2 ⟨c, List.mem_of_getElem? d, e⟩)
    have v : (SC).valid B ω' C.L σ.box = (SC).valid B ω C.L σ.box := by
      simp only [scheme, Valid, ((anchors_loc h1).1 _).an, List.map_congr_left t, decide_eq_decide]
      exact and_congr_left' (and_congr_right' (forall₂_congr fun x m => by rw [N5, t x m]))
    simp only [answer, v]; split; swap; rfl
    refine congrArg _ (fold_eq (J := fun σ' => cur σ' = cur σ ∧ σ'.adr = σ.adr) _ ⟨rfl, rfl⟩ fun σ' x m j => ?_).1
    obtain ⟨u, -, m⟩ := List.mem_filterMap.1 m
    have g := ag_flat.1 h3 x (List.mem_of_find?_eq_some m)
    simp only [land]
    cases e : C.pays.lookup x.1.u; exact ⟨rfl, j⟩
    simp only [e, Option.toList_some, List.flatMap_singleton, ag_append] at g
    simp only [Option.elim, tk (C := { C with L := C.L ++ [B] }) j.1 g.1]
    refine fold_eq (J := fun σ' => cur σ' = cur σ ∧ σ'.adr = σ.adr) _ ⟨(take_cur ..).trans j.1, j.2⟩ fun σ2 o m j => ?_
    have g := ag_flat.1 g.2 o (List.mem_filter.1 m).1
    rw [show σ2.res o.1.2.2.1 = σ.res o.1.2.2.1 by simp only [Priv.res, j.2]]
    cases f : (C.K b).adr.lookup o.1.2.2.1; exact ⟨rfl, j⟩
    cases f' : σ.res o.1.2.2.1; exact ⟨rfl, j⟩
    simp only [f, f', Option.toList_some, List.flatMap_singleton] at g
    exact ⟨congrArg Prod.snd (tk (C := { C with L := C.L ++ [B] }) j.1 g), (take_cur ..).trans j.1, j.2⟩
omit k z a in
theorem pts_loc (A : Adv G) : ∀ {C σ ws}, Kept σ → (∀ c ∈ pts P S R b X ω A C σ ws, ω' c = ω c) →
    pts P S R b X ω' A C σ ws = pts P S R b X ω A C σ ws := by
  have ag : ∀ {D : List Call}, (∀ c ∈ D.map pt, ω' c = ω c) → Ag D := fun h c m => h _ (List.mem_map_of_mem m)
  induction A with
  | out => intros; rfl
  | call c f ih =>
    intro C σ ws k h
    obtain ⟨h1, h2⟩ := List.forall_mem_append.1 h
    obtain ⟨a, g⟩ := ag_append.1 (ag h1)
    simp only [pts, call_loc a g, (anchors_loc a).2]; rw [ih _ (by exact k) h2]
  | query q f ih =>
    intro C σ ws k h
    obtain ⟨⟨z, h1⟩, h2⟩ := (List.forall_mem_append.1 h).imp_left List.forall_mem_cons.1
    have h1 := ag h1; simp only [ag_append] at h1
    obtain ⟨⟨⟨a, g⟩, p⟩, n⟩ := h1
    obtain ⟨e1, e2⟩ := query_loc hP sk k z a g
    simp only [pts, e1, e2, (anchors_loc a).2]
    generalize hr : (if C.allows P.E P.M X q then answer P.E SC ω b C σ q else (.refused, σ)) = r at *
    have k' : Kept r.2 := by rw [← hr]; split; exacts [k.answer q, k]
    rw [flat_eq p fun y _ g => (provers_loc hP sk k' g a).1, List.flatMap_congr fun y m =>
      (provers_loc hP sk k' (ag_flat.1 p y m) a).2.1, ih _ k' h2, flat_eq n fun l _ g => by
        obtain ⟨s, c, d⟩ := (ag_append.1 g).imp_right ag_append.1
        rw [(search_loc s c).1, (search_loc s c).2, callsV_eq c, flat_eq d fun _ _ => note_eq]]
omit sk k z a
theorem reads_loc (A : Adv G) (h : ∀ c ∈ reads P S R b X ω A, ω' c = ω c) : reads P S R b X ω' A = reads P S R b X ω A :=
  congrArg _ (pts_loc hP (fun a => h _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange a)))) A
    (fun _ _ m => absurd m List.not_mem_nil)
    fun c m => h c (List.mem_append_right _ m))
omit hP in
theorem trace_sub (A : Adv G) : ∀ {C σ ws}, ∀ c ∈ trace P S R X ω b A C σ ws, pt c ∈ pts P S R b X ω A C σ ws := by
  induction A with
  | out => nofun
  | call c f ih => exact fun c m => List.mem_append_right _ (ih _ c m)
  | query q f ih =>
    refine fun c m => List.mem_append.2 ((List.mem_append.1 m).imp (fun m => .tail _ (List.mem_map_of_mem
      (List.mem_append_right _ ?_))) (ih _ c))
    obtain ⟨l, a, m⟩ := List.mem_flatMap.1 m
    exact List.mem_flatMap.2 ⟨l, a, List.mem_append_right _ m⟩
variable {N : Nat}
theorem reads_fin (A : Adv G) : ∃ l₀, ∀ ω, (∀ c, ω c < N) → reads P S R b X ω A ⊆ l₀ := by
  have : IsLocallyConstant fun v : K Tag Nat → Fin N => reads P S R b X (v ·) A :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun v => ((Filter.eventually_all_finite (List.finite_toSet
      (reads P S R b X (v ·) A))).2 fun c _ => ((isOpen_discrete {v c}).preimage (continuous_apply c)).mem_nhds rfl).mono
        fun v' h => reads_loc hP A fun c m => congrArg _ (Eq.symm (h c m))
  exact ⟨this.range_finite.toFinset.toList.flatten, fun ω o c m => List.mem_flatten.2 ⟨_, by
    simpa using ⟨fun c => ⟨ω c, o c⟩, rfl⟩, m⟩⟩
/-- **The finder's chance.** -/
theorem wins_reads (hN : 0 < N) (A : Adv G) : ∃ l₀, ∀ l, l₀ ⊆ l →
    wins P S R X N l A b ≤ Ex N l (fun ω => (reads P S R b X ω A).dedup.length ^ 2) / N := by
  refine (reads_fin hP A).imp fun l₀ g l hl => (Ex_mono l fun ω => ?_).trans (birthday (s := (reads P S R b X · A))
    (fun ω c v m => reads_loc hP A fun d n => Function.update_of_ne (by rintro rfl; exact m n) ..) hN
    fun ω o => List.Subset.trans (g ω o) hl)
  cases e : finder (envR (U := U) S ω).H (found P S R X ω b A) with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, if_false]; split <;> simp
  | some z =>
    obtain ⟨k, a, c⟩ := finder_some e
    rw [if_pos Option.isSome_some, if_pos ⟨_, List.mem_append_right _ (trace_sub A _ a), k.symm.imp_right fun g =>
      ⟨_, List.mem_append_right _ (trace_sub A _ c), fun n => g.1 (by injection n with n1 n2; exact Prod.ext n1 n2), g.2⟩⟩]
/-- **The plain wallet with the literal tests**: q bounds the points that a run and the finder read -/
theorem lit_bound {held Q q} {Z : Bool → Nat} (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv G) (hA : Sound A)
    (h1 : R.last = fun _ => none) (h2 : R.grid = none)
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P S R s t A) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P S R s t A) .init) fun _ => none)
    (hq : ∀ b ω, (∀ c, ω c < N) → (reads P S R b (Xs P [0, 1, 2]) ω A).dedup.length ≤ q) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M (lit P S R held) (Xs P [0, 1, 2]) N l A ≤ (2 * Q * (Z false + Z true) + 2 * q ^ 2) / N := by
  obtain ⟨l₀, g⟩ := lit_plain (held := held) hP hS hL hN A hA h1 h2 hb hc
  choose l₁ f using fun b => wins_reads (S := S) (R := R) (X := Xs P [0, 1, 2]) (b := b) hP hN A
  refine ⟨l₀ ++ l₁ false ++ l₁ true, fun l hl => ?_⟩
  have w : ∀ b, wins P S R (Xs P [0, 1, 2]) N l A b ≤ q ^ 2 / N := fun b =>
    (f b l fun c m => hl (by cases b <;> simp [m])).trans (div_le_div_of_nonneg_right ((Ex_mono' (g := fun _ => (q : ℚ) ^ 2) hN l
      fun ω o => pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hq b ω o)) 2).trans (Ex_const hN l _).le) (by positivity))
  have := g l fun c m => hl (by simp [m]); have := w false; have := w true
  rw [add_div, mul_div_assoc 2]; linarith
/-- every A has such a q -/
theorem reads_some (A : Adv G) : ∃ q, ∀ b ω, (∀ c, ω c < N) → (reads P S R b X ω A).dedup.length ≤ q := by
  choose l f using fun b => reads_fin (S := S) (R := R) (X := X) (b := b) (N := N) hP A
  exact ⟨(l false).length + (l true).length, fun b ω o => (((List.nodup_dedup _).subperm fun c m =>
    f b ω o (List.mem_dedup.1 m)).length_le).trans (by cases b <;> omega)⟩
#print axioms wins_reads
#print axioms lit_bound
end PrivacyGame.Recursive
