import SlhRegistry.TruthLemma
import LedgerRules.SpanDeviceHashSigner
/-! The end (the form of whole_node) when a row is judged by a predicate rho on the leaf and the message. Twins of Ev.sound, quorum_sound, true_quorum, whole_Y, devH. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness.RowPred
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {sg lk rr : W → W → Bool} {ρ : List W → W → Prop} {d : Nat} {alg : U} {D : Cs W}
/-- max(1, t) distinct places of p whose leaf has Q -/
def MetL (p : Quo W) (Q : W × W → Prop) : Prop := ∃ s : List Nat, s.Nodup ∧ s ≠ [] ∧ p.t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ k, p.ks[i]? = some k ∧ Q k
theorem MetL.imp {p : Quo W} {Q Q'} (h : MetL p Q) (g : ∀ k ∈ p.ks, Q k → Q' k) : MetL p Q' := let ⟨s, a, b, c, e⟩ := h; ⟨s, a, b, c, fun i m => (e i m).imp fun _ x => ⟨x.1, g _ (mem_of_getElem? x.1) x.2⟩⟩
variable (o d alg ρ D) in
def SgL (x : W × W) : Prop := ∀ p : Quo W, polQ o d alg p ⊆ D → p.au o d alg = x.1 → MetL p fun k => ρ [k.1, k.2] x.2
theorem quorum_leaf (n : Safe.NumInj o) {r} {p : Quo W} {hd l msg} (c : NC o.H (zero o) D) (rl : r < 2 ^ 64)
    (sh : (hd :: l).map Row.shape = (quorum r d alg).shape) (k : allOk ((quorum r d alg).met (val o) (p.au o d alg) msg (hd :: l)))
    (d1 : (DomainTagNumber.au, [(val o).pk p.t alg (.ofNat d) 0, root o DomainTagNumber.kn d (p.lv o), p.hv]) ∈ D) (d2 : treeC o (zero o) DomainTagNumber.kn d (p.lv o) ⊆ D) (d5 : ∀ k ∈ p.ks, (DomainTagNumber.kl, [k.1, k.2]) ∈ D)
    (d3 : (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) alg (.ofNat d) 0 :: hd.ws) ∈ D) (d4 : Safe.rowC o l ⊆ D) : MetL p fun k => ∃ y ∈ l, y.ws = [k.1, k.2] := by
  cases l with
  | nil => simp [quorum, quorumMet, allOk, Chk.ok, Alg.tt, val] at k
  | cons x l =>
  simp only [quorum, quorumMet, allOk, List.forall_mem_cons] at k
  have sh := (List.cons.inj sh).2
  have e : p.au o d alg = auOf (val o) alg d (hd.ns.headD 0) hd.ws := by simpa [Chk.ok, Alg.tt, val, zero] using k.1
  have e := List.cons.inj (c.args d1 d3 e).2
  have kr : hd.key (val o) = root o DomainTagNumber.kn d (p.lv o) := by rw [Row.key, ← e.2]; rfl
  have ln : l.length + 1 = r := by simpa using congrArg List.length sh
  obtain ⟨s, a, t, q, f⟩ := rise_ok _ _ l 1 _ (by omega) k.2.2
  have a := List.cons_subset_cons x a; have f : ∀ r ∈ x :: l, (r.under (val o) (hd.key (val o))).2.ok = true := List.forall_mem_cons.2 ⟨k.2.1, f⟩
  refine ⟨(x :: s).map fun r => AppendTrees.idx r.path, List.pairwise_map.2 ((List.pairwise_map.1 (show ((x :: s).map (·.place (val o))).Pairwise (· < ·) from q)).imp fun z u => ?_), by simp, by simpa [(n.pk e.1).1, val, Nat.add_comm] using t, ?_⟩
  · simp only [Row.place, val, ofBits_idx, u] at z; exact UInt64.lt_irrefl _ z
  simp only [List.forall_mem_map]
  intro y m
  have pl : y.path.length = d := by
    have := List.mem_map_of_mem (f := Row.shape) (a m); rw [sh] at this
    simpa [Row.shape] using congrArg (·.2.2.2) (List.eq_of_mem_replicate this)
  have z := c.climb (fun _ z => d4 (List.mem_flatMap.2 ⟨y, a m, .tail _ z⟩)) d2 pl (by rw [← climb_val, ← root_tr, ← kr]; simpa [Row.under, Chk.ok, Alg.tt, val] using f y (a m))
  rw [List.getD_eq_getElem?_getD] at z
  have u := d4 (List.mem_flatMap.2 ⟨y, a m, .head _⟩)
  cases w : p.ks[AppendTrees.idx y.path]? with
  | none => simp [Quo.lv, w] at z; exact (c.ne u z).elim
  | some v =>
    simp [Quo.lv, w] at z
    exact ⟨v, rfl, y, a m, (c.args u (d5 v (List.mem_of_getElem? w)) z).2⟩
theorem true_leaf {r} (c : Safe.Cx o P D) (rl : r < 2 ^ 64) {x w l} (h : R o P Hs (quorum r d alg) (.s x) (.s w) = some l)
    (v : ∀ y ∈ w.auth.tail, ρ y.ws (w.msg (val o) P x)) (cs : rowsQ o d alg w.auth ⊆ D) : SgL o ρ d alg D (w.au, w.msg (val o) P x) := by
  intro p pc e
  simp only [R, c.ok.on, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h
  obtain ⟨⟨⟨_, sh⟩, ok⟩, -⟩ := h
  have mt := (S_ok c.ok.on ok).met
  simp only [polQ, cons_subset, append_subset] at pc
  cases g : w.auth with
  | nil => rw [g] at sh; cases sh
  | cons hd l =>
    rw [g] at sh mt cs v; rw [← show _ = w.au from e] at mt
    exact (quorum_leaf c.num c.nc rl sh (fun y m => by simpa [c.ok.on] using all_eq_true.1 mt y m) pc.1 pc.2.1
      (fun k m => pc.2.2 (mem_map_of_mem m)) (cs (.head _)) fun _ m => cs (.tail _ m)).imp fun _ _ ⟨y, m, q⟩ => q ▸ v y m
theorem rows_sg {kr msg y} : ∀ rs n l, RecursiveSoundness.rows o sg d kr msg rs n l = some y → ∀ x ∈ rs, sg (x.2.1.key (val o)) x.2.2
  | [], _, _, _ => nofun
  | (_, _, _) :: rs, _, _, e => by
    simp only [RecursiveSoundness.rows, Option.ite_none_right_eq_some, Bool.and_eq_true] at e; exact forall_mem_cons.2 ⟨e.1.1.2, rows_sg rs _ _ e.2⟩
/-- the row-file registry's rows: sg on the key -/
theorem valid_sg : ∀ {l}, valid o P Hs sg d alg lk rr l → ∀ s ∈ l, ∀ x ∈ rws s, sg (x.2.1.key (val o)) x.2.2
  | [], _ => fun _ m => nomatch m
  | s :: _, v => forall_mem_cons.2 ⟨by
    replace v := (Bool.and_eq_true_iff.1 v).1
    cases s
    case g => exact rows_sg _ _ _ (Option.ite_none_right_eq_some.1 (eq_of_beq (Bool.and_eq_true_iff.1 v).2)).2
    case r => simp only [StStep.ok, Rl.ok, Bool.and_eq_true, beq_iff_eq] at v; exact rows_sg _ _ _ (Option.ite_none_right_eq_some.1 v.2.1.1.2).2
    all_goals exact fun _ m => (nomatch m), valid_sg (Bool.and_eq_true_iff.1 v).2⟩
variable (o P Hs ρ d) in
/-- what a registry owes for one root: a valid derivation, no S file, rho on every row -/
def Der (l : List (StStep W)) (y : W) : Prop := (∃ sg, valid o P Hs sg d 1 (fun _ _ => false) (fun _ _ => false) l) ∧ y ∈ l.map (·.root o) ∧ ∀ s ∈ l, (∀ y w, s ≠ .baseStep (.s y w)) ∧ ∀ x ∈ rws s, ρ x.2.1.ws x.2.2
variable (o) in
def Rw (ρ : Nat → List W → W → Prop) (Pt : Nat → Par) : Ub W → Prop | .inl (t, .inr (.s x, .s w)) => ∀ z ∈ w.auth.tail, ρ t z.ws (w.msg (val o) (Pt t) x) | .inl (_, .inl _) => False | _ => True
theorem rw_s {ρ : Nat → List W → W → Prop} {Pt t x hd rs} {u : SWit W U Bool} (h : ∀ z ∈ rs, ρ t z.ws (u.msg (val o) (Pt t) x)) : Rw o ρ Pt (.inl (t, .inr (.s x, .s { u with auth := hd :: rs }))) := h
variable (o P ρ) in
def Owed (a r d m dp : Nat) (D : Cs W) (vs : List (View W)) (as : List (Anc W)) (us : List (Step W)) (p : Pack W) : Prop := TwoLoose o P d m dp D vs as us ∧ (∀ s ∈ us, s.calls o ⊆ D) ∧
  ∀ f ∈ p.facts o P, HeldH o P (outQuad P true d m) us (Signed o P (outQuad P true d m) ρ a 1 D r) f
end
/-- a valid derivation of the node's root, no S file, rho on every row: the statement's facts are held -/
theorem held_ev {o : Ops W4} {P Hs sg lk rr ρ d alg D r p} {l : List (StStep W4)} (hP : P.Ok) (nj : ChainCircuits.NumInj o) (hd : d < 64) (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) (nc : NC o.H (zero o) D) (v : valid o P Hs sg d alg lk rr l)
    (f : ∀ s ∈ l, (∀ y w, s ≠ .baseStep (.s y w)) ∧ ∀ x ∈ rws s, ρ x.2.1.ws x.2.2) (an : ∀ y ∈ p, y.2.2 = anc o p) (e : o.H DomainTagNumber.it [((evH o P p l []).tr o 4094).1, anc o p] ∈ l.map (·.root o))
    (q : (evH o P p l []).own o P 4094 p ++ l.flatMap (·.calls o d alg) ⊆ D) : ∀ z ∈ p.facts o P, HeldH o P Hs (l.flatMap (·.base)) (Signed o P Hs ρ d alg D r) z := fun z mf => by
  obtain ⟨y, my, mf⟩ := mem_flatMap.1 mf; rw [an y my] at mf
  have s := sound (K := fun _ => none) hd nj hP hr nc v (fun u i _ j => q (mem_append_right _ (mem_flatMap.2 ⟨u, i, j⟩))) f (q (.head _)) e
  have m : unit2 o (fun _ => none) (y.1.facts o P (anc o p)) ∈ els2 o P (fun _ => none) p := an y my ▸ mem_map_of_mem my
  have h5 : (els2 o P (fun _ => none) p).map (·.1) ⊆ (evH o P p l []).ls.flatten := by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _
  have g := s.1 y.1 (fun _ z => q (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, m, z⟩)))))
    ((Ev.below.1 _ (h5 (mem_map_of_mem m))).trans .refl fun _ z => q (mem_append_left _ (mem_append_left _ (mem_append_left _ (.tail _ z))))) z mf
  cases z with
  | s y => exact g.resolve_right nofun
  | _ => exact g
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {ρ : Nat → List W4 → W4 → Prop} {s : St W4 (Win W4 × Ch W4)} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {dp : Nat} {D : Cs W4}
/-- EndY on leaves: by height, for ANY further calls B, chosen after the units -/
def EndL (net : UInt64) (chid pk : W4) (Kp : List U → W4) (P : Par) (a : Nat) (v0 : Nat → Dial) (ρ : Nat → List W4 → W4 → Prop) (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Win W4 × Ch W4)) (D : Cs W4) (vs : List (View W4)) {β : Type} (Q : List (Nat × Pack W4 × β)) (us : Nat × Pack W4 × β → List (Step W4)) (R : Nat) (k : DialOk P fun t => { v0 t with R := R }) : Prop :=
  let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k
  ChainS o P (({ v0 0 with R := R } : Dial).h P) F.sch (ch.map (Fam.mb o)) s ∧ ∃ X, (∀ u ∈ X, ∃ q ∈ Q, FromH o (upP P (v0 q.1).par) a (v0 q.1).d (v0 q.1).m D vs (us q) R q.1 u) ∧ ∀ B, Tg B → let C := clear1 F ch ++ B ++ X.flatMap (cl1 a F)
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B) X (cl1 a F)
      (WitClean F (CompiledCircuits.SgT o P ch C fun t => SgL o (ρ t) a 1 C) ch C (clear2 F ch ++ X.flatMap (cl2 F))))
attribute [local irreducible] msgOf in
theorem row_pred_end {vs as β} {Q : List (Nat × Pack W4 × β)} (us : Nat × Pack W4 × β → List (Step W4)) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ y, (r.length, p, y) ∈ Q) (fr : Fresh ch) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par
    NC o.H (zero o) D → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ Owed o (Pt t) (ρ t) a (v0 t).r (v0 t).d (v0 t).m dp D vs as (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, ∀ k, NodeO o P (({ v0 0 with R := R } : Dial).h P) (famQ net chid pk Kp a k).sch Ln ch s → EndL net chid pk Kp P a v0 ρ ch s D vs Q us R k := by
  intro o Pt nc g
  let l := Q.flatMap fun q => (q.2.1.facts o (Pt q.1)).map (q, ·)
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => ∀ x, y.2 = .v x → HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (us y.1) R x) l (forall_mem_flatMap.2 fun q m => forall_mem_map.2 fun f n => by
    obtain x | _ | _ := f
    · have ⟨g1, g3, g2, g4, g5⟩ := g q m
      refine (held_loose (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) nc g1 g2 g4 ?_ (g5 _ n)).imp fun _ z R i x' j => Fact.v.inj j ▸ z R i
      obtain ⟨y, p, r⟩ := mem_flatMap.1 n
      simp only [Body.facts, g1.1.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at r
      obtain ⟨_, -, r | r⟩ := r <;> cases r; exact g3 y p
    all_goals exact ⟨0, fun _ _ _ => nofun⟩)
  refine ⟨R0, fun R i k n => ?_⟩
  obtain ⟨X, p, b⟩ := gather (g := fun u => (AllTrue (famQ net chid pk Kp a k) (fun _ => True) [u] ∧ Rw o ρ Pt u) ∧ ∃ q ∈ Q, FromH o (Pt q.1) a (v0 q.1).d (v0 q.1).m D vs (us q) R q.1 u)
    (p := fun y X => Backed (famQ net chid pk Kp a k) X y.1.1 y.2) (fun _ _ _ => back_mono _ _) l (forall_mem_flatMap.2 fun q a1 => forall_mem_map.2 fun f m => by
    have a2 := (g q a1).2.2.2.2 f m
    obtain x | y | _ := f
    · obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ (mem_flatMap.2 ⟨q, a1, mem_map_of_mem m⟩) R i x rfl
      exact ⟨.inl (q.1, .inr (.v { x with anc := b }, .v [] { w with hist := rows })) :: ls.map .inr, forall_mem_cons.2 ⟨⟨⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], (R_up ..).trans z4, nofun⟩, trivial⟩, q, a1, .inr (.inl ⟨_, _, _, z3, rfl⟩)⟩,
        forall_mem_map.2 fun l j => ⟨⟨by simp [Safe.AllTrue], trivial⟩, q, a1, .inl ⟨l, z1 j, rfl⟩⟩⟩, _, _, .head _, .head _, .inr ⟨x, b, ls, rfl, rfl, unlift_up ls _ ▸ z2, fun _ j => .tail _ (mem_map_of_mem j)⟩⟩
    · obtain ⟨u, z, hd, rs, ps, r, r1, r2, r3⟩ := a2
      exact ⟨[.inl (q.1, .inr (.s y, .s _))], forall_mem_singleton.2 ⟨⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨ps, (R_s ..).trans ((R_s ..).symm.trans r), fun _ _ => trivial⟩, rw_s r1⟩,
        q, a1, .inr (.inr ⟨y, u, hd, rs, z, r3, r2, rfl⟩)⟩, _, _, .head _, .head _, .inl rfl⟩
    · obtain ⟨_, _, m⟩ := mem_flatMap.1 m; exact (fact_vs m _ _ rfl).elim)
  have tr : AllTrue (famQ net chid pk Kp a k) (fun _ => True) X := fun t y m => (p _ m).1.1 t y (.head _)
  refine ⟨n.split.1, X, fun u m => (p u m).2, fun B hB => nodeQuad k tr hB n fun nc => ⟨fr, fun z r j y m w u => ?_⟩⟩
  obtain ⟨p', i, m'⟩ := mem_flatten.1 m; obtain ⟨_, i⟩ := cv z r j p' i
  obtain ⟨v, ⟨a1, a2⟩, c1, c2⟩ := (b (_, w) (mem_flatMap.2 ⟨_, i, mem_map_of_mem (mem_flatMap.2 ⟨y, m', u⟩)⟩)).cover (Sg := SgL o (ρ r.length) a 1 _) fun e x m mx => by
    obtain ⟨l, r', -⟩ := tr _ e m x mx
    refine ⟨Option.isSome_of_eq_some r', fun y' w' e1 e2 => ?_⟩
    obtain ⟨_, _⟩ := x; cases e1; cases e2
    have v := (p _ m).1.2; cases e; exact v.elim
    cases mem_singleton.1 mx
    exact true_leaf ⟨nc, opsQuad_num _ _ _ _, (famQ net chid pk Kp a k).ok _⟩ (k.each _).2 r' v fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_right _ (mem_flatMap.2 ⟨_, mx, q⟩)⟩)
  refine ⟨v, ⟨a1, fun x s e1 e2 => ?_⟩, c1, c2⟩
  cases e1; cases e2
  obtain ⟨_, -, u⟩ := mem_flatMap.1 u
  simp only [((famQ net chid pk Kp a k).ok r.length).on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at u
  obtain u | u := u <;> cases u
  exact ⟨_, _, _, c1 (.tail _ (.tail _ (.head _))), by unfold SWit.msg msgOf; rfl, z, r, j, ⟨y, m, rfl⟩, a2 _ _ rfl rfl⟩
open LedgerRules.ChainCircuits.DevicePress in
/-- AUTHORITY on leaves. A body that shows the nullifier of an honest note has one message y on which max(1, t) places have rho at the height of ITS block; and every release that let y out, under any key, was for this header and account and listed the note, as did every other plain release of the header -/
def OwnL (o : Ops W4) (P : Par) (Hs : Hist) (d : Nat) (ρ : Nat → List W4 → W4 → Prop) (J : Nat) (ch : List (Blk W4 × List (Mt W4))) (N : List (HN W4 × Quo W4)) {Rd : ChainCircuits.Reads W4} (L : List (DevicePress.Rel Rd)) : Prop :=
  ∀ x ∈ N, x.1.2.cm o ∈ leafs o ch → ∀ l r, l :: r <:+ ch → ∀ b ∈ l.1.flatten, ∀ g ∈ b.1.pairs, x.1.hit o P Hs J g = true → ∃ lo hi, let y := msgOf (val o) P (b.1.m o P) lo hi
    MetL x.2 (fun k => ρ r.length [k.1, k.2] y) ∧ ∀ π ∈ L, y ∈ π.r.1.2.1.map (·.2) → (π.F.q.hd = b.1.toHd ∧ π.c.avk o d π.sd = x.1.1.au ∧ x.1.2 ∈ π.F.q.acts true) ∧
      ∀ π' ∈ L, π'.F.q.hd = b.1.toHd → π'.F.q.tau = none → π'.c.avk o d π'.sd = x.1.1.au ∧ x.1.2 ∈ π'.F.q.acts true
open LedgerRules.ChainCircuits.DevicePress in
theorem ownL {o : Ops W4} {Hs} {F : Fam o P Hs} {A d D2 J N Rd} {L : List (DevicePress.Rel Rd)} (ok : ∀ π ∈ L, π.Ok F A d) (nt : ∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) (k : (hon o d N L).calls d F J ⊆ D)
    (nd : ((Safe.bodies (ch.map (·.1))).map (·.m o P)).Nodup) (w : WitClean F (CompiledCircuits.SgT o P ch D fun t => SgL o (ρ t) d 1 D) ch D D2) : OwnL o P Hs d ρ J ch N L := fun x m lf l r sf b mb g mg e => by
  obtain ⟨_, w⟩ := w; have c : Safe.Cx o P D := w.1
  have rn := fun (π : DevicePress.Rel Rd) (m : π ∈ L) => have p := (pressL_inv _ _ _ _ _ ((F.ok π.t).on _) (DefaultFormat.press_inv (ok π m).facts.2).1).1; press_run (Q := F.p π.t) c.ok.on p
  have n := append_subset.1 fun _ q => k (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  obtain ⟨lo, hi, s, u⟩ := wit_theft (Lg := (hon o d N L).runs.map (·.2)) w ⟨(nt x m).1, n.1⟩ (forall_mem_map.2 (forall_mem_map.2 fun π m => by
    obtain ⟨_, _, _, _, s, e⟩ := (rn π m).1
    have := c.ran (N := F.N π.t) (Fam.cx c π.t) s fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, e ▸ q⟩))
    rwa [e] at this)) lf (inb sf mb) mg e
  refine ⟨lo, hi, CompiledCircuits.pin nd sf mb s _ n.2 (nt x m).2, fun π mr q => ?_⟩
  obtain ⟨z, q, e⟩ := mem_map.1 q; obtain ⟨t, rfl⟩ := (rn π mr).2 _ q
  have := u _ (mem_map_of_mem (mem_map_of_mem mr)) t e; refine ⟨⟨this.2.1.hd, this.1, this.2.2⟩, fun π' m' hd' t' => ?_⟩
  have a := Bool.and_eq_true_iff.1 (ok π mr).wh; have a' := Bool.and_eq_true_iff.1 (ok π' m').wh
  have := u _ (mem_map_of_mem (mem_map_of_mem m')) t' (by rw [← e]; simp only [SReq.msg, beq_iff_eq.1 a.1, beq_iff_eq.1 a.2, beq_iff_eq.1 a'.1, beq_iff_eq.1 a'.2, hd', show π.F.q.hd = _ from this.2.1.hd])
  exact ⟨this.1, this.2.2⟩
end LedgerRules.RecursiveRows.RecursiveSoundness.RowPred
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (A : Table W4) (ρ : ℕ → List W4 → W4 → Prop) (ch : List (Blk W4 × List (Mt W4))) (D : List (LedgerRules.Safe.Call W4))
  (Q : List (ℕ × Pack W4 × LedgerRules.Bytes)) (us : ℕ × Pack W4 × LedgerRules.Bytes → List (Step W4))
/-- DevH with authority on leaves (OwnL); Screened and More as in DevH, with their own signature clause left empty -/
def DevL (R : ℕ) : Prop := let b := cs 0; let o := (I0 h).o; let F := famR h R; let J := b.P.x ch.length + 2; let H := H0 fun t => { cs t with K := R }
  ∃ X, (∀ u ∈ X, ∃ q ∈ Q, FromH o (F.at' q.1) b.d (cs q.1).dQuad (cs q.1).m D (viewsM o b.P (ch.map (mb o))) (us q) R q.1 u) ∧
  ∀ Rd N ms KL (I : List (Enr W4)) (L : List (DevicePress.Rel Rd)), (A.ok = true → Lawful o A) → (∀ π ∈ L, RelA h A π ∧ Small π.c) → (∀ e ∈ I, e.Ok o A KL) → (∀ x ∈ N, x.1.2.pk = x.1.1.pk o b.P ∧ x.2.au o b.d = x.1.1.au) →
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) (clear1 F ch ++ (finC o b.d I L ++ relC F b.d (bodies (ch.map (·.1))) J N L)) X (cl1 b.d F)
      (RowPred.OwnL o b.P H b.d ρ J ch N L ∧ Screened o b.P H b.d (Kept F A J ch ms) (fun _ => True) J ch N L ∧ More F A b.d KL 1 (fun _ => True) J ch N I L))
variable {h A ρ ch D Q us}
attribute [local irreducible] OrBreak WitClean Screened FromH RowPred.OwnL in
theorem devL {s R} (w : RowPred.EndL (cs 0).nt (cs 0).chid (cs 0).chid QuadByteHash.p12 (cs 0).P (cs 0).d (fun t => (cs t).dial) ρ ch s D (viewsM (I0 h).o (cs 0).P (ch.map (mb (I0 h).o))) Q us R ⟨(dials h).base, (dials h).each⟩)
    (fr : LedgerRules.Safe.Fresh ch) (ok : A.ok = true) (ti : TiedBase (famR h R) A (cs 0).d 1) : DevL h A ρ ch D Q us R := w.2.imp fun _ x => ⟨x.1, fun Rd N ms KL I L la u io nt =>
  have u := fun π m => have ⟨⟨a, b, d, e, i, j⟩, n⟩ := u π m; (⟨⟨a, b, fun B v z => ⟨(ti B (i v)).2.2 _ (z.trans d).symm, (ti B (i v)).2.1⟩, e, i, j⟩, n⟩ : π.Ok (famR h R) A (cs 0).d ∧ _)
  (x.2 (finC (I0 h).o (cs 0).d I L ++ relC (famR h R) (cs 0).d (bodies (ch.map (·.1))) _ N L)
    (Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold cardC; tg, Tg_flat fun _ => by unfold SingleDevice.inC LedgerRules.Safe.noteC cmC; tg⟩, Tg_app.2 ⟨Hon.tg (scQuad (dials (cs := fun t => { cs t with K := R }) h)) _ _, Tg_flat fun _ => Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩)).imp (·.imp fun z =>
    have y := dev_words (Ver := fun _ => True) (la ok) ti u io nt (fun _ q => mem_append_left _ (mem_append_right _ q)) (by show (cs 0).P.x _ < _; omega) w.1 fr
      (wit_imp (fun _ ⟨_, _, _, _, _, _, _, _, _, s⟩ p a b => have ⟨i, a, b, c, e⟩ := s p a b; ⟨i, a, b, c, fun j m => (e j m).imp fun _ v => ⟨v.1, trivial⟩⟩) z)
    ⟨RowPred.ownL (fun π m => (u π m).1) nt (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ q)))) y.2.words.replay z, y⟩)⟩
#print axioms devL
end CompiledCircuits.Cfg
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.RowPred.row_pred_end
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.RowPred.held_ev
