import Registry
import Instances
/-! From derivations over the registry to the ledger end, for both instances. -/
set_option linter.unusedSectionVars false
set_option linter.defProp false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List Fam LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
variable {W β : Type} [DecidableEq W] {o : Ops W} {M : Mode W β} (ft : Fit o M)
theorem pickAll {α γ} {r : α → γ → Prop} : ∀ l : List α, (∀ x ∈ l, ∃ u, r x u) → ∃ X : List γ, (∀ u ∈ X, ∃ x ∈ l, r x u) ∧ ∀ x ∈ l, ∃ u ∈ X, r x u
  | [], _ => ⟨[], nofun, nofun⟩
  | x :: l, h => let ⟨u, e⟩ := h x (.head _); let ⟨X, a, b⟩ := pickAll l fun y q => h y (.tail _ q)
    ⟨u :: X, forall_mem_cons.2 ⟨⟨x, .head _, e⟩, fun v q => let ⟨y, i, j⟩ := a v q; ⟨y, .tail _ i, j⟩⟩, forall_mem_cons.2 ⟨⟨u, .head _, e⟩, fun y q => let ⟨v, i, j⟩ := b y q; ⟨v, .tail _ i, j⟩⟩⟩
theorem kt_t2 : ∀ t : KT W, T2 (t.calls o)
  | .leaf .. => by simp +decide [T2, KT.calls]
  | .node l r _ => forall_mem_cons.2 ⟨by simp +decide, forall_mem_cons.2 ⟨by simp, forall_mem_append.2 ⟨kt_t2 l, kt_t2 r⟩⟩⟩
theorem aw_t2 {a x y} (w : Aw W) : T2 (w.calls o a x y) := forall_mem_cons.2 ⟨by simp, forall_mem_cons.2 ⟨by simp +decide [polC], forall_mem_cons.2 ⟨by simp [Aw.q, okC], kt_t2 _⟩⟩⟩
theorem mc_t2 : ∀ (l : List (Sg W)) x, T2 (mcC o l x)
  | [], _ => nofun
  | y :: l, _ => forall_mem_cons.2 ⟨by unfold Sg.call; split <;> simp +decide, mc_t2 l _⟩
theorem stReg_t2 {P a m pe} (s : StReg W) : T2 (s.calls o P a m pe) := forall_mem_append.2 ⟨forall_mem_append.2 ⟨by cases s <;> simp +decide [StReg.top], by
  obtain ⟨_, _, _ | _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ := s <;> simp only [StReg.own, Leaf.own, ptC, Rw.calls, krC, climbC, ndC, cons_append, nil_append, forall_mem_cons, forall_mem_append, forall_mem_map]
  · exact ⟨by decide, fun _ _ => by decide⟩
  · exact ⟨by decide, by decide, aw_t2 _, fun _ _ => by decide⟩
  · exact ⟨aw_t2 _, fun _ _ => by decide⟩
  · exact fun _ _ => by decide
  · nofun
  · exact ⟨by decide, by decide, T2.of tree_tc, fun _ _ => by decide⟩
  · exact ⟨by decide, ⟨T2.of ups_tc, T2.of ups_tc⟩, by simp +decide [Rw.ok, Rw.pg, okC]⟩
  · exact ⟨by decide, mc_t2 _ _⟩
  · nofun
  · nofun⟩, T2.of (Tc_flat.2 fun s _ => step_tc s)⟩
variable (o) in
/-- what Check computes of stamp p at anchor anc: (ev ..).tr is the word of a lone bundle, else the chain -/
def ev (P : Par) (p : Pack W) (anc : W) : RecursiveSoundness.Ev W := ⟨[(els2 o P (fun _ => none) p).map (·.1)], anc, fun _ => none, [], [], []⟩
variable (o) in
/-- the witness is made of a leaf's witness, lifts and reads of the derivation, or of rows whose calls it lists -/
def From (d m K a : Nat) (D : Cs W) (l : List (StReg W)) : Fact W → ChainCircuits.Wit W → Prop
  | .v x, .v ls u => ∃ b w y, .v { x with anc := b } w ∈ l.flatMap (·.base) ∧ ls ⊆ lifts (l.flatMap (·.base)) ∧ y ∈ l.flatMap (·.rd) ∧ u = { w with hist := w.hist ++ pad o d m K y }
  | .s y, .s u => ∃ w hd rs, .s y w ∈ l.flatMap (·.base) ∧ u = { w with auth := hd :: rs } ∧ (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) 1 (.ofNat a) 0 :: hd.ws) ∈ D ∧ Safe.rowC o rs ⊆ D
  | _, _ => False
/-- Each stamp of an accepted chain has one anchor and a finite valid derivation of its root. Then a step of a derivation holds a preimage for the trapdoor, or primitive calls of a stamp and two steps are dirty, or the end holds on units taken from the derivations. -/
theorem registry_end {P : Par} {a : Nat} {v : Nat → Dial} (k : DialOk P v) {Ln : Lane W} {ch s B} {hon : Hon W} {sg : W → W → Bool} {pe tc} (hB : Dom B) (ho : hon.Ok a (fam ft a k))
    (h : NodeO o P (hs (v 0) P) (fam ft a k).sch Ln ch s) {Q : List (Nat × Pack W × W × List (StReg W))} (ha : a < 64) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ Q) :
    let F := fam ft a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
    let own := fun q : Nat × Pack W × W × List (StReg W) => (ev o (F.at' q.1) q.2.1 q.2.2.1).own o (F.at' q.1) 4094 q.2.1
    (∀ q ∈ Q, let t := q.1; 2 ^ a ≤ (v t).r ∧ PeInj (v t).m pe ∧ (∀ y ∈ q.2.1, y.2.2 = q.2.2.1) ∧ Valid o (F.at' t) sg a (v t).d (v t).m (v t).R pe tc q.2.2.2 ∧
      o.H DomainTagNumber.it [((ev o (F.at' t) q.2.1 q.2.2.1).tr o 4094).1, q.2.2.1] ∈ q.2.2.2.map (·.root o (F.at' t))) →
    (∃ q ∈ Q, ∃ z ∈ q.2.2.2.flatMap (·.td), Td o tc z) ∨ (∃ q ∈ Q, OrDirty M (own q) q.2.2.2 (·.calls o (F.at' q.1) a (v q.1).m pe) False) ∨
    ∃ X : List (Ub W), (∀ u ∈ X, ∃ q ∈ Q, ∃ f w, u = .inl (q.1, .inr (f, w)) ∧ f ∈ q.2.1.facts o (F.at' q.1) ∧
        From o (v q.1).d (v q.1).m (v q.1).R a (own q ++ q.2.2.2.flatMap (·.calls o (F.at' q.1) a (v q.1).m pe)) q.2.2.2 f w) ∧
      ((NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Safe.Fresh ch) →
        OrDirty M (clear2 F ch) X (cl2 F) (OrDirty M C X (cl1 a F) (hon.Safe o P (hs (v 0) P) a (fun p => sg p.1 p.2) J ch))) := by
  intro F J C own g
  refine Classical.or_iff_not_imp_left.2 fun nt => Classical.or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨X, x1, x2⟩ := pickAll (r := fun (y : _ × Fact W) (u : Ub W) => ∃ w, u = .inl (y.1.1, .inr (y.2, w)) ∧ From o (v y.1.1).d (v y.1.1).m (v y.1.1).R a (own y.1 ++ y.1.2.2.2.flatMap (·.calls o (F.at' y.1.1) a (v y.1.1).m pe)) y.1.2.2.2 y.2 w ∧
      ∃ l, R o (F.at' y.1.1) (upH (hs (v 0) P) (F.h y.1.1)) (F.Au y.1.1) y.2 w = some l ∧ ∀ s ∈ l, sg s.1 s.2 = true)
    (Q.flatMap fun q => (q.2.1.facts o (F.at' q.1)).map (q, ·)) (forall_mem_flatMap.2 fun q i => forall_mem_map.2 fun f mf => by
      obtain ⟨g1, g2, g3, g4, g5⟩ := g q i
      have nc := (dirty ft (orBad (us := q.2.2.2) (B := own q) (f := (·.calls o (F.at' q.1) a (v q.1).m pe)) id) (.t2 own_t2) fun s _ => .t2 (stReg_t2 s)).resolve_right fun b => n ⟨_, i, .inr b⟩
      obtain ⟨y, my, mf⟩ := mem_flatMap.1 mf; rw [g3 y my] at mf
      have u : unit2 o (fun _ => none) (y.1.facts o (F.at' q.1) q.2.2.1) ∈ els2 o (F.at' q.1) (fun _ => none) q.2.1 := g3 y my ▸ mem_map_of_mem my
      have := soundReg (F.ok _) ha ft.num ⟨g1, (k.each _).2⟩ g2 (fun z j t => nt ⟨q, i, z, j, t⟩) nc g4 (fun u i _ j => mem_append_right _ (mem_flatMap.2 ⟨u, i, j⟩)) (.head _) g5 y.1
        (fun _ z => mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, u, z⟩))))
        ((RecursiveSoundness.Ev.below.1 _ (mem_flatten.2 ⟨_, .head _, mem_map_of_mem u⟩)).trans .refl fun _ z => mem_append_left _ (mem_append_left _ (mem_append_left _ (.tail _ z)))) f mf
      cases f with
      | v x => obtain ⟨b, w, ls, y, p1, p2, p3, p4⟩ := this; exact ⟨_, .v ls _, rfl, ⟨b, w, y, p1, p2, p3, rfl⟩, [], p4, nofun⟩
      | s y => obtain ⟨w, p1, hd, rs, ps, p2, p3, p4⟩ := this; exact ⟨_, .s _, rfl, ⟨w, hd, rs, p1, rfl, p4⟩, ps, p2, p3⟩
      | d => exact (fact_vs mf _ _ rfl).elim)
  refine ⟨X, fun u i => ?_, fun f => whole_node ft k (fun t e i y my => ?_) hB ho h fun nc => ⟨f nc, fun l r e y m z q => ?_⟩⟩
  · obtain ⟨_, j, w, e, p, -⟩ := x1 u i; obtain ⟨q, j', c⟩ := mem_flatMap.1 j; obtain ⟨f, c', rfl⟩ := mem_map.1 c; exact ⟨q, j', f, w, e, c', p⟩
  · obtain ⟨_, -, w, c, -, p⟩ := x1 _ i; cases c; cases mem_singleton.1 my; exact p
  · obtain ⟨p, u, m⟩ := mem_flatten.1 m; obtain ⟨_, u⟩ := cv l r e p u
    obtain ⟨_, i, w, rfl, -⟩ := x2 _ (mem_flatMap.2 ⟨_, u, mem_map_of_mem (mem_flatMap.2 ⟨y, m, q⟩)⟩)
    exact ⟨_, _, i, .head _, .inl rfl⟩
variable (o) in
/-- the ports' digest at m = 8, after hist -/
def pe8 (x : Rows W) : List W := let A := val o; let n i := (x.getD i ⟨[], [], [], []⟩).n A 0
  A.n (A.bits (x.map (·.b A 0))) :: A.pk (n 0) (n 1) (n 2) 0 :: A.pk (n 3) (n 4) (n 5) 0 :: A.pk (n 6) (n 7) 0 0 :: x.map (·.w A 0)
theorem port_eq {r : Row W U Bool} (h : r.shape = (1, 1, 1, 0)) : ∃ w n b, r = ⟨[w], [n], [b], []⟩ := by
  obtain ⟨ws, ns, bs, p⟩ := r; simp only [Row.shape, Prod.mk.injEq, length_eq_one_iff, length_eq_zero_iff] at h
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
theorem bits_inj : ∀ {x y : List Bool}, x.length = y.length → ofBits x = ofBits y → x = y
  | [], [], _, _ => rfl
  | a :: x, b :: y, l, e => by
    have e : 2 * ofBits x + a.toNat = 2 * ofBits y + b.toNat := e
    have : a = b ∧ ofBits x = ofBits y := by cases a <;> cases b <;> simp at e ⊢ <;> omega
    rw [this.1, bits_inj (Nat.succ.inj l) this.2]
theorem bits_lt : ∀ x : List Bool, ofBits x < 2 ^ x.length
  | [] => Nat.one_pos
  | a :: x => by have := bits_lt x; have := a.toNat_le; show 2 * ofBits x + a.toNat < 2 ^ (x.length + 1); omega
theorem pe8_inj (nj : Safe.NumInj o) : PeInj 8 (pe8 o) := fun x y a b e => by
  have lx : x.length = 8 := by simpa using congrArg length a
  have ly : y.length = 8 := by simpa using congrArg length b
  simp only [pe8, cons.injEq] at e; obtain ⟨e0, e1, e2, e3, e4⟩ := e
  have e0 := congrArg UInt64.toNat (nj.n e0); have e1 := nj.pk e1; have e2 := nj.pk e2; have e3 := nj.pk e3
  have u := bits_lt (x.map (·.b (val o) 0)); have v := bits_lt (y.map (·.b (val o) 0)); rw [length_map] at u v; rw [lx] at u; rw [ly] at v
  have e0 := bits_inj (x := x.map (·.b (val o) 0)) (y := y.map (·.b (val o) 0)) (by simp [lx, ly]) (by simp only [val, UInt64.toNat_ofNat'] at e0 u v ⊢; omega)
  refine ext_getElem (lx.trans ly.symm) fun i p q => ?_
  have n : (x.getD i ⟨[], [], [], []⟩).n (val o) 0 = (y.getD i ⟨[], [], [], []⟩).n (val o) 0 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [e1, e2, e3]
  have c0 := congrArg (·[i]?) e0; have c4 := congrArg (·[i]?) e4
  simp only [getElem?_map, getD_eq_getElem?_getD, getElem?_eq_getElem p, getElem?_eq_getElem q, Option.map_some, Option.some.injEq, Option.getD_some] at c0 c4 n
  obtain ⟨_, _, _, s⟩ := port_eq (eq_of_mem_replicate (a ▸ mem_map_of_mem (getElem_mem p)))
  obtain ⟨_, _, _, t⟩ := port_eq (eq_of_mem_replicate (b ▸ mem_map_of_mem (getElem_mem q)))
  rw [s, t] at c0 c4 n ⊢; cases c0; cases c4; cases n; rfl
/-- the model writes alg = 1 in avk; this instance hashes alg in its place (and 1 in alg's) -/
def swb (alg : U) (x : W4) : W4 := if x.b = 1 then { x with b := alg } else if x.b = alg then { x with b := 1 } else x
theorem swb_swb (alg x) : swb alg (swb alg x) = x := by obtain ⟨a, b, c, d⟩ := x; unfold swb; by_cases u : b = 1 <;> by_cases v : b = alg <;> by_cases w : alg = 1 <;> simp_all
def sww (alg : U) (x : Wd) : Wd := if byte x then emb (swb alg (un x)) else x
theorem sww_sww (alg x) : sww alg (sww alg x) = x := by unfold sww; cases h : byte x <;> simp [h, byte_emb, un_emb, swb_swb]; exact beq_iff_eq.1 h
def swc (alg : U) (c : Safe.Call Wd) : Safe.Call Wd := (c.1, if c.1 = 192 then c.2.modifyHead (sww alg) else c.2)
theorem swc_swc (alg c) : swc alg (swc alg c) = c := by obtain ⟨t, _ | ⟨x, l⟩⟩ := c <;> by_cases h : t = 192 <;> simp [swc, h, sww_sww]
def modeA (alg net : U) (chid : W4) (C : Wd → Wd → T4 → Wd) : Mode Wd (List W4) := { modeM net chid C with enc := fun c => (modeM net chid C).enc (swc alg c) }
theorem totChain_A {alg net chid C t} : ∀ l, (modeA alg net chid C).totChain t l = (modeM net chid C).totChain t l | [] => rfl | _ :: l => by simp only [Mode.totChain, totChain_A l]; rfl
theorem ch_A {alg net chid C t k} : ∀ l, (modeA alg net chid C).ch t k l = (modeM net chid C).ch t k l | [] | [_] => rfl | _ :: y :: l => by simp only [Mode.ch, ch_A (y :: l)]; rfl
theorem A_is_M {alg net chid C t} (n : t ≠ 192) (xs) : (modeA alg net chid C).H0 t xs = (modeM net chid C).H0 t xs := by
  have e : (modeA alg net chid C).enc (t, xs) = (modeM net chid C).enc (t, xs) := congrArg (modeM net chid C).enc (by simp [swc, n])
  simp only [Mode.H0, Mode.plan, Mode.total, totChain_A, ch_A, e]; rfl
theorem A_avk (alg net chid C) (t d : U) (l : List W4) : (modeA alg net chid C).H0 192 ((⟨t, 1, d, 0⟩ :: l).map emb) = emb (hashT net chid 192 (⟨t, alg, d, 0⟩ :: l)) := by
  have e : (modeA alg net chid C).enc (192, (⟨t, 1, d, 0⟩ :: l).map emb) = some (b3in net chid (192, ⟨t, alg, d, 0⟩ :: l)) := by simp [modeA, modeM, swc, sww, swb, byte_emb, Function.comp_def, un_emb]
  have n : (modeA alg net chid C).pub 192 = false := by simp [modeA, modeM]
  simp only [Mode.H0, Mode.plan, n, e, ite_true]; rfl
def withAlg (o : Ops W) (N : Mode W β) : Ops W := { o with H := fun t xs => if t = 192 then N.H0 t xs else o.H t xs }
theorem Fit.withAlg (f : Fit o M) {N : Mode W β} (ok : N.Ok) (z : M.z = N.z) (e : ∀ t, t ≠ 192 → ∀ xs, N.H0 t xs = M.H0 t xs) : Fit (withAlg o N) N :=
  ⟨f.num, f.ord, f.split, ⟨f.two.quad, f.two.link⟩, ok, f.z.trans z, fun t xs h => by unfold TenWordLedger.withAlg; dsimp only; split; rfl; rw [e t ‹_›]; exact f.H t xs h⟩
theorem fitA (alg net chid C) : Fit (withAlg (oM net chid C (key (2 ^ 29))) (modeA alg net chid C)) (modeA alg net chid C) := (fitM_ops net chid C).withAlg
  ⟨fun a b x l l' u v => by rw [← swc_swc alg a, (fitM_ops net chid C).ok.enc (swc alg a) (swc alg b) x l l' u v, swc_swc], wid_inj⟩ rfl fun _ => A_is_M
def reg_A (alg net chid C) := @registry_end _ _ _ _ _ (fitA alg net chid C)
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.reg_A
#print axioms LedgerRules.TenWordLedger.A_avk
#print axioms LedgerRules.TenWordLedger.pe8_inj
