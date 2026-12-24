import LeafJoin
import GadgetSoundness
/-! The registry at the chosen settings (pay over the leaves v, vs, s, td and the history table; mv and mw with cond joins, bit one and the walk cut at its registers; mc; sig; rl; wraps and seal). A step laid inside its parent is a step of the list. A finite derivation gives witnesses of the byte-level relation R. -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.dupNamespace false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (sg : W → W → Bool) (a d m K : Nat) (pe : Rows W → List W) (tc : W × W) (D : Cs W)
/-- the member tree, opened where on -/
inductive KT (W : Type) | leaf (on : Bool) (key tk hint : W) | node (l r : KT W) (hint : W)
def KT.on : KT W → Bool | leaf b .. => b | node l r _ => l.on || r.on
def KT.val : KT W → W | leaf b k r h => if b then o.H DomainTagNumber.kl [k, r] else h | node l r h => if l.on || r.on then o.H DomainTagNumber.kn [l.val, r.val] else h
def KT.kv : KT W → W | leaf b k .. => if b then o.H 1060 [k] else zero o | node l r _ => o.H 1061 [l.kv, r.kv]
def KT.full : KT W → Nat → Prop | leaf .., n => n = 0 | node l r _, n => ∃ k, n = k + 1 ∧ l.full k ∧ r.full k
def KT.calls : KT W → Cs W | leaf _ k r _ => [(DomainTagNumber.kl, [k, r]), (1060, [k])] | node l r _ => (DomainTagNumber.kn, [l.val o, r.val o]) :: (1061, [l.kv o, r.kv o]) :: (l.calls ++ r.calls)
structure Aw (W : Type) where
  t : U
  (kr hv : W)
  T : KT W
def Aw.Ok (w : Aw W) (au : W) : Prop := au = hc o (polC o a 1 w.t w.kr w.hv) ∧ 1 ≤ w.t ∧ w.T.full a ∧ (w.T.on → w.T.val o = w.kr)
def Aw.q (w : Aw W) (msg : W) : Safe.Call W := okC o w.t 0 msg (w.T.kv o)
def Aw.calls (w : Aw W) (msg y : W) : Cs W := (1062, [y, hc o (w.q o msg)]) :: polC o a 1 w.t w.kr w.hv :: w.q o msg :: w.T.calls o
inductive Leaf (W : Type)
  | v (x : VPub W U Bool) (w : VWit W U Bool) (h : Option (Rows W))
  | vs (x : VPub W U Bool) (w : VWit W U Bool) (h : Option (Rows W)) (y : SPub W U) (s : SWit W U Bool) (A : Aw W) | s (y : SPub W U) (s : SWit W U Bool) (A : Aw W) | td (s y : W)
def Leaf.out : Leaf W → W
  | v x .. => x.D (val o) | vs x _ _ y t A => o.H 1062 [sn o (x.D (val o)) (itemS (val o) y), hc o (A.q o (t.msg (val o) P y))] | s y t A => o.H 1062 [itemS (val o) y, hc o (A.q o (t.msg (val o) P y))] | td _ y => y
def Leaf.base : Leaf W → List (RecursiveRows.Step W) | v x w _ => [.v x w] | vs x w _ y t _ => [.v x w, .s y t] | s y t _ => [.s y t] | td .. => []
def Leaf.own : Leaf W → Cs W
  | v _ w _ => [ptC m pe w] | vs x w _ y t A => ptC m pe w :: (tsn, [x.D (val o), itemS (val o) y]) :: A.calls o a (t.msg (val o) P y) (sn o (x.D (val o)) (itemS (val o) y))
  | s y t A => A.calls o a (t.msg (val o) P y) (itemS (val o) y) | td .. => []
/-- s is a preimage of the simulation trapdoor's public constant -/
def Td (s : W) : Prop := o.H 1064 [s] = tc.1 ∧ o.H 1065 [s] = tc.2
def Leaf.Ok (x0 anc : W) : Leaf W → Prop
  | v x w h => VOk o P d m K pe x0 anc x w h
  | vs x w h y t A => VOk o P d m K pe x0 anc x w h ∧ (R o P (hout P d m) box (.s y) (.s t)).isSome ∧ A.Ok o a t.au
  | s y t A => (R o P (hout P d m) box (.s y) (.s t)).isSome ∧ A.Ok o a t.au
  | td z _ => Td o tc z
def Leaf.rd : Leaf W → List (Rows W) | v _ _ h | vs _ _ h .. => h.toList | _ => []
abbrev Kr (W : Type) := W × Path W Bool
def plc (r : Kr W) : U := (val o).bits (r.2.map (·.1))
def krC (r : Kr W) : Cs W := (1060, [r.1]) :: climbC o 1061 (o.H 1060 [r.1]) r.2
/-- rl's row -/
structure Rw (W : Type) where
  (on act strip keep : Bool)
  (t need mask : U)
  (msg K y : W)
  r : Kr W
def Rw.n0 (w : Rw W) : U × U := if w.on then (w.need, w.mask) else (w.t, 0)
def Rw.n1 (w : Rw W) : U × U := if w.act then (w.n0.1 - 1, .ofNat (w.n0.2.toNat ||| 2 ^ (plc o w.r).toNat)) else w.n0
def Rw.ok (w : Rw W) (y : U × U) : Safe.Call W := okC o y.1 y.2 w.msg w.K
def Rw.pg (w : Rw W) (y : U × U) : Safe.Call W := (1063, [hc o (w.ok o (w.t, 0)), hc o (w.ok o y)])
def Rw.Ok (w : Rw W) (x u : W) : Prop := (w.on → x = hc o (w.pg o (w.need, w.mask))) ∧
  (w.act → w.r.2.length = a ∧ (val o).climb 1061 (o.H 1060 [w.r.1]) w.r.2 = w.K ∧ sg w.r.1 w.msg ∧ 1 ≤ w.n0.1 ∧ (plc o w.r).toNat < 64 ∧ w.n0.2.toNat.testBit (plc o w.r).toNat = false) ∧
  (w.strip → (w.n1 o).1 = 0 ∧ u = o.H 1062 [w.y, hc o (w.ok o (w.t, 0))])
def Rw.out (w : Rw W) (u : W) : W := if w.strip then w.y else if w.keep then sn o (hc o (w.pg o (w.n1 o))) u else u
def Rw.calls (w : Rw W) (u : W) : Cs W := [w.ok o (w.t, 0), w.ok o (w.need, w.mask), w.ok o (w.n1 o), w.pg o (w.need, w.mask), w.pg o (w.n1 o), (1062, [w.y, hc o (w.ok o (w.t, 0))]),
  (tsn, [hc o (w.pg o (w.n1 o)), u])] ++ krC o w.r
/-- pops (and the walk table): registers (A, B, out) before, after -/
def Pops : List (Pop W) → W × W × W → W × W × W → Prop
  | [], r, e => e = r
  | y :: l, r, e => (y.a → r.1 = ls o y.p y.v) ∧ (y.b → r.2.1 = ls o y.p y.v) ∧ (y.e → r.2.2 = ls o y.q y.v ∧ y.a = !y.b) ∧ Pops l (if y.a then y.p else r.1, if y.b then y.p else r.2.1, if y.e then y.q else r.2.2) e
/-- the rest of mv: the first n pops inline (to mid), the others in the walk table (to aft); bit one with its opening -/
structure Mx (W : Type) where
  n : Nat
  (mid aft : W × W × W)
  one : Bool
  (p v : W)
/-- a child of mc -/
structure Sg (W : Type) where
  (on seg : Bool)
  (en t : W)
def Sg.call (y : Sg W) (c : W) : Safe.Call W := if y.seg then (1066, [c, y.en]) else (tls, [c, y.t])
def Sg.next (y : Sg W) (c : W) : W := if y.on then (if y.seg then y.en else hc o (y.call c)) else c
def mcE : List (Sg W) → W → W | [], c => c | y :: l, c => mcE l (y.next o c)
def mcC : List (Sg W) → W → Cs W | [], _ => [] | y :: l, c => y.call c :: mcC l (y.next o c)
def mcK : List (Sg W) → W → Prop | [], _ => True | y :: l, c => (y.seg → y.t = hc o (y.call c)) ∧ mcK l (y.next o c)
/-- pay: lh = the history leaf (hist, ports, reads), if any. mv: cs = (c_i, y_i) a child, any number of children. n: a node of the recursive design (any Cfg). -/
inductive StReg (W : Type)
  | pay (x anc : W) (f : Leaf W) (lh : Option (W × Rows W × Rows W)) | n (g : Cfg) (rs : List W) (w : RecursiveRows.Wit W)
  | mv (g : Cfg) (rs : List W) (w : RecursiveRows.Wit W) (cs : List (Bool × W)) (q : W) (wrap : Bool) (x : Mx W) | r (kid : W) (w : RecursiveRows.Wit W) (s0 s1 : RecursiveRows.Slot W) (z : Rw W)
  | mc (w : RecursiveRows.Wit W) (cs : List (Sg W)) (frm : W) (close : Bool) | sig (key msg : W) | wrap (root : W)
def StReg.base : StReg W → List (RecursiveRows.Step W) | pay _ _ f _ => f.base | n g rs w | mv g rs w .. => [.n g rs w] | r kid w .. => [.n k1 [kid] w] | mc w .. => [.n k1 [] w] | _ => []
/-- the call that gives the root -/
def StReg.top : StReg W → Cs W
  | pay _ anc f _ => [(DomainTagNumber.it, [f.out o P, anc])] | n g _ w => [(DomainTagNumber.it, [w.t o g, w.x])] | mv _ _ w _ _ _ x => [(DomainTagNumber.it, [if x.one then x.v else w.out, w.x])] | r _ w _ s1 z => [(DomainTagNumber.it, [z.out o s1.v, w.x])]
  | mc w cs f c => [(DomainTagNumber.it, [if c then mcE o cs f else o.H 1066 [f, mcE o cs f], w.x])] | sig k x => [(1033, [k, x])] | wrap _ => []
def StReg.root : StReg W → W | wrap x => x | s => hc o ((s.top o P).headD (0, []))
def jn (w : RecursiveRows.Wit W) (cs : List (Bool × W)) := tree o false false cs.length (cs.map (·.2)) w.join
def StReg.own : StReg W → Cs W
  | pay _ _ f h => f.own o P a m pe ++ h.toList.map fun y => (35, y.1 :: pe y.2.1)
  | mv _ _ w cs q _ x => (tls, [x.p, x.v]) :: (1062, [(jn o w cs).1, q]) :: (jn o w cs).2 ++ cs.map fun y => (1062, [y.2, q])
  | r _ _ s0 s1 z => (1033, [z.r.1, z.msg]) :: (ups o s0.v s0.p).2 ++ (ups o s1.v s1.p).2 ++ z.calls o s1.v | mc _ cs f _ => (1066, [f, mcE o cs f]) :: mcC o cs f | _ => []
def StReg.calls (s : StReg W) : Cs W := s.top o P ++ s.own o P a m pe ++ s.base.flatMap (·.calls o)
def StReg.Ok (known : List W) : StReg W → Prop
  | pay x anc f h => f.Ok o P a d m K pe tc x anc ∧ match h with | none => x = zero o | some y => x = o.H 35 (y.1 :: pe y.2.1) ∧ Rd o P d m K y.1 y.2.1 y.2.2
  | n g rs w => rs ⊆ known ∧ w.ok o P g rs
  | mv g _ w cs q wr x => (∀ y ∈ cs, ∃ k ∈ w.kids, ∃ t ∈ known, k.ok o P g w t ∧ if y.1 then wr ∧ (k.val o g).1 = o.H 1062 [y.2, q] else y.2 = (k.val o g).1) ∧
      w.u = (if wr then o.H 1062 [(jn o w cs).1, q] else (jn o w cs).1) ∧ (∀ s ∈ w.slots, s.ok o g.lax g.depth w.u) ∧
      (Pops o (w.walk.take x.n) ((w.sv.getD 0 (zero o, false)).1, (w.B o).1, w.out) x.mid ∧ Pops o (w.walk.drop x.n) x.mid x.aft ∧ x.aft.2.2 = if w.e0 then x.aft.1 else if w.e1 then x.aft.2.1 else zero o) ∧
      (x.one → w.out = ls o x.p x.v)
  | r kid w s0 s1 z => kid ∈ known ∧ w.ok o P k1 [kid] ∧ s0.ok o true 5 (w.t o k1) ∧ s1.ok o true 5 (w.t o k1) ∧ z.Ok o (fun k x => known.contains (o.H 1033 [k, x])) a s0.v s1.v
  | mc w cs f c => (∀ y ∈ cs, ∃ k ∈ w.kids, ∃ t ∈ known, k.ok o P k1 w t ∧ y.t = k.t) ∧ mcK o cs f ∧ (c → f = zero o)
  | sig k x => sg k x | wrap x => x ∈ known
def Valid : List (StReg W) → Prop
  | [] => True | s :: l => s.Ok o P sg a d m K pe tc (l.map (·.root o P)) ∧ Valid l
/-- the word that a step offers as a preimage for the simulation trapdoor -/
def StReg.td : StReg W → List W | pay _ _ (.td z _) _ => [z] | _ => []
def StReg.rd : StReg W → List (Rows W) | pay _ _ f h => f.rd ++ h.toList.map (·.2.2) | _ => []
/-- t − n keys in the key tree k, at distinct places set in l, signed msg -/
def Prog (msg k : W) (t n l : U) : Prop := ∃ s : List (Kr W), (s.map (plc o)).Pairwise (· < ·) ∧ t.toNat = n.toNat + s.length ∧
  ∀ r ∈ s, (r.2.length = a ∧ (val o).climb 1061 (o.H 1060 [r.1]) r.2 = k ∧ krC o r ⊆ D ∧ sg r.1 msg) ∧ l.toNat.testBit (plc o r).toNat
def XX (c : Safe.Call W) : Prop := ∃ t n l msg k, okC o t 0 msg k ∈ D ∧ Prog o sg a D msg k t n l ∧
  (n = 0 ∧ c = (0, [hc o (okC o t 0 msg k)]) ∨ okC o n l msg k ∈ D ∧ c = (1063, [hc o (okC o t 0 msg k), hc o (okC o n l msg k)]))
variable {o P sg a d m K pe tc D}
theorem Pops.app : ∀ {l l' : List (Pop W)} {x y z}, Pops o l x y → Pops o l' y z → Pops o (l ++ l') x z
  | [], _, _, _, _, h, k => by cases h; exact k
  | _ :: _, _, _, _, _, h, k => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.app k⟩
theorem Pops.walk {e0 e1 : Bool} : ∀ {l : List (Pop W)} {x z}, Pops o l x z → (z.2.2 = if e0 then z.1 else if e1 then z.2.1 else zero o) → RecursiveRows.walk o true e0 e1 l x.1 x.2.1 x.2.2
  | [], _, _, h, k => by cases h; simpa [RecursiveRows.walk] using k
  | y :: _, _, _, ⟨a, b, c, h⟩, k => by
    have := h.walk k; simp only [RecursiveRows.walk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, true_or, true_and]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, this⟩
    · cases e : y.a; exact .inl rfl; exact .inr (a e)
    · cases e : y.b; exact .inl rfl; exact .inr (b e)
    · cases e : y.e; exact .inl rfl; exact .inr ⟨by rw [(c e).2]; cases y.b <;> rfl, (c e).1⟩
theorem chain_app : ∀ (l l' : List (W × Bool)) x, chain o x (l ++ l') = ((chain o (chain o x l).1 l').1, (chain o x l).2 ++ (chain o (chain o x l).1 l').2)
  | [], _, _ => rfl
  | _ :: l, _, _ => by simp only [cons_append, chain, chain_app l]
/-- a derived root typed 1033 names a signature -/
theorem sigReg (nc : NC o.H (zero o) D) {k x} (i : (1033, [k, x]) ∈ D) : ∀ {l : List (StReg W)}, Valid o P sg a d m K pe tc l → (∀ s ∈ l, s.calls o P a m pe ⊆ D) → o.H 1033 [k, x] ∈ l.map (·.root o P) → sg k x
  | s :: l, v, c, q => by
    have ih := sigReg nc i v.2 fun s i => c s (.tail _ i)
    refine (mem_cons.1 q).elim (fun e => ?_) ih
    have c := c s (.head _)
    cases s with
    | wrap y => exact ih (e ▸ v.1)
    | sig => cases (nc.args i (c (.head _)) e).2; exact v.1
    | _ => cases (nc.args i (c (.head _)) e).1
theorem climb_snoc (t x) (p : Path W Bool) (s) : (val o).climb t x (p ++ [s]) = o.H t (pr s ((val o).climb t x p)) ∧ climbC o t x (p ++ [s]) = climbC o t x p ++ [(t, pr s ((val o).climb t x p))] := by
  refine ⟨by simp only [Alg.climb, foldl_append]; rfl, ?_⟩
  obtain ⟨_ | _, _⟩ := s <;> simp [climbC, calls_append, ndC, AppendTrees.calls, AppendTrees.arg, pr, climb_val]
/-- a key in the key tree stands at the same place under the member root -/
theorem KT.find (nc : NC o.H (zero o) D) {k} : ∀ (t : KT W) (p : Path W Bool), t.full p.length → t.calls o ⊆ D → krC o (k, p) ⊆ D → (ChainCircuits.val o).climb 1061 (o.H 1060 [k]) p = t.kv o →
    t.on ∧ ∃ r q, q.map (·.1) = p.map (·.1) ∧ (ChainCircuits.val o).climb DomainTagNumber.kn (o.H DomainTagNumber.kl [k, r]) q = t.val o ∧ Safe.rowC o [⟨[k, r], [], [], q⟩] ⊆ D
  | leaf b k' r _, p, f, c, u, e => by
    cases length_eq_zero_iff.1 f; cases b
    · exact (nc.ne (u (.head _)) e).elim
    · cases (nc.args (u (.head _)) (c (.tail _ (.head _))) e).2
      exact ⟨rfl, r, [], rfl, rfl, cons_subset.2 ⟨c (.head _), nil_subset _⟩⟩
  | node l r _, p, ⟨n, f, fl, fr⟩, c, u, e => by
    obtain rfl | ⟨p, s, rfl⟩ := eq_nil_or_concat p; cases f
    simp only [concat_eq_append, length_append, length_singleton, Nat.add_right_cancel_iff, krC, climb_snoc, calls, cons_subset, append_subset] at *
    subst f
    have e := (nc.args u.2.2.1 c.2.1 e).2
    obtain ⟨_ | _, x⟩ := s <;> simp only [pr, Bool.false_eq_true, ite_false, ite_true, cons.injEq, and_true] at e
    · obtain ⟨i, y, q, a, b, g⟩ := find nc l p fl c.2.2.1 (cons_subset.2 ⟨u.1, u.2.1⟩) e.1
      refine ⟨by simp [on, i], y, q ++ [(false, r.val o)], by simp [a], by simp [climb_snoc, pr, b, val, i], ?_⟩
      simp only [Safe.rowC, flatMap_cons, flatMap_nil, append_nil, climb_snoc, cons_subset, append_subset, b] at g ⊢; exact ⟨g.1, g.2, c.1, nil_subset _⟩
    · obtain ⟨i, y, q, a, b, g⟩ := find nc r p fr c.2.2.2 (cons_subset.2 ⟨u.1, u.2.1⟩) e.2
      refine ⟨by simp [on, i], y, q ++ [(true, l.val o)], by simp [a], by simp [climb_snoc, pr, b, val, i], ?_⟩
      simp only [Safe.rowC, flatMap_cons, flatMap_nil, append_nil, climb_snoc, cons_subset, append_subset, b] at g ⊢; exact ⟨g.1, g.2, c.1, nil_subset _⟩
theorem ok_inj (nc : NC o.H (zero o) D) (nj : ChainCircuits.NumInj o) {n l x k n' l' x' k'} (u : okC o n l x k ∈ D) (v : okC o n' l' x' k' ∈ D) (e : hc o (okC o n l x k) = hc o (okC o n' l' x' k')) :
    n = n' ∧ l = l' ∧ x = x' ∧ k = k' := by
  have q := nc.inj _ u _ v e; simp only [okC, Prod.mk.injEq, cons.injEq, true_and, and_true] at q; exact ⟨(nj.pk q.1).1, (nj.pk q.1).2.1, q.2⟩
theorem mapAll {α γ δ} {f : α → δ} {g : γ → δ} {Q : γ → Prop} : ∀ s : List α, (∀ r ∈ s, ∃ u, g u = f r ∧ Q u) → ∃ t : List γ, t.map g = s.map f ∧ ∀ u ∈ t, Q u
  | [], _ => ⟨[], rfl, nofun⟩
  | r :: s, h => let ⟨u, a, b⟩ := h r (.head _); let ⟨t, c, e⟩ := mapAll s fun x q => h x (.tail _ q); ⟨u :: t, by rw [map_cons, map_cons, a, c], forall_mem_cons.2 ⟨b, e⟩⟩
/-- if q is met, avk's policy signed msg -/
theorem Aw.met (nc : NC o.H (zero o) D) (nj : ChainCircuits.NumInj o) {w : Aw W} {au msg y} (k : w.Ok o a au) (c : w.calls o a msg y ⊆ D) (h : XX o sg a D (0, [hc o (w.q o msg)])) : ∃ l, RecursiveSoundness.OkT o sg a 1 D 0 l msg au := by
  simp only [Aw.calls, cons_subset] at c
  obtain ⟨t, n, l, x, kk, i, ⟨s, s1, s2, s3⟩, ⟨rfl, e⟩ | ⟨_, e⟩⟩ := h <;> cases (Prod.mk.inj e).1
  obtain ⟨rfl, -, rfl, rfl⟩ := ok_inj nc nj c.2.2.1 i (cons.inj (Prod.mk.inj e).2).1
  obtain ⟨u, u1, u2⟩ := mapAll (f := plc o) (g := fun r : Rb W => r.place (val o)) (Q := fun r => r.shape = (2, 0, 0, a) ∧ (r.under (val o) w.kr).2.ok ∧ (sg (r.key (val o)) msg ∧ Safe.rowC o [r] ⊆ D) ∧ l.toNat.testBit (r.place (val o)).toNat) s fun r q => by
    obtain ⟨⟨p1, p2, p3, p4⟩, p5⟩ := s3 r q
    obtain ⟨j, z, p, b1, b2, b3⟩ := KT.find nc w.T r.2 (p1 ▸ k.2.2.1) c.2.2.2 p3 p2
    have e : Row.place (val o) ⟨[r.1, z], [], [], p⟩ = plc o r := congrArg (val o).bits b1
    exact ⟨⟨[r.1, z], [], [], p⟩, e, by have := congrArg length b1; simp at this; simp [Row.shape, this, p1], beq_iff_eq.2 (b2.trans (k.2.2.2 j)), ⟨p4, b3⟩, e ▸ p5⟩
  exact ⟨l, _, _, _, u, k.1, c.2.1, k.2.1, by have := congrArg length u1; simp at this; omega, u1 ▸ s1, u2⟩
theorem Rw.step {w : Rw W} {x u} (k : w.Ok o sg a x u) (c : krC o w.r ⊆ D) (h : Prog o sg a D w.msg w.K w.t w.n0.1 w.n0.2) : Prog o sg a D w.msg w.K w.t (w.n1 o).1 (w.n1 o).2 := by
  unfold n1; split; swap; exact h
  obtain ⟨s, s1, s2, s3⟩ := h; obtain ⟨e1, e2, e3, p, b, q⟩ := k.2.1 ‹_›
  obtain ⟨t, t1, t2, t3⟩ := RecursiveSoundness.ins (f := plc o) w.r s s1 fun x k z => by have := (s3 x k).2; rw [z, q] at this; cases this
  refine ⟨t, t1, ?_, fun x k => ?_⟩
  · rw [UInt64.toNat_sub_of_le _ _ p]; rw [UInt64.le_iff_toNat_le] at p; simp at p ⊢; omega
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.or_lt_two_pow w.n0.2.toNat_lt (Nat.pow_lt_pow_right (by decide) b)), Nat.testBit_or]
    obtain rfl | k := t3 x k
    · exact ⟨⟨e1, e2, c, e3⟩, by simp⟩
    · exact ⟨(s3 x k).1, by simp [(s3 x k).2]⟩
/-- V leaves are true without reads, and have their reads -/
theorem leafReg (nc : NC o.H (zero o) D) (pi : PeInj m pe) {x w} : ∀ {l : List (StReg W)}, Valid o P sg a d m K pe tc l → (∀ s ∈ l, s.calls o P a m pe ⊆ D) → .v x w ∈ l.flatMap (·.base) →
    (R o P (hout P d m) box (.v x) (.v [] w)).isSome ∧ ∃ y ∈ l.flatMap (·.rd), Rd o P d m K w.hr (w.hist.take m) y
  | s :: l, k, c, q => (mem_append.1 q).elim (fun q => by
      have c : s.own o P a m pe ⊆ D := fun _ z => c s (.head _) (mem_append_left _ (mem_append_right _ z))
      obtain ⟨x0, anc, f, h⟩ | _ | _ | _ | _ | _ | _ := s <;> simp only [StReg.base, mem_singleton, reduceCtorEq, not_mem_nil] at q
      obtain ⟨t, v, i, j⟩ : ∃ t, VOk o P d m K pe x0 anc x w t ∧ ptC m pe w ∈ D ∧ f.rd = t.toList := by
        cases f <;> simp [Leaf.base] at q <;> obtain ⟨rfl, rfl⟩ := q
        exacts [⟨_, k.1.1, c (.head _), rfl⟩, ⟨_, k.1.1.1, c (.head _), rfl⟩]
      refine ⟨v.2.1, ?_⟩
      cases t with
      | some y => exact ⟨y, mem_append_left _ (mem_append_left _ (j ▸ .head _)), v.2.2⟩
      | none => cases h with
        | none => exact (nc.nz _ i (v.2.2.symm.trans k.1.2)).elim
        | some y =>
          have e := cons.inj (nc.args i (c (mem_append_right _ (.head _))) (v.2.2.symm.trans k.1.2.1)).2
          exact ⟨_, mem_append_left _ (mem_append_right _ (.head _)), e.1 ▸ pi _ _ (by rw [map_take, hist_shape v.2.1, take_left' (by simp)]) k.1.2.2.1 e.2 ▸ k.1.2.2⟩)
    fun q => (leafReg nc pi k.2 (fun s i => c s (.tail _ i)) q).imp_right (·.imp fun _ h => ⟨mem_append_right _ h.1, h.2⟩)
section
variable {us r} (c : RecursiveRows.Cx o P (hout P d m) box us D) (hd : a < 64) (nj : ChainCircuits.NumInj o) (hr : 2 ^ a ≤ r ∧ r < 2 ^ 64)
local notation "SG" => Signed o P (hout P d m) sg a 1 D r
local notation "E" => TruthClauses.El o P us D SG (XX o sg a D)
include c
theorem uncond {b t y q} (h : E b t) (i : (1062, [y, q]) ∈ D) (e : t = o.H 1062 [y, q]) (k : XX o sg a D (0, [q])) : E b y := by
  obtain ⟨_, _, _, -, -, -, e⟩ | ⟨_, _, -, -, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨-, ⟨e, -⟩ | ⟨_, _, e, z⟩ | ⟨_, _, e, -⟩⟩ := h.read c i e <;> cases e
  exact z k
/-- mc's run is a chain over true words -/
theorem mc_el {b} : ∀ (cs : List (Sg W)) x, mcC o cs x ⊆ D → mcK o cs x → (∀ y ∈ cs, E b y.t) → ∃ l, (chain o x l).1 = mcE o cs x ∧ (chain o x l).2 ⊆ D ∧ ∀ y ∈ l, E b y.1
  | [], _, _, _, _ => ⟨[], rfl, nil_subset _, nofun⟩
  | ⟨on, seg, en, t⟩ :: cs, x, s, k, h => by
    obtain ⟨s0, s⟩ := cons_subset.1 s; obtain ⟨h0, h⟩ := forall_mem_cons.1 h
    obtain ⟨l, e, p, q⟩ := mc_el cs _ s k.2 h
    cases on; exact ⟨l, e, p, q⟩
    cases seg
    · exact ⟨(t, true) :: l, e, cons_subset.2 ⟨s0, p⟩, forall_mem_cons.2 ⟨h0, q⟩⟩
    · obtain ⟨_, _, _, -, -, -, z⟩ | ⟨_, _, -, -, z⟩ | ⟨_ | _, _, _, -, -, z⟩ | ⟨-, ⟨z, -⟩ | ⟨_, _, z, -⟩ | ⟨_, u, z, i, j⟩⟩ := h0.read c (k := 1066) (ws := [x, en]) s0 (k.1 rfl) <;> cases z
      exact ⟨u ++ l, by rw [chain_app]; exact e, by rw [chain_app]; exact append_subset.2 ⟨i, p⟩, forall_mem_append.2 ⟨j, q⟩⟩
include hd nj hr
theorem truthReg : ∀ l : List (StReg W), (∀ z ∈ l.flatMap (·.td), ¬ Td o tc z) → (∀ s ∈ l, s.base ⊆ us ∧ s.calls o P a m pe ⊆ D) → Valid o P sg a d m K pe tc l → ∀ z ∈ l.map (·.root o P), TruthClauses.Tru o P us D SG (XX o sg a D) z
  | [], _, _, _ => nofun
  | s :: l, nt, q, ⟨k, k'⟩ => by
    have ⟨⟨b, q⟩, q'⟩ := forall_mem_cons.1 q
    have ih := truthReg l (fun z i => nt z (mem_append_right _ i)) q' k'
    have q0 : s.top o P ⊆ D := fun _ z => q (mem_append_left _ (mem_append_left _ z))
    have q : s.own o P a m pe ⊆ D := fun _ z => q (mem_append_left _ (mem_append_right _ z))
    refine forall_mem_cons.2 ⟨?_, ih⟩
    cases s with
    | wrap x => exact ih x k
    | sig => exact .inl (.inr ⟨_, q0 (.head _), rfl⟩)
    | mc w cs f cl =>
      have s := c.sub _ (b (.head _))
      simp only [RecursiveRows.Step.calls, RecursiveRows.Wit.calls, StReg.own, cons_append, cons_subset, append_subset] at s q
      obtain ⟨u, e, i, j⟩ := mc_el c (b := w.x) cs f q.2 k.2.1 fun y n => by
        obtain ⟨u, i, t, p, e, f⟩ := k.1 y n
        rw [f]; exact TruthClauses.kid_el c (b (.head _)) i (fun _ y => s.2.2.1.1.1.1.1 (mem_flatMap.2 ⟨_, i, y⟩)) e (ih t p)
      refine .inr ⟨_, _, rfl, q0 (.head _), ?_⟩
      rw [← e] at q ⊢; split
      · exact TruthClauses.chain_el _ _ i (k.2.2 ‹_› ▸ .z) j
      · exact .sg q.1 i j
    | n g rs w => exact .inr ⟨_, _, rfl, q0 (.head _), TruthClauses.node_el c (b (.head _)) k.2 fun r n => ih r (k.1 n)⟩
    | pay x anc f h =>
      have q := (append_subset.1 q).1; have k := k.1
      have hs : ∀ {y t A u}, .s y t ∈ us → (R o P (hout P d m) box (.s y) (.s t)).isSome ∧ Aw.Ok o a A t.au → A.calls o a (t.msg (val o) P y) u ⊆ D → XX o sg a D (0, [hc o (A.q o (t.msg (val o) P y))]) → E anc (itemS (val o) y) :=
        fun {y t A u} n k p z => by
          obtain ⟨_, z⟩ := Aw.met c.nc nj k.2 p z
          obtain ⟨_, i, j⟩ := RecursiveSoundness.okt_signed (g := ⟨false, false, false, false, 0, 0, 0, x, x, x, _, _, x, x, []⟩) hd z k.1 rfl rfl
          exact .s n (j r (Nat.le_trans i hr.1) hr.2)
      refine .inr ⟨_, _, rfl, q0 (.head _), ?_⟩
      cases f with
      | v x u t => exact .v (b (.head _)) (nil_subset _) (congrArg some k.1.symm)
      | vs x u t y v A => exact .cd (q (.tail _ (.tail _ (.head _)))) fun z => .sn false (.v (b (.head _)) (nil_subset _) (congrArg some k.1.1.symm)) (hs (b (.tail _ (.head _))) k.2 (fun _ z => q (.tail _ (.tail _ z))) z) (q (.tail _ (.head _)))
      | s y v A => exact .cd (q (.head _)) (hs (b (.head _)) k q)
      | td => exact (nt _ (.head _) k).elim
    | mv g rs w cs z wrap x =>
      have s := c.sub _ (b (.head _))
      simp only [RecursiveRows.Step.calls, RecursiveRows.Wit.calls, StReg.own, cons_append, cons_subset, append_subset] at s q
      obtain ⟨-, -, ⟨⟨⟨⟨s1, -⟩, s3⟩, s4⟩, -⟩, s6⟩ := s; obtain ⟨k1, k2, k3, k4, k5⟩ := k; obtain ⟨q1, q⟩ := q
      have j : (wrap → XX o sg a D (0, [z])) → E w.x (jn o w cs).1 := fun h => TruthClauses.tree_el _ _ _ q.2.1 (forall_mem_map.2 fun y n => by
        obtain ⟨u, i, t, p, e, f⟩ := k1 y n
        have v := TruthClauses.kid_el c (b (.head _)) i (fun _ y => s1 (mem_flatMap.2 ⟨_, i, y⟩)) e (ih t p)
        split at f; exact uncond c v (q.2.2 (mem_map_of_mem n)) f.2 (h f.1); exact f ▸ v)
      have u : E w.x w.u := by rw [k2]; split; exact .cd q.1 fun h => j fun _ => h; exact j fun h => absurd h ‹_›
      have sv : ∀ y ∈ w.sv, E w.x y.1 := forall_mem_map.2 fun q n => TruthClauses.slot_el c (k3 q n) (fun _ y => s3 (mem_flatMap.2 ⟨_, n, y⟩)) u
      have y : E w.x w.out := TruthClauses.walk_el c _ _ _ _ s6 ((take_append_drop x.n w.walk ▸ k4.1.app k4.2.1).walk k4.2.2) (TruthClauses.getD_el sv .z) (TruthClauses.chain_el _ _ s4 (TruthClauses.E_ite (TruthClauses.getD_el sv .z) .z) fun y n => sv y (mem_of_mem_drop n))
      refine .inr ⟨_, _, rfl, q0 (.head _), ?_⟩
      split; exact (TruthClauses.El.open c true q1 (k5 ‹_› ▸ y : E w.x (ls o x.p x.v))).2; exact y
    | r kid w s0 s1 z =>
      obtain ⟨k0, k1, k3, k4, k⟩ := k
      simp only [StReg.own, Rw.calls, append_subset, cons_subset] at q; obtain ⟨⟨⟨p0, q3⟩, q4⟩, ⟨p1, p2, p3, p4, p5, p6, p7, -⟩, q⟩ := q
      have k : z.Ok o sg a s0.v s1.v := ⟨k.1, fun e => let y := k.2.1 e; ⟨y.1, y.2.1, sigReg c.nc p0 k' (fun s i => (q' s i).2) (contains_iff_mem.1 y.2.2.1), y.2.2.2⟩, k.2.2⟩
      have h : E w.x _ := TruthClauses.node_el c (b (.head _)) k1 (forall_mem_singleton.2 (ih _ k0))
      have h0 := TruthClauses.slot_el c k3 q3 h; have h1 := TruthClauses.slot_el c k4 q4 h
      have g := Rw.step k q (by
        unfold Rw.n0; split
        · obtain ⟨_, _, _, -, -, -, e⟩ | ⟨_, _, -, -, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨-, ⟨-, t, n, l, x, y, i, g, ⟨_, e⟩ | ⟨j, e⟩⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩⟩ := h0.read c p4 (k.1 ‹_›) <;> cases (Prod.mk.inj e).1
          have e := cons.inj (Prod.mk.inj e).2
          obtain ⟨rfl, -, rfl, rfl⟩ := ok_inj c.nc nj p1 i e.1; obtain ⟨rfl, rfl, -⟩ := ok_inj c.nc nj p2 j (cons.inj e.2).1; exact g
        · exact ⟨[], .nil, rfl, nofun⟩)
      refine .inr ⟨_, _, rfl, q0 (.head _), ?_⟩
      unfold Rw.out; split
      · have := k.2.2 ‹_›; exact uncond c h1 p6 this.2 ⟨_, _, _, _, _, p1, g, .inl ⟨this.1, rfl⟩⟩
      · exact TruthClauses.E_ite (.sn false (.k p5 rfl ⟨_, _, _, _, _, p1, g, .inr ⟨p3, rfl⟩⟩) h1 p7) h1
end
variable (o P sg a d m K) in
/-- a witness of the byte-level relation, taken from the derivation -/
def Got (r : Nat) (D : Cs W) (l : List (StReg W)) : Fact W → Prop
  | .v x => ∃ b w ls y, .v { x with anc := b } w ∈ l.flatMap (·.base) ∧ ls ⊆ lifts (l.flatMap (·.base)) ∧ y ∈ l.flatMap (·.rd) ∧
      R o P (h2 P false true d m K) (quorum r a) (.v x) (.v ls { w with hist := w.hist ++ pad o d m K y }) = some []
  | .s y => ∃ w, .s y w ∈ l.flatMap (·.base) ∧ Signed o P (h2 P false true d m K) sg a 1 D r y w
  | .d .. => True
/-- D holds the checker's calls and those of all steps, and no step offers a preimage of the simulation trapdoor's constant; every bundle below a derived root has the byte-level V and S for each cell. -/
theorem soundReg (hP : P.Ok) (hd : a < 64) (nj : ChainCircuits.NumInj o) {r} (hr : 2 ^ a ≤ r ∧ r < 2 ^ 64) (pi : PeInj m pe) {D l t anc} (nt : ∀ z ∈ List.flatMap StReg.td l, ¬ Td o tc z) (nc : NC o.H (zero o) D) (k : Valid o P sg a d m K pe tc l)
    (q : ∀ s ∈ l, s.calls o P a m pe ⊆ D) (s : (DomainTagNumber.it, [t, anc]) ∈ D) (e : o.H DomainTagNumber.it [t, anc] ∈ l.map (·.root o P)) (y : Body W)
    (u : (unit2 o (fun _ => none) (y.facts o P anc)).2 ⊆ D) (b : Below o D (unit2 o (fun _ => none) (y.facts o P anc)).1 t) : ∀ z ∈ y.facts o P anc, Got o P sg a d m K r D l z := by
  have c : RecursiveRows.Cx o P (hout P d m) box _ D := ⟨hP.on, nc, fun _ m _ z => let ⟨u, i, j⟩ := mem_flatMap.1 m; q u i (mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)), fun i => (leafReg nc pi k q i).1⟩
  have g := truthReg c hd nj hr l nt (fun u i => ⟨fun _ j => mem_flatMap.2 ⟨u, i, j⟩, q u i⟩) k
  intro z mz
  have h := TruthClauses.held c nj hP.C.2 u ((TruthClauses.Tru.read c s (g _ e)).down c b) z mz
  cases z with
  | v x => obtain ⟨b, w, ls, i, j, -, h⟩ := h; obtain ⟨y, p, q⟩ := (leafReg nc pi k q i).2; exact ⟨b, w, ls, y, i, j, p, join hP h q⟩
  | s y => exact h.resolve_right nofun
  | d => trivial
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.soundReg
