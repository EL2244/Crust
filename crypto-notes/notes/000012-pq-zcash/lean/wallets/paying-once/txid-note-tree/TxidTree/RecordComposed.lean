import TxidTree.WindowRecordTyped
import TxidTree.RecordByProduct
/-! The record claim composed: from the PUBLIC claim (f, T_f, the previous record, c) and facts with merge rules, as batches give them. tl: the chain's tag; M: counts are mod M.
    any deletes the leftmost bit, off deletes the test of the record's fields. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) (D : List (Call W)) (tl M : Nat)
/-- the chain from L over words, newest first -/
inductive Ch (L : W) : List W → W → Prop
  | nil : Ch L [] L
  | cons {r x g} : Ch L r x → (tl, [g, x]) ∈ D → Ch L (g :: r) (o.H tl [g, x])
inductive Kd | ep (d : Nat) | bl (d : Nat) (left : Bool) | wb | wt
inductive OpenF (any : Bool) (f : U) (dB : Nat) : Kd → W → W → W → Nat → Prop
  | zero {κ L} : OpenF any f dB κ (zero o) L L 0
  | quad {q L L'} : (DomainTagNumber.wc, q) ∈ D → Ch o D tl L (q.filter (· ≠ ChainCircuits.zero o)).reverse L' → OpenF any f dB .wt (o.H DomainTagNumber.wc q) L L' (q.filter (· ≠ ChainCircuits.zero o)).length
  | wtN {a b L L1 L2 i j} : (DomainTagNumber.wt, [a, b]) ∈ D → OpenF any f dB .wt a L L1 i → OpenF any f dB .wt b L1 L2 j → OpenF any f dB .wt (o.H DomainTagNumber.wt [a, b]) L L2 ((i + j) % M)
  | wtx {e fee chg sd m t0 t1 L L' k} : (DomainTagNumber.wtx, [(val o).n2 e fee, chg, sd, m, t0, t1]) ∈ D → OpenF any f dB .wt (if e = f then t0 else t1) L L' k →
      OpenF any f dB .wb (o.H DomainTagNumber.wtx [(val o).n2 e fee, chg, sd, m, t0, t1]) L L' k
  | wbN {a b L L1 L2 i j} : (DomainTagNumber.wb, [a, b]) ∈ D → OpenF any f dB .wb a L L1 i → OpenF any f dB .wb b L1 L2 j → OpenF any f dB .wb (o.H DomainTagNumber.wb [a, b]) L L2 ((i + j) % M)
  | mem {x k L L' i} : OpenF any f dB .wb x L L' i → OpenF any f dB (.bl 0 k) x L L' i
  | skip {x k L} : (k || any) = true → OpenF any f dB (.bl 0 k) x L L 0
  | blN {d k a b L L1 L2 i j} : (DomainTagNumber.nd, [a, b]) ∈ D → OpenF any f dB (.bl d k) a L L1 i → OpenF any f dB (.bl d false) b L1 L2 j → OpenF any f dB (.bl (d+1) k) (o.H DomainTagNumber.nd [a, b]) L L2 ((i + j) % M)
  | blk {x L L' i} : OpenF any f dB (.bl dB true) x L L' i → OpenF any f dB (.ep 0) x L L' i
  | epN {d a b L L1 L2 i j} : (DomainTagNumber.nd, [a, b]) ∈ D → OpenF any f dB (.ep d) a L L1 i → OpenF any f dB (.ep d) b L1 L2 j → OpenF any f dB (.ep (d+1)) (o.H DomainTagNumber.nd [a, b]) L L2 ((i + j) % M)
/-- Q: the base row's dials (the two gap tests may be off) -/
inductive HereF (Q : Par) (cv : Bool) (d : Nat) (c : W) : W → W → Prop
  | nil {L} : HereF Q cv d c L L
  | read {r : Row W U Bool} {g L} : Q.ok (rowQuad (val o) Q cv d c r) = true → r.b (val o) 0 = true → g ∈ r.q (val o) 0 →
      (DomainTagNumber.record, r.w (val o) 0 :: (val o).pk (r.n (val o) 1) (r.n (val o) 0) (r.n (val o) 2) 0 :: r.q (val o) (d+1)) ∈ D →
      (∀ l ≤ d, (if l = 0 then DomainTagNumber.leaf else DomainTagNumber.quad, r.q (val o) l) ∈ D) → (tl, [g, L]) ∈ D → HereF Q cv d c L (o.H tl [g, L])
  | seq {L L1 L2} : HereF Q cv d c L L1 → HereF Q cv d c L1 L2 → HereF Q cv d c L L2
/-- level, node; first, last, count -/
inductive UpF : Nat → W → W → W → Nat → Prop
  | nil {l} : UpF l (zero o) (one o) (one o) 0
  | leaf {a b c d} : (DomainTagNumber.leaf, [a, b, c, d]) ∈ D → o.lt b a = false → o.lt c b = false → o.lt d c = false → a ≠ one o → UpF 0 (o.H DomainTagNumber.leaf [a, b, c, d]) a d (cnt o [b, c, d])
  | quad {l w x y z a b c d e i j k m} : (DomainTagNumber.quad, [w, x, y, z]) ∈ D → UpF l w a b i → UpF l x b c j → UpF l y c d k → UpF l z d e m → a ≠ one o →
      UpF (l+1) (o.H DomainTagNumber.quad [w, x, y, z]) a e ((i + j + k + m) % M)
def Top (off : Bool) (f : U) (cp c : W) (n : Nat) : Prop := ∃ l w x y z b c' d i j k m f' lo fmt, UpF o D M l w (zero o) b i ∧ UpF o D M l x b c' j ∧ UpF o D M l y c' d k ∧ UpF o D M l z d (one o) m ∧
  (i + j + k + m) % M = n % M ∧ 3 * 4^(l+1) ≤ M ∧ (l = 0 ∨ x ≠ zero o) ∧ (DomainTagNumber.record, cp :: (val o).pk f' lo fmt 0 :: [w, x, y, z]) ∈ D ∧ c = linkQuad (val o) cp f' lo [w, x, y, z] fmt ∧
  (off = true ∨ f' = f ∧ lo = f ∧ fmt = 0)
/-- the evidence that a node takes -/
def Claim (any off : Bool) (Q : Par) (cv : Bool) (d dB lgE : Nat) (f : U) (x cp c : W) : Prop :=
  ∃ L k, OpenF o D tl M any f dB (.ep lgE) x (zero o) L k ∧ HereF o D tl Q cv d c (zero o) L ∧ Top o D M off f cp c k
def Sem (any : Bool) (f : U) (dB : Nat) : Kd → W → List W → Prop
  | .wt => Op o D DomainTagNumber.wt (LfP o D) | .wb => Op o D DomainTagNumber.wb (LfW o D f) | .bl d k => OpD o D any (Op o D DomainTagNumber.wb (LfW o D f)) d k | .ep d => CovB o D any f dB d
variable {o D tl M}
theorem Ch.app {L x y a b} (p : Ch o D tl L a x) (q : Ch o D tl x b y) : Ch o D tl L (b ++ a) y := by
  induction q with
  | nil => exact p
  | cons _ m ih => exact .cons ih m
theorem Ch.inv {L a x} (p : Ch o D tl L a x) : (a = [] ∧ x = L) ∨ ∃ g r y, a = g :: r ∧ Ch o D tl L r y ∧ (tl, [g, y]) ∈ D ∧ x = o.H tl [g, y] := by
  cases p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons p m => exact .inr ⟨_, _, _, rfl, p, m, rfl⟩
theorem Ch.inj (nc : NC o.H (zero o) D) {a x} (p : Ch o D tl (zero o) a x) : ∀ {b}, Ch o D tl (zero o) b x → a = b := by
  induction p with
  | nil => intro b q; rcases q.inv with e | ⟨_, _, _, _, _, m, e⟩; exact e.1.symm; exact (nc.ne m e.symm).elim
  | cons _ m ih =>
    intro b q; rcases q.inv with e | ⟨_, _, _, rfl, q, m', e⟩; exact (nc.ne m e.2).elim
    have := (nc.args m m' e).2; simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this; rw [ih q]
theorem two {L L1 L2} {p q : List W} {i j} (a : Ch o D tl L p.reverse L1 ∧ p.length % M = i % M) (b : Ch o D tl L1 q.reverse L2 ∧ q.length % M = j % M) :
    Ch o D tl L (p ++ q).reverse L2 ∧ (p ++ q).length % M = (i + j) % M % M :=
  ⟨by rw [List.reverse_append]; exact a.1.app b.1, by rw [List.length_append, Nat.mod_mod, Nat.add_mod, a.2, b.2, ← Nat.add_mod]⟩
theorem open_sound {any f dB κ x L L' k} (h : OpenF o D tl M any f dB κ x L L' k) : ∃ l, Sem o D any f dB κ x l ∧ Ch o D tl L l.reverse L' ∧ l.length % M = k % M := by
  induction h with
  | @zero κ => exact ⟨[], by cases κ <;> exact .zero, .nil, rfl⟩
  | quad m c => exact ⟨_, .leaf ⟨_, m, rfl, rfl⟩, c, rfl⟩
  | wtN m _ _ p q => obtain ⟨_, a, p⟩ := p; obtain ⟨_, b, q⟩ := q; exact ⟨_, .node m a b, two p q⟩
  | wtx m _ p => obtain ⟨_, a, p⟩ := p; exact ⟨_, .leaf ⟨_, _, _, _, _, _, _, m, rfl, a⟩, p⟩
  | wbN m _ _ p q => obtain ⟨_, a, p⟩ := p; obtain ⟨_, b, q⟩ := q; exact ⟨_, .node m a b, two p q⟩
  | mem _ p => obtain ⟨_, a, p⟩ := p; exact ⟨_, .leaf a, p⟩
  | skip e => exact ⟨[], .skip e, .nil, rfl⟩
  | blN m _ _ p q => obtain ⟨_, a, p⟩ := p; obtain ⟨_, b, q⟩ := q; exact ⟨_, .node m a b, two p q⟩
  | blk _ p => obtain ⟨_, a, p⟩ := p; exact ⟨_, .leaf a, p⟩
  | epN m _ _ p q => obtain ⟨_, a, p⟩ := p; obtain ⟨_, b, q⟩ := q; exact ⟨_, .node m a b, two p q⟩
theorem here_sound {Q : Par} {cv d c L L'} (o0 : Q.off .gapAt = false) (o1 : Q.off .gapIn = false) (o2 : Q.off (.slot 10) = false) (h : HereF o D tl Q cv d c L L') :
    ∃ l, Ch o D tl L l L' ∧ ∀ g ∈ l, ∃ pv w Z, (DomainTagNumber.record, pv :: w :: Z) ∈ D ∧ c = o.H DomainTagNumber.record (pv :: w :: Z) ∧ ∃ z ∈ Z, Rd o D g z := by
  induction h with
  | nil => exact ⟨[], .nil, nofun⟩
  | read k lv m a cs t =>
    refine ⟨[_], .cons .nil t, fun g e => ?_⟩
    cases List.mem_singleton.1 e
    refine ⟨_, _, _, a, ?_, rowQuad_Rd o1 o2 k lv m cs⟩
    simp only [Par.ok, rowQuad, List.cons_append, List.all_cons, o0, Bool.false_or, Bool.and_eq_true, Chk.ok, lv] at k
    simpa [linkQuad, val] using k.1
  | seq _ _ p q => obtain ⟨a, p, u⟩ := p; obtain ⟨b, q, v⟩ := q; exact ⟨_, p.app q, fun g m => (List.mem_append.1 m).elim (v g) (u g)⟩
theorem up4 {l s t u v a b c d e i j k m} (p : up o no l s = some (a, b, i)) (q : up o no l t = some (b, c, j)) (r : up o no l u = some (c, d, k)) (w : up o no l v = some (d, e, m))
    (n : a ≠ one o) : up o no (l+1) (.quad s t u v) = some (a, e, i + j + k + m) := by simp [up, join, p, q, r, w, n]
theorem mod4 {i j k m i' j' k' m' : Nat} (a : i % M = i' % M) (b : j % M = j' % M) (c : k % M = k' % M) (d : m % M = m' % M) : (i + j + k + m) % M = (i' + j' + k' + m') % M := by
  rw [Nat.add_mod, Nat.add_mod (i + j), Nat.add_mod i, a, b, c, d, ← Nat.add_mod i', ← Nat.add_mod (i' + j'), ← Nat.add_mod (i' + j' + k')]
theorem up_sound {l N a b s} (h : UpF o D M l N a b s) : ∃ (t : Tq W) (s' : Nat), t.word o = N ∧ t.calls o ⊆ D ∧ up o no l t = some (a, b, s') ∧ s' % M = s % M := by
  induction h with
  | @nil l => exact ⟨.nil, 0, rfl, nofun, by cases l <;> rfl, rfl⟩
  | leaf m p q r n => exact ⟨.leaf _ _ _ _, _, rfl, by simpa [Tq.calls] using m, by simp [up, p, q, r, n], rfl⟩
  | quad m _ _ _ _ n p q r w =>
    obtain ⟨s, _, rfl, p1, p2, p3⟩ := p; obtain ⟨t, _, rfl, q1, q2, q3⟩ := q; obtain ⟨u, _, rfl, r1, r2, r3⟩ := r; obtain ⟨v, _, rfl, w1, w2, w3⟩ := w
    exact ⟨.quad s t u v, _, rfl, by simp [Tq.calls, m, p1, q1, r1, w1], up4 p2 q2 r2 w2 n, by rw [Nat.mod_mod]; exact mod4 p3 q3 r3 w3⟩
theorem rec_rd (od : Gap.Ord o.lt) (nc : NC o.H (zero o) D) {l s t u v k} {F : List W} (fm : F.length < M) (nd : F.Nodup) (nz : zero o ∉ F) (n1 : one o ∉ F)
    (c : ((s.calls o ⊆ D ∧ t.calls o ⊆ D) ∧ u.calls o ⊆ D) ∧ v.calls o ⊆ D) (h : up o no (l+1) (.quad s t u v) = some (zero o, one o, k)) (hk : k % M = F.length % M) (hm : 3 * 4^(l+1) ≤ M)
    (h6 : l = 0 ∨ t.word o ≠ zero o) (rd : ∀ g ∈ F, ∃ y ∈ [s.word o, t.word o, u.word o, v.word o], Rd o D g y) : [s.word o, t.word o, u.word o, v.word o] = topQuad o (sortW o F) := by
  obtain ⟨G, len⟩ := good od h
  have sub : F ⊆ (ws o (l+1) (.quad s t u v)).filter (· ≠ one o) := fun g m => by
    obtain ⟨y, my, r⟩ := rd g m
    have := kids_mem od (g := g) (Q := Rd o D g) h my r fun y m a b k p q => rd_mem od nc (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> simp [c]) p q
    rcases List.mem_cons.1 this with rfl | this; exact (nz m).elim
    exact List.mem_filter.2 ⟨this, by simpa using fun e : g = one o => n1 (e ▸ m)⟩
  have lt : cnt o (ws o (l+1) (.quad s t u v)) < 3 * 4^(l+1) := len ▸ List.length_filter_lt_length_iff_exists.2 ⟨_, G.m, by simp⟩
  rw [Nat.mod_eq_of_lt fm, Nat.mod_eq_of_lt (by have := G.k; omega)] at hk
  exact rec_perm od n1 h h6 ((List.subperm_of_subset nd sub).perm_of_length_le (Nat.le_of_eq (G.k.symm.trans hk)))
/-- The record claim, composed. ep: the node's blocks of epoch f, on the whole run (so the epoch is closed); the previous record is the node's own record. -/
theorem claim_sound {P Q : Par} {f : U} (hP : P.Ok) (od : Gap.Ord o.lt) (hn : NumInj o) (nc : NC o.H (zero o) D) (z1 : zero o ≠ one o) {R vs w} (r : Run o P (hGap P false R) vs w)
    {bs : List (List (Mem W))} (v : vs.map View.pairs = bs.map pairsOf) (m : 2 ^ P.dF ≤ M) (n1 : one o ∉ setOf P false vs f.toNat) {dB cv d c}
    (o0 : Q.off .gapAt = false) (o1 : Q.off .gapIn = false) (o2 : Q.off (.slot 10) = false) : let ep := (bs.drop (f.toNat * 2^P.lgE)).take (2^P.lgE)
    nodeCalls o P dB P.lgE ep ⊆ D → (∀ b ∈ ep, Wf o dB b) → Claim o D tl M false false Q cv d dB P.lgE f (rtB o P dB P.lgE ep) (chQuad o false (setOf P false vs) f.toNat) c →
    c = chQuad o false (setOf P false vs) (f.toNat + 1) := by
  intro ep N wf ⟨L, k, a, b, l, w, x, y, z, _, _, _, _, _, _, _, f', lo, fmt, u1, u2, u3, u4, hk, hm, h6, mc, ec, fl⟩
  obtain ⟨rfl, rfl, rfl⟩ := fl.resolve_left nofun
  have i := run_inv o false hP r; have pm := set_filed (f := lo) hP i v
  obtain ⟨F, cov, c1, kF⟩ := open_sound a
  obtain rfl := covB_exact (P := P) nc (fun _ _ _ _ e => (hn.pk e).1) (List.length_take_le ..) N wf cov
  obtain ⟨F', c2, rd⟩ := here_sound o0 o1 o2 b
  obtain rfl := c1.inj nc c2
  obtain ⟨s, _, rfl, p1, p2, p3⟩ := up_sound u1; obtain ⟨t, _, rfl, q1, q2, q3⟩ := up_sound u2; obtain ⟨u, _, rfl, r1, r2, r3⟩ := up_sound u3; obtain ⟨v', _, rfl, w1, w2, w3⟩ := up_sound u4
  have e := rec_rd (M := M) od nc (F := filedB lo ep) (pm.length_eq ▸ Nat.lt_of_lt_of_le (set_lt o false hP i _) m) (pm.nodup_iff.1 (set_nodup i _)) (fun m => ?_) (fun m => n1 (pm.mem_iff.2 m))
    ⟨⟨⟨p1, q1⟩, r1⟩, w1⟩ (up4 p2 q2 r2 w2 z1) (((mod4 p3 q3 r3 w3).trans hk).trans kF.symm) hm h6 fun g m => ?_
  · rw [ec, ← rec_link (files := setOf P false vs) (w := lo.toNat) (e.trans (by rw [sortW_eq o od, sortW_eq o od, Gap.sort_perm od pm])), UInt64.ofNat_toNat]; rfl
  · obtain ⟨a, ma, k⟩ := List.mem_flatMap.1 m; obtain ⟨y, my, k⟩ := List.mem_flatMap.1 k; obtain ⟨b, mb, k⟩ := List.mem_flatMap.1 k; obtain ⟨g, mg, k⟩ := List.mem_map.1 k
    have := (wf a ma).2.2 y my b mb g mg; split at k; exact this.1 k; exact this.2 k
  · obtain ⟨pv, w', Z, m1, e1, h⟩ := rd g (List.mem_reverse.2 m)
    have := (nc.args m1 mc (e1.symm.trans ec)).2; simp only [List.cons.injEq] at this
    exact this.2.2 ▸ h
/-! Completeness of the facts: an opening, reads and a passing tree can be cut into facts. -/
theorem Ch.split {L y a} : ∀ {b}, Ch o D tl L (b ++ a) y → ∃ x, Ch o D tl L a x ∧ Ch o D tl x b y := by
  intro b; induction b generalizing y with
  | nil => exact fun h => ⟨_, h, .nil⟩
  | cons g b ih =>
    intro h; rcases h.inv with e | ⟨_, _, _, e, q, m, rfl⟩; cases e.1
    cases e; obtain ⟨x, p, q⟩ := ih q; exact ⟨x, p, .cons q m⟩
theorem ch_dig : ∀ {l : List W}, digCalls o tl l ⊆ D → Ch o D tl (zero o) l (dig o tl l)
  | [], _ => .nil
  | _ :: _, h => .cons (ch_dig fun _ m => h (.tail _ m)) (h (.head _))
variable (o D tl M) in
def Live (G : W → W → W → Nat → Prop) (x : W) (l : List W) : Prop := ∀ L L', Ch o D tl L l.reverse L' → ∃ k, G x L L' k ∧ k % M = l.length % M
theorem Live.nil {G : W → W → W → Nat → Prop} {x} (h : ∀ L, G x L L 0) : Live o D tl M G x [] := fun L L' c => by
  rcases c.inv with e | ⟨_, _, _, e, _⟩; exact ⟨0, e.2 ▸ h L, rfl⟩; cases e
theorem Live.two {G G1 G2 : W → W → W → Nat → Prop} {a b x p q} (u : Live o D tl M G1 a p) (v : Live o D tl M G2 b q)
    (h : ∀ L L1 L2 i j, G1 a L L1 i → G2 b L1 L2 j → G x L L2 ((i + j) % M)) : Live o D tl M G x (p ++ q) := fun L L' c => by
  rw [List.reverse_append] at c; obtain ⟨y, c1, c2⟩ := c.split
  obtain ⟨i, g1, e1⟩ := u _ _ c1; obtain ⟨j, g2, e2⟩ := v _ _ c2
  exact ⟨_, h _ _ _ _ _ g1 g2, by rw [List.length_append, Nat.mod_mod, Nat.add_mod, e1, e2, ← Nat.add_mod]⟩
theorem Live.imp {G G' : W → W → W → Nat → Prop} {x y l} (u : Live o D tl M G x l) (h : ∀ L L' i, G x L L' i → G' y L L' i) : Live o D tl M G' y l :=
  fun L L' c => let ⟨k, g, e⟩ := u L L' c; ⟨k, h _ _ _ g, e⟩
theorem open_live {any f dB d x l} (h : CovB o D any f dB d x l) : Live o D tl M (OpenF o D tl M any f dB (.ep d)) x l := by
  have a : ∀ {x l}, Op o D DomainTagNumber.wt (LfP o D) x l → Live o D tl M (OpenF o D tl M any f dB .wt) x l := fun h => by
    induction h with
    | zero => exact .nil fun _ => .zero
    | leaf e => obtain ⟨q, m, rfl, rfl⟩ := e; exact fun L L' c => ⟨_, .quad m c, rfl⟩
    | node m _ _ p q => exact p.two q fun _ _ _ _ _ => .wtN m
  have b : ∀ {x l}, Op o D DomainTagNumber.wb (LfW o D f) x l → Live o D tl M (OpenF o D tl M any f dB .wb) x l := fun h => by
    induction h with
    | zero => exact .nil fun _ => .zero
    | leaf e => obtain ⟨_, _, _, _, _, _, _, m, rfl, e⟩ := e; exact (a e).imp fun _ _ _ => .wtx m
    | node m _ _ p q => exact p.two q fun _ _ _ _ _ => .wbN m
  have c : ∀ {d k x l}, OpD o D any (Op o D DomainTagNumber.wb (LfW o D f)) d k x l → Live o D tl M (OpenF o D tl M any f dB (.bl d k)) x l := fun h => by
    induction h with
    | zero => exact .nil fun _ => .zero
    | skip e => exact .nil fun _ => .skip e
    | leaf e => exact (b e).imp fun _ _ _ => .mem
    | node m _ _ p q => exact p.two q fun _ _ _ _ _ => .blN m
  have e : ∀ {d k x l}, OpD o D false (OpD o D any (Op o D DomainTagNumber.wb (LfW o D f)) dB true) d k x l → k = false → Live o D tl M (OpenF o D tl M any f dB (.ep d)) x l := fun h => by
    induction h with
    | zero => exact fun _ => .nil fun _ => .zero
    | skip e => rintro rfl; cases e
    | leaf e => exact fun _ => (c e).imp fun _ _ _ => .blk
    | node m _ _ p q => exact fun k => (p k).two (q rfl) fun _ _ _ _ _ => .epN m
  exact e h rfl
theorem here_live {Q : Par} {cv d c L L' l} (h : Ch o D tl L l L') (rd : ∀ g ∈ l, ∀ L, (tl, [g, L]) ∈ D → HereF o D tl Q cv d c L (o.H tl [g, L])) : HereF o D tl Q cv d c L L' := by
  induction h with
  | nil => exact .nil
  | cons _ m ih => exact .seq (ih fun g k => rd g (.tail _ k)) (rd _ (.head _) _ m)
theorem up_live : ∀ {t : Tq W} {l a b s}, up o no l t = some (a, b, s) → t.calls o ⊆ D → ∃ s', UpF o D M l (t.word o) a b s' ∧ s' % M = s % M
  | .nil, l, _, _, _, h, _ => by cases l <;> cases h <;> exact ⟨0, .nil, rfl⟩
  | .leaf .., _, _, _, _, h, c => by obtain ⟨rfl, p, q, r, n, e⟩ := up_leaf h; cases e; exact ⟨_, .leaf (c (.head _)) p q r n, rfl⟩
  | .quad .., 0, _, _, _, h, _ => by cases h
  | .quad s t u v, l+1, _, _, _, h, c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, p, q, r, w, n, e⟩ := up_quad h; cases e
    simp only [Tq.calls, List.cons_subset, List.append_subset] at c
    obtain ⟨_, p, p'⟩ := up_live p c.2.1.1.1; obtain ⟨_, q, q'⟩ := up_live q c.2.1.1.2; obtain ⟨_, r, r'⟩ := up_live r c.2.1.2; obtain ⟨_, w, w'⟩ := up_live w c.2.2
    exact ⟨_, .quad c.1 p q r w n, by rw [Nat.mod_mod]; exact mod4 p' q' r' w'⟩
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.up_live
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.open_live
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.claim_sound
