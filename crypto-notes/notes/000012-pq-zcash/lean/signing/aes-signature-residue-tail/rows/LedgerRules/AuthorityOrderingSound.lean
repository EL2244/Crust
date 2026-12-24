import LedgerRules.AuthorityOrdering
import LedgerRules.QuorumRowsSound
/-! The authority ordering, hash part: sound off collisions, complete, natural. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W}
def rowCW (o : Ops W) (l : List (Row W UInt64 Bool)) : List (Call W) :=
  l.flatMap fun r => (DomainTagNumber.kl, r.ws) :: climbC o DomainTagNumber.kn (r.pw (val o)) r.path
theorem riseW_ok (t : UInt64) (kr : W) (l : List (Row W UInt64 Bool)) : ∀ (j : Nat) (p : UInt64), j + l.length < 2 ^ 64 → allOk (riseW (val o) true t kr j p l) →
    ∃ n ≤ l.length, t.toNat ≤ j + n ∧ (p :: (l.take n).map (·.place (val o))).Pairwise (· < ·) ∧ ∀ r ∈ l.take n, (r.below (val o) true kr).2.ok := by
  induction l with
  | nil => intro j p b k; exact ⟨0, by simp, by simpa [allOk, riseW, Chk.ok, lt_val (j := j) b, show (val o).cB false = false from rfl] using k, by simp, nofun⟩
  | cons r l ih =>
    intro j p b k
    simp only [allOk, riseW, List.forall_mem_cons, List.length_cons] at k b ⊢
    obtain ⟨n, a, c, e, f⟩ := ih (j + 1) _ (by omega) k.2.2
    by_cases g : j < t.toNat
    · rw [lt_val (by omega), decide_eq_true g] at k
      have k2 : p < r.place (val o) := by simpa [Chk.ok, val] using k.2.1
      exact ⟨n + 1, by omega, by omega, List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨k2, fun x m => UInt64.lt_trans k2 ((List.pairwise_cons.1 e).1 x m)⟩, e⟩, List.forall_mem_cons.2 ⟨k.1, f⟩⟩
    · exact ⟨0, by omega, by omega, by simp, nofun⟩
/-- a signed cell on the word of the account (t, ms, hv): the first n >= max(1, t) rows show the ak of members at distinct places, off collisions among the calls D -/
theorem ord_sound (nj : NumInj o) {D r d alg t hv} {ms : List (W × W)} {hd l} (c : NC o.H (zero o) D) (rl : r < 2 ^ 64)
    (sh : (hd :: l).map Row.shape = linkShape r d) (k : allOk (ordMet (val o) alg d true ((Quo.mk t ms hv).au o d alg) (hd :: l)))
    (d1 : (DomainTagNumber.au, [(val o).pk t (algW alg) (.ofNat d) 0, root o DomainTagNumber.kn d ((Quo.mk t ms hv).lv o), hv]) ∈ D) (d2 : treeC o (zero o) DomainTagNumber.kn d ((Quo.mk t ms hv).lv o) ⊆ D)
    (d5 : ∀ m ∈ ms, (DomainTagNumber.kl, [m.1, m.2]) ∈ D)
    (d3 : (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) (algW alg) (.ofNat d) 0 :: hd.ws) ∈ D) (d4 : rowCW o l ⊆ D) :
    ∃ n ≤ l.length, 0 < n ∧ t.toNat ≤ n ∧ ((l.take n).map fun y => AppendTrees.idx y.path).Nodup ∧ ∀ y ∈ l.take n, ∃ m, ms[AppendTrees.idx y.path]? = some m ∧ y.key (val o) = m.1 := by
  cases l with
  | nil => simp [ordMet, allOk, Chk.ok, Alg.tt, val] at k
  | cons x l =>
  simp only [ordMet, allOk, List.forall_mem_cons] at k
  have sh := (List.cons.inj sh).2
  have e : (Quo.mk t ms hv).au o d alg = auOf (val o) alg d (hd.ns.headD 0) hd.ws := by simpa [Chk.ok, Alg.tt, val, zero] using k.1
  have e := List.cons.inj (c.args d1 d3 e).2
  have kr : hd.key (val o) = root o DomainTagNumber.kn d ((Quo.mk t ms hv).lv o) := by rw [Row.key, ← e.2]; rfl
  have ln : l.length + 1 = r := by simpa using congrArg List.length sh
  obtain ⟨n, a, u, q, f⟩ := riseW_ok _ _ l 1 _ (by omega) k.2.2
  have f : ∀ r ∈ x :: l.take n, (r.below (val o) true (hd.key (val o))).2.ok = true := List.forall_mem_cons.2 ⟨k.2.1, f⟩
  refine ⟨n + 1, by simpa using a, by omega, by simpa [(nj.pk e.1).1, val, Nat.add_comm] using u,
    List.pairwise_map.2 ((List.pairwise_map.1 (show ((x :: l.take n).map (·.place (val o))).Pairwise (· < ·) from q)).imp fun z u => ?_), fun y m => ?_⟩
  · simp only [Row.place, val, ofBits_idx, u] at z; exact UInt64.lt_irrefl _ z
  have a := List.mem_of_mem_take m
  have pl : y.path.length = d := by
    have := List.mem_map_of_mem (f := Row.shape) a; rw [sh] at this
    simpa [Row.shape] using congrArg (·.2.2.2) (List.eq_of_mem_replicate this)
  have z := c.climb (fun _ z => d4 (List.mem_flatMap.2 ⟨y, a, .tail _ z⟩)) d2 pl (by rw [← climb_val, ← root_tr, ← kr]; simpa [Row.below, Chk.ok] using f y m)
  rw [List.getD_eq_getElem?_getD] at z
  have u1 := d4 (List.mem_flatMap.2 ⟨y, a, .head _⟩)
  cases w : ms[AppendTrees.idx y.path]? with
  | none => simp [Quo.lv, w] at z; exact (c.ne u1 z).elim
  | some v =>
    simp [Quo.lv, w] at z; have v1 := d5 v (List.mem_of_getElem? w)
    exact ⟨v, rfl, by rw [Row.key, (c.args u1 v1 z).2]; rfl⟩
theorem riseW_full (hd : Bool) (t : UInt64) (kr : W) (s u : List (Row W UInt64 Bool)) (c : ∀ r ∈ s, ∀ g, (r.below (val o) g kr).2.ok) : ∀ (j : Nat) p, j + s.length + u.length < 2 ^ 64 →
    t.toNat ≤ j + s.length + u.length → (hd → t.toNat ≤ j + s.length) → (p :: s.map (·.place (val o))).Pairwise (· < ·) → allOk (riseW (val o) hd t kr j p (s ++ u)) := by
  induction s with
  | nil =>
    induction u with
    | nil => intro j p a b _ _; simpa [allOk, riseW, Chk.ok, lt_val (j := j) a] using .inl b
    | cons k u ih =>
      intro j p a b e _
      simp only [List.nil_append, riseW, allOk, List.forall_mem_cons, List.length_cons, List.length_nil] at *
      have g : (val o).and hd ((val o).lt ((val o).cN (.ofNat j)) t) = false := by rw [lt_val (by omega)]; cases hd; rfl; simpa [val] using e rfl
      rw [g]; exact ⟨rfl, rfl, ih _ _ (by omega) (by omega) (fun h => by have := e h; omega) (by simp)⟩
  | cons k s ih =>
    intro j p a b e q
    simp only [List.cons_append, List.map_cons, riseW, allOk, List.forall_mem_cons, List.length_cons] at *
    have q := List.pairwise_cons.1 q
    exact ⟨c.1 _, Bool.or_eq_true_iff.2 (.inr (decide_eq_true (q.1 _ (.head _)))), ih c.2 _ _ (by omega) (by omega) (fun h => by have := e h; omega) q.2⟩
/-- members at rising places s, then any rows u: a signed cell needs max(1, t) members, another cell none -/
theorem ord_full {d alg t hv} {ms : List (W × W)} (hd : Bool) (s : List Nat) (u : List (Row W UInt64 Bool)) (rl : s.length + u.length < 2 ^ 64) (dl : d ≤ 64) (n : ms.length ≤ 2 ^ d)
    (a : ∀ i ∈ s, i < ms.length) (q : s.Pairwise (· < ·)) (r0 : 0 < s.length + u.length) (b : t.toNat ≤ s.length + u.length) (e : hd → s ≠ [] ∧ t.toNat ≤ s.length) :
    let p := Quo.mk t ms hv; allOk (ordMet (val o) alg d hd (p.au o d alg) (headW o d p :: (s.map (p.row o d) ++ u))) := by
  intro p
  have c : ∀ r ∈ s.map (p.row o d), ∀ g, (r.below (val o) g (root o DomainTagNumber.kn d (p.lv o))).2.ok := by
    simp only [List.forall_mem_map]; intro k h g
    have := (path_tr (o := o) DomainTagNumber.kn d (p.lv o) k (by simpa [p, Quo.lv] using a k h) (by have := a k h; omega)).1
    exact Bool.or_eq_true_iff.2 (.inr (by simpa [p, Quo.row, Row.pw, List.getD_eq_getElem?_getD, a k h, Quo.lv, val] using this))
  have v : ((s.map (p.row o d)).map (·.place (val o))).Pairwise (· < ·) := List.pairwise_map.2 (List.pairwise_map.2 (q.imp_of_mem fun {x y} hx hy z => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) dl; have := a x hx; have := a y hy
    simp only [Row.place, Quo.row, val, ofBits]
    rw [path_idx _ _ _ _ _ (by omega), path_idx _ _ _ _ _ (by omega), UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega))
  have h : (Chk.eqW (N := UInt64) (val o).tt (p.au o d alg) (auOf (val o) alg d t (headW o d p).ws)).ok := by simp [Chk.ok, Quo.au, headW, p]
  cases s with
  | nil =>
    obtain rfl : hd = false := by cases hd; rfl; exact ((e rfl).1 rfl).elim
    cases u with
    | nil => cases r0
    | cons x u => exact List.forall_mem_cons.2 ⟨h, List.forall_mem_cons.2 ⟨rfl, riseW_full false t _ [] u nofun 1 _ (by simp at rl ⊢; omega) (by simp at b ⊢; omega) nofun (by simp)⟩⟩
  | cons x s =>
    have c := List.forall_mem_cons.1 c
    exact List.forall_mem_cons.2 ⟨h, List.forall_mem_cons.2 ⟨c.1 _, riseW_full hd t _ _ u c.2 1 _ (by simp at rl ⊢; omega) (by simp at b ⊢; omega) (fun g => by have := (e g).2; simp at this ⊢; omega) v⟩⟩
end LedgerRules.Safe
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A')
include h
theorem w_below (r : Row W N B) (g kr) : (rowMap f r).below A' (f.b g) (f.w kr) = ((r.below A g kr).1, (r.below A g kr).2.map f) := by
  simp only [Row.below, Row.pw, Chk.map, q_climb h, h.H]; rfl
theorem riseW_hom (hd t kr l) : ∀ j p, (riseW A hd t kr j p l).map (fun c => (c.1, c.2.map f)) = riseW A' (f.b hd) (f.n t) (f.w kr) j (f.n p) (l.map (rowMap f)) := by
  induction l with
  | nil => intros; simp [riseW, Chk.map, h.cB, h.lt, h.cN]
  | cons r l ih => intros; simp only [riseW, List.map_cons, ih, ← w_below h, q_place h]; simp only [Chk.map, h.lt, h.cN, h.and]
theorem ord_hom (alg d hd au) : ∀ l, (ordMet A alg d hd au l).map (fun c => (c.1, c.2.map f)) = ordMet A' alg d (f.b hd) (f.w au) (l.map (rowMap f))
  | [] | [_] => by simp [ordMet, Chk.map, Alg.tt, h.cB]
  | a :: r :: l => by
    have n : (rowMap f a).ns.headD (A'.cN 0) = f.n (a.ns.headD (A.cN 0)) := by cases a with | mk _ ns => cases ns <;> simp [rowMap, h.cN]
    simp only [ordMet, List.map_cons, riseW_hom h, n, q_key h, w_below h, q_place h]
    simp only [Chk.map, auOf, h.H, Alg.tt, h.cB, h.pk, h.cN, List.map_cons]; rfl
theorem OIn.cks_hom (P d alg) (i : OIn W N B) : OIn.cks A' P d alg (Tr.oin.map f i) = mapC f (OIn.cks A P d alg i) := by
  rw [OIn.cks, OIn.cks, mapC_app]
  refine congr (congrArg _ ?_) (ord_hom h ..).symm
  show Lcore A' P (i.1.map f) (i.2.1.map f) ++ [(_, .eqN (f.b _) (f.n _) (f.n _)), (_, .isT _ (A'.lt (f.n _) _))] = _
  hom h [List.cons_append, List.nil_append, Lcore, openA, cellOf_hom h, rkOf_hom h, List.map_map, Function.comp_def, owOf_hom h, LW.map, SPub.map]
theorem OIn.ports_hom (i : OIn W N B) : OIn.ports A' (Tr.oin.map f i) = (OIn.ports A i).map (Prod.map f.w f.w) := by
  show (i.2.2.map (rowMap f)).tail.map _ = _
  rw [OIn.ports, ← List.map_tail, List.map_map, List.map_map]
  refine List.map_congr_left fun r _ => Prod.ext ?_ h.z.symm
  cases r with | mk ws => cases ws <;> simp [rowMap, Row.key, h.z]
end LedgerRules.ChainCircuits
#print axioms LedgerRules.Safe.ord_sound
#print axioms LedgerRules.Safe.ord_full
#print axioms LedgerRules.ChainCircuits.OIn.cks_hom
