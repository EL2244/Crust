import LedgerRules.StampDerivationSound
import LedgerRules.QuorumRowsSound
/-! Row back end, the S lane for any t: rows spread over hidden steps give a witness of S for quorum r. sg = the signature row's predicate. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (sg : W → W → Bool) (d : Nat) (alg : U)
abbrev Rb (W : Type) := Row W U Bool
def okC (n l : U) (msg au : W) : Call W := (1030, [(val o).n2 n l, msg, au])
def polC (t : U) (kr hv : W) : Call W := (DomainTagNumber.au, [(val o).pk t (algW alg) (.ofNat d) 0, kr, hv])
def hc (a : Call W) : W := o.H a.1 a.2
/-- rows (active, row, message that it verifies) on (need, least free place) -/
def rows (kr msg : W) : List (Bool × Rb W × W) → U → U → Option (U × U)
  | [], n, l => some (n, l)
  | (a, r, m) :: s, n, l => if r.shape == (2, 0, 0, d) && sg (r.key (val o)) m && (!a || (r.under (val o) kr).2.ok && m == msg && decide (1 ≤ n) && decide (l ≤ r.place (val o)))
      then rows kr msg s (if a then n - 1 else n) (if a then r.place (val o) + 1 else l) else none
/-- null (nul; then x = 0 and keep = live), sgx or sgt -/
structure Gw (W : Type) where
  (nul on la keep : Bool)
  (need last t : U)
  (kid x ca msg au kr hv : W)
  rs : List (Bool × Rb W × W)
def Gw.run (known : List W) (w : Gw W) : Option (U × U) :=
  if (if w.nul then w.x == zero o else known.contains w.kid && (!(w.on || w.keep) || w.kid == o.H 1024 [w.x, w.ca])) && (!w.on || w.x == hc o (okC o w.need w.last w.msg w.au)) &&
    (w.on || decide (1 ≤ w.t)) && ((w.on && !w.rs.any (·.1)) || w.au == hc o (polC o d alg w.t w.kr w.hv))
  then rows o sg d w.kr w.msg w.rs (if w.on then w.need else w.t) (if w.on then w.last else 0) else none
def Gw.out (w : Gw W) (y : U × U) : Call W := okC o y.1 (if w.la then 0 - 1 else y.2) w.msg w.au
def Gw.top (w : Gw W) (y : U × U) : Call W := (1024, [hc o (w.out o y), if w.keep && !w.nul then w.ca else zero o])
def Gw.root (s : Gw W × U × U) : W := if s.1.nul && !s.1.keep then zero o else hc o (s.1.top o s.2)
def Gw.calls (s : Gw W × U × U) : Cs W := [okC o s.1.need s.1.last s.1.msg s.1.au, polC o d alg s.1.t s.1.kr s.1.hv, (1024, [s.1.x, s.1.ca]), s.1.out o s.2, s.1.top o s.2] ++ rowC o (s.1.rs.map (·.2.1))
/-- private steps with their results, newest first -/
def validG : List (Gw W × U × U) → Bool
  | [] => true
  | s :: r => s.1.run o sg d alg (r.map (Gw.root o)) == some s.2 && validG r
variable (D : Cs W)
/-- S holds for quorum r on rows whose calls are in D, and every port is signed -/
def Signed (r : Nat) (y : SPub W U) (w : SWit W U Bool) : Prop := ∃ hd rs ps, R o P Hs (quorum r d alg) (.s y) (.s { w with auth := hd :: rs }) = some ps ∧ (∀ p ∈ ps, sg p.1 p.2) ∧
  (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) (algW alg) (.ofNat d) 0 :: hd.ws) ∈ D ∧ rowC o rs ⊆ D
def Good (kr msg : W) (l : U) (s : List (Rb W)) : Prop := (s.map (·.place (val o))).Pairwise (· < ·) ∧
  ∀ r ∈ s, r.shape = (2, 0, 0, d) ∧ (r.under (val o) kr).2.ok ∧ (sg (r.key (val o)) msg ∧ rowC o [r] ⊆ D) ∧ r.place (val o) < l
def OkT (n l : U) (msg au : W) : Prop := ∃ t kr hv s, au = hc o (polC o d alg t kr hv) ∧ polC o d alg t kr hv ∈ D ∧ 1 ≤ t ∧ t.toNat = n.toNat + s.length ∧ Good o sg d D kr msg l s
variable {o P Hs sg d alg D} (hd : d < 64)
include hd
theorem place_lt {r : Rb W} (h : r.shape = (2, 0, 0, d)) : (r.place (val o)).toNat < 2 ^ 63 ∧ (r.place (val o)).toNat < 2 ^ d := by
  have a := ofBits_lt (r.path.map (·.1)); rw [length_map, show r.path.length = d from congrArg (·.2.2.2) h] at a
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show d ≤ 63 by omega)
  simp only [Row.place, val, UInt64.toNat_ofNat']; omega
theorem rows_ok {kr msg y} : ∀ rs n l s, rows o sg d kr msg rs n l = some y → rowC o (rs.map (·.2.1)) ⊆ D → Good o sg d D kr msg l s →
    ∃ s', Good o sg d D kr msg y.2 s' ∧ n.toNat + s.length = y.1.toNat + s'.length
  | [], _, _, s, e, _, g => by cases e; exact ⟨s, g, rfl⟩
  | (a, r, m) :: rs, n, l, s, e, c, g => by
    replace c : rowC o [r] ⊆ D ∧ rowC o (rs.map (·.2.1)) ⊆ D := by simpa only [rowC, map_cons, flatMap_cons, flatMap_nil, append_nil, append_subset] using c
    simp only [rows, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at e
    cases a
    · exact rows_ok rs _ _ s e.2 c.2 g
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e⟩ := e
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e3
    obtain ⟨⟨⟨u, rfl⟩, p⟩, q⟩ := e3
    have b := place_lt (o := o) hd e1
    have z : r.place (val o) < r.place (val o) + 1 := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp; omega
    obtain ⟨s', g', f⟩ := rows_ok rs _ _ (s ++ [r]) e c.2 ⟨by
      rw [map_append, pairwise_append]
      exact ⟨g.1, by simp, by simpa using fun x k => UInt64.lt_of_lt_of_le (g.2 x k).2.2.2 q⟩, forall_mem_append.2
      ⟨fun x k => let ⟨a, b, c, e⟩ := g.2 x k; ⟨a, b, c, UInt64.lt_trans (UInt64.lt_of_lt_of_le e q) z⟩, forall_mem_singleton.2 ⟨e1, u, ⟨e2, c.1⟩, z⟩⟩⟩
    refine ⟨s', g', ?_⟩
    rw [ite_eq_left rfl, UInt64.toNat_sub_of_le _ _ p] at f; rw [UInt64.le_iff_toNat_le] at p; simp at f p; omega
omit hd in
theorem rows_idle {kr msg y} : ∀ rs n l, rs.any (·.1) = false → rows o sg d kr msg rs n l = some y → y = (n, l)
  | [], _, _, _, e => (Option.some.inj e).symm
  | (a, r, m) :: rs, n, l, i, e => by
    simp only [any_cons, Bool.or_eq_false_iff] at i; cases i.1
    exact rows_idle rs n l i.2 (Option.ite_none_right_eq_some.1 e).2
def TruG (o : Ops W) (sg : W → W → Bool) (d : Nat) (alg : U) (D : Cs W) (r : W) : Prop := r = zero o ∨
  ∃ n l m a c, r = o.H 1024 [hc o (okC o n l m a), c] ∧ (1024, [hc o (okC o n l m a), c]) ∈ D ∧ okC o n l m a ∈ D ∧ OkT o sg d alg D n l m a
variable (nj : ChainCircuits.NumInj o) (nc : NC o.H (zero o) D)
include nj nc
theorem run_ok {k w y} (s : Gw.calls o d alg (w, y) ⊆ D) (e : w.run o sg d alg k = some y) (h : ∀ r ∈ k, TruG o sg d alg D r) : OkT o sg d alg D y.1 y.2 w.msg w.au := by
  simp only [Gw.run, Gw.calls, cons_append, nil_append, cons_subset, Option.ite_none_right_eq_some, Bool.and_eq_true] at s e
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e⟩ := e
  cases z : w.on <;> simp only [z, Bool.false_or, Bool.false_and, Bool.true_and, Bool.true_or, Bool.not_true, beq_iff_eq, decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.not_eq_true'] at e1 e2 e3 e4 e
  · obtain ⟨q, g, f⟩ := rows_ok hd _ _ _ [] e s.2.2.2.2.2 ⟨.nil, by simp⟩; exact ⟨_, _, _, q, e4, s.2.1, e3, f, g⟩
  split at e1
  · exact (nc.nz _ s.1 (e2.symm.trans (eq_of_beq e1))).elim
  simp only [Bool.and_eq_true, contains_iff_mem, beq_iff_eq] at e1
  obtain p | ⟨n, l, m, a, c, p, p1, p2, p3⟩ := h _ e1.1
  · exact (nc.nz _ s.2.2.1 (e1.2.symm.trans p)).elim
  have q := nc.inj _ s.1 _ p2 (e2.symm.trans (cons.inj (nc.args s.2.2.1 p1 (e1.2.symm.trans p)).2).1)
  simp only [okC, Prod.mk.injEq, cons.injEq, true_and, and_true] at q
  obtain ⟨rfl, rfl, -⟩ := nj.pk q.1; obtain ⟨-, rfl, rfl⟩ := q
  obtain i | i := e4
  · cases rows_idle _ _ _ i e; exact p3
  obtain ⟨t, kr, hv, u, a, b, c, f, g⟩ := p3
  cases (cons.inj (cons.inj (Prod.mk.inj (nc.inj _ b _ s.2.1 (a.symm.trans i))).2).2).1
  obtain ⟨q, g, f'⟩ := rows_ok hd _ _ _ u e s.2.2.2.2.2 g
  exact ⟨t, _, hv, q, a, b, c, f.trans f', g⟩
theorem truthG : ∀ l, (∀ s ∈ l, Gw.calls o d alg s ⊆ D) → validG o sg d alg l → ∀ r ∈ l.map (Gw.root o), TruG o sg d alg D r
  | [], _, _ => by simp
  | s :: l, m, k => by
    simp only [validG, Bool.and_eq_true, beq_iff_eq, forall_mem_cons, map_cons] at m k ⊢
    have ih := truthG l m.2 k.2
    refine ⟨?_, ih⟩
    unfold Gw.root; split
    · exact .inl rfl
    obtain ⟨t, kr, hv, u, a, b, c, f, g⟩ := run_ok hd nj nc m.1 k.1 ih
    refine .inr ⟨_, _, _, _, _, rfl, m.1 (by simp [Gw.calls, Gw.top, Gw.out]), m.1 (by simp [Gw.calls, Gw.out]), t, kr, hv, u, a, b, c, f, g.1, fun r n => ?_⟩
    obtain ⟨p, q, x, y⟩ := g.2 r n
    refine ⟨p, q, x, ?_⟩
    split
    · have := place_lt (o := o) hd p; rw [UInt64.lt_iff_toNat_lt]; simp; omega
    · exact y
omit hd nj nc
theorem rise_ex {t : U} {kr : W} : ∀ (l : List (Rb W)) j p, j + l.length < 2 ^ 64 → t.toNat ≤ j + l.length → (∀ r ∈ l, (r.under (val o) kr).2.ok) →
    (p :: (l.take (t.toNat - j)).map (·.place (val o))).Pairwise (· < ·) → allOk (rise (val o) t kr j p l)
  | [], j, p, b, e, _, _ => by simpa [allOk, rise, Chk.ok, lt_val (j := j) b, show (val o).cB false = false from rfl] using e
  | r :: l, j, p, b, e, u, q => by
    simp only [allOk, rise, forall_mem_cons, length_cons] at b e u ⊢
    rw [lt_val (by omega)]
    by_cases g : j < t.toNat
    · rw [show t.toNat - j = t.toNat - (j + 1) + 1 by omega, take_succ_cons, map_cons, pairwise_cons] at q
      exact ⟨u.1, by simpa [Chk.ok, g, val] using q.1 _ (.head _), rise_ex l _ _ (by omega) (by omega) u.2 q.2⟩
    · exact ⟨u.1, by simp [Chk.ok, g], rise_ex l _ _ (by omega) (by omega) u.2 (by simp [show t.toNat - (j + 1) = 0 by omega])⟩
theorem few {N} : ∀ (l : List U) k, l.Pairwise (· < ·) → (∀ x ∈ l, k ≤ x.toNat ∧ x.toNat < N) → k ≤ N → k + l.length ≤ N
  | [], _, _, _, h => h
  | x :: l, k, p, h, _ => by
    have ⟨a, h⟩ := forall_mem_cons.1 h; have ⟨b, p⟩ := pairwise_cons.1 p
    have := few l (x.toNat + 1) p (fun y m => ⟨b y m, (h y m).2⟩) a.2; rw [length_cons]; omega
/-- sgt: S with the box, the last rows, need = 0. Off collisions in D (it holds the calls of all steps), Signed for every r from some t <= 2^d on. -/
theorem many (hd : d < 64) (nj : ChainCircuits.NumInj o) {l g z y} {w : SWit W U Bool} (k : validG o sg d alg l) (e : g.run o sg d alg (l.map (Gw.root o)) = some (0, z))
    (b : (R o P Hs box (.s y) (.s w)).isSome) (a : g.au = w.au) (m : g.msg = w.msg (val o) P y) (nc : NC o.H (zero o) D)
    (sub : ∀ s ∈ (g, 0, z) :: l, Gw.calls o d alg s ⊆ D) : ∃ t ≤ 2 ^ d, ∀ r, t ≤ r → r < 2 ^ 64 → Signed o P Hs sg d alg D r y w := by
  obtain ⟨t, kr, hv, s, u, pc, c, f, p, q⟩ := run_ok hd nj nc (sub _ (.head _)) e (truthG hd nj nc l (fun _ x => sub _ (.tail _ x)) k)
  refine ⟨t.toNat, by simpa [f] using few _ 0 p (forall_mem_map.2 fun r m => ⟨Nat.zero_le _, (place_lt hd (q r m).1).2⟩) (Nat.zero_le _), fun r h h' => ?_⟩
  rw [UInt64.le_iff_toNat_le] at c
  obtain _ | ⟨x, s⟩ := s
  · simp at f c; omega
  have q : ∀ v ∈ x :: (s ++ replicate (r - t.toNat) x), _ := fun v n => q v (by simp only [mem_cons, mem_append, mem_replicate] at n ⊢; grind)
  simp only [UInt64.toNat_zero, length_cons] at f
  simp only [R, Option.isSome_ite, Bool.and_eq_true, Par.ok, S, box, append_nil] at b
  refine ⟨⟨[kr, hv], [t], [], []⟩, x :: (s ++ replicate (r - t.toNat) x), _, ite_eq_left ?_, fun v n => ?_, pc,
    fun _ n => let ⟨v, n, i⟩ := mem_flatMap.1 n; (q v n).2.2.1.2 (mem_flatMap.2 ⟨v, .head _, i⟩)⟩
  · simp only [Bool.and_eq_true, Par.ok, S, all_append]
    refine ⟨⟨b.1.1, beq_iff_eq.2 (congrArg (_ :: ·) (eq_replicate_iff.2 ⟨by simp; omega, forall_mem_map.2 fun v n => (q v n).1⟩))⟩, b.2, all_eq_true.2 fun v n => Bool.or_eq_true_iff.2 (.inr ?_)⟩
    have : allOk (quorumMet (val o) alg d w.au (⟨[kr, hv], [t], [], []⟩ :: x :: (s ++ replicate (r - t.toNat) x))) := by
      simp only [quorumMet, allOk, forall_mem_cons]
      exact ⟨beq_iff_eq.2 (a.symm.trans u), (q x (.head _)).2.1, rise_ex (t := t) (kr := kr) _ 1 _ (by simp; omega) (by simp; omega) (fun v n => (q v (.tail _ n)).2.1)
        (by rw [show t.toNat - 1 = s.length by omega, take_left]; exact p)⟩
    exact this v n
  · split at n
    · cases n
    · obtain ⟨v, n', rfl⟩ := mem_map.1 n; exact (m ▸ (q v n').2.2.1.1 : sg _ (w.msg (val o) P y))
theorem rise_pad {t : U} {kr : W} {x n} (u : (Row.under (val o) x kr).2.ok) : ∀ (l : List (Rb W)) j p, j + l.length + n < 2 ^ 64 → allOk (rise (val o) t kr j p l) →
    allOk (rise (val o) t kr j p (l ++ replicate n x))
  | [], j, p, b, k => by
    obtain ⟨s, a, c, -⟩ := rise_ok t kr [] j p (by omega) k
    cases subset_nil.1 a
    exact rise_ex _ _ _ (by simpa using b) (by simp at c ⊢; omega) (fun _ m => eq_of_mem_replicate m ▸ u) (by simp [show t.toNat - j = 0 by simp at c; omega])
  | r :: l, j, p, b, k => by
    simp only [allOk, rise, cons_append, forall_mem_cons, length_cons] at b k ⊢; exact ⟨k.1, k.2.1, rise_pad u l _ _ (by omega) k.2.2⟩
/-- a leaf signed at r0 rows under the tower profile meets every larger r -/
theorem pad (on : ∀ c, P.off c = false) {r0 r y w} (h : Signed o P Hs sg d alg D r0 y w) (l : r0 ≤ r) (b : r < 2 ^ 64) : Signed o P Hs sg d alg D r y w := by
  obtain ⟨hd, rs, ps, h, g, c1, c2⟩ := h
  simp only [R, Option.ite_none_right_eq_some, Bool.and_eq_true, Par.ok, S, all_append, on, Bool.false_or, quorum, beq_iff_eq, Option.some.injEq, Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := h
  obtain _ | ⟨x, s⟩ := rs
  · cases h4
  have ⟨e, h2⟩ := cons.inj h2; have ⟨n, h2⟩ := eq_replicate_iff.1 h2
  simp only [quorumMet, all_cons, Bool.and_eq_true, all_eq_true, length_map, length_cons] at h4 n
  have q : ∀ v ∈ x :: (s ++ replicate (r - r0) x), v ∈ x :: s := fun v n => by simp only [mem_cons, mem_append, mem_replicate] at n ⊢; grind
  refine ⟨hd, x :: (s ++ replicate (r - r0) x), _, ite_eq_left ?_, fun v m => ?_, c1, fun _ n => let ⟨v, n, i⟩ := mem_flatMap.1 n; c2 (mem_flatMap.2 ⟨v, q v n, i⟩)⟩
  · simp only [Bool.and_eq_true, Par.ok, S, all_append, on, Bool.false_or, quorum, quorumMet, beq_iff_eq]
    refine ⟨⟨h1, congr (congrArg _ e) (eq_replicate_iff.2 ⟨by simp; omega, forall_mem_map.2 fun v n => h2 _ (mem_map_of_mem (q v n))⟩)⟩, h3, ?_⟩
    simp only [all_cons, Bool.and_eq_true, all_eq_true]
    exact ⟨h4.1, h4.2.1, rise_pad h4.2.1 s 1 _ (by omega) h4.2.2⟩
  · rw [on] at m; obtain ⟨v, n', rfl⟩ := mem_map.1 m; exact g _ (mem_map_of_mem (q v n'))
/-- a leaf under any authority, with its auth rows dropped, is a leaf for the box, the form in which both kinds enter 'sound' -/
theorem strip {Au y} {w : SWit W U Bool} (h : (R o P Hs Au (.s y) (.s w)).isSome) : (R o P Hs box (.s y) (.s { w with auth := [] })).isSome := by
  simp only [R, Option.isSome_ite, Bool.and_eq_true, Par.ok, S, all_append, box] at h ⊢; exact ⟨⟨h.1.1, rfl⟩, h.2.1, rfl⟩
end LedgerRules.RecursiveRows
#print axioms LedgerRules.RecursiveRows.many
#print axioms LedgerRules.RecursiveRows.pad
