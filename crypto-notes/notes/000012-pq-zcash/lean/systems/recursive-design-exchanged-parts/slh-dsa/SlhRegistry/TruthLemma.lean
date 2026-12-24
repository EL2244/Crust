import RecursiveNode.TruthSoundness
/-! The truth lemma and its corollary with a predicate rho on the leaf and the message, held by every row of every step. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness.RowPred
open LedgerRules.ChainCircuits LedgerRules.Safe List
local macro "exacts" "[" a:term "," b:term "]" : tactic => `(tactic| ((· exact $a); (· exact $b)))
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (us : List (Step W)) (D : Cs W) (Sg : SPub W U → SWit W U Bool → Prop) (X : Call W → Prop)
variable {o P Hs Au us D Sg X} {a b t u v : W} (c : RecursiveRows.Cx o P Hs Au us D)
/-- the signature rows of a step -/
def rws : StStep W → List (Bool × Rb W × W) | .g w _ => w.rs | .r _ w _ => w.g.rs | _ => []
/-- Signed, each row with rho -/
def Signed (o : Ops W) (P : Par) (Hs : Hist) (ρ : List W → W → Prop) (d : Nat) (alg : U) (D : Cs W) (r : Nat) (y : SPub W U) (w : SWit W U Bool) : Prop := ∃ hd rs ps, R o P Hs (quorum r d alg) (.s y) (.s { w with auth := hd :: rs }) = some ps ∧
  (∀ x ∈ rs, ρ x.ws (w.msg (val o) P y)) ∧ (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) alg (.ofNat d) 0 :: hd.ws) ∈ D ∧ rowC o rs ⊆ D
/-- the rows so far, sorted by place; each place is set in the mask -/
def Good (o : Ops W) (ρ : List W → W → Prop) (d : Nat) (D : Cs W) (kr msg : W) (l : U) (s : List (Rb W)) : Prop := (s.map (·.place (val o))).Pairwise (· < ·) ∧
  ∀ r ∈ s, r.shape = (2, 0, 0, d) ∧ (r.under (val o) kr).2.ok ∧ (ρ r.ws msg ∧ rowC o [r] ⊆ D) ∧ l.toNat.testBit (r.place (val o)).toNat
def OkT (o : Ops W) (ρ : List W → W → Prop) (d : Nat) (alg : U) (D : Cs W) (n l : U) (msg au : W) : Prop := ∃ t kr hv s, au = hc o (polC o d alg t kr hv) ∧ polC o d alg t kr hv ∈ D ∧ 1 ≤ t ∧ t.toNat = n.toNat + s.length ∧ Good o ρ d D kr msg l s
variable {sg lk rr : W → W → Bool} {ρ : List W → W → Prop} {d : Nat} {alg : U} (hd : d < 64)
include hd
theorem rows_ok {kr msg y} : ∀ rs n l s, rows o sg d kr msg rs n l = some y → (∀ x ∈ rs, ρ x.2.1.ws x.2.2) → rowC o (rs.map (·.2.1)) ⊆ D → Good o ρ d D kr msg l s →
    ∃ s', Good o ρ d D kr msg y.2 s' ∧ n.toNat + s.length = y.1.toNat + s'.length
  | [], _, _, s, e, _, _, g => by cases e; exact ⟨s, g, rfl⟩
  | (a, r, m) :: rs, n, l, s, e, j, c, g => by
    replace c : rowC o [r] ⊆ D ∧ rowC o (rs.map (·.2.1)) ⊆ D := by simpa only [rowC, map_cons, flatMap_cons, flatMap_nil, append_nil, append_subset] using c
    simp only [rows, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at e
    cases a
    · exact rows_ok rs _ _ s e.2 (forall_mem_cons.1 j).2 c.2 g
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e⟩ := e
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at e3
    obtain ⟨⟨⟨u, rfl⟩, p⟩, b, q⟩ := e3
    obtain ⟨t, t1, t2, t3⟩ := ins (f := (·.place (val o))) r s g.1 fun x k z => by have := (g.2 x k).2.2.2; rw [show x.place (val o) = _ from z, q] at this; cases this
    have z : (UInt64.ofNat (l.toNat ||| 2 ^ (r.place (val o)).toNat)).toNat = l.toNat ||| 2 ^ (r.place (val o)).toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.or_lt_two_pow l.toNat_lt (Nat.pow_lt_pow_right (by decide) b))]
    obtain ⟨s', g', f⟩ := rows_ok rs _ _ t e (forall_mem_cons.1 j).2 c.2 ⟨t1, fun x k => by
      rw [ite_eq_left rfl, z, Nat.testBit_or]
      obtain rfl | k := t3 x k
      · exact ⟨e1, u, ⟨j _ (.head _), c.1⟩, by simp⟩
      · exact let ⟨a, b, c, e⟩ := g.2 x k; ⟨a, b, c, by simp [e]⟩⟩
    refine ⟨s', g', ?_⟩
    rw [ite_eq_left rfl, UInt64.toNat_sub_of_le _ _ p] at f; rw [UInt64.le_iff_toNat_le] at p; simp at f p; omega
theorem okt_signed {z y} {w : SWit W U Bool} {g : Gw W} (k : OkT o ρ d alg D 0 z g.msg g.au) (b : (R o P Hs box (.s y) (.s w)).isSome) (a : g.au = w.au) (m : g.msg = w.msg (val o) P y) :
    ∃ t ≤ 2 ^ d, ∀ r, t ≤ r → r < 2 ^ 64 → Signed o P Hs ρ d alg D r y w := by
  obtain ⟨t, kr, hv, s, u, pc, c, f, p, q⟩ := k
  refine ⟨t.toNat, by simpa [f] using few _ 0 p (forall_mem_map.2 fun r m => ⟨Nat.zero_le _, (place_lt hd (q r m).1).2⟩) (Nat.zero_le _), fun r h h' => ?_⟩
  rw [UInt64.le_iff_toNat_le] at c
  obtain _ | ⟨x, s⟩ := s
  · simp at f c; omega
  have q : ∀ v ∈ x :: (s ++ replicate (r - t.toNat) x), _ := fun v n => q v (by simp only [mem_cons, mem_append, mem_replicate] at n ⊢; grind)
  simp only [UInt64.toNat_zero, length_cons] at f
  simp only [R, Option.isSome_ite, Bool.and_eq_true, Par.ok, S, box, append_nil] at b
  refine ⟨⟨[kr, hv], [t], [], []⟩, x :: (s ++ replicate (r - t.toNat) x), _, ite_eq_left ?_, fun v n => m ▸ (q v n).2.2.1.1, pc,
    fun _ n => let ⟨v, n, i⟩ := mem_flatMap.1 n; (q v n).2.2.1.2 (mem_flatMap.2 ⟨v, .head _, i⟩)⟩
  · simp only [Bool.and_eq_true, Par.ok, S, all_append]
    refine ⟨⟨b.1.1, beq_iff_eq.2 (congrArg (_ :: ·) (eq_replicate_iff.2 ⟨by simp; omega, forall_mem_map.2 fun v n => (q v n).1⟩))⟩, b.2, all_eq_true.2 fun v n => Bool.or_eq_true_iff.2 (.inr ?_)⟩
    have : allOk (quorumMet (val o) alg d w.au (⟨[kr, hv], [t], [], []⟩ :: x :: (s ++ replicate (r - t.toNat) x))) := by
      simp only [quorumMet, allOk, forall_mem_cons]
      exact ⟨beq_iff_eq.2 (a.symm.trans u), (q x (.head _)).2.1, rise_ex (t := t) (kr := kr) _ 1 _ (by simp; omega) (by simp; omega) (fun v n => (q v (.tail _ n)).2.1)
        (by rw [show t.toNat - 1 = s.length by omega, take_left]; exact p)⟩
    exact this v n
def Xk (o : Ops W) (us : List (Step W)) (D : Cs W) (Sg : SPub W U → SWit W U Bool → Prop) (ρ : List W → W → Prop) (d : Nat) (alg : U) (lk rr : W → W → Bool) (c : Call W) : Prop := (∃ n l m a, c = okC o n l m a ∧ OkT o ρ d alg D n l m a) ∨
  (∃ f k, c = (1050, [f, k]) ∧ (lk f k ∨ ∃ y w, .s y w ∈ us ∧ Sg y w ∧ f = itemS (val o) y)) ∨ ∃ f k, c = (1051, [f, k]) ∧ rr f k
variable (nj : ChainCircuits.NumInj o)
include nj c
theorem core_ok {w y} (s : coreC o d alg w ⊆ D) (e : core o sg d alg w = some y) (j : ∀ x ∈ w.rs, ρ x.2.1.ws x.2.2) (h : w.on → El o P us D Sg (Xk o us D Sg ρ d alg lk rr) a w.x) : OkT o ρ d alg D y.1 y.2 w.msg w.au := by
  simp only [core, coreC, cons_subset, Option.ite_none_right_eq_some, Bool.and_eq_true] at s e
  obtain ⟨⟨⟨e2, e3⟩, e4⟩, e⟩ := e
  cases z : w.on <;> simp only [z, Bool.false_or, Bool.false_and, Bool.true_and, Bool.not_true, beq_iff_eq, decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.not_eq_true'] at e2 e3 e4 e
  · obtain ⟨q, g, f⟩ := rows_ok hd _ _ _ [] e j s.2.2 ⟨.nil, by simp⟩; exact ⟨_, _, _, q, e4, s.2.1, e3, f, g⟩
  obtain ⟨_, _, _, -, -, -, q⟩ | ⟨_, _, -, -, q⟩ | ⟨_ | _, _, _, -, -, q⟩ | ⟨-, ⟨n, l, m, a, q, p3⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, -⟩⟩ := (h z).read c s.1 e2 <;> cases (Prod.mk.inj q).1
  simp only [okC, Prod.mk.injEq, cons.injEq, true_and, and_true] at q
  obtain ⟨rfl, rfl, -⟩ := nj.pk q.1; obtain ⟨-, rfl, rfl⟩ := q
  obtain i | i := e4
  · cases rows_idle _ _ _ i e; exact p3
  obtain ⟨t, kr, hv, u, a, b, k, f, g⟩ := p3
  cases (cons.inj (cons.inj (Prod.mk.inj (c.nc.inj _ b _ s.2.1 (a.symm.trans i))).2).2).1
  obtain ⟨q, g, f'⟩ := rows_ok hd _ _ _ u e j s.2.2 g
  exact ⟨t, _, hv, q, a, b, k, f.trans f', g⟩
/-- the truth lemma with no S file, and rho on every row -/
theorem truth {r} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) : ∀ l : List (StStep W), (∀ s ∈ l, s.base ⊆ us ∧ s.own o d alg ⊆ D) → (∀ s ∈ l, (∀ y w, s ≠ .baseStep (.s y w)) ∧ ∀ x ∈ rws s, ρ x.2.1.ws x.2.2) → valid o P Hs sg d alg lk rr l →
    ∀ z ∈ l.map (·.root o), Tru o P us D (Signed o P Hs ρ d alg D r) (Xk o us D (Signed o P Hs ρ d alg D r) ρ d alg lk rr) z
  | [], _, _, _ => nofun
  | s :: l, m, f, k => by
    have ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; have ⟨⟨m, q⟩, m'⟩ := forall_mem_cons.1 m
    have ih := truth hr l m' (forall_mem_cons.1 f).2 k'; have f := f _ (.head _)
    refine forall_mem_cons.2 ⟨?_, ih⟩
    cases s with
    | baseStep s =>
      have m := m (.head _); have q := c.sub _ m
      refine .inr ⟨_, _, rfl, ?_⟩
      cases s with
      | v x w => exact ⟨q (.head _), .v m (nil_subset _) rfl⟩
      | s y w => exact (f.1 _ _ rfl).elim
      | n g rs w =>
        simp only [StStep.ok, Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem] at k
        exact ⟨q (.tail _ (.head _)), node_el c m k.2 fun r n => ih r (k.1 r n)⟩
    | g w y =>
      simp only [StStep.ok, StStep.own, Bool.and_eq_true, beq_iff_eq, cons_subset] at k q
      simp only [StStep.root]
      split
      · exact .inl rfl
      obtain ⟨t, kr, hv, u, a, b, p, e, g⟩ := core_ok (a := w.ca) (Sg := Signed o P Hs ρ d alg D r) (lk := lk) (rr := rr) c hd nj q.2.2.2 k.2 f.2 fun z => by
        have k := k.1; split at k
        · rw [eq_of_beq k]; exact .z
        · simp only [z, Bool.and_eq_true, contains_iff_mem, Bool.true_or, Bool.not_true, Bool.false_or, beq_iff_eq] at k; exact Tru.read c q.1 (by rw [← k.2]; exact ih _ k.1)
      refine .inr ⟨_, _, rfl, q.2.2.1, .k q.2.1 (.head _) (.inl ⟨_, _, _, _, rfl, t, kr, hv, u, a, b, p, e, g.1, fun r n => ?_⟩)⟩
      obtain ⟨p, q, x, y⟩ := g.2 r n
      refine ⟨p, q, x, ?_⟩
      split
      · rw [show (0 - 1 : U).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (bit_lt y)
      · exact y
    | r kid w y =>
      simp only [StStep.ok, Rl.ok, StStep.own, Bool.and_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset, contains_iff_mem, all_eq_true] at k q
      obtain ⟨k0, ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := k; obtain ⟨q1, q2, ⟨⟨⟨⟨q3, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩ := q
      have h : El o P us D (Signed o P Hs ρ d alg D r) (Xk o us D (Signed o P Hs ρ d alg D r) ρ d alg lk rr) w.x w.t := Tru.read c q1 (by rw [← k2]; exact .inr ⟨_, _, rfl, c.sub _ (m (.head _)) (.tail _ (.head _)), node_el c (m (.head _)) k1 (forall_mem_singleton.2 (ih _ k0))⟩)
      have g := core_ok c hd nj q5 k6 f.2 fun _ => k5 ▸ slot_el c k3 q3 h
      refine .inr ⟨_, _, rfl, q2, tree_imp c _ _ _ _ (imp_map _ fun x n z => ?_) q6 q7 (k7 ▸ slot_el c k4 q4 h :)⟩
      unfold Lf.out; split
      · next e =>
        have p := (k8 x n).2; simp only [e, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at p
        obtain ⟨_, i, j⟩ := okt_signed hd (p.1.1 ▸ g) (k8 x n).1 p.1.2 p.2
        have m := m (.tail _ (mem_map_of_mem (mem_filter.2 ⟨n, e⟩))); have j := j r (Nat.le_trans i hr.1) hr.2
        have s : El o P us D _ (Xk o us D (Signed o P Hs ρ d alg D r) ρ d alg lk rr) w.x (x.it o) := E_ite (.k (q8 (mem_flatMap.2 ⟨_, n, .tail _ (.head _)⟩)) (.tail _ (.head _)) (.inr (.inl ⟨_, _, rfl, .inr ⟨_, _, m, j, rfl⟩⟩))) (.s m j)
        exact E_ite s (.sn false z s (q8 (mem_flatMap.2 ⟨_, n, .head _⟩)))
      · exact z
    | l f kw => exact .inr ⟨_, _, rfl, q (.head _), .k (c := (1050, _)) (q (.tail _ (.head _))) (by simp) (.inr (.inl ⟨_, _, rfl, .inl k⟩))⟩
    | a u =>
      simp only [StStep.ok, StStep.own, cons_append, cons_subset, append_subset, all_eq_true] at k q
      exact .inr ⟨_, _, rfl, q.1, chain_el _ _ q.2.1 .z (forall_mem_map.2 fun x n => .k (c := (1051, _)) (q.2.2 (mem_map_of_mem n)) (by simp) (.inr (.inr ⟨_, _, rfl, k x n⟩)))⟩
    | e kid w =>
      simp only [StStep.ok, Re.ok, StStep.own, Bool.and_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset, contains_iff_mem, all_eq_true] at k q
      obtain ⟨k0, ⟨⟨⟨k1, k2⟩, k4⟩, k7⟩, k8⟩ := k; obtain ⟨q1, q2, ⟨⟨q4, q6⟩, q7⟩, q8⟩ := q
      have h : El o P us D (Signed o P Hs ρ d alg D r) (Xk o us D (Signed o P Hs ρ d alg D r) ρ d alg lk rr) w.x w.t := Tru.read c q1 (by rw [← k2]; exact .inr ⟨_, _, rfl, c.sub _ (m (.head _)) (.tail _ (.head _)), node_el c (m (.head _)) k1 (forall_mem_singleton.2 (ih _ k0))⟩)
      refine .inr ⟨_, _, rfl, q2, tree_imp c _ _ _ _ (imp_map _ fun x n z => ?_) q6 q7 (k7 ▸ slot_el c k4 q4 h :)⟩
      unfold Le.out; split
      · next e =>
        have p := k8 x n; simp only [e, Bool.not_true, Bool.false_or] at p
        have s : El o P us D (Signed o P Hs ρ d alg D r) (Xk o us D (Signed o P Hs ρ d alg D r) ρ d alg lk rr) w.x (hc o x.dl) := .k (q8 (mem_flatMap.2 ⟨_, n, .tail _ (.head _)⟩)) (.tail _ (.head _)) (.inr (.inl ⟨_, _, rfl, .inl p⟩))
        exact E_ite s (.sn false z s (q8 (mem_flatMap.2 ⟨_, n, .head _⟩)))
      · exact z
omit hd in
theorem held {K} (hC : P.C ≤ 60) {y : Body W} (q : (unit2 o K (y.facts o P a)).2 ⊆ D) (h : El o P us D Sg (Xk o us D Sg ρ d alg lk rr) a (unit2 o K (y.facts o P a)).1) :
    ∀ f ∈ y.facts o P a, HeldSig o P Hs Au us Sg lk K f := by
  intro f mf
  simp only [unit2, append_subset] at q h
  have h := (h.down c (full_op _ q.2 _ (mem_map_of_mem (mem_map_of_mem mf)))).read c (q.1.2 (mem_map_of_mem mf)) rfl
  have q := q.1.1 (mem_map_of_mem mf)
  simp only [Body.facts, c.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at mf
  obtain ⟨j, -, rfl | rfl⟩ := mf
  · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := h <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DV ∉ _)
    have := (words_inj nj (x := { y.vpub o P a j with anc := x.anc }) (x' := x) (k := 0) (by simp [Body.vpub]; omega) rfl (Prod.mk.inj e).2).1
    refine ⟨x.anc, w, ls, this ▸ p, l, g, ?_⟩
    have r := c.lv p; rw [← this] at r
    simpa only [R, unlift, show (y.vpub o P a j).anc = a from rfl, g] using r
  · generalize y.spub o P j = y at h q
    simp only [word2, HeldSig] at h ⊢
    cases u : K y <;> simp only [u] at h
    · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := h <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DS ∉ _)
      cases ds_inj nj e; exact .inl ⟨w, p, z⟩
    · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, e, z⟩ | ⟨_, _, e, -⟩⟩ := h <;> cases (Prod.mk.inj e).1
      cases (Prod.mk.inj e).2
      obtain z | ⟨x, w, p, z, e⟩ := z
      · exact .inr ⟨_, rfl, z⟩
      · cases ds_inj nj (c.nc.inj _ q _ (c.sub _ p (.tail _ (.head _))) e); exact .inl ⟨w, p, z⟩
omit c in
/-- soundness. D holds the checker's calls and those of all steps; t is ANY tree under the root. Each bundle below t has its facts held: V held; S Signed, or linked to the kw shown. Each row word below t has verified rows. -/
theorem sound (hP : P.Ok) {r K} {l : List (StStep W)} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) (nc : NC o.H (zero o) D) (k : valid o P Hs sg d alg lk rr l) (q : ∀ s ∈ l, s.calls o d alg ⊆ D)
    (f : ∀ s ∈ l, (∀ y w, s ≠ .baseStep (.s y w)) ∧ ∀ x ∈ rws s, ρ x.2.1.ws x.2.2) (s : (DomainTagNumber.it, [t, a]) ∈ D) (e : o.H DomainTagNumber.it [t, a] ∈ l.map (·.root o)) :
    (∀ y : Body W, (unit2 o K (y.facts o P a)).2 ⊆ D → Below o D (unit2 o K (y.facts o P a)).1 t → ∀ z ∈ y.facts o P a, HeldSig o P Hs box (l.flatMap (·.base)) (Signed o P Hs ρ d alg D r) lk K z) ∧
      ∀ g kw, (1051, [g, kw]) ∈ D → Below o D (o.H 1051 [g, kw]) t → rr g kw := by
  have c : RecursiveRows.Cx o P Hs box _ D := ⟨hP.on, nc, fun _ m _ z => let ⟨u, i, j⟩ := mem_flatMap.1 m; q u i (mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)), leaf_v k⟩
  have t := Tru.read c s (truth c hd nj hr l (fun u i => ⟨fun _ j => mem_flatMap.2 ⟨u, i, j⟩, (append_subset.1 (q u i)).1⟩) f k _ e)
  refine ⟨fun y m b => held c nj hP.C.2 m (t.down c b), fun g kw m b => ?_⟩
  obtain ⟨_, _, _, -, -, -, e⟩ | ⟨_, _, -, -, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, z⟩⟩ := (t.down c b).read c m rfl <;> cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2; exact z
end LedgerRules.RecursiveRows.RecursiveSoundness.RowPred
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.RowPred.sound
