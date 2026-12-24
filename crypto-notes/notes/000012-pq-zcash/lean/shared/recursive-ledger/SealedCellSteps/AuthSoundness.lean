import SealedCellSteps.SealedCellSteps
/-! Truth of OK and PART; soundness of Au0 and Au on witnesses. -/
set_option linter.deprecated false
namespace SealedCell
open TowerField Leaf
variable {E : Env} {Q : Qy → Prop}
abbrev All (Q : Qy → Prop) (l : List Qy) : Prop := ∀ q ∈ l, Q q
/-- Q = inputs evaluated by anyone. No two under one key share a digest; none under st or td gives Z. -/
structure Inj (E : Env) (Q : Qy → Prop) : Prop where
  inj : ∀ {p q}, Q p → Q q → p.1 = q.1 → ev E p = ev E q → p.2 = q.2
  nz : ∀ {q}, Q q → q.1 = "st" ∨ q.1 = "td" → ev E q ≠ Z
theorem l_inj {a b : Dg} {x y : List K} (h : a.l ++ x = b.l ++ y) : a = b ∧ x = y := by
  simp only [D.l, List.cons_append, List.nil_append, List.cons.injEq] at h; exact ⟨D.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1, h.2.2.2.2⟩
theorem l_inj1 {a b : Dg} (h : a.l = b.l) : a = b := (l_inj (x := []) (y := []) (by simpa using h)).1
theorem l_inj2 {a b c d : Dg} (h : a.l ++ b.l = c.l ++ d.l) : a = c ∧ b = d := ⟨(l_inj h).1, l_inj1 (l_inj h).2⟩
theorem nn {k : Nat} (h : k < 2 ^ 64) : (n64 k).toNat = k := by simp only [BitVec.toNat_ofNat]; omega
theorem n64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : n64 a = n64 b) : a = b := by rw [← nn ha, h, nn hb]
theorem Inj.com (J : Inj E Q) {d m m' s s'} (p : Q (comQ E d m s)) (q : Q (comQ E d m' s')) (e : ev E (comQ E d m s) = ev E (comQ E d m' s')) : m = m' := by
  obtain ⟨a, b⟩ := l_inj (J.inj p q rfl e)
  simp only [Cell.Mask.l, List.append_assoc] at b
  have f := l_inj b; have g := l_inj2 f.2
  have : s = s' := Prod.ext f.1 (Prod.ext g.1 g.2)
  subst this; simp only [Cell.xorD, D.mk.injEq] at a
  exact D.ext (by simpa using a.1) (by simpa using a.2.1) (by simpa using a.2.2.1) (by simpa using a.2.2.2)
theorem Inj.com2 (J : Inj E Q) {d m m' s s'} (p : All Q (com2Q E d m s)) (q : All Q (com2Q E d m' s')) (e : ev E (com2 E d m s) = ev E (com2 E d m' s')) : m = m' := by
  simp only [All, com2Q, List.forall_mem_cons] at p q; exact J.inj p.2.1 q.2.1 rfl (J.com p.1 q.1 e)
theorem flat_inj {f g : Nat → Dg} : ∀ l : List Nat, (l.flatMap fun i => (f i).l) = (l.flatMap fun i => (g i).l) → ∀ i ∈ l, f i = g i
  | [], _ => by simp
  | _ :: l, h => by simp only [List.flatMap_cons] at h; exact List.forall_mem_cons.2 ⟨(l_inj h).1, flat_inj l (l_inj h).2⟩
theorem okQ_inj {m m' s s'} (a : Ok.rng s) (b : Ok.rng s') (h : (okQ m s).2 = (okQ m' s').2) : m = m' ∧ s = s' := by
  simp only [okQ, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at h
  have h1 := l_inj h.2; have h2 := l_inj h1.2; have h3 := l_inj h2.2; have h4 := l_inj2 h3.2
  obtain ⟨n, l, k⟩ := s; obtain ⟨n', l', k'⟩ := s'; simp only [Ok.rng] at *
  have := n64_inj (by omega) (by omega) h.1
  exact ⟨h1.1, by rw [D.ext h2.1 h3.1 h4.1 h4.2]; congr 1 <;> omega⟩
theorem partQ_inj {c c' a a' R R'} (x : c < 2 ^ 32) (y : c' < 2 ^ 32) (h : (partQ c a R).2 = (partQ c' a' R').2) : c = c' ∧ a = a' ∧ R = R' := by
  simp only [partQ, List.cons_append, List.nil_append, List.cons.injEq] at h
  have := n64_inj (by omega) (by omega) h.1
  exact ⟨by omega, l_inj2 h.2⟩
theorem bit_lt {m i n : Nat} (c : m < 2 ^ n) (b : m.testBit i) : i < n :=
  Nat.lt_of_not_le fun g => by rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c (Nat.pow_le_pow_right (by omega) g))] at b; cases b

variable (E Q)
/-- leaf i of the key tree kr opens to a key whose row holds on msg -/
def Signed (kr msg : Dg) (i : Nat) : Prop := ∃ kd uw p sig, idxOf p 4 = i ∧ climb E pn (ev E (plQ kd uw)) p 4 = kr ∧ Q (plQ kd uw) ∧ All Q (climbQ E pn (ev E (plQ kd uw)) p 4) ∧ E.Vf kd msg sig
def Part (msg pol : Dg) (need last : Nat) : Prop := ∃ t kr s, ∃ I : List Nat, All Q (com2Q E "pol" (polM E t kr) s) ∧ pol = ev E (com2 E "pol" (polM E t kr) s) ∧ 1 ≤ t.toNat ∧
  I.length + need = t.toNat ∧ I.Pairwise (· < ·) ∧ ∀ i ∈ I, i < last ∧ Signed E Q kr msg i
/-- pol = (alg, t, kr), t >= 1, and t distinct leaves of kr signed msg -/
def Met (msg pol : Dg) : Prop := ∃ l, Part E Q msg pol 0 l
def OkT (msg : Dg) (s : Ok) : Prop := s.rng ∧ (∀ a ∈ [s.ak.b, s.ak.c, s.ak.d], a = Z ∨ Met E Q msg a) ∧ ((s.ak.a = Z ∧ s.need = 0) ∨ Part E Q msg s.ak.a s.need s.last)
/-- y commits to two policies, both met on msg -/
def RkMet (msg y : Dg) : Prop := ∃ p0 p1 : Dg, ∃ s, All Q (com2Q E "rk" (p0.l ++ p1.l) s) ∧ y = ev E (com2 E "rk" (p0.l ++ p1.l) s) ∧ Met E Q msg p0 ∧ Met E Q msg p1
def mq (m : Fin 3 → Dg) (M : Nat × Fin 3) : Qy := msgQ (m M.2) M.1
/-- the masks L (each with its class k) partition cov -/
structure Tiles (cov : Nat) (L : List (Nat × Fin 3)) : Prop where
  cover : ∀ i, cov.testBit i ↔ ∃ M ∈ L, M.1.testBit i
  apart : L.Pairwise fun M N => ∀ i, M.1.testBit i → ¬ N.1.testBit i
def PartT (cov : Nat) (S R : Dg) : Prop := cov < 2 ^ 32 ∧ ∃ L, Tiles cov L ∧ ∀ M ∈ L, M.1 < 2 ^ 32 ∧ ∃ m, (Q (scQ m) ∧ S = ev E (scQ m) ∧ Q (mq m M)) ∧
  ∃ rk, Q (rQ rk) ∧ R = ev E (rQ rk) ∧ ∀ i, M.1.testBit i → RkMet E Q (ev E (mq m M)) (rk i)
def Td : Prop := ∃ a b, Q (tdQ a b) ∧ ev E (tdQ a b) = Z
/-- derivations of authority objects (any depth; ranks are not used; Arr passes the root, so adds nothing) -/
inductive ObjA : Dg → Prop
  | null : ObjA Z
  | au0 {msg l s} : SgRun E msg l .empty s → All Q (au0Q E msg l s) → ObjA (ev E (au0Out E msg s))
  | au {kid w} : ObjA kid → AuRel E kid w → All Q (w.Q E) → ObjA (ev E (w.out E))
  | j {k1 k2 w} : ObjA k1 → ObjA k2 → JRel E k1 k2 w → All Q (w.Q E) → ObjA (ev E (w.out E))
  | td {y} : Td E Q → ObjA y
def ObjP (y : Dg) : Prop := (∃ x w, PRel E x w ∧ All Q (PQ E x w) ∧ y = ev E x.Q) ∨ Td E Q
variable {E Q}
theorem Inj.td (J : Inj E Q) : ¬ Td E Q := fun ⟨_, _, a, b⟩ => J.nz a (.inr rfl) b
theorem idx_lt (p : Cell.Path2) : ∀ n, idxOf p n < 2 ^ n
  | 0 => by simp [idxOf]
  | n+1 => by have := idx_lt p n; unfold idxOf; cases (p n).1 <;> simp <;> omega
theorem OkT.empty {msg} : OkT E Q msg .empty := ⟨by simp [Ok.rng, Ok.empty], by simp [Ok.empty], .inl ⟨rfl, rfl⟩⟩
theorem OkT.done {msg s} (h : OkT E Q msg s) (n : s.need = 0) : ∀ a ∈ s.ak.l, a = Z ∨ Met E Q msg a :=
  List.forall_mem_cons.2 ⟨h.2.2.imp (·.1) fun p => ⟨_, n ▸ p⟩, h.2.1⟩
theorem sg_sound (J : Inj E Q) {msg g s s'} (r : SgRel E msg g s s') (q : All Q (g.Q E)) (h : OkT E Q msg s) : OkT E Q msg s' := by
  unfold SgRel at r; unfold Sg.Q at q; split at r
  · next a =>
    rw [if_pos a] at q; simp only [All, List.forall_mem_append, List.forall_mem_cons] at q
    obtain ⟨t, c, v, r⟩ := r; have il := idx_lt g.path 4
    have sg : Signed E Q g.kr msg (idxOf g.path 4) := ⟨_, _, _, _, rfl, c, q.1.2.1, q.2, v⟩
    split at r
    · obtain ⟨n, t1, rfl⟩ := r; have d := h.done n
      simp only [D.l, List.forall_mem_cons] at d
      refine ⟨by simp only [Ok.rng]; omega, by simp only [List.forall_mem_cons]; exact ⟨d.1, d.2.1, d.2.2.1, by simp⟩, .inr ⟨g.t, g.kr, _, [idxOf g.path 4], q.1.1, rfl, t1, by simp; omega, by simp, by simpa using sg⟩⟩
    · obtain ⟨e, n, l, rfl⟩ := r
      obtain ⟨t', kr, sp, I, a1, a2, a3, a4, a5, a6⟩ := h.2.2.resolve_left (by omega)
      have := J.com2 q.1.1 a1 (e.trans a2); simp only [polM, List.cons_append, List.nil_append, List.cons.injEq, true_and] at this
      have ek := l_inj1 this.2; have := h.1.1
      refine ⟨by simp only [Ok.rng]; omega, h.2.1, .inr ⟨t', kr, sp, I ++ [idxOf g.path 4], a1, a2, a3, by simp; omega, ?_, ?_⟩⟩
      · exact List.pairwise_append.2 ⟨a5, by simp, fun i m j n => by have := (a6 i m).1; simp at n; omega⟩
      · exact List.forall_mem_append.2 ⟨fun i m => ⟨by have := (a6 i m).1; show i < _ + 1; omega, (a6 i m).2⟩, by simpa [← ek] using sg⟩
  · exact r ▸ h
theorem run_sound (J : Inj E Q) {msg} : ∀ {l s s'}, SgRun E msg l s s' → All Q (l.flatMap fun g => g.1.Q E) → OkT E Q msg s → OkT E Q msg s'
  | [], _, _, r, _, h => r ▸ h
  | _ :: _, _, _, r, q, h => by simp only [All, List.flatMap_cons, List.forall_mem_append] at q; exact run_sound J r.2 q.2 (sg_sound J r.1 q.1 h)
/-- what an authority object says -/
def ATrue (E : Env) (Q : Qy → Prop) (y : Dg) : Prop := ∀ p o, Q (snQ p o) → y = ev E (snQ p o) →
  (∀ c a R, c < 2 ^ 32 → Q (partQ c a R) → p = ev E (partQ c a R) → PartT E Q c a R) ∧ ∀ m s, Ok.rng s → Q (okQ m s) → o = ev E (okQ m s) → OkT E Q m s
theorem ObjA.sound (J : Inj E Q) {y} (h : ObjA E Q y) : ATrue E Q y := by
  induction h with
  | null => exact fun p o q e => absurd e.symm (J.nz q (.inl rfl))
  | td t => exact absurd t J.td
  | @j _ _ w _ _ r q i1 i2 =>
    simp only [All, JWit.Q, List.forall_mem_cons] at q
    obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := q; obtain ⟨r1, r2, r3, r4, r5⟩ := r
    obtain ⟨-, L1, t1, f1⟩ := (i1 _ _ q3 r1).1 _ _ _ r3 q4 rfl; obtain ⟨-, L2, t2, f2⟩ := (i2 _ _ q5 r2).1 _ _ _ r4 q6 rfl
    intro p o q' e; obtain ⟨rfl, rfl⟩ := l_inj2 (J.inj q1 q' rfl e); have lt := Nat.or_lt_two_pow r3 r4
    refine ⟨fun c a R g q e => ?_, fun m s g q' e => absurd e.symm (J.nz q' (.inl rfl))⟩
    obtain ⟨rfl, rfl, rfl⟩ := partQ_inj lt g (J.inj q2 q rfl e)
    refine ⟨lt, L1 ++ L2, ⟨fun i => by simp only [Nat.testBit_or, Bool.or_eq_true, t1.cover, t2.cover, List.mem_append, or_and_right, exists_or],
      List.pairwise_append.2 ⟨t1.apart, t2.apart, fun M m N n i a b => ?_⟩⟩, List.forall_mem_append.2 ⟨f1, f2⟩⟩
    have := congrArg (·.testBit i) r5; simp [Nat.testBit_and, (t1.cover i).2 ⟨M, m, a⟩, (t2.cover i).2 ⟨N, n, b⟩] at this
  | au0 r q =>
    simp only [All, au0Q, List.forall_mem_append, List.forall_mem_cons] at q
    intro p o q' e; obtain ⟨rfl, rfl⟩ := l_inj2 (J.inj q.1.1 q' rfl e); have T := run_sound J r q.2 .empty
    exact ⟨fun c a R _ q e => absurd e.symm (J.nz q (.inl rfl)), fun m s g q' e => by obtain ⟨rfl, rfl⟩ := okQ_inj T.1 g (J.inj q.1.2.1 q' rfl e); exact T⟩
  | @au kid w _ r q ih =>
    simp only [All, AWit.Q, List.forall_mem_append, List.forall_mem_cons] at q
    obtain ⟨⟨⟨⟨⟨⟨⟨q1, q2, q3, qs, -⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩ := q
    have k := fun h : (w.onp || w.ono) = true => ih w.p w.o (q5 _ (by rw [if_pos h]; simp)) (r.kid h)
    have T0 : OkT E Q w.msg w.s := by
      have := r.ok; split at this
      · next a => exact (k (by simp [a])).2 _ _ this.2 (q7 _ (by simp [a])) this.1
      · exact this ▸ .empty
    have T := sg_sound J r.sg q8 T0
    have P0 : PartT E Q w.cov (w.M E) (w.R E) := by
      have := r.part; split at this
      · next a => exact (k (by simp [a])).1 _ _ _ this.2 (q6 _ (by simp [a])) this.1
      · exact this ▸ ⟨by omega, [], ⟨by simp, by simp⟩, by simp⟩
    have P1 : PartT E Q w.cov' (w.M E) (w.R E) := by
      unfold AWit.cov'; split
      · next a =>
        obtain ⟨c1, c2, c3, c4, c5⟩ := r.close a; obtain ⟨b, L, t, f⟩ := P0
        rw [if_pos a, List.forall_mem_cons] at q9
        refine ⟨Nat.or_lt_two_pow b c2, (w.mask, w.k) :: L, ⟨fun i => by simp only [Nat.testBit_or, Bool.or_eq_true, t.cover, List.mem_cons, exists_eq_or_imp]; exact or_comm, List.pairwise_cons.2 ⟨fun N m i a b => ?_, t.apart⟩⟩,
          List.forall_mem_cons.2 ⟨⟨c2, _, ⟨qs, rfl, q9.1⟩, _, q3, rfl, fun i b => ?_⟩, f⟩⟩
        · have := congrArg (·.testBit i) c4; simp [Nat.testBit_and, show w.mask.testBit i = true from a, (t.cover i).2 ⟨N, m, b⟩] at this
        · have d := T.done c1; obtain ⟨e1, e2, e3⟩ := c5 i b
          rw [c3] at d
          exact ⟨_, _, _, fun y m => q9.2 y (List.mem_flatMap.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 (bit_lt c2 b), b⟩, m⟩), e1, (d _ e2.2).resolve_left e2.1, (d _ e3.2).resolve_left e3.1⟩
      · exact P0
    intro p o q' e; obtain ⟨rfl, rfl⟩ := l_inj2 (J.inj q1 q' rfl e)
    refine ⟨fun c a R g q e => by obtain ⟨rfl, rfl, rfl⟩ := partQ_inj P1.1 g (J.inj q2 q rfl e); exact P1, fun m s g q' e => ?_⟩
    split at e
    · next a => obtain ⟨rfl, rfl⟩ := okQ_inj T.1 g (J.inj (q4 _ (by simp [a])) q' rfl e); exact T
    · exact absurd e.symm (J.nz q' (.inl rfl))
end SealedCell
