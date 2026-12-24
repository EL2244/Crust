import SealedCellSteps.EndToEnd
/-! Masks are bound too: one token a rung, a ref with the same policy digest, joining parts. -/
set_option linter.deprecated false
namespace SealedCell
open TowerField Leaf
variable {E : Env} {P : Par} {Q : Qy → Prop}
theorem Inj.mask (J : Inj E Q) {d m m' s s'} (p : Q (comQ E d m s)) (q : Q (comQ E d m' s')) (e : ev E (comQ E d m s) = ev E (comQ E d m' s')) : s = s' := by
  have b := (l_inj (J.inj p q rfl e)).2; simp only [Cell.Mask.l, List.append_assoc] at b
  exact Prod.ext (l_inj b).1 (Prod.ext (l_inj2 (l_inj b).2).1 (l_inj2 (l_inj b).2).2)
/-- on any two chains, tokens of one body and rung have one sibling, one amount and one Ex(seed) -/
theorem token {A B x y} {t u : Tx} (J : Inj E Q) (a : t.OK E P Q A x) (b : u.OK E P Q B y) (e : t.cells = u.cells) (j : t.j = u.j) (z : t.j ≠ 0) :
    t.sib = u.sib ∧ P.exg t.seed = P.exg u.seed ∧ n64 (t.rung P x) = n64 (u.rung P y) := by
  obtain ⟨c, cs, ec⟩ := List.exists_cons_of_ne_nil a.c1.1; have z' : u.j ≠ 0 := j ▸ z
  have k := (a.tok z c (by rw [ec]; rfl)).symm.trans (b.tok z' c (by rw [← e, ec]; rfl))
  have p := a.q; have q := b.q; simp only [All, Tx.Q, if_neg z, if_neg z', List.forall_mem_append, List.forall_mem_cons] at p q
  have p1 := p.1.2.1; have q1 := q.1.2.1; unfold Tx.tokQ at k p1 q1; rw [← j] at k q1; split at k
  · next w => rw [if_pos w] at p1 q1; have := l_inj2 (J.inj p1 q1 rfl k); exact ⟨this.2, J.mask p.1.2.2.1 q.1.2.2.1 this.1, cv_inj J p.1.2.2.1 q.1.2.2.1 this.1⟩
  · next w => rw [if_neg w] at p1 q1; have := l_inj2 (J.inj p1 q1 rfl k); exact ⟨this.1, J.mask p.1.2.2.1 q.1.2.2.1 this.2, cv_inj J p.1.2.2.1 q.1.2.2.1 this.2⟩
/-- the same pol gives the same t, key root and mask; kmax follows if the mask binds the account text -/
theorem same_ref {a r : Acct} (J : Inj E Q) (p : All Q (a.qs E)) (q : All Q (r.qs E)) (e : r.pol E = a.pol E) : r.t = a.t ∧ r.kr E = a.kr E ∧ r.s = a.s := by
  simp only [All, Acct.qs, List.forall_mem_append] at p q
  have k := J.com2 q.1.1 p.1.1 e; simp only [polM, List.cons_append, List.nil_append, List.cons.injEq, true_and] at k
  exact ⟨k.1, l_inj1 k.2, J.mask (q.1.1 _ (.head _)) (p.1.1 _ (.head _)) e⟩
/-- the inputs of one J for each further part -/
def joinQ (E : Env) (M R : Dg) : Nat → List Nat → List Qy
  | _, [] => []
  | c, d :: l => JWit.Q E ⟨Z, Z, M, R, c, d⟩ ++ joinQ E M R (c ||| d) l
/-- joining: parts with disjoint masks on one (M, R) join, in any number, on just those inputs -/
theorem join {M R} : ∀ (l : List Nat) c, All Q (joinQ E M R c l) → c < 2 ^ 32 → ObjA E Q (ev E (snQ (ev E (partQ c M R)) Z)) → (c :: l).Pairwise (· &&& · = 0) →
    (∀ d ∈ l, d < 2 ^ 32 ∧ ObjA E Q (ev E (snQ (ev E (partQ d M R)) Z))) → ObjA E Q (ev E (snQ (ev E (partQ (l.foldl (· ||| ·) c) M R)) Z))
  | [], _, _, _, o, _, _ => o
  | d :: l, c, q, b, o, p, h => by
    simp only [List.pairwise_cons, List.forall_mem_cons] at p h; rw [All, joinQ, List.forall_mem_append] at q
    exact join l _ q.2 (Nat.or_lt_two_pow b h.1.1) (.j (w := ⟨Z, Z, M, R, c, d⟩) o h.1.2 ⟨rfl, rfl, b, h.1.1, p.1.1⟩ q.1)
      (List.pairwise_cons.2 ⟨fun e m => by rw [Nat.and_or_distrib_right, p.1.2 e m, p.2.1 e m]; rfl, p.2.2⟩) h.2
/-- issuance caps the pool while ext, the transparent balance, is not negative (premise) -/
theorem cap {A s} (r : Reach E P Q A s) (x : 0 ≤ s.ext) : s.pool ≤ (((List.range s.ctx.length).map P.subsidy).sum : Nat) := by have := r.books; omega
theorem cap_le {p : Press} (h : p.OK E P Q) : p.cap ≤ 3 * p.phi := by
  unfold Press.cap on; split
  · next z => have := h.a4 z; omega
  · omega
/-- whoever opens the leaf of an output opens the pk and value the device computed; an own output opens under home only, and home can open it -/
theorem owner (J : Inj E Q) {o : Out} {a nf cm amt} (i : o.Is E Q nf cm) (w : o.Own E Q a) (q : Q (leafQ cm 0 amt 0 0)) :
    (o.own → (o.note E a nf amt).lam E = ev E (leafQ cm 0 amt 0 0)) ∧ ∀ M, Opens E Q M → M.lam E = ev E (leafQ cm 0 amt 0 0) →
      ev E (com2 E "pk" (M.pkM E) M.sbl) = o.pk ∧ M.val = o.v.toNat - amt.toNat ∧ (o.own → M.pol = a.pol E ∧ M.nk = a.nk) := by
  refine ⟨fun z => by rw [i.2, (w z).1]; rfl, fun M h e => ?_⟩
  have v := VL_open J h; rw [e, VL_leaf J q, if_pos (by decide), i.2, (VC_cm J i.1).1] at v
  simp only [Opens, All, Note.Q, List.forall_mem_append, List.forall_mem_cons] at h
  have b := J.com2 h.1.1.2 i.1 ((l_inj (J.inj h.1.1.1.2.1 q rfl e)).1.trans i.2)
  simp only [Note.cmIn, cmM, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc, true_and] at b
  have b := (l_inj2 (l_inj b.2).2).2
  refine ⟨b, v.symm, fun z => ?_⟩; obtain ⟨u, t⟩ := w z; rw [All, List.forall_mem_append] at t
  have := l_inj2 (J.com2 h.2 t.2 (l_inj2 (J.com2 h.1.2 t.1 (b.trans u))).1); exact ⟨this.2, this.1⟩
/-- what the chain holds for output o of a screen -/
def Lands (E : Env) (Q : Qy → Prop) (s : Led) (o : Out) (a : Acct) (nf : Dg) (amt : Nat) : Prop := amt ≤ o.v.toNat ∧
  ∃ y ∈ s.leaves, y = ev E (leafQ (ev E (com2 E "cm" (cmM o.v nf o.rcm o.pk) o.s)) 0 (n64 amt) 0 0) ∧ (o.own → (o.note E a nf (n64 amt)).lam E = y) ∧
  ∀ M, Opens E Q M → M.lam E = y → ev E (com2 E "pk" (M.pkM E) M.sbl) = o.pk ∧ M.val = o.v.toNat - amt ∧ (o.own → M.pol = a.pol E ∧ M.nk = a.nk)
/-- outputs: kept and named lines are leaves of the shown value and owner; only output 0 loses the bump -/
theorem lands (J : Inj E Q) {A s M i c} {u : Ctx × Tx} {p : Press} (t : u.2.OK E P Q A u.1) (l : ∀ q ∈ outQ (u.2.rung P u.1) (cms u.2.cells), ev E q ∈ s.leaves) (h : p.OK E P Q) (o : p.On P u.1 u.2 M) (b : p.mask.testBit i) (e : u.2.cells[i]? = some c) :
    Lands E Q s (p.o0 i) p.home c.nf0 (if i = 0 then u.2.rung P u.1 else 0) ∧ Lands E Q s (p.o1 i) p.home c.nf1 0 := by
  obtain ⟨_, -, -, r1, r2⟩ := tx_loc J t
  have q : All Q _ := fun q m => t.q q (List.mem_append_right _ m)
  obtain ⟨-, -, i0, i1⟩ := h.a2 i c b (o.1 ▸ e); obtain ⟨w0, w1⟩ := h.a3.2 i b
  obtain ⟨c0, cs, ec⟩ := List.exists_cons_of_ne_nil t.c1.1; rw [ec] at l q e r2
  have tl : ∀ {o : Out} {nf y}, y ∈ c0.cm1 :: cms cs → o.Is E Q nf y → o.Own E Q p.home → Lands E Q s o p.home nf 0 := fun n i w =>
    have n := List.mem_cons_of_mem (leafQ c0.cm0 0 (n64 (u.2.rung P u.1)) 0 0) (List.mem_map_of_mem (f := (leafQ · 0 0 0 0)) n); ⟨Nat.zero_le _, _, l _ n, by rw [i.2]; rfl, owner J i w (q _ n)⟩
  cases i with
  | zero =>
    cases e; have k := owner J i0 w0 (q _ (.head _)); rw [nn (by omega)] at k
    exact ⟨⟨by have := (r2 _ rfl).1; rwa [i0.2, (VC_cm J i0.1).1] at this, _, l _ (.head _), by rw [i0.2]; rfl, k⟩, tl (.head _) i1 w1⟩
  | succ i =>
    have n : c ∈ cs := List.mem_of_getElem? e
    exact ⟨tl (.tail _ (List.mem_flatMap.2 ⟨c, n, .head _⟩)) i0 w0, tl (.tail _ (List.mem_flatMap.2 ⟨c, n, .tail _ (.head _)⟩)) i1 w1⟩
theorem out_mem {a i c} : ∀ {l : List Cl}, l[i]? = some c → leafQ c.cm0 0 (n64 (if i = 0 then a else 0)) 0 0 ∈ outQ a (cms l) ∧ leafQ c.cm1 0 0 0 0 ∈ outQ a (cms l)
  | c0 :: cs, e => by
    have tl : ∀ {y}, y ∈ c0.cm1 :: cms cs → leafQ y 0 0 0 0 ∈ outQ a (cms (c0 :: cs)) := fun n => .tail _ (List.mem_map_of_mem (f := (leafQ · 0 0 0 0)) n)
    cases i with
    | zero => cases e; exact ⟨.head _, tl (.head _)⟩
    | succ i => have n : c ∈ cs := List.mem_of_getElem? e; exact ⟨tl (.tail _ (List.mem_flatMap.2 ⟨c, n, .head _⟩)), tl (.tail _ (List.mem_flatMap.2 ⟨c, n, .tail _ (.head _)⟩))⟩
/-- what the chain takes in the cells of the mask: the notes behind their nullifiers, and with cell 0 the transparent inputs -/
noncomputable def Press.taken (E : Env) (Q : Qy → Prop) (p : Press) (tx : Tx) : Int :=
  p.sum (fun i => VN E Q (tx.cells.getD i default).nf0 + VN E Q (tx.cells.getD i default).nf1) + on p.head tx.xin
/-- what the chain gives back: the leaves of the own outputs (which open under home, by lands), after the bump -/
noncomputable def Press.returned (E : Env) (P : Par) (Q : Qy → Prop) (p : Press) (x : Ctx) (tx : Tx) : Int := p.sum fun i =>
  on (p.o0 i).own (VL E Q (ev E (leafQ (tx.cells.getD i default).cm0 0 (n64 (if i = 0 then tx.rung P x else 0)) 0 0))) + on (p.o1 i).own (VL E Q (ev E (leafQ (tx.cells.getD i default).cm1 0 0 0 0)))
theorem cost0 (J : Inj E Q) {A x M} {tx : Tx} {p : Press} (t : tx.OK E P Q A x) (h : p.OK E P Q) (o : p.On P x tx M) (b : p.b = tx.unit P x) :
    p.taken E Q tx - p.returned E P Q x tx ≤ p.named + p.share + p.cap ∧ p.cap ≤ 3 * tx.phi P x ∧
    p.share = p.sum (fun _ => 2 * tx.unit P x) + on p.head ((3 + tx.nX) * tx.unit P x : Nat) := by
  have l := loss J t h o; have e := o.1; obtain ⟨_, -, -, r1, r2⟩ := tx_loc J t
  have g : ∀ i < p.eff.cells.length, tx.cells[i]? = some (tx.cells.getD i default) := fun i l => by rw [e] at l; simp [List.getD, l]
  have k1 : p.taken E Q tx = p.inn := by
    rw [Press.taken, Press.inn, Press.sum, Press.sum, S_congr _ fun i l => ?_, e]
    cases z : p.mask.testBit i; rfl
    obtain ⟨s1, s2, -⟩ := screen J h z (c := tx.cells.getD i default) (by rw [e]; exact g i l); rw [s1, s2]
  obtain ⟨n, en⟩ : ∃ n, p.eff.cells.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 (e ▸ t.c1.1))).symm⟩
  have k2 : p.returned E P Q x tx + on p.head (tx.rung P x) = p.own := by
    rw [← S_first (y := on p.head _) n, ← en, Press.returned, Press.own, Press.sum, Press.sum, ← S_add]; refine S_congr _ fun i l => ?_
    cases z : p.mask.testBit i
    · cases i <;> simp [on, Press.head, z]
    obtain ⟨-, -, s3, s4⟩ := screen J h z (c := tx.cells.getD i default) (by rw [e]; exact g i l); obtain ⟨m0, m1⟩ := out_mem (a := tx.rung P x) (g i l)
    rw [VL_leaf J (t.q _ (List.mem_append_right _ m0)), VL_leaf J (t.q _ (List.mem_append_right _ m1)), if_pos (show (0 : K).toNat = 0 from rfl), if_pos (show (0 : K).toNat = 0 from rfl), s3, s4]
    cases i with
    | zero =>
      have := (r2 _ (by rw [List.head?_eq_getElem?]; exact g 0 l)).1; rw [s3] at this
      rw [if_pos rfl, nn (by omega), (h.a4 z).1]; simp [on, Press.head, z]; omega
    | succ i => simp [on]
  have := cap_le h; have : p.phi = tx.phi P x := by rw [Press.phi, b, e]; rfl
  exact ⟨by omega, by omega, by rw [Press.share, b, e]⟩
/-- an approval costs, in values on the chain, at most the named lines, the mask's share of the fee and the cap, whatever token the transaction is mined with; and every output on the screen is made -/
theorem cost (J : Inj E Q) {A s u M} {p : Press} (r : Reach E P Q A s) (m : u ∈ s.acc) (h : p.OK E P Q) (o : p.On P u.1 u.2 M) (b : p.b = u.2.unit P u.1) :
    p.taken E Q u.2 - p.returned E P Q u.1 u.2 ≤ p.named + p.share + p.cap ∧ p.cap ≤ 3 * u.2.phi P u.1 ∧ p.share = p.sum (fun _ => 2 * u.2.unit P u.1) + on p.head ((3 + u.2.nX) * u.2.unit P u.1 : Nat) ∧
    ∀ i c, p.mask.testBit i → u.2.cells[i]? = some c → Lands E Q s (p.o0 i) p.home c.nf0 (if i = 0 then u.2.rung P u.1 else 0) ∧ Lands E Q s (p.o1 i) p.home c.nf1 0 :=
  have ⟨a, b, c⟩ := cost0 J (r.acc u m).2.1 h o b; ⟨a, b, c, fun _ _ => lands J (r.acc u m).2.1 (r.acc u m).2.2 h o⟩
/-- on any cover (so on any branch): t distinct KEYS, the mask holds the cell, the class is within the enrolled kmax if pol's mask binds it -/
theorem pressed (J : Inj E Q) {x tx L N log att} {a : Acct} {leak : List Nat} (C : Cover E P Q x tx L) (o : Opens E Q N) (n : N.nf E ∈ nfs tx.cells) (e : N.pol = a.pol E) (q : All Q (a.qs E))
    (H : ∀ j < a.n, j ∉ leak → Honest E P Q log att (a.kd j) x tx) (d : ∀ i < a.n, ∀ j < a.n, a.kd i = a.kd j → i = j) (k : ∀ p ∈ log, ∀ r ∈ p.refs, r.s = a.s → r.kmax = a.kmax) :
    ∃ M ∈ L, (∃ i c, M.1.testBit i ∧ tx.cells[i]? = some c ∧ (N.nf E = c.nf0 ∨ N.nf E = c.nf1)) ∧ ∃ I : List Nat, I.length = a.t.toNat ∧ (I.map a.kd).Nodup ∧ (leak.length < a.t.toNat → ∃ j ∈ I, j ∉ leak) ∧
      ∀ j ∈ I, j ∉ leak → M.2.val ≤ a.kmax ∧ ∃ p ∈ log, p.key = a.kd j ∧ p.OK E P Q ∧ p.On P x tx M := by
  obtain ⟨c, mc, n'⟩ := List.mem_flatMap.1 n; obtain ⟨i, il, ec⟩ := List.getElem_of_mem mc; obtain ⟨M, mM, b⟩ := (C.cover i).1 il
  have ec : tx.cells[i]? = some c := by simp [il, ec]
  have n' : N.nf E = c.nf0 ∨ N.nf E = c.nf1 := by simpa using n'
  obtain ⟨I, i1, i2, i3, i4⟩ := authority J C mM b ec o n' e q H
  refine ⟨M, mM, ⟨i, c, b, ec, n'⟩, I, i1, List.pairwise_map.2 (i2.imp_of_mem fun u v ne z => ne (d _ (i4 _ u).1 _ (i4 _ v).1 z)), i3, fun j u v => ?_⟩
  obtain ⟨p, p1, p2, p3, p4, r, r1, r2, r3⟩ := (i4 j u).2 v
  exact ⟨k p p1 r r1 (same_ref J q (p3.key.2 r r1) r2).2.2 ▸ r3, p, p1, p2, p3, p4⟩
end SealedCell
