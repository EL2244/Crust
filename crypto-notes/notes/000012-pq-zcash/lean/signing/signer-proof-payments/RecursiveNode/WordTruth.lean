import RecursiveNode.TruthSoundness
import RecursiveNode.LaidOutNatural
import LedgerRules.SafeBytes
import LedgerRules.ProfileRefine
import LedgerRules.QuorumAuthority
/-! With V leaves, nodes, re and rl only, every word below a root is true under its tag. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (d : Nat) (rr : W → W → Bool) (D : Cs W)
/-- for every policy p that opens au beside the recursive design's calls of D with no collision: max(t, 1) - n distinct places, set in m, have Q on their tk -/
def MetU (Q : W → Prop) (n : U) (m : Nat → Bool) (au : W) : Prop := ∀ D', (∀ c ∈ D, ledgerTag c.1 → c ∈ D') → NC o.H (zero o) D' → ∀ p : Quo W, polQ o d 1 p ⊆ D' → p.au o d = au →
  ∃ s : List Nat, s.Nodup ∧ max p.t.toNat 1 = n.toNat + s.length ∧ ∀ i ∈ s, m i = true ∧ ∃ k, p.ks[i]? = some k ∧ Q k.2
/-- a blind of k has Z -/
def Op (Z : W → Prop) (k : W) : Prop := ∃ al, (202, [al, k]) ∈ D ∧ Z (o.H 202 [al, k])
/-- v names (u, x); each place has a record on the label x, or is linked to u -/
def FinU (au v : W) : Prop := ∃ u x c k, (1071, [u, x, c, k]) ∈ D ∧ v = o.H 1071 [u, x, c, k] ∧ MetU o d D (Op o D fun y => rr x y ∨ y = u) 0 (fun _ => true) au
def LeafU (A v : W) : Prop := ∃ au z r bl c, bl.length = P.C ∧ oaC o P au z r bl 0 c ⊆ D ∧ A = openA (val o) P au z r bl 0 c ∧ (∃ u x k, (1071, [u, x, (val o).n c, k]) ∈ D ∧ v = o.H 1071 [u, x, (val o).n c, k]) ∧ FinU o d rr D au v
def XU (c : Call W) : Prop := (∃ n m a x, c = (1074, [(val o).n2 n m, a, x]) ∧ MetU o d D (Op o D (rr x ·)) n m.toNat.testBit a) ∨ (∃ a v, c = (1072, [a, v]) ∧ FinU o d rr D a v) ∨
  (∃ a v, c = (1050, [a, v]) ∧ LeafU o P d rr D a v) ∨ ∃ f k, c = (1051, [f, k]) ∧ rr f k
def StStep.hu : StStep W → Prop
  | .baseStep (.s ..) | .g .. | .r .. | .l .. | .e .. => False | _ => True
variable {o P d rr D}
theorem MetU.imp {Q Q' n m m' a} (h : MetU o d D Q n m a) (q : ∀ k, Q k → Q' k) (g : ∀ i, m i = true → m' i = true) : MetU o d D Q' n m' a := fun D' x y p u v =>
  (h D' x y p u v).imp fun _ z => ⟨z.1, z.2.1, fun i j => ⟨g _ (z.2.2 i j).1, (z.2.2 i j).2.imp fun _ w => ⟨w.1, q _ w.2⟩⟩⟩
theorem hot_no : ∀ (s : List Bool) j, (hot (val o) false s)[j]? = if j < 2 ^ s.length then some false else none
  | [], 0 => rfl
  | [], j + 1 => by simp [hot]
  | s :: r, j => by
    rw [hot, pair_get, hot_no r, length_cons, Nat.pow_succ]
    by_cases c : j / 2 < 2 ^ r.length
    · rw [ite_eq_left c, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right c, ite_eq_right (by omega)]; rfl
theorem bits_bit {m : List Bool} (l : m.length ≤ 64) (i) : ((val o).bits m).toNat.testBit i = m.getD i false := by
  rw [← bit_of]; exact congrArg (·.testBit i) (UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ofBits_lt m) (Nat.pow_le_pow_right (by decide) l))))
variable {h : Hu W} {Q : W → Prop} (pc : polC o h.d 1 (h.v.n 2) (h.v.w 1) (h.v.w 2) ∈ D)
include pc
theorem link_ok {j a n m} (l : m.length = 2 ^ h.d) (k : ∀ c ∈ (linkU (val o) h.v h.d j a n m).1, c.2.ok = true) (s : h.lkC o a ⊆ D) (q : h.v.b a → Q (h.v.w a)) (z : MetU o h.d D Q n (m.getD · false) (auU (val o) h.v h.d)) :
    let y := (linkU (val o) h.v h.d j a n m).2; y.2.length = 2 ^ h.d ∧ MetU o h.d D Q y.1 (y.2.getD · false) (auU (val o) h.v h.d) := by
  simp only [linkU, forall_mem_cons, forall_mem_map, Chk.ok, Hu.lkC, cons_subset] at k s ⊢
  have e : ((pth h.v (a + 3) h.d).map (·.1)).length = h.d := by simp [pth]
  have ix := ofBits_idx (pth h.v (a + 3) h.d); have lt := ofBits_lt ((pth h.v (a + 3) h.d).map (·.1)); rw [e] at lt
  have gz : ∀ j, ((hot (val o) (h.v.b a) ((pth h.v (a + 3) h.d).map (·.1))).zip m)[j]? = if j < 2 ^ h.d then some (h.v.b a && j == ofBits ((pth h.v (a + 3) h.d).map (·.1)), m.getD j false) else none := fun j => by
    rw [List.zip, List.getElem?_zipWith]; cases h.v.b a <;> simp only [hot_no, hot_get, e] <;> by_cases c : j < 2 ^ h.d <;> simp [c, l]
  generalize (hot ..).zip m = y at k gz; generalize ofBits _ = i at ix lt gz
  have ln : y.length = 2 ^ h.d := Nat.le_antisymm (List.getElem?_eq_none_iff.1 ((gz _).trans (ite_eq_right (Nat.lt_irrefl _)))) (by have := (List.getElem?_eq_some_iff.1 ((gz (2 ^ h.d - 1)).trans (ite_eq_left (by omega)))).1; omega)
  have g : ∀ j, (m.getD j false = true ∨ h.v.b a ∧ j = i) → (y.map fun x => (val o).or x.2 x.1).getD j false = true := fun j u => by
    have : j < 2 ^ h.d := u.elim (fun u => l ▸ Decidable.by_contra fun n => by simp [getD, getElem?_eq_none (Nat.le_of_not_lt n)] at u) (·.2 ▸ lt)
    rw [getD, getElem?_map, gz, ite_eq_left this]; simpa [val] using u
  refine ⟨by rwa [length_map], fun D' x nc p u v => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := z D' x nc p u v
  cases b : h.v.b a <;> simp only [b, Bool.not_true, Bool.false_or, beq_iff_eq, forall_const, true_and] at k q g gz
  · exact ⟨t, t1, by simpa [val, ofBits] using t2, fun j w => ⟨g j (.inl (t3 j w).1), (t3 j w).2⟩⟩
  simp only [polQ, cons_subset, append_subset] at u
  have r := (cons.inj (cons.inj (nc.args u.1 (x _ pc (show ledgerTag DomainTagNumber.au by decide)) v).2).2).1
  have w := nc.climb (fun _ c => x _ (s.2.2 c) ((show Tg (climbC o DomainTagNumber.kn _ _) from Tg_map) _ c)) u.2.1 (by simp [pth]) (by rw [← climb_val, ← root_tr]; exact k.1.trans r.symm)
  rw [getD_eq_getElem?_getD, ← ix] at w; have u2 := x _ s.2.1 (show ledgerTag DomainTagNumber.kl by decide)
  have c := k.2.2 _ (mem_of_getElem? ((gz i).trans (ite_eq_left lt))); have f := k.2.1
  simp [val, Alg.le] at c f; replace f : 1 ≤ n.toNat := Nat.pos_of_ne_zero fun e => f (UInt64.toNat_inj.1 e)
  refine ⟨i :: t, nodup_cons.2 ⟨fun j => by simpa [c] using (t3 _ j).1, t1⟩, ?_, forall_mem_cons.2 ⟨⟨g _ (.inr rfl), ?_⟩, fun j w => ⟨g j (.inl (t3 j w).1), (t3 j w).2⟩⟩⟩
  · show _ = (n - 1).toNat + (t.length + 1); rw [UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.2 f)]; simp; omega
  · cases y : p.ks[i]? with
    | none => simp [Quo.lv, y] at w; exact (nc.ne u2 w).elim
    | some e => simp [Quo.lv, y] at w; exact ⟨e, rfl, (cons.inj (cons.inj (nc.args u2 (u.2.2 (mem_map_of_mem (mem_of_getElem? y))) w).2).2).1 ▸ q⟩
theorem pay_ok : ∀ l n m, m.length = 2 ^ h.d → (∀ c ∈ (payU (val o) h.v h.d l n m).1, c.2.ok = true) → (∀ a ∈ l, h.lkC o a ⊆ D ∧ (h.v.b a → Q (h.v.w a))) → MetU o h.d D Q n (m.getD · false) (auU (val o) h.v h.d) →
    let y := (payU (val o) h.v h.d l n m).2; y.2.length = 2 ^ h.d ∧ MetU o h.d D Q y.1 (y.2.getD · false) (auU (val o) h.v h.d)
  | [], _, _, l, _, _, z => ⟨l, z⟩
  | a :: r, n, m, l, k, s, z => have k := forall_mem_append.1 k; have s := forall_mem_cons.1 s; have y := link_ok pc l k.1 s.1.1 s.1.2 z; pay_ok r _ _ y.1 k.2 s.2 y.2
omit pc
theorem chU_val : ∀ l x, chU (val o) h.v x l = (chain o x ((l.map fun a => ((h.v.w 0, uU (val o) h.v a), h.v.b a)).map fun x => (o.H 1051 [x.1.1, x.1.2], x.2))).1
  | [], _ => rfl | _ :: l, _ => chU_val l _
variable {Hs Au us Sg} {a t : W} (c : RecursiveRows.Cx o P Hs Au us D) (nj : ChainCircuits.NumInj o)
include c
theorem chain_dn {X} : ∀ l (x : W), (chain o x l).2 ⊆ D → El o P us D Sg X a (chain o x l).1 → El o P us D Sg X a x ∧ ∀ y ∈ l, y.2 → El o P us D Sg X a y.1
  | [], _, _, e => ⟨e, nofun⟩
  | (y, false) :: l, x, s, e => (chain_dn l _ (cons_subset.1 s).2 e).imp_right fun z => forall_mem_cons.2 ⟨nofun, z⟩
  | (y, true) :: l, x, s, e => have z := chain_dn l _ (cons_subset.1 s).2 e; have w := z.1.open c true (cons_subset.1 s).1; ⟨w.1, forall_mem_cons.2 ⟨fun _ => w.2, z.2⟩⟩
theorem El.rd {X k ws} (e : El o P us D Sg X a (o.H k ws)) (m : (k, ws) ∈ D) (g : 1040 < k) : X (k, ws) := by
  obtain ⟨_, _, _, -, -, -, q⟩ | ⟨_, _, -, -, q⟩ | ⟨_ | _, _, _, -, -, q⟩ | ⟨-, z⟩ := e.read c m rfl
  all_goals first | exact z | cases (Prod.mk.inj q).1; exact absurd g (by decide)
theorem El.rcd {f k} (e : El o P us D Sg (XU o P d rr D) a (o.H 1051 [f, k])) (m : (1051, [f, k]) ∈ D) : rr f k := by
  obtain ⟨_, _, _, _, q, -⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, z⟩ := e.rd c m (by decide) <;> cases q; exact z
omit c in
theorem ra_el {q} (s : raC o q ⊆ D) (k : ∀ x ∈ q, rr x.1.1 x.1.2) : El o P us D Sg (XU o P d rr D) a (raL o q).1 := chain_el _ _ (append_subset.1 s).1 .z (forall_mem_map.2 fun x n =>
  .k (c := (1051, _)) ((append_subset.1 s).2 (mem_map_of_mem n)) (by simp) (.inr (.inr (.inr ⟨_, _, rfl, k x n⟩))))
include nj
/-- the head: the state word is true, and so is the l word of each leaf that joins -/
theorem head_ok (hd : d ≤ 6) {w : Re W} (s : h.calls o w.lv.length ⊆ D) (k : h.ok o P d rr w) (e : El o P us D Sg (XU o P d rr D) a w.t) :
    (∀ x ∈ w.lv, x.e → XU o P d rr D x.dl) ∧ El o P us D Sg (XU o P d rr D) a (stU (val o) h.v h.d h.g h.k) := by
  simp only [Hu.ok, Hu.calls, headU, Bool.and_eq_true, beq_iff_eq, all_eq_true, forall_mem_cons, forall_mem_append, cons_append, cons_subset, append_subset, Chk.ok] at k s
  obtain ⟨⟨⟨⟨⟨rfl, kC⟩, k0⟩, k1, k2, k3, k4, k5, k6, k7, k8⟩, k9, ka⟩, kb⟩ := k; obtain ⟨s1, s2, s3, s4, s5, ⟨⟨⟨s6, s7⟩, s8⟩, s9⟩, sa⟩ := s
  replace e := slot_el c k0 s6 e
  have lk : ∀ i ≤ h.g, h.lkC o (lkU h.d i) ⊆ D := fun i l _ z => s9 (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_range.2 (Nat.lt_succ_of_le l)), z⟩)
  have p2 : 2 ^ h.d ≤ 64 := Nat.pow_le_pow_right (i := h.d) (j := 6) (by decide) hd
  have ml : (mkU h.v h.d).length = 2 ^ h.d := by simp [mkU]
  have f := (chain_dn (Sg := Sg) (a := a) c _ _ (append_subset.1 s8).1 ((ka.trans ((eq_of_beq k3).trans (chU_val ..))) ▸ ra_el (d := h.d) s7 k9 :)).2
  obtain ⟨y1, y2⟩ := pay_ok (Q := Op o D (rr (h.v.w 0) ·)) s5 _ _ _ ml k7 (forall_mem_map.2 fun i m => have l := lk i (Nat.le_of_lt (mem_range.1 m)); have m := mem_map_of_mem (f := fun a => ((h.v.w 0, uU (val o) h.v a), h.v.b a)) (mem_map_of_mem (f := lkU h.d) m)
      ⟨l, fun b => ⟨_, l (.head _), (f _ (mem_map_of_mem m) b).rcd c ((append_subset.1 s8).2 (mem_map_of_mem m))⟩⟩) (by
    cases b : h.v.b 0 <;> simp only [b, Bool.not_true, Bool.false_or, beq_iff_eq] at k1 k2
    · refine fun D' x nc p u v => ⟨[], .nil, ?_, nofun⟩
      rw [(nj.pk (cons.inj (nc.args (u (.head _)) (x _ s5 (show ledgerTag DomainTagNumber.au by decide)) v).2).1).1]
      simp only [val, Bool.false_eq_true, ite_false, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]; split <;> simp at * <;> omega
    · obtain ⟨_, _, _, _, q, z⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, -⟩ := (k1 ▸ e :).rd c s1 (by decide) <;> cases (Prod.mk.inj q).1
      simp only [Prod.mk.injEq, cons.injEq, true_and, and_true] at q
      obtain ⟨rfl, rfl, -⟩ := nj.pk q.1; obtain ⟨-, rfl, rfl⟩ := q
      exact z.imp (fun _ => id) fun i u => by rw [← bits_bit (o := o) (ml ▸ p2), ← eq_of_beq k2]; exact u)
  have fn : hdU (val o) h.v = true → FinU o h.d rr D (auU (val o) h.v h.d) (vU (val o) h.v h.k) := fun b => by
    rcases Bool.or_eq_true_iff.1 b with b | b <;> simp only [b, Bool.not_true, Bool.false_or, beq_iff_eq] at k5 k6
    · obtain ⟨_, _, _, _, q, -⟩ | ⟨_, _, q, z⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, -⟩ := (k6 ▸ e :).rd c s3 (by decide) <;> cases q; exact z
    · have l := lk _ (Nat.le_refl _)
      exact ⟨_, _, _, _, s4, rfl, (k5 ▸ (link_ok (Q := Op o D fun y => rr (h.v.w 0) y ∨ y = h.v.w 4) s5 y1 k8 l (fun b => ⟨_, l (.head _), .inr (eq_of_beq (by rwa [b] at k4)).symm⟩) (y2.imp (fun _ => .imp fun _ => .imp_right .inl) fun _ => id)).2).imp (fun _ => id) fun _ _ => rfl⟩
  refine ⟨fun x m b => ?_, ?_⟩
  · obtain ⟨i, g⟩ := getElem?_of_mem m; have z := kb (x, i) (mem_zipIdx_iff_getElem?.2 g)
    simp only [b, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at z
    have r : ∀ al l, rkOf (val o) P al l = o.H DomainTagNumber.rk (al :: l) := fun _ _ => by rw [rkOf, funext (u_on c.on _), map_id']; rfl
    refine .inr (.inr (.inl ⟨_, _, rfl, _, h.v.w (lfU h.d h.g h.C i + 1), h.v.w (lfU h.d h.g h.C i + 2), blU h.v h.C (lfU h.d h.g h.C i), h.v.n 3, by simp [blU, kC], ?_, ?_, ⟨_, _, _, s4, z.2⟩, z.2 ▸ fn z.1.1⟩))
    · simp only [oaC, rkC, alOf, r, u_on c.on]; exact fun _ z => sa (mem_flatMap.2 ⟨i, mem_range.2 (List.getElem?_eq_some_iff.1 g).1, z⟩)
    · simp only [openA, r, u_on c.on]; exact z.1.2
  · show El _ _ _ _ _ _ _ (if _ then _ else _); split
    · exact .k s3 (by simp) (.inr (.inl ⟨_, _, rfl, fn ‹_›⟩))
    · exact .k s2 (by simp [Hu.okC]) (.inl ⟨_, _, _, _, rfl, y2.imp (fun _ => id) fun i u => (bits_bit (y1 ▸ p2) i).trans u⟩)
theorem truthU (hd : d ≤ 6) {sg lk alg} : ∀ l : List (StStep W), (∀ s ∈ l, s.base ⊆ us ∧ s.own o d alg ⊆ D ∧ s.hu) → valid o P Hs sg d alg lk rr l → ∀ z ∈ l.map (·.root o), Tru o P us D Sg (XU o P d rr D) z
  | [], _, _ => nofun
  | s :: l, m, k => by
    have ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; have ⟨⟨m, q, u⟩, m'⟩ := forall_mem_cons.1 m
    have ih := truthU hd l m' k'
    refine forall_mem_cons.2 ⟨?_, ih⟩
    cases s with
    | baseStep s =>
      have m := m (.head _); have q := c.sub _ m
      refine .inr ⟨_, _, rfl, ?_⟩
      cases s with
      | v x w => exact ⟨q (.head _), .v m (nil_subset _) rfl⟩
      | s y w => cases u
      | n g rs w =>
        simp only [StStep.ok, Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem] at k
        exact ⟨q (.tail _ (.head _)), node_el c m k.2 fun r n => ih r (k.1 r n)⟩
    | a y => exact .inr ⟨_, _, rfl, q (.head _), ra_el (cons_subset.1 q).2 (all_eq_true.1 k)⟩
    | u kid w h =>
      simp only [StStep.ok, Bool.and_eq_true, contains_iff_mem] at k
      exact hu_el c m q k.1.2 (ih _ k.1.1) (head_ok c nj hd (fun _ z => q (mem_append_right _ z)) k.2)
    | _ => cases u
omit c
/-- t is ANY tree under a derived root -/
theorem soundU (hP : P.Ok) (hd : d ≤ 6) {sg lk alg} {l : List (StStep W)} (nc : NC o.H (zero o) D) (k : valid o P Hs sg d alg lk rr l) (q : ∀ s ∈ l, s.calls o d alg ⊆ D ∧ s.hu) (s : (DomainTagNumber.it, [t, a]) ∈ D) (e : o.H DomainTagNumber.it [t, a] ∈ l.map (·.root o)) :
    (∀ (y : Body W) j, let x := y.vpub o P a j; dvC o x ∈ D → Below o D (x.D (val o)) t → Held o P Hs box (l.flatMap (·.base)) (.v x)) ∧
    (∀ g z, (1050, [g, z]) ∈ D → Below o D (o.H 1050 [g, z]) t → LeafU o P d rr D g z) ∧ ∀ g z, (1051, [g, z]) ∈ D → Below o D (o.H 1051 [g, z]) t → rr g z := by
  have c : RecursiveRows.Cx o P Hs box _ D := ⟨hP.on, nc, fun _ m _ z => let ⟨u, i, j⟩ := mem_flatMap.1 m; (q u i).1 (mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)), leaf_v k⟩
  have u := Tru.read c s (truthU (Sg := fun _ _ => False) c nj hd l (fun u i => ⟨fun _ j => mem_flatMap.2 ⟨u, i, j⟩, (append_subset.1 (q u i).1).1, (q u i).2⟩) k _ e)
  refine ⟨fun y j m b => ?_, fun g z m b => ?_, fun g z m b => (u.down c b).rcd c m⟩
  · have hC := hP.C.2
    obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := (u.down c b).read c m rfl <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DV ∉ _)
    have := (words_inj nj (x := { y.vpub o P a j with anc := x.anc }) (x' := x) (k := 0) (by simp [Body.vpub]; omega) rfl (Prod.mk.inj e).2).1
    refine ⟨x.anc, w, ls, this ▸ p, l, g, ?_⟩
    have r := c.lv p; rw [← this] at r
    simpa only [ChainCircuits.R, unlift, show (y.vpub o P a j).anc = a from rfl, g] using r
  · obtain ⟨_, _, _, _, q, -⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, z⟩ | ⟨_, _, q, -⟩ := (u.down c b).rd c m (by decide) <;> cases q; exact z
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.soundU
