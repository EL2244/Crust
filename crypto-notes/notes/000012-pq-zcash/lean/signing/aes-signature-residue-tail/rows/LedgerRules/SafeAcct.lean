import LedgerRules.QuorumAuthority
import LedgerRules.DeviceAccounts
/-! Enrolled accounts. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
  {z : WB W} {a : AP W} {K : PK W} {r d : Nat} {alg : U}
variable (o d) in
def cardC (sd : W) (c : Card W) : List (Call W) :=
  [(DomainTagNumber.acc, [sub o sd 3 [], o.num (3 : Nat), o.num c.single.toNat, c.avk o d sd, c.label, o.num c.n, o.num c.place, c.key, c.lz]),
   (DomainTagNumber.au, [(val o).pk c.t (algW 1) (.ofNat d) 0, c.root, o.H DomainTagNumber.hv [c.view o sd]]), (DomainTagNumber.hv, [c.view o sd])]
variable (o) in
/-- the card as the device reads it -/
def asRead (sd : W) (c : Card W) : Card W := { c with vr := c.view o sd }
def Small (c : Card W) : Prop := c.n < 2 ^ 256 ∧ c.place < 2 ^ 256
/-- a tag names one card -/
theorem Cx.card (c : Cx o P D) {sd} {x y : Card W} (cx : cardC o d sd x ⊆ D) (cy : cardC o d sd y ⊆ D) (sx : Small x) (sy : Small y)
    (e : x.tag o d sd = y.tag o d sd) : asRead o sd x = asRead o sd y := by
  simp only [cardC, cons_subset] at cx cy
  have := (c.nc.args cx.1 cy.1 e).2
  simp only [cons.injEq, and_true, true_and] at this
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := this
  have := (c.nc.args cx.2.1 cy.2.1 e2).2
  simp only [cons.injEq, and_true] at this
  have t := (c.num.pk this.1).1; have v := (c.nc.args cx.2.2.1 cy.2.2.1 this.2.2).2
  have b : ∀ b : Bool, b.toNat < 2 ^ 256 := by decide
  have e1 := c.num _ _ (b _) (b _) e1; have e4 := c.num _ _ sx.1 sy.1 e4; have e5 := c.num _ _ sx.2 sy.2 e5
  have e1 : x.single = y.single := by revert e1; cases x.single <;> cases y.single <;> simp
  simp only [asRead, e1, e3, e4, e5, e6, e7, t, this.2.1, (cons.inj v).1]
theorem rising_nodup (ho : Gap.Ord o.lt) {l : List W} (h : rising o l = true) : l.Nodup := by
  have : l.Pairwise fun a b => o.lt a b = true := by
    fun_induction rising o l with
    | case1 a b l ih =>
      have h := Bool.and_eq_true_iff.1 h; have ih := ih h.2
      exact .cons (forall_mem_cons.2 ⟨h.1, fun x m => ho.tr _ _ _ h.1 ((pairwise_cons.1 ih).1 x m)⟩) ih
    | case2 l n => match l, n with
      | [], _ => exact .nil
      | [_], _ => simp
      | a :: b :: l, n => exact (n a b l rfl).elim
  exact this.imp fun g e => by rw [e, ho.irr] at g; cases g
/-- what Enrol tested: the card opens on the roster shown, members have distinct keys, the own leaf stands at the own place -/
theorem enrol_ok (hP : P.Ok) (ho : Gap.Ord o.lt) {KL sd Rs x en} (h : enrol o P KL r d sd Rs = some (x, en)) :
    en = x.tag o d sd ∧ x.avk o d sd = (Rs.quo o).au o d ∧ (Rs.ks.map (·.1)).Nodup ∧ 0 < Rs.t.toNat ∧ Rs.t.toNat ≤ Rs.ks.length ∧
    Rs.ks[x.place]? = some (KL (x.seed o sd)) ∧ x.key = (KL (x.seed o sd)).1 ∧ myShare o sd Rs ∈ Rs.cs := by
  simp only [enrol, Roster.cks, hP.on, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨t0, _⟩, _⟩, t1⟩, _⟩, n⟩, g, u, _⟩, rfl, rfl⟩ := h
  have l := (List.getElem?_eq_some_iff.1 u).1
  exact ⟨rfl, rfl, rising_nodup ho g.1, t0, t1, by rw [n] at l; exact (getElem?_eq_getElem l).trans (congrArg some (getElem_idxOf l)), rfl, mem_of_getElem? u⟩
/-- a single account is 1 of 1 on the own leaf -/
theorem enrol1_ok {KL sd i LZ x en} (h : enrol1 o P KL d sd i LZ = some (x, en)) : en = x.tag o d sd ∧ x.key = (KL (x.seed o sd)).1 ∧
    x.avk o d sd = Quo.au o d ⟨1, [KL (x.seed o sd)], o.H DomainTagNumber.hv [x.view o sd]⟩ := by
  cases (Option.ite_none_right_eq_some.1 h).2; exact ⟨rfl, rfl, rfl⟩
/-- an address is shown only for an enrolled card, or on a forged tag; its notes are under the card's avk -/
theorem show_ok (c : Cx o P D) {sd x en j y} {iss : List (Card W)} (h : showAddr o P d sd x en j = some y) (k : cardC o d sd x ⊆ D ∧ Small x)
    (is : ∀ x ∈ iss, cardC o d sd x ⊆ D ∧ Small x) : y = (pakV o (x.avk o d sd) (x.view o sd) j).pk o P ∧
    (asRead o sd x ∈ iss.map (asRead o sd) ∨ en = x.tag o d sd ∧ en ∉ iss.map (·.tag o d sd)) := by
  obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  have g : en = x.tag o d sd := by simpa [Card.ok, c.ok.on] using g
  refine ⟨rfl, (Decidable.em _).imp (fun u => ?_) (⟨g, ·⟩)⟩
  obtain ⟨b, mb, q⟩ := mem_map.1 u
  exact c.card (is b mb).1 k.1 (is b mb).2 k.2 (q.trans g) ▸ mem_map_of_mem mb
variable (o d) in
def rosterC (R : Roster W) : List (Call W) := (DomainTagNumber.hv, [R.vr o]) :: (DomainTagNumber.vr, R.label :: R.lz :: R.cs) :: polQ o d 1 (R.quo o)
/-- members who compared avk enrolled one roster -/
theorem Cx.roster (c : Cx o P D) {KL KL' sd sd' R R' x x' en en'} (h : enrol o P KL r d sd R = some (x, en)) (h' : enrol o P KL' r d sd' R' = some (x', en'))
    (k : rosterC o d R ⊆ D) (k' : rosterC o d R' ⊆ D) (e : x.avk o d sd = x'.avk o d sd') : R = R' := by
  simp only [enrol, Roster.cks, c.ok.on, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq] at h h'
  obtain ⟨⟨⟨⟨_, l⟩, n⟩, _⟩, rfl, _⟩ := h; obtain ⟨⟨⟨_, n'⟩, _⟩, rfl, _⟩ := h'
  simp only [rosterC, polQ, cons_subset, append_subset] at k k'
  have := (c.nc.args k.2.2.1 k'.2.2.1 e).2
  simp only [cons.injEq, and_true, root_tr] at this
  have v := (c.nc.args k.2.1 k'.2.1 (cons.inj (c.nc.args k.1 k'.1 this.2.2).2).1).2
  simp only [cons.injEq] at v
  have u := c.nc.map (f := fun k : W × W => [k.1, k.2]) (fun a b e => by simpa [Prod.ext_iff] using e) k.2.2.2.2 k'.2.2.2.2
    (c.nc.root k.2.2.2.1 k'.2.2.2.1 (by simp [Roster.quo, ← n, ← n', v.2.2]) (by simpa [Quo.lv, Roster.quo] using l) this.2.1)
  have t := (c.num.pk this.1).1
  cases R; cases R'; simp only [Roster.quo] at u t v; simp [u, t, v]
/-- a press at the rules of height t -/
structure Pr (W : Type) where
  t : Nat
  sd : W
  c : Card W
  en : W
  q : SReq W
variable (F D d) in
def Pr.Ok (p : Pr W) (ss : List (W × W)) : Prop := (∃ chk ln dp kp, press o (F.at' p.t) d p.sd chk p.c p.en ln p.q = some (dp, kp, ss)) ∧
  devC (F.N p.t).sc (p.c.avk o d p.sd) p.q ⊆ D ∧ cardC o d p.sd p.c ⊆ D ∧ Small p.c
theorem Pr.Ok.dev (c : Cx o P D) {p : Pr W} {ss y} (h : p.Ok F D d ss) (m : y ∈ ss) : p.en = p.c.tag o d p.sd ∧ p.q.tau = none ∧
    y = (p.c.key, p.q.msg o P) ∧ ∃ ks, Dev o P D (p.c.avk o d p.sd) p.q ks := by
  obtain ⟨⟨_, _, _, _, e⟩, k, _⟩ := h
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, g, _, _, _, _, ⟨_, s0⟩, e, _, _, rfl⟩ := e
  obtain ⟨_, u, v⟩ := (cx (F := F) c p.t).sign e k
  obtain ⟨x, mx, rfl⟩ := mem_map.1 m
  obtain ⟨t, rfl⟩ := u x mx
  rw [t] at v
  refine ⟨?_, t, rfl, _, c.dev (cx c p.t) v⟩
  split at g
  · next q => simpa [Card.ok, (F.ok p.t).on] using q
  · cases g
/-- ACCOUNTS. Lg: the presses made; iss sd: the cards that device sd enrolled; bad: keys lost or forged. A note of policy p moves only if
    max(1, t) places are bad or pressed this bundle under p's avk, seeing the note, on an enrolled card or a forged tag. -/
theorem account (c : Cx o P D) {Lg : List (Pr W × List (W × W))} {iss : W → List (Card W)} {bad : W → Prop} {p : Quo W}
    (lg : ∀ x ∈ Lg, x.1.Ok F D d x.2) (is : ∀ sd, ∀ x ∈ iss sd, cardC o d sd x ⊆ D ∧ Small x)
    (h : F.B (SgQ o d 1 (fun y => bad y.1 ∨ ∃ x ∈ Lg, y ∈ x.2) D) D z) (m : a ∈ F.sps z) (kc : keyC o K ⊆ D)
    (pk : (a.note o P).pk = K.pk o P) (pc : polQ o d 1 p ⊆ D) (au : p.au o d = K.au) :
    Met p fun k => bad k ∨ ∃ x ∈ Lg, x.1.c.key = k ∧ x.1.c.avk o d x.1.sd = p.au o d ∧ x.1.q.hd = z.b.toHd ∧ a.note o P ∈ x.1.q.acts true ∧
      Shown o (F.at' z.t) z x.1.q ∧ (asRead o x.1.sd x.1.c ∈ (iss x.1.sd).map (asRead o x.1.sd) ∨ x.1.en = x.1.c.tag o d x.1.sd ∧ x.1.en ∉ (iss x.1.sd).map (·.tag o d x.1.sd)) := by
  obtain ⟨_, _, _, _, _, s, g⟩ := Fam.authority c h m kc pk
  refine (s p pc au).imp fun k => Or.imp_right fun ⟨x, mx, y⟩ => ?_
  obtain ⟨en, t, e, ks, v⟩ := (lg x mx).dev c y
  obtain ⟨e1, e2, e3, e4⟩ := g _ _ _ v t (congrArg Prod.snd e).symm
  refine ⟨x, mx, (congrArg Prod.fst e).symm, e1.trans au.symm, e2, e3, e4, (Decidable.em _).imp (fun u => ?_) (⟨en, ·⟩)⟩
  obtain ⟨b, mb, q⟩ := mem_map.1 u
  exact (c.card (is _ b mb).1 (lg x mx).2.2.1 (is _ b mb).2 (lg x mx).2.2.2 (q.trans en)) ▸ mem_map_of_mem mb
/-- What a payment protocol's Check owes: a line marked kept pays the account's address at an index that the program idx names. -/
def KeepsBy (o : Ops W) (P : Par) (chk : W → W → SReq W → Option (List (ChainCircuits.Shown W))) (idx : W → W → SReq W → List Nat) : Prop :=
  ∀ avk vr q ls, chk avk vr q = some ls → ∀ y ∈ (q.paid o P).zip ls, y.2.kept = true → ∃ j ∈ idx avk vr q, y.1.pk = (pakV o avk vr j).pk o P
/-- the same with a free index: weak on bytes, where most words are an address at SOME index -/
def Keeps (o : Ops W) (P : Par) (chk : W → W → SReq W → Option (List (ChainCircuits.Shown W))) : Prop := ∀ avk vr q ls, chk avk vr q = some ls →
  ∀ y ∈ (q.paid o P).zip ls, y.2.kept = true → ∃ j, y.1.pk = (pakV o avk vr j).pk o P
theorem keeps0 : KeepsBy o P (chkEmpty o P) fun _ _ _ => [] := fun avk vr q ls h y m k => by
  obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  rw [← map_id (q.paid o P), map_map, zip_map'] at m
  obtain ⟨_, _, rfl⟩ := mem_map.1 m; cases k
/-- a kept note is at the card's address j, so that account applies to its spend -/
theorem kept_pk {chk idx sd x en ln q dp ls ss} (g : KeepsBy o P chk idx) (h : press o P d sd chk x en ln q = some (dp, ls, ss)) :
    ∀ y ∈ (q.paid o P).zip ls, y.2.kept = true → x.own o P ln q = true ∧
      ∃ j ∈ idx (x.avk o d sd) (x.view o sd) q, y.1.pk = (pakV o (x.avk o d sd) (x.view o sd) j).pk o P := fun y m k => by
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, l, e, _, _, _, _, _, rfl, _⟩ := h
  rw [zip_map_right] at m
  obtain ⟨u, mu, rfl⟩ := mem_map.1 m
  have k := Bool.and_eq_true_iff.1 k
  exact ⟨k.1, g _ _ _ _ e u mu k.2⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.account
#print axioms LedgerRules.Safe.enrol_ok
