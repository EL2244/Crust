import WalletProgram.Devices
/-! What the device sends: SingleDevice.give with its screen (outp_give), ask by ask. The device sends nothing else. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
variable (cf : Conf) (s : Sd)
def outp (w : SingleDevice.Who) (act : SingleDevice.Act) (br : U) (a : SingleDevice.Ask) (x : List W := []) := (dev cf s br a x).filter fun y => (w.act cf.d.o y.1 act).any (SingleDevice.yes y.1)
/-- a card takes two screens: the account, then its keys under her name for it -/
def gCd (w : SingleDevice.Who) (ks zk) (y : SingleDevice.Screen × SingleDevice.Ans) := (mkCd cf s ks zk y).filter fun z => (outp cf s w (.see 5 []) (br0 cf) (.view z.2.c z.2.en)).isSome
def gOne (i : Nat) := (outp cf s .new (.see 8 [cf.d.o.num i]) (br0 cf) (.one i)).bind (gCd cf s (.idx i) [] [])
def gLeaf := let l := (ltx cf.t (.replicate cf.n 0)).less; (outp cf s .new (.see 6 (cf.label :: l.map .ofNat)) (br0 cf) (.leaf cf.label l)).bind mkPt
/-- lv: leaves that the members read out (zs, in gEnrol: lane keys) -/
def gShare (lv : List W) (y : Ro) := (outp cf s .new (.see 7 (cf.label :: (y.r cf).lz :: (val cf.d.o).n (.ofNat cf.t) :: lv)) (br0 cf) (.share (y.r cf))).bind mkPt
def gEnrol (nm : W) (zs : List W) (y : Ro) := (outp cf s .new (.see 9 (nm :: (val cf.d.o).n (.ofNat cf.t) :: cf.d.o.num cf.n :: if cf.t ≤ 3 then (ltx cf.t (.replicate cf.n 0)).less.map .ofNat ++ zs else []))
  (br0 cf) (.join (y.r cf) (y.tx cf))).bind (gCd cf s (.avk nm) y.ks (y.lk cf))
def Sh.ask (h : Sh) (x : Cd) : SingleDevice.Ask := match h.kind with | 0 => .shw x.c x.en h.j | 2 => .shwM x.c x.en h.j | _ => .shwL x.c x.en (ltx x.c.t.toNat x.k.zk) h.j
def gShw (w : SingleDevice.Who) (x : Cd) (h : Sh) := (dShw cf s x h).filter fun g => (w.act cf.d.o g.1 (.see g.1.kind [])).any (SingleDevice.yes g.1)
def gPress (a : Act) (x : Rq) (co : W) := (dPress cf s x co).filter (means cf a ·.1)
variable {cf s}
abbrev giv (cf : Conf) (s : Sd) (w act br a) (x : List W := []) := SingleDevice.give FixedLane.prim cf.d.o cf.tb (fun _ => s.kl) FixedLane.cz (occ cf s x) s.sn w act br a
theorem outp_give (w act br a x) : (outp cf s w act br a x).map (·.2) = giv cf s w act br a x := by
  simp only [outp, dev, giv, SingleDevice.give, SingleDevice.release]; cases SingleDevice.device .. with | none => rfl | some y => ?_
  simp only [Option.bind_some, Option.filter_some]; cases y.1.fit <;> cases e : w.act cf.d.o y.1 act <;> simp [Option.filter, e]
theorem outp_inv {w act br a x y} (h : outp cf s w act br a x = some y) : dev cf s br a x = some y ∧ giv cf s w act br a x = some y.2 := ⟨(Option.filter_eq_some_iff.1 h).1, by rw [← outp_give, h]; rfl⟩
/-- the card and each key word in it were given -/
def Gave (cf : Conf) (s : Sd) (w : SingleDevice.Who) (act : SingleDevice.Act) (a : SingleDevice.Ask) (ks : List (W × W)) (zk : List Nat) (d : Cd) : Prop := giv cf s .new act (br0 cf) a = some (.card (d.c, d.en)) ∧ ∃ r, giv cf s w (.see 5 []) (br0 cf) (.view d.c d.en) = some (.words (d.k.au :: d.k.vr :: r)) ∧
  d.k.ks = ks ++ (r.take 1).map (d.c.key, ·) ∧ d.k.zk = zk ++ r.tail.map (·.toNat)
theorem card_give {w act a ks zk z} (h : (outp cf s .new act (br0 cf) a).bind (gCd cf s w ks zk) = some z) : (dev cf s (br0 cf) a).bind (mkCd cf s ks zk) = some z ∧ Gave cf s w act a ks zk z.2 := by
  obtain ⟨⟨g, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨d, v⟩ := outp_inv e; obtain ⟨m, u⟩ := Option.filter_eq_some_iff.1 h; obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 u; obtain ⟨i, j⟩ := outp_inv u
  refine ⟨Option.bind_eq_some_iff.2 ⟨_, d, m⟩, ?_⟩; cases r <;> try cases m
  rw [mkCd] at m; split at m; rename_i f; all_goals cases m
  cases f.symm.trans i; exact ⟨v, _, j, rfl, rfl⟩
theorem part_give {act a z} (h : (outp cf s .new act (br0 cf) a).bind mkPt = some z) : (dev cf s (br0 cf) a).bind mkPt = some z ∧ ∃ l, giv cf s .new act (br0 cf) a = some (.words l) ∧ z.2 = ⟨l.getD 0 .z, l.getD 1 .z, (l.getD 2 .z).toNat⟩ := by
  obtain ⟨⟨g, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨d, v⟩ := outp_inv e; refine ⟨Option.bind_eq_some_iff.2 ⟨_, d, h⟩, ?_⟩; cases r <;> cases h; exact ⟨_, v, rfl⟩
/-- each output narrows the link's device (so the laws hold of it); cards, shows and presses are also gives -/
theorem outps : (∀ i z, gOne cf s i = some z → dOne cf s i = some z ∧ ∃ t, Gave cf s (.idx i) t (.one i) [] [] z.2) ∧
    (∀ n l y z, gEnrol cf s n l y = some z → dEnrol cf s y = some z ∧ ∃ t, Gave cf s (.avk n) t (.join (y.r cf) (y.tx cf)) y.ks (y.lk cf) z.2) ∧
    (∀ z, gLeaf cf s = some z → dLeaf cf s = some z) ∧ (∀ l y z, gShare cf s l y = some z → dShare cf s y = some z) ∧
    (∀ w x h g, gShw cf s w x h = some g → dShw cf s x h = some g ∧ (giv cf s w (.see g.1.kind []) h.br (h.ask x)).isSome) ∧
    ∀ a x co y, gPress cf s a x co = some y → dPress cf s x co = some y ∧ means cf a y.1 = true ∧ ∃ t ∈ a.one cf y.1.1, ∃ k ∈ x.ask cf co, ∃ ps ls, giv cf s (who cf a.acct a.src) t k.1 k.2 x.x = some (.sigs ps ls) ∧ y.2 = sgOf cf s x co ps ls := by
  refine ⟨fun _ _ h => (card_give h).imp_right (⟨_, ·⟩), fun _ _ _ _ h => (card_give h).imp_right (⟨_, ·⟩), fun _ h => (part_give h).1, fun _ _ _ h => (part_give h).1, fun w x h g e => ?_, fun a x co y e => ?_⟩
  · obtain ⟨d, u⟩ := Option.filter_eq_some_iff.1 e; obtain ⟨⟨z, r⟩, v, j⟩ := Option.map_eq_some_iff.1 d; have k : g.1 = z := by rw [← j]; cases r <;> rfl
    exact ⟨d, Option.isSome_iff_exists.2 ⟨_, (outp_inv (y := (z, r)) (Option.filter_eq_some_iff.2 ⟨v, k ▸ u⟩)).2⟩⟩
  · obtain ⟨d, u⟩ := Option.filter_eq_some_iff.1 e; refine ⟨d, u, ?_⟩; obtain ⟨_, e, v⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 u).2; obtain ⟨t, i, j⟩ := Option.bind_eq_some_iff.1 e
    simp only [dPress, Option.bind_eq_some_iff] at d; obtain ⟨⟨z, r⟩, ⟨k, m, b⟩, c⟩ := d; cases r <;> cases c
    exact ⟨t, i, k, m, _, _, (outp_inv (Option.filter_eq_some_iff.2 ⟨b, (Option.any_eq_true _ _).2 ⟨_, j, v⟩⟩)).2, rfl⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.outp_give
#print axioms WalletNet.PlanLaws.outps
