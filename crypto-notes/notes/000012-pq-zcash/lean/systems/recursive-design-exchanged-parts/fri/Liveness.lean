import RegistryEnd
/-! The hypotheses of registry_end can be met. Check's tree; approvals one a step, in any order of places. -/
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {sg : W → W → Bool} {a d m K : Nat} {pe : Rows W → List W} {tc : W × W}
theorem tr_is (p : Pack W) (anc) : let l := (els2 o P (fun _ => none) p).map (·.1)
    (∀ x, l = [x] → ((ev o P p anc).tr o 4094).1 = x) ∧ (2 ≤ l.length → l.length ≤ 4095 → ((ev o P p anc).tr o 4094).1 = (RecursiveRows.list o l).1) := by
  intro l; show (∀ x, l = [x] → (canon o 4094 l).1 = x) ∧ (_ → _ → (canon o 4094 l).1 = _)
  refine ⟨fun x e => e ▸ rfl, fun u v => ?_⟩
  obtain _ | ⟨x, _ | ⟨y, l⟩⟩ := l <;> simp at u
  have e : RecursiveRows.chunks 4094 (x :: y :: l).length (x :: y :: l) = [x :: y :: l] := by
    rw [length_cons, RecursiveRows.chunks, take_of_length_le v, drop_of_length_le v]; rfl
  rw [canon, e]; rfl; nofun
variable (o P) in
def kid1 (t anc : W) : RecursiveRows.Wit W := ⟨anc, t, t, t, t, t, 0, [⟨t, anc, 0, false, true, replicate (P.lgE + 2) (false, t), []⟩], [], false, false, false, [], [], []⟩
/-- a slot on the root, or on one side of its pair -/
def sl0 (t : W) : RecursiveRows.Slot W := ⟨true, t, replicate 5 (false, false, t), [true, false, false, false, false, false]⟩
def sl1 (s : Bool) (x y : W) : RecursiveRows.Slot W := ⟨true, x, replicate 5 (false, s, y), [false, true, false, false, false, false]⟩
theorem kid1_ok (t anc) : (kid1 P t anc).ok o P k1 [o.H DomainTagNumber.it [t, anc]] = true ∧ (kid1 P t anc).t o k1 = t := ⟨by simp [kid1, RecursiveRows.Wit.ok, Kid.ok, k1, unOk], rfl⟩
/-- first approval (on = 0) on the object u, later ones (on = 1) on the pair; any row that meets Rw.Ok extends a derivation by the signature step and rl -/
theorem approve {l anc u} (v : Valid o P sg a d m K pe tc l) (z : Rw W) (ac : z.act) : let x := hc o (z.pg o (z.need, z.mask)); let t := if z.on then sn o x u else u
    o.H DomainTagNumber.it [t, anc] ∈ l.map (·.root o P) → z.Ok o sg a x u → ∃ s : StReg W, Valid o P sg a d m K pe tc (s :: .sig z.r.1 z.msg :: l) ∧ s.root o P = o.H DomainTagNumber.it [z.out o u, anc] := by
  intro x t i k
  have y := k.2.1 ac; have v : Valid o P sg a d m K pe tc (.sig z.r.1 z.msg :: l) := ⟨y.2.2.1, v⟩
  have k : z.Ok o (fun k x => ((StReg.sig z.r.1 z.msg :: l).map (·.root o P)).contains (o.H 1033 [k, x])) a x u := ⟨k.1, fun _ => ⟨y.1, y.2.1, contains_iff_mem.2 (.head _), y.2.2.2⟩, k.2.2⟩
  cases e : z.on <;> simp only [t, e, Bool.false_eq_true, ite_false, ite_true] at i
  · exact ⟨.r _ (kid1 P u anc) (sl0 u) (sl0 u) z, ⟨⟨.tail _ i, (kid1_ok ..).1, by simp [kid1_ok, sl0, Slot.ok, ups], by simp [kid1_ok, sl0, Slot.ok, ups], by simp [e], k.2⟩, v⟩, rfl⟩
  · exact ⟨.r _ (kid1 P _ anc) (sl1 false x u) (sl1 true u x) z, ⟨⟨.tail _ i, (kid1_ok ..).1, by simp [kid1_ok, sl1, Slot.ok, ups, pair, tg, sn], by simp [kid1_ok, sl1, Slot.ok, ups, pair, tg, sn], k⟩, v⟩, rfl⟩
/-- the plain payment: pay over the leaf vs, sig, rl, wrap; the root is Check's for a bundle of one cell -/
theorem pay_one {x0 anc x w h y s A lh} {r : Kr W} (k : (StReg.pay x0 anc (.vs x w h y s A) lh).Ok o P sg a d m K pe tc []) (t : A.t = 1) (l : r.2.length = a) (q : (plc o r).toNat < 64)
    (c : (val o).climb 1061 (o.H 1060 [r.1]) r.2 = A.T.kv o) (g : sg r.1 (s.msg (val o) P y)) :
    ∃ u : List (StReg W), u.length = 3 ∧ Valid o P sg a d m K pe tc (.wrap (o.H DomainTagNumber.it [(unit2 o (fun _ => none) [.v x, .s y]).1, anc]) :: u) := by
  obtain ⟨z, v, e⟩ := approve (l := [.pay x0 anc (.vs x w h y s A) lh]) (anc := anc) ⟨k, trivial⟩ ⟨false, true, true, true, A.t, 0, 0, s.msg (val o) P y, A.T.kv o, sn o (x.D (val o)) (itemS (val o) y), r⟩ rfl
    (.head _) ⟨nofun, fun _ => ⟨l, c, g, by simp [Rw.n0, t], q, by simp [Rw.n0]⟩, fun _ => ⟨by simp [Rw.n1, Rw.n0, t], rfl⟩⟩
  exact ⟨_, by rfl, And.symm ⟨v, mem_cons.2 (.inl e.symm)⟩⟩
/-- mc over singles at one anchor: a segment from f, or the list; over one segment from 0: the list -/
theorem mc_one {l anc f} {ws : List W} {cl : Bool} (v : Valid o P sg a d m K pe tc l) (h : ∀ t ∈ ws, o.H DomainTagNumber.it [t, anc] ∈ l.map (·.root o P)) (z : cl → f = zero o) : let e := (chain o f (ws.map (·, true))).1
    ∃ s : StReg W, Valid o P sg a d m K pe tc (s :: l) ∧ s.root o P = o.H DomainTagNumber.it [if cl then e else o.H 1066 [f, e], anc] := by
  have k : ∀ (ws : List W) f, mcK o (ws.map fun t => ⟨true, false, t, t⟩) f ∧ mcE o (ws.map fun t => ⟨true, false, t, t⟩) f = (chain o f (ws.map (·, true))).1 := fun ws => by
    induction ws with | nil => exact fun _ => ⟨trivial, rfl⟩ | cons _ _ i => exact fun _ => ⟨⟨nofun, (i _).1⟩, (i _).2⟩
  exact ⟨.mc { kid1 P f anc with kids := ws.flatMap fun t => (kid1 P t anc).kids } _ f cl, ⟨⟨forall_mem_map.2 fun t i => ⟨_, mem_flatMap.2 ⟨t, i, .head _⟩, _, h t i, by simp [kid1, Kid.ok, k1, unOk], rfl⟩, (k ws f).1, z⟩, v⟩, (k ws f).2 ▸ rfl⟩
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.tr_is
#print axioms LedgerRules.TenWordLedger.pay_one
#print axioms LedgerRules.TenWordLedger.mc_one
