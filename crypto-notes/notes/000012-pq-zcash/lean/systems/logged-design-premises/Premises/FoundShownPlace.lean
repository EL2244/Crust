import Premises.Found
/-! Confirm shows the place: "equal" needs distinct places; nothing is assumed on shared seeds.
honest m: m's seed is unrevealed and m's screen true. t' counts MEMBERS that are not honest. -/
open Classical
set_option linter.deprecated false
namespace WitnessLedger.Par.Fnd
variable {W : Type} {P : Par W} (F : Fnd P)
structure RunPress where
  (conf press addr : F.Call → Prop)
  pressed : ∀ c, press c → conf c
  stored : ∀ c, conf c → F.honest c.m → F.store c.m c.x
  meant : ∀ c, press c → F.honest c.m → c.ρ.name = F.name → c.ρ.t = F.t ∧ c.ρ.lines.length = Fintype.card F.M ∧
    ∃ d : F.M → F.Call, (∀ j, F.honest j → conf (d j) ∧ (d j).m = j ∧ (d j).wd = c.wd) ∧
      ∀ i j, F.honest i → F.honest j → (d i).p = (d j).p → i = j
  tau : ∀ c, addr c → F.honest c.m → ∃ d, press d ∧ d.m = c.m ∧ d.ρ.name = c.ρ.name ∧ d.wd = c.wd
  wd_inj : ∀ c d, conf c ∨ addr c → conf d → c.wd = d.wd → F.kd c.ρ = F.kd d.ρ ∧ c.x = d.x
  po_inj : ∀ c d, conf c ∨ addr c → conf d → F.kd c.ρ = F.kd d.ρ → F.po c.ρ = F.po d.ρ
  hv_inj : ∀ c d, conf c ∨ addr c → conf d → F.hv c.ρ = F.hv d.ρ → c.ρ = d.ρ
  /-- the device's test 'rising leaves' -/
  rising : ∀ ρ, F.test ρ → (ρ.lines.map (·.1)).Nodup
variable {F} (U : F.RunPress)
/-- One honest press on the meant name shows that honest members' leaves differ, so that they share no seed. -/
theorem RunPress.apart {c} (pr : U.press c) (ho : F.honest c.m) (nm : c.ρ.name = F.name) (i j) (a : F.honest i) (b : F.honest j)
    (e : (F.line i F.name).1 = (F.line j F.name).1) : i = j := by
  obtain ⟨-, -, d, hd, inj⟩ := U.meant c pr ho nm
  have own : ∀ j, F.honest j → (c.ρ.lines.map (·.1))[(d j).p]? = some (F.line j F.name).1 := fun j h => by
    have x := Or.inl (b := U.addr c) (U.pressed c pr)
    have := (d j).own
    rw [← U.hv_inj c _ x (hd j h).1 (Call.po.inj (U.po_inj c _ x (hd j h).1 (U.wd_inj c _ x (hd j h).1 (hd j h).2.2.symm).1)).2.1,
      (hd j h).2.1, nm] at this
    rw [List.getElem?_map, this]; rfl
  exact inj i j a b ((List.getElem?_inj (List.getElem?_eq_some_iff.mp (own i a)).1 (U.rising _ c.tested)).mp (by rw [own i a, own j b, e]))
def RunPress.run {c} (pr : U.press c) (ho : F.honest c.m) (nm : c.ρ.name = F.name) : F.Run :=
  {U with meant := fun c a b e => (U.meant c a b e).imp_right (.imp_right fun ⟨d, h, _⟩ j x => ⟨d j, h j x⟩), apart := U.apart pr ho nm}
/-- **Places shown.** -/
theorem RunPress.founded {c} (pr : U.press c) (ho : F.honest c.m) (nm : c.ρ.name = F.name) : F.Good c.ρ ∧ (∀ j, F.honest j → F.store j c.x) ∧
    ((∃ j, F.honest j ∧ j ≠ c.m) → F.parse c.x = some c.ρ) := (U.run pr ho nm).founded pr ho nm
theorem RunPress.shown {c} (ad : U.addr c) (ho : F.honest c.m) (nm : c.ρ.name = F.name) : F.Good c.ρ := by
  obtain ⟨d, pr, m, n, -⟩ := U.tau c ad ho
  exact (U.run pr (m ▸ ho) (n.trans nm)).shown ad ho nm
end WitnessLedger.Par.Fnd
#print axioms WitnessLedger.Par.Fnd.RunPress.apart
#print axioms WitnessLedger.Par.Fnd.RunPress.founded
#print axioms WitnessLedger.Par.Fnd.RunPress.shown
