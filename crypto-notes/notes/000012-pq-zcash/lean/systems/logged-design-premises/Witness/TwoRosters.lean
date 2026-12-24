import Wallet.CompressingRingRoute
/-! founded with a host that swaps a line, hv and Wd that read their inputs; and the signed route of owned. -/
set_option maxRecDepth 100000
namespace WitnessLedger.MetInstances
open Par Toy Toy.Tm
abbrev F2 : Fnd Q := {Fd with Wd := Roster Tm Unit Unit, wd := fun _ x => x, hv := fun ρ => Q.h (.bA (ρ.lines.map (num ·.1)))}
def Y0 : F2.R := ⟨(), 2, [F2.line 0 (), F2.line 1 (), (z 5, ())]⟩
def Y1 : F2.R := ⟨(), 2, [F2.line 0 (), (z 9, ()), (z 5, ())]⟩
theorem u0 : F2.test Y0 := by show List.Nodup _; decide +kernel
def cl (m : Fin 3) : F2.Call := if m = 0 then ⟨0, Y0, 0, Y0, Y0, rfl, by decide, rfl, u0⟩ else ⟨1, Y0, 1, Y0, Y0, rfl, by decide, rfl, u0⟩
def At (Y : F2.R) (c : F2.Call) : Prop := c.x = Y ∧ c.ρ = Y
theorem at0 (m) : At Y0 (cl m) := by unfold cl; split_ifs <;> exact ⟨rfl, rfl⟩
def swapped : F2.Call := ⟨0, Y1, 0, Y1, Y1, rfl, by decide, rfl, by show List.Nodup _; decide +kernel⟩
theorem cases2 {c d : F2.Call} {p : F2.R → F2.R → Prop} (a : (At Y0 c ∨ At Y1 c) ∨ At Y0 c) (b : At Y0 d ∨ At Y1 d) (r : ∀ x, p x x)
    (u : p Y0 Y1) (v : p Y1 Y0) : c.x = c.ρ ∧ d.x = d.ρ ∧ p c.ρ d.ρ := by
  rcases a with (⟨a, a'⟩ | ⟨a, a'⟩) | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a, a', b, b'] <;> exact ⟨rfl, rfl, by first | exact r _ | assumption⟩
def U2 : F2.RunPress where
  conf c := At Y0 c ∨ At Y1 c
  press := At Y0
  addr := At Y0
  pressed _ := .inl
  stored _ h _ := h.elim (fun h => congrArg (·.t) h.1) fun h => congrArg (·.t) h.1
  meant _ h _ _ := ⟨congrArg (·.t) h.2, congrArg (·.lines.length) h.2, cl, fun j x => ⟨.inl (at0 j), by revert j; decide, (at0 j).1.trans h.1.symm⟩, by decide⟩
  tau c h _ := ⟨c, h, rfl, rfl, rfl⟩
  wd_inj _ _ a b e := let ⟨x, y, _⟩ := cases2 (p := fun _ _ => True) a b (fun _ => trivial) trivial trivial
    ⟨congrArg _ (x.symm.trans (Eq.trans e y)), e⟩
  po_inj _ _ a b := (cases2 (p := fun x y => F2.kd x = F2.kd y → F2.po x = F2.po y) a b (fun _ _ => rfl)
    (absurd · (by decide +kernel)) (absurd · (by decide +kernel))).2.2
  hv_inj _ _ a b := (cases2 (p := fun x y => F2.hv x = F2.hv y → x = y) a b (fun _ _ => rfl)
    (absurd · (by decide +kernel)) (absurd · (by decide +kernel))).2.2
  rising _ := id
/-- The first roster meets the hypotheses of founded. The swapped roster is confirmed by an honest member, and is not good: without the
comparison of Wd the claim fails. -/
theorem two_rosters : (U2.press (cl 0) ∧ F2.honest (cl 0).m ∧ (cl 0).ρ.name = F2.name) ∧ U2.conf swapped ∧ F2.honest swapped.m ∧ ¬ F2.Good swapped.ρ :=
  ⟨⟨at0 0, by decide, rfl⟩, .inr ⟨rfl, rfl⟩, by decide, fun g => by
    obtain ⟨pl, own, -⟩ := g.own
    have m := List.mem_of_getElem? (own 1 (by decide))
    revert m; decide +kernel⟩
def ow2 : Owner Q Unit Unit := ⟨none, some (), (), ()⟩
/-- The route by a signature: the owner has a key, which signed this txid and no other. -/
theorem signed_met : Owns ow2 fun _ m => m = Q.tid (en 0 2).x.f.sd :=
  ⟨ctx, by simp [TapeTheorems.NoColl, Owner.aw, Owner.x, Owner.x', ow2, tq], nofun, .head _, nofg _ (.head _),
    .sig 3 () () rfl (by simp [Owner.aw, Owner.x, Owner.x', ow2, tq]) rfl⟩
end WitnessLedger.MetInstances
#print axioms WitnessLedger.MetInstances.two_rosters
#print axioms WitnessLedger.MetInstances.signed_met
