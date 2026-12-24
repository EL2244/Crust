import Wallet.CompressingInstances
import Premises.OwnerPolicy
/-! Toy instances on a compressing hash h. RunPress.founded for 2 of 3, with two honest members, one foreign line, and constant maps for hv and Wd. Led.issued with a deposit; finds0 and the ring route (tq reads little) on the chain of the compressing instances. -/
set_option maxRecDepth 100000
namespace WitnessLedger.MetInstances
open Par Toy Toy.Tm
abbrev Fd : Fnd Q := {
  M := Fin 3, Nm := Unit, Sh := Unit, X := Roster Tm Unit Unit, Wd := Unit, Y := fun m _ => 2 * m, uw := fun _ _ => z 1, sh := fun _ _ => ()
  parse := some, hv := fun _ => z 2, wd := fun _ _ => (), test := fun ρ => (ρ.lines.map (·.1)).Nodup, honest := (· ≠ 2), store := fun _ x => x.t = 2, name := (), t := 2 }
def X0 : Fd.R := ⟨(), 2, [Fd.line 0 (), Fd.line 1 (), (z 5, ())]⟩
theorem t0 : Fd.test X0 := by show List.Nodup _; decide +kernel
def call (m : Fin 3) : Fd.Call := if m = 0 then ⟨0, X0, 0, X0, X0, rfl, by decide, rfl, t0⟩ else ⟨1, X0, 1, X0, X0, rfl, by decide, rfl, t0⟩
def On (c : Fd.Call) : Prop := c.x = X0 ∧ c.ρ = X0
theorem on (m) : On (call m) := by unfold call; split_ifs <;> exact ⟨rfl, rfl⟩
def U : Fd.RunPress where
  conf := On; press := On; addr := On
  pressed _ := id
  stored _ h _ := congrArg (·.t) h.1
  meant _ h _ _ := ⟨congrArg (·.t) h.2, congrArg (·.lines.length) h.2, call, fun j x => ⟨on j, by revert j; decide, rfl⟩, by decide⟩
  tau c h _ := ⟨c, h, rfl, rfl, rfl⟩
  wd_inj _ _ a b _ := ⟨by rw [(a.elim id id).2, b.2], (a.elim id id).1.trans b.1.symm⟩
  po_inj _ _ a b _ := by rw [(a.elim id id).2, b.2]
  hv_inj _ _ a b _ := (a.elim id id).2.trans b.2.symm
  rising _ := id
/-- The hypotheses of founded, in the run U. -/
theorem founded_met : U.press (call 0) ∧ Fd.honest (call 0).m ∧ (call 0).ρ.name = Fd.name ∧ ¬ Fd.honest 2 := ⟨on 0, by decide, rfl, by decide⟩
theorem issued_met (f : Q.Form) (v : f.sd.vbal = -4) : ∃ ch ms, Led (P := Q) (fun _ => 10) 2 ch ms [(2, 6)] ∧ ch ≠ [] :=
  ⟨_, _, .block (b := [f]) [] [] 0 (.block (b := []) [] [(1, 10)] 0 .zero (.nil _) (.refl _) (by decide))
    (.bundle ⟨[(1, 10)], [(2, 6)], [], .refl _, .refl _, v ▸ rfl⟩ (.nil _)) (.refl _) (Nat.zero_le _), by simp [block]⟩
def V1 : View Q := ⟨6, es.map fun e => (e.x, e.q), ms, lg, [], []⟩
/-- The hypotheses of finds0. -/
theorem finds0_met : ¬ V1.Dev ∧ fm 0 2 ∈ V1.ch ∧ (14, rq 0 2) ∈ V1.lg ∧ Q.tid (fm 0 2).f.sd = Q.tid (rq 0 2).sd ∧ (rq 0 2).Ok ∧
    A.Kept () kd (7 : ℕ) (rq 0 2) () true :=
  ⟨ctx.no_dev rfl rfl rfl (fun y h => (logged y h).1) (fun y h => (logged y h).2) nofun nofun, .head _, .head _, rfl, okq 0 2 (by decide), rfl, by decide +kernel⟩
def tq : Tq Q Unit Unit → ℕ | .ring _ _ => 1 | .sig _ _ => 2 | .shut _ => 3 | .aw _ _ => 4
def ow : Owner Q Unit Unit := ⟨some ψ, none, (), ()⟩
/-- The hypotheses of owned, for the owner o, the signatures Sig and the first bundle of the chain. -/
def Owns (o : Owner Q Unit Unit) (Sig : Unit → ℕ → Prop) : Prop := let L := [o.aw tq, o.x, o.x']; let e := en 0 2
  Ctx 6 es ms C C1 ∧ TapeTheorems.NoColl tq L ∧ (∀ φ ∈ o.pol, φ.calls ⊆ C) ∧ e ∈ es ∧
    (∀ g < groups e.n, g < e.x.f.sd.R → ∀ Y k, Y = 14 → (e.r g).1 = Q.Lk k Y → ∃ r, (Y, r) ∈ lg ∧ Q.tid r.sd = Q.tid e.x.f.sd) ∧
    Takes tq Sig L C C1 e.x.f (tq (o.aw tq))
theorem Owns.owned {o Sig} (h : Owns o Sig) : (∃ pk ∈ o.key, Sig pk (Q.tid (en 0 2).x.f.sd)) ∨ ∃ φ ∈ o.pol, ∃ S : Finset ℕ, φ.t ≤ S.card ∧
    ∀ p ∈ S, p < φ.N ∧ (¬ (φ.raw p = none ∧ φ.Y p = 14) ∨ ∃ r, (φ.Y p, r) ∈ lg ∧ Q.tid r.sd = Q.tid (en 0 2).x.f.sd) :=
  Par.owned tq (Hon := (· = 14)) h.1 h.2.1 (List.Subset.refl _) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
/-- The route by a ring: the owner has a policy, and nothing is signed. -/
theorem owned_met : Owns ow fun _ _ => False := by
  have g : 0 < groups (en 0 2).n := by decide
  have p := ctx.planSub (.head _) g
  have u := ctx.tieMem (.head _) g
  simp only [Plan.calls, List.cons_subset] at p u
  exact ⟨ctx, by simp [TapeTheorems.NoColl, Owner.aw, Owner.x, Owner.x', ow, tq],
    by rintro _ ⟨⟩ _ c; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ c)), .head _, nofg _ (.head _),
    .ring () kd 3 60 1 0 ((rq 0 2).plan 0).D2 rfl (by simp [Owner.aw, Owner.x, Owner.x', ow, tq, kd_eq]) rfl
      (List.cons_subset.mpr ⟨p.1, List.cons_subset.mpr ⟨p.2.1, List.nil_subset _⟩⟩) u.2.1⟩
end WitnessLedger.MetInstances
#print axioms WitnessLedger.MetInstances.founded_met
#print axioms WitnessLedger.MetInstances.issued_met
#print axioms WitnessLedger.MetInstances.finds0_met
#print axioms WitnessLedger.MetInstances.owned_met
