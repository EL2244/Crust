import Vrf.Ring.Statement.Honest
import Vrf.Ring.Statement.AnyKey
/-! # Correctness, and outputs of dishonest keys beside honest members (the last sentence of part 4) -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
namespace Scheme
variable {W : Ideal.World} {K X M V Y : Type} (S : Scheme W K X M V) {U : ℕ}

/-! ## Correctness -/
/-- A request for a proof: the member, the root, the path, the input and the message. -/
abbrev Request (U : ℕ) := Fin U × S.T.Root × S.T.Path × X × M
/-- After any history, a member serves a request of the attacker's choice, and its proof is missing or refused. -/
def gapped (A : S.Attacker U (S.Request U)) : S.Attacker U Prop := fun pk => do
  let (i, root, p, x, m) ← A pk
  let r : Option (V × Option S.Pf) ← call (R := Ask.Reply S) (.prove i root p x m)
  r.elim (pure False) fun r => r.2.elim (pure True) fun π => (· = false) <$> S.base (S.verify ⟨root, x, m, r.1⟩ π)
variable [Fintype K] [Nonempty K]
/-- The reduction plays the members, and names the last statement with its witness. -/
def gapR (A : S.Attacker U (S.Request U)) : S.Base ((S.St × S.C) × S.Wit) := do
  let k ← sample (unif (Fin U → K))
  let pk ← each U fun i => up (S.F (k i) none).prog
  let (i, root, p, x, m) ← (A pk).via (S.member k pk)
  let v ← up (S.F (k i) (some x)).prog
  let c ← up (S.inst ⟨root, x, m, v⟩).prog
  ((⟨root, x, m, v⟩, c), ·) <$> up (S.wit ⟨root, x, m, v⟩ (k i) p).prog

/-! ## Many proofs beside honest members -/
abbrev Crowd (U : ℕ) (Y : Type) := (Fin U → V) → S.Forges U Y (List S.Sub)
variable [Fintype Y] [Nonempty Y]
/-- The proofs whose statements no member proved, each with its statement. -/
def fresher (A : S.Crowd U Y) : S.Attacker U (List (S.Sub × S.St)) := fun pk => aside (fun _ => unif Y) do
  let r ← (A pk).serve S.noting []
  (·.filter (·.2 ∉ r.2)) <$> forEach r.1 fun u => (fun root => (u, ⟨root, u.x, u.m, u.v⟩)) <$> up (S.base (up (S.T.root u.ring).prog))
/-- On one input, some accepted proofs of new statements have more values than their rings list dishonest keys. -/
def crowded (A : S.Crowd U Y) : S.Attacker U Prop := fun pk => do
  let l ← S.fresher A pk
  let l ← forEach l fun u => (u.1, ·) <$> S.base (S.verify u.2 u.1.π)
  pure (∃ x, ∃ l' : List S.Sub, (∀ u ∈ l', (u, true) ∈ l ∧ u.x = x) ∧
    ((l'.flatMap fun u => S.T.keys u.ring).toFinset.filter fun a => ∀ i, a ≠ pk i).card < (l'.map (·.v)).toFinset.card)
/-- The same run beside simulated proofs, with each proof checked by the extractor. -/
def sifted (A : S.Crowd U Y) : S.Sim _ (Vals U X V) ((Fin U → V) × List (S.Sub × S.Found)) := do
  let r ← S.simulated (S.fresher A)
  (r.1, ·) <$> forEach r.2 fun u => (u.1, ·) <$> S.check u.2 u.1.π
def crowdExt (A : S.Crowd U Y) : Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G Unit := do
  let k ← sample (unif (Fin U → K))
  (fun _ => ()) <$> S.close (S.values k) (S.sifted A)
/-- The first extracted path from an unlisted key. -/
def crowdStray (A : S.Crowd U Y) : Prog W.Z W.R (Option (S.T.Ring × S.T.Path × V)) := do
  let k ← sample (unif (Fin U → K))
  let r ← closeWorld (S.values k) (S.inside true (S.sifted A))
  pure (r.2.findSome? fun u => u.2.2.bind fun f => if f.2.2 ∉ S.T.keys u.1.ring then some (u.1.ring, f.2.1, f.2.2) else none)
/-- The first two extracted keys that differ and have one public key. -/
def crowdColl (A : S.Crowd U Y) : Prog W.Z W.R (Option (Option X × K × K)) := do
  let k ← sample (unif (Fin U → K))
  let r ← closeWorld (S.values k) (S.inside true (S.sifted A))
  let f := r.2.filterMap (·.2.2)
  pure ((f.product f).findSome? fun g => if g.1.1 ≠ g.2.1 ∧ g.1.2.2 = g.2.2.2 then some (none, g.1.1, g.2.1) else none)
/-- Accepts if an extracted key or a guess opens an honest public key. -/
def crowdPrf (A : S.Crowd U Y) : PrfAdv W U (Option X) V := S.inside true do
  let r ← S.sifted A
  ((∃ u ∈ r.2, ∃ f ∈ u.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·) <$> S.opened r.1
end Scheme

/-- **Correctness.** A served request gives a proof that verifies, except with the proof system's error of completeness. -/
def Correct : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] (S : Scheme W K X M V) (U : ℕ)
    (A : S.Attacker U (S.Request U)), S.real (S.gapped A) ≤ S.Γ.incomplete S.env (S.gapR A)
/-- **After part 4.** New statements open only dishonest keys, so c dishonest keys give at most c values on an input. -/
def Outnumbered : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (U : ℕ) (A : S.Crowd U Y),
  S.real (S.crowded A) ≤ S.Γ.slack S.env (S.zkR (S.crowded A)) + S.Γ.simExt S.env (S.crowdExt A) + stray S.T (S.crowdStray A)
    + coll S.F (S.crowdColl A) + prf S.F (S.crowdPrf A) + U * Fintype.card K / Fintype.card V

end Vrf.Ring
