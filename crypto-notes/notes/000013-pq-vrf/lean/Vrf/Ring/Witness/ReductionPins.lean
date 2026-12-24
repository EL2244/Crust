import Vrf.Ring.Statement.Figures
/-! # Pins for the reductions, on all attackers: what they pass on, and what they name at the end -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Math Scheme
section
variable {W : Ideal.World} {K X M V Y B : Type} (S : Scheme W K X M V) [Fintype Y] [Nonempty Y]
/-- Pin: the reductions of parts 1 and 2 name only what the extractor gave. -/
theorem owner_reductions (β : PMF B) (A : S.Owner Y B) : let run := closeWorld (fun _ => pure ()) (S.inside true (S.extracted β A))
    S.comR β A = ((List.flatMap fun u => u.2.2.elim [] fun f => [((none, f.2.2), f.1), ((some u.1.x, u.1.v), f.1)]) <$>
      S.inside true (S.extracted β A) : Prog _ _ _) ∧
    S.strayR β A = (·.findSome? fun u => u.2.2.bind fun f => if f.2.2 ∉ S.T.keys u.1.ring then some (u.1.ring, f.2) else none) <$> run ∧
    S.collR β A = (fun l => ((l.filterMap (·.2.2)).product (l.filterMap (·.2.2))).findSome? fun g =>
      if g.1.1 ≠ g.2.1 ∧ g.1.2.2 = g.2.2.2 then some (none, g.1.1, g.2.1) else none) <$> run := ⟨rfl, rfl, rfl⟩
variable {U : ℕ}
/-- Pin: the distinguishers accept only if the attacker does, or if an extracted key or a listed guess opens a public key. -/
theorem prf_reductions : (∀ pk, S.opened (U := U) pk = call (R := Try.Reply (Two W.R (Vals U X V)) S.RZ S.Wit S.G) .guesses >>= fun l =>
      (fun vs => ∃ i, pk i ∈ vs) <$> forEach l fun g => S.pub (S.F (S.keyOf g.2) none).prog) ∧
    (∀ A : S.Attacker U Prop, S.prfR A = S.inside true (S.simulated A >>= fun r => (r.2 ∨ ·) <$> S.opened r.1)) ∧
    (∀ A : S.Forger U Y, S.forgePrf A =
      S.inside true (S.opening A >>= fun r => ((∃ f ∈ r.2.2.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·) <$> S.opened r.1)) ∧
    ∀ A : S.Crowd U Y, S.crowdPrf A =
      S.inside true (S.sifted A >>= fun r => ((∃ u ∈ r.2, ∃ f ∈ u.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·) <$> S.opened r.1) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- Pin: the finders of part 4 name the extracted path or key, and nothing in the other cases. -/
theorem forge_reductions [Fintype K] [Nonempty K] (A : S.Forger U Y) (C : S.Crowd U Y) :
    let run {α β : Type} (p : S.Sim _ (Vals U X V) α) (f : (Fin U → K) → α → β) : Prog W.Z W.R β :=
      sample (unif (Fin U → K)) >>= fun k => f k <$> closeWorld (S.values k) (S.inside true p)
    S.forgeStray A = run (S.opening A) (fun _ r => r.2.2.2.2.bind fun f =>
      match r.2.1 with | .ring g .. => some (g, f.2) | .frame .. => none) ∧
    S.forgeColl A = run (S.opening A) (fun k r => r.2.2.2.2.bind fun f =>
      match r.2.1 with | .frame s _ i _ => some (some s.x, f.1, k i) | .ring .. => none) ∧
    S.crowdStray C = run (S.sifted C) (fun _ r => r.2.findSome? fun u => u.2.2.bind fun f =>
      if f.2.2 ∉ S.T.keys u.1.ring then some (u.1.ring, f.2) else none) ∧
    S.crowdColl C = run (S.sifted C) fun _ r => ((r.2.filterMap (·.2.2)).product (r.2.filterMap (·.2.2))).findSome? fun g =>
      if g.1.1 ≠ g.2.1 ∧ g.1.2.2 = g.2.2.2 then some (none, g.1.1, g.2.1) else none := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> refine congrArg (_ >>= ·) (funext fun k => congrArg (_ >>= ·) (funext ?_)) <;>
    rintro ⟨_, _ | _, _, _, _ | _⟩ <;> rfl
end
end Vrf.Ring.Witness
