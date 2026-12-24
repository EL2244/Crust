import Vrf.Ring.Statement.Figures
import Vrf.Ring.Statement.SharedAscon
/-! # Pins for the runs under the reductions, and for the reductions from the shared games, on all attackers -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Scheme
variable {W : Ideal.World} {K X M V Y B E α : Type} {RE : E → Type} (S : Scheme W K X M V) {U : ℕ}
/-- Pin: a check learns the verdict and the extractor's witness, and the simulated world passes calls on. -/
theorem check_pins (s π) (p : Prog W.Z W.R α) (e : E) (b) (r : S.Sim E RE α) (h : (e : E) → Prog W.Z W.R (RE e))
    (t : Prog (W.Z ⊕ E) (Two W.R RE) α) (k : Fin U → K) (a) :
    S.check (RE := RE) s π = (S.pub (S.inst s).prog >>= fun c => .ask (.check (s, c) π) fun r : Bool × Option S.Wit => r.2.elim (pure (r.1, none)) fun w =>
      if S.rel (s, c) w then (fun pk => (r.1, some (S.key w, S.path w, pk))) <$> S.pub (S.F (S.key w) none).prog else pure (r.1, none)) ∧
    S.pub (RE := RE) p = p.via (fun z => .ask (.other (.inl z)) .ret) ∧ S.further (RE := RE) e = .ask (.other (.inr e)) .ret ∧
    S.inside b r = aside S.ν (Prod.fst <$> S.Γ.ideal b r) ∧
    closeWorld h t = t.via (fun | .inl z => .ask z .ret | .inr e => h e) ∧ S.values k a = (S.F (k a.1) a.2).prog :=
  ⟨congrArg (_ >>= ·) (funext fun _ => congrArg (Prog.ask _) (funext fun ⟨_, w⟩ => by cases w <;> rfl)), rfl, rfl, rfl, rfl, rfl⟩
/-- Pin: the owner's run answers H′ from a table of its own, presents each pair and key, and checks each proof. -/
theorem extracted_pin [Fintype Y] [Nonempty Y] (β : PMF B) (A : S.Owner Y B) (z p x v T u) :
    S.extracted β A = ((Prog.bind A (forEach · S.announce)).serve (S.ownerSim β) (fun _ => none) >>= fun r => forEach r.1 fun u =>
      S.pub (S.T.root u.1.ring).prog >>= fun root => (u.1, ·) <$> S.check ⟨root, u.1.x, u.1.m, u.1.v⟩ u.1.π) ∧
    S.ownerSim (Y := Y) β (.world z) T = .ask (.other (.inl z)) (fun r => .ret (r, T)) ∧
    S.ownerSim (Y := Y) β (.hash p) T = .ask (.hash p) (fun r => .ret (r, T)) ∧
    S.ownerSim (Y := Y) β (.out x v) T = .ask (.other (.inr (some x, v))) (fun _ => lookup (x, v) T) ∧
    S.ownerSim (Y := Y) β (.show v) T = .ask (.other (.inr (none, v))) (fun r => .ret (r, T)) ∧
    S.ownerSim (Y := Y) β .coin T = (·, T) <$> sample β ∧
    S.announce (Y := Y) (B := B) u = forEach (S.T.keys u.ring) (fun pk => S.act (.show pk)) >>= fun _ => .ask (.out u.x u.v) fun y => .ret (u, y) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Pin: in the simulated world the members pass calls on, ask for values, and simulate a proof only for a path that opens. -/
theorem shadow_pin (A : S.Attacker U α) (pk : Fin U → V) (z p i root path x m) :
    S.simulated A = (each U (fun i => S.further (RE := Vals U X V) (i, none)) >>= fun pk => (pk, ·) <$> (A pk).via (S.shadow pk)) ∧
    S.shadow pk (.world z) = .ask (.other (.inl z)) .ret ∧ S.shadow pk (.hash p) = .ask (.hash p) .ret ∧
    S.shadow pk (.prove i root path x m) = S.pub (S.T.opens root path (pk i)).prog >>= fun ok => if ok then
      S.further (RE := Vals U X V) (i, some x) >>= fun v : V => S.pub (S.inst ⟨root, x, m, v⟩).prog >>= fun c =>
        .ask (.simulate (⟨root, x, m, v⟩, c)) fun π => .ret (some (v, π)) else pure none := ⟨rfl, rfl, rfl, rfl⟩
variable [Fintype K] [Nonempty K]
/-- Pin: the reduction to hiding plays the members with keys of its own, and gives the attacker's verdict. -/
theorem zkR_pin (A : S.Attacker U Prop) (pk) :
    let pub {α : Type} (p : Prog W.Z W.R α) : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf α := p.via fun z => .ask (.other z) .ret
    S.zkR A = (sample (unif (Fin U → K)) >>= fun k => each U (fun i => pub (S.F (k i) none).prog) >>= fun pk => (A pk).via fun
      | .world z => .ask (.other z) .ret
      | .hash z => .ask (.hash z) .ret
      | .value i x => pub (S.F (k i) (some x)).prog
      | .prove i root p x m => pub (S.T.opens root p (pk i)).prog >>= fun ok => if ok then pub (S.F (k i) (some x)).prog >>= fun v =>
          pub (S.inst ⟨root, x, m, v⟩).prog >>= fun c => pub (S.wit ⟨root, x, m, v⟩ (k i) p).prog >>= fun w =>
            .ask (.prove (⟨root, x, m, v⟩, c) w) fun π => .ret (some (v, π)) else pure none) ∧
    S.flip A pk = Not <$> A pk := ⟨rfl, rfl⟩
variable [Fintype Y] [Nonempty Y]
omit [Fintype K] [Nonempty K] in
/-- Pin: the runs of part 4 check the attacker's own proofs, and the judge gives the verifier's verdict on a new claim. -/
theorem opening_pin (A : S.Forger U Y) (C : S.Crowd U Y) (pk) :
    S.opening A = (S.simulated (S.claimed A) >>= fun r => (r.1, r.2.1, r.2.2.1, ·) <$> S.check r.2.2.1 r.2.2.2.1) ∧
    S.sifted C = (S.simulated (S.fresher C) >>= fun r => (r.1, ·) <$> forEach r.2 fun u => (u.1, ·) <$> S.check u.2 u.1.π) ∧
    S.judged A pk = (S.claimed A pk >>= fun r => S.base (S.verify r.2.1 r.2.2.1) >>= fun ok => pure (ok = true ∧ r.2.2.2)) ∧
    S.fresher C pk = aside (fun _ => unif Y) ((C pk).serve S.noting [] >>= fun r => (·.filter (·.2 ∉ r.2)) <$>
      forEach r.1 fun u => (fun root => (u, ⟨root, u.x, u.m, u.v⟩)) <$> up (S.base (up (S.T.root u.ring).prog))) ∧
    S.claimed A pk = aside (fun _ => unif Y) ((A pk).serve S.noting [] >>= fun r => match r.1 with
      | .ring g x m v π => up (S.base (up (S.T.root g).prog)) >>= fun root =>
        pure (r.1, ⟨root, x, m, v⟩, π, ⟨root, x, m, v⟩ ∉ r.2 ∧ ∀ a ∈ S.T.keys g, ∃ i, a = pk i)
      | .frame s π i x' => .ask (.inl (.value i x')) fun v' : V => .ask (.inr (s.x, s.v)) fun y : Y => .ask (.inr (x', v')) fun y' : Y =>
        .ret (r.1, s, π, s ∉ r.2 ∧ y = y')) :=
  ⟨rfl, rfl, rfl, rfl, congrArg (aside _) (congrArg (_ >>= ·) (funext fun ⟨r, _⟩ => by cases r <;> rfl))⟩
variable {S} (L : S.Listed)
omit [Fintype Y] [Nonempty Y] in
/-- Pin: the members of Theorem 1 answer a request of the shared game. -/
theorem relay_pin (pk : Fin U → V) (z p a e i l x m) :
    L.relay (Y := Y) pk (.inl (.inl (.inl z))) = .ask (.inl (.world z)) .ret ∧ L.relay (Y := Y) pk (.inl (.inl (.inr p))) = .ask (.inl (.hash p)) .ret ∧
    L.relay (Y := Y) pk (.inl (.inr a)) = .ask (.inr a) .ret ∧
    L.relay (Y := Y) pk (.inr (.output e)) = .ask (.inl (.value e.1 e.2)) (fun v : V => .ask (.inr (e.2, v)) fun y : Y => .ret (some y)) ∧
    L.relay (Y := Y) pk (.inr (.act (.corrupt i))) = pure none ∧
    L.relay (Y := Y) pk (.inr (.act (.prove i l x m ()))) = if pk i ∈ l then (fun π => some (some π, ())) <$> (L.ring l).elim (pure none) fun g =>
      up (S.base (up (S.T.root g).prog) >>= fun root => S.base (up (L.path l (pk i)).prog) >>= fun p =>
        .ask (.prove i root p x m) fun r : Option (V × Option S.Pf) => .ret (r.bind fun r => r.2.map (r.1, ·))) else pure none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Pin: the reductions from the shared games hand on the attacker's verdict or claims, and nothing else. -/
theorem shared_reductions (P : ((L.vrf Y).system U false).Player α) (O : Unit → Prog _ (S.Hashes Y) (List (L.vrf Y).Claim))
    (A : ((L.vrf Y).system U false).Player (L.vrf Y).Claim) (C : ((L.vrf Y).system U false).Player (Fin U × X × (L.vrf Y).Claim)) (d pk c) :
    L.sub (Y := Y) c = ((L.ring c.1).bind fun g => c.2.2.2.map fun p => ⟨g, c.2.1, c.2.2.1, p.1, p.2⟩) ∧
    L.toValues P pk = aside (fun _ => unif Y) ((P pk).via (L.relay pk)) ∧
    L.toOwner O = (List.filterMap L.sub <$> (O ()).via fun
      | .inl (.inl z) => .ask (.world z) .ret | .inl (.inr z) => .ask (.hash z) .ret | .inr a => .ask (.out a.1 a.2) .ret : Prog _ _ _) ∧
    L.toForger d A pk = (fun c => (L.sub c).elim d fun u => .ring u.ring u.x u.m u.v u.π) <$> (A pk).via (L.relay pk) ∧
    L.toFramer d C pk = (C pk).via (L.relay pk) >>= fun c => (L.sub c.2.2).elim (pure d) fun u =>
      (fun root => .frame ⟨root, u.x, u.m, u.v⟩ u.π c.1 c.2.1) <$> up (S.base (up (S.T.root u.ring).prog)) := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Pin: the finders that play the real game name lists that the attacker used, and keys of members. -/
theorem played_reductions (P : ((L.vrf Y).system U false).Player α) (C : ((L.vrf Y).system U false).Player (Fin U × X × (L.vrf Y).Claim)) (list) :
    let c := ((L.vrf Y).system U false).game (α := α) fun _ _ => pure True
    L.played P = aside S.ν (aside (fun _ => unif Y) (Quantum.Code.run ⟨c.σ, c.first, c.host, fun a s => pure (a, s)⟩ P ())) ∧
    L.twinR P list = (fun r => (list r.1, (Core.System.acts r.2.2.2).filterMap fun | (.prove _ l .., _) => some l | _ => none)) <$> L.played P ∧
    L.pairR C = L.played C >>= fun r => let k : Fin U → K := r.2.2.1; each U (fun j => (S.F (k j) (some r.1.2.1)).prog) >>= fun v =>
      pure (((List.finRange U).find? fun j => k j ≠ k r.1.1 ∧ v j = v r.1.1).map fun j => (some r.1.2.1, k j, k r.1.1)) := by
  refine ⟨rfl, congrArg (· <$> _) (funext fun r => congrArg (Prod.mk _) (List.filterMap_congr ?_)), rfl⟩
  rintro ⟨_ | _, _⟩ - <;> rfl
/-- Pin: the log of served statements, the count of values beside honest members, and the sums of errors. -/
theorem judge_terms [Fintype X] [Fintype V] [Nonempty V] (A : S.Attacker U Prop) (F : S.Forger U Y) (C : S.Crowd U Y) (p : S.Base α)
    (pk : Fin U → V) (i : Fin U) (root path x m z h a l q) :
    S.noting (Y := Y) (.inl (.prove i root path x m)) l = .ask (.inl (.prove i root path x m))
      (fun r : Option (V × Option S.Pf) => .ret (r, r.elim l fun r => ⟨root, x, m, r.1⟩ :: l)) ∧
    (∀ c ∈ [.inl (.world z), .inl (.hash h), .inl (.value i x), .inr a], S.noting (U := U) (Y := Y) c l = .ask c fun r => .ret (r, l)) ∧
    S.base (U := U) p = p.via (fun | .inl z => .ask (.world z) .ret | .inr z => .ask (.hash z) .ret) ∧
    S.crowded C pk = (S.fresher C pk >>= fun l => forEach l (fun u => (u.1, ·) <$> S.base (S.verify u.2 u.1.π)) >>= fun l =>
      pure (∃ x, ∃ l' : List S.Sub, (∀ u ∈ l', (u, true) ∈ l ∧ u.x = x) ∧
        ((l'.flatMap fun u => S.T.keys u.ring).toFinset.filter fun a => ∀ i, a ≠ pk i).card < (l'.map (·.v)).toFinset.card)) ∧
    S.twoErrors A = S.Γ.slack S.env (S.zkR A) + |prfReal S.F (S.prfR A) - prfIdeal (S.prfR A)| ∧
    S.forgeErrors F q = S.Γ.slack S.env (S.zkR (S.judged F)) + S.Γ.simExt S.env (S.forgeExt F) + stray S.T (S.forgeStray F) +
      coll S.F (S.forgeColl F) + prf S.F (S.forgePrf F) + (q + 2) ^ 2 / (2 * Fintype.card Y) + U * Fintype.card K / Fintype.card V := by
  refine ⟨rfl, fun c m => ?_, congrArg (Prog.via · p) (funext fun | .inl _ => rfl | .inr _ => rfl), rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> rfl
/-- Pin: the games of the weak PRF and of stray paths, on all programs. -/
theorem prf_stray {A : Type} [Fintype A] [Fintype V] [Nonempty V] (F : Fn W K A V) (D : PrfAdv W U A V) (T : Members W V) (P) :
    let run (f : Fin U × A → V) : Prog W.Z W.R Prop := D.via fun | .inl z => .ask z .ret | .inr p => .ret (f p)
    prf F D = |W.Pr (fun ω => sample (unif (Fin U → K)) >>= fun k => run fun p => (F (k p.1) p.2).val ω) -
      W.Pr fun _ => sample (unif (Fin U × A → V)) >>= run| ∧
    stray T P = W.Pr fun ω => (fun r => ∃ g p v, r = some (g, p, v) ∧ v ∉ T.keys g ∧ (T.opens ((T.root g).val ω) p v).val ω) <$> P := by
  have e (f) : withValues f D = D.via fun | .inl z => .ask z .ret | .inr p => .ret (f p) :=
    congrArg (Prog.via · D) (funext fun | .inl _ => rfl | .inr _ => rfl)
  exact ⟨by simp only [← e]; rfl, rfl⟩
end Vrf.Ring.Witness
