import Vrf.Ring.Quantum.Statement.ForgeRoot
import Vrf.Ring.Quantum.Statement.Twins
/-! # Pins for the reductions against quantum queries, on all attackers, and for the games in which they land -/
noncomputable section
namespace Vrf.Ring.QPins
open Common Classical Vrf.Ideal Vrf.Nizk Vrf.Qrom Vrf.Ring.Scheme
section Games
variable {W : Ideal.World} {K A V G α : Type} {RG : G → Type} (E : Env G RG) (F : Fn W K A V) {U : ℕ}
/-- Pin: the games of the terms that stay in the bounds run the program on the drawn tables, and judge what it names. -/
theorem term_pins (T : Members W V) :
    let run {β : Type} (B : Prog (W.Z ⊕ G) (Two W.R RG) β) (φ : W.Ω → β → Prop) : ℝ :=
      ((W.μ.bind fun ω => (Core.beside (.fixed (W.g ω)) E).law (φ ω <$> B)) True).toReal
    (∀ B, twin F E B = run B fun ω l => ∃ c ∈ l, ∃ k k', k ≠ k' ∧ (F k c.1).val ω = c.2 ∧ (F k' c.1).val ω = c.2) ∧
    (∀ B, qstray T E B = run B fun ω r => ∃ g p v, r = some (g, p, v) ∧ v ∉ T.keys g ∧ (T.opens ((T.root g).val ω) p v).val ω) ∧
    (∀ B, qcoll F E B = run B fun ω r => ∃ a k k', r = some (a, k, k') ∧ k ≠ k' ∧ (F k a).val ω = (F k' a).val ω) ∧
    ∀ ring B, T.twinsBy ring E B =
      run B fun ω r => ∃ l ∈ r.2, l ≠ r.1 ∧ ∃ g ∈ ring r.1, ∃ g' ∈ ring l, (T.root g).val ω = (T.root g').val ω :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
/-- Pin: the real world of ε_tell has uniform keys, true values and true tests, and the ideal one has uniform values and no pass. -/
theorem tell_pins [Fintype K] [Nonempty K] [Fintype A] [Fintype V] [Nonempty V] (D : Teller W RG U K A V Prop) :
    (∀ f t, telling f t D = D.via fun | .inl z => .ask z .ret | .inr (.inl p) => .ret (f p) | .inr (.inr p) => .ret (t p)) ∧
    tell F E D = |chanceBy W E (fun ω => sample (unif (Fin U → K)) >>= fun k =>
        telling (fun p => (F (k p.1) p.2).val ω) (fun p => decide (k p.1 = p.2)) D) -
      chanceBy W E fun _ => sample (unif (Fin U × A → V)) >>= fun f => telling f (fun _ => false) D| ∧
    ∀ o j q d h v, D.Fits o j q d h v ↔ Counted Tell.oracle (onTell o) j q d h D ∧ Law.Calls (!Tell.oracle ·) D v :=
  ⟨fun _ _ => rfl, rfl, fun _ _ _ _ _ _ => .rfl⟩
end Games

variable {W : Ideal.World} {K X M V Y N B : Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed) (T : S.Told) (O : S.Opener)
/-- Pin: the changes of order pass each call to the same oracle. -/
theorem order_pins (z : W.Z) (p : S.Z) (a : X × V) :
    (toWide (S := S) (Y := Y) (.inl (.inl z)) = .ask (.inl (.inl z)) .ret ∧ toWide (Y := Y) (.inl (.inr p)) = .ask (.inr p) .ret ∧
      toWide (S := S) (Y := Y) (.inr a) = .ask (.inl (.inr a)) .ret) ∧
    (toSide (S := S) (Y := Y) (.inl (.inl z)) = .ask (.inl z) .ret ∧ toSide (Y := Y) (.inl (.inr p)) = .ask (.inr (.inl p)) .ret ∧
      toSide (S := S) (Y := Y) (.inr a) = .ask (.inr (.inr a)) .ret) ∧
    (ofWide (S := S) (Y := Y) (.inl (.inl z)) = .ask (.inl (.inl z)) .ret ∧ ofWide (Y := Y) (.inr p) = .ask (.inl (.inr p)) .ret ∧
      ofWide (S := S) (Y := Y) (.inl (.inr a)) = .ask (.inr a) .ret) ∧
    (O.into (Y := Y) (.inl (.inl z)) = .ask (.inl z) .ret ∧ O.into (Y := Y) (.inl (.inr p)) = .ask (.inr (.inl (.inl p))) .ret ∧
      O.into (Y := Y) (.inr a) = .ask (.inr (.inr a)) .ret) ∧
    wanted (S := S) (Y := Y) (I := N) (.inl (.inl z)) = .ask (.other (.inl z)) .ret ∧
    world (S := S) (U := U) (Y := Y) (call z) = .ask (.inl (.inl z)) .ret ∧ hashing (U := U) (Y := Y) p = .ask (.inl (.inr (.inl p))) .ret :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
variable [Fintype K] [Nonempty K]
/-- Pin: the listers name the keys of the claims' rings and the claimed values, and nothing else. -/
theorem lister_pins (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) :
    let keys (l : List (L.vrf Y).Claim) : List (Option X × V) := (l.filterMap L.sub).flatMap fun u => (S.T.keys u.ring).map (none, ·)
    L.keysOf A = keys <$> A.via toSide ∧
    L.pairsOf A = (fun l => keys l ++ (l.filterMap L.sub).map fun u => (some u.x, u.v)) <$> A.via toSide := ⟨rfl, rfl⟩
/-- Pin: the liar hands in one of the claims, and the player gives the outputs that the verifier accepts. -/
theorem owner_pins (u₀) (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) (C : L.QOwner Y N B) (ω z p m) :
    L.liar u₀ A = (A >>= fun l => up ((l.filterMap L.sub).foldr (fun u w => up (S.T.root u.ring).prog >>= fun root =>
      up (S.inst ⟨root, u.x, u.m, u.v⟩).prog >>= fun c => own (S.Γ.verify (⟨root, u.x, u.m, u.v⟩, c) u.π) >>= fun ok =>
        if ok = true ∧ ¬ ∃ w, S.rel (⟨root, u.x, u.m, u.v⟩, c) w then pure (⟨root, u.x, u.m, u.v⟩, u.π) else w) (pure u₀) : S.Base _)).via toWide ∧
    L.judged C = Prog.bind C (fun l => up (List.filterMap id <$> forEach l fun c : (L.vrf Y).Claim =>
      Option.map (Output.mk c.1 c.2.1) <$> (L.vrf Y).check c)) ∧
    L.player C = (sample W.μ >>= fun ω => (L.judged C).via (asPlayer ω) : Prog _ _ _) ∧
    asPlayer (S := S) (Y := Y) (N := N) (B := B) ω (.inl (.inl (.inl z))) = .ret (W.g ω z) ∧
    asPlayer (S := S) (Y := Y) (N := N) (B := B) ω (.inl (.inl (.inr p))) = .ask (.inl (.inl (.inl p))) .ret ∧
    asPlayer (S := S) (Y := Y) (N := N) (B := B) ω (.inr m) = .ask (.inr m) .ret := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Pin: the finders name only what the extractor gave, and the prover hands in the claims. -/
theorem finder_pins (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) :
    let run := A.via O.into >>= fun l => List.filterMap id <$> forEach (l.filterMap L.sub) O.found
    L.strayer O A = (fun f => (f.find? fun r => decide (r.2.2.2 ∉ S.T.keys r.1)).map fun r => (r.1, r.2.2)) <$> run ∧
    L.collider O A = (fun f => ((f.product f).find? fun r => decide (r.1.2.1 ≠ r.2.2.1 ∧ r.1.2.2.2 = r.2.2.2.2)).map
      fun r => (none, r.1.2.1, r.2.2.1)) <$> run ∧
    L.prover A = (A >>= fun l => forEach (l.filterMap L.sub) fun u =>
      (fun root => ((⟨root, u.x, u.m, u.v⟩ : S.St), u.π)) <$> up (up (S.T.root u.ring).prog)).via toWide := ⟨rfl, rfl, rfl⟩
/-- Pin: after any proofs the teller passes calls on, asks for values, and tests only the key of a guess. -/
theorem teller_pins (u : T.τ) (l : List (Fin U × S.St × S.T.Path)) (z p a e i s path t) (k : Fin U → K) (c) (A : L.Player Y U Prop) :
    L.teller T A = L.plays (T.telling U Y) A ∧ L.asker A = L.plays (S.asking U Y) A ∧ (S.asking U Y).oracle k c = wanted c ∧
    (T.telling U Y).oracle (u, l) (.inl (.inl z)) = .ask (.inl (.inl z)) .ret ∧
    (T.telling U Y).oracle (u, l) (.inl (.inr p)) = (T.query u p).via (fun | .inl z => hashing z | .inr t => tested l t) ∧
    (T.telling U Y).oracle (u, l) (.inr a) = .ask (.inl (.inr (.inr a))) .ret ∧ (T.telling U Y).value (u, l) e = .ask (.inr (.inl e)) .ret ∧
    (T.telling U Y).prove i s path (u, l) = (world (S.inst s).prog >>= fun c =>
      (fun r => (r.1, r.2, l ++ [(i, s, path)])) <$> (T.simulate (s, c) u).via hashing) ∧
    tested (Y := Y) l t = l[t.1]?.elim (pure none) fun e => .ask (.inr (.inr (e.1, S.keyOf t.2))) fun ok : Bool => if ok then
      (fun w => (some w).filter fun w => decide (S.Γ.secret w = t.2)) <$> world (S.wit e.2.1 (S.keyOf t.2) e.2.2).prog else pure none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Pin: the judges run the attacker, and give the verdict of the shared game on its log. -/
theorem judge_pins (A : L.Player Y U (L.vrf Y).Claim) (C : L.Player Y U (Fin U × X × (L.vrf Y).Claim)) (pk) :
    L.forging A pk = ((A pk).serve L.noting [] >>= fun r =>
      up ((L.vrf Y).forges (c := false) r.1 (pk, fun _ => Classical.arbitrary K, r.2))) ∧
    L.framing C pk = (C pk).serve L.noting [] >>= fun r => up ((L.vrf Y).check r.1.2.2) >>= fun v =>
      call (R := L.Reply) (.inr (.output (r.1.1, r.1.2.1))) >>= fun y : Option Y =>
        pure (v ≠ none ∧ v = y ∧ (.corrupt r.1.1, true) ∉ Core.System.acts r.2 ∧
          (r.1.2.1 = r.1.2.2.2.1 → ∀ a, (.prove r.1.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2.1 a, true) ∉ Core.System.acts r.2)) := ⟨rfl, rfl⟩
/-- Pin: the ideal run gives the attacker's result, and the listers of rings name its list and those of its requests to prove. -/
theorem ideal_pins [Fintype X] [Fintype V] [Nonempty V] {α : Type} (P : L.Player Y U α) (A : L.Player Y U (L.vrf Y).Claim)
    (C : L.Player Y U (Fin U × X × (L.vrf Y).Claim)) (pk f c d) (claim : α → _) :
    let asked (l : ((L.vrf Y).system U false).Log) : List (List V) :=
      (Core.System.acts l).filterMap fun | (.prove _ l .., _) => some l | _ => none
    L.ideal T P = (Prod.fst <$> (L.plays (S.lying U Y) P).serve T.bare (T.start, [])).via ofWide ∧
    L.forged T A = (fun c => [c]) <$> L.ideal T A ∧ (S.lying U Y).oracle f c = wanted c ∧
    L.provedOn A pk = (fun r => (r.1.1, asked r.2)) <$> (A pk).serve L.noting [] ∧
    L.lists C pk = (fun r => (r.1.2.2.1, asked r.2)) <$> (C pk).serve L.noting [] ∧
    L.forger d claim P = L.plays (S.lying U Y) P >>= fun r => (L.sub (claim r)).elim (pure d) fun u =>
      (fun root => (⟨root, u.x, u.m, u.v⟩, u.π)) <$> (S.T.root u.ring).prog.via fun z => .ask (.other (.inl z)) .ret := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩ <;> refine congrArg (· <$> _) (funext fun r => congrArg (Prod.mk _) (List.filterMap_congr ?_)) <;>
    rintro ⟨_ | _, _⟩ - <;> rfl
/-- Pin: in the mode's world a teller makes the same calls, requests and tests. -/
theorem mode_pin [Fintype X] {G α : Type} {RG : G → Type} (D : Teller (hashed asconWorld (Option X) Block) RG U KeyBits (Option X) Block α) (z g) :
    D.toMode = D.via (fun | .inl c => up (toMode c) | .inr c => .ask (.inr c) .ret) ∧
    toMode (X := X) (RG := RG) (.inl z) = .ask (.inl (.inl z)) .ret ∧ toMode (X := X) (RG := RG) (.inr g) = .ask (.inr g) .ret :=
  ⟨congrArg (Prog.via · D) (funext fun | .inl _ => rfl | .inr _ => rfl), rfl, rfl⟩
end Vrf.Ring.QPins
