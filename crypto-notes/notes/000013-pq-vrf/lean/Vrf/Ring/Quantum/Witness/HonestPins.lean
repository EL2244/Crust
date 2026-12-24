import Vrf.Ring.Quantum.Statement.Honest
/-! # Pins for the games, reductions and marks of parts 3 and 4 -/
noncomputable section
namespace Vrf.Ring.QHonest.Witness
open Common Classical Vrf.Ideal Vrf.Nizk Vrf.Qrom Vrf.Ring.Scheme
variable {W : Ideal.World} {K X M V Y Q : Type} {R : Q → Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed) (T : S.Told)
  [Fintype K] [Nonempty K]
/-- The members' code on its parts. -/
theorem members_pins (B : S.Back U Y R) (pk : Fin U → V) (u : B.σ) (i l x m c) (A : L.Player Y U Prop) :
    L.members B (.inl c) (pk, u) = (·, pk, u) <$> B.oracle u c ∧
    L.members B (.inr (.output (i, x))) (pk, u) = (B.value u (i, some x) >>= fun v => (fun y : Y => (some y, pk, u)) <$> B.oracle u (.inr (x, v))) ∧
    L.members B (.inr (.act (.corrupt i))) (pk, u) = pure (none, pk, u) ∧
    (pk i ∉ l → L.members B (.inr (.act (.prove i l x m ()))) (pk, u) = pure (none, pk, u)) ∧
    (pk i ∈ l → L.ring l = none → L.members B (.inr (.act (.prove i l x m ()))) (pk, u) = pure (some (some none, ()), pk, u)) ∧
    (∀ g, pk i ∈ l → L.ring l = some g → L.members B (.inr (.act (.prove i l x m ()))) (pk, u) = do
      let root ← (S.T.root g).prog.via fun z => B.oracle u (.inl (.inl z)); let p ← (L.path l (pk i)).prog.via fun z => B.oracle u (.inl (.inl z))
      let v ← B.value u (i, some x)
      (fun r => (some (some (r.1.map (v, ·)), ()), pk, r.2)) <$> B.prove i ⟨root, x, m, v⟩ p u) ∧
    L.plays B A = B.start >>= fun u => each U (fun i => B.value u (i, none)) >>= fun pk => Prod.fst <$> (A pk).serve (L.members B) (pk, u) :=
  ⟨rfl, rfl, rfl, fun h => if_neg h, fun h e => (if_pos h).trans (by rw [e]; rfl), fun _ h e => (if_pos h).trans (by rw [e]; rfl), rfl⟩
/-- The asker hands in witnesses, the teller asks for values and tests, and the liar draws values and hands in its claim. -/
theorem reduction_pins [Fintype X] [Fintype V] [Nonempty V] (k : Fin U → K) (i s p e z a g) (u : T.τ) (f : Fin U × Option X → V) (d) :
    (wanted (Y := Y) (I := Unit) (.inl (.inr z)) = .ask (.hash z) .ret ∧ wanted (S := S) (Y := Y) (I := Unit) (.inr a) = .ask (.other (.inr a)) .ret) ∧
    ((S.asking U Y).start = sample (unif (Fin U → K)) ∧
      (S.asking U Y).value k e = (S.F (k e.1) e.2).prog.via (fun z => .ask (.other (.inl z)) .ret) ∧
      (S.asking U Y).prove i s p k = (S.wit s (k i) p).prog.via (fun z => .ask (.other (.inl z)) .ret) >>= fun w =>
        .ask (.prove s w) fun π => .ret (π, k)) ∧
    ((T.telling U Y).start = pure (T.start, []) ∧ (T.telling U Y).value (u, []) e = .ask (.inr (.inl e)) .ret ∧
      (T.telling U Y).oracle (u, []) (.inr a) = .ask (.inl (.inr (.inr a))) .ret ∧
      (T.telling U Y).oracle (u, []) (.inl (.inr z)) = (T.query u z).via (fun | .inl z => hashing z | .inr t => tested [] t) ∧
      ((T.telling U Y).prove i s p (u, []) = world (S.inst s).prog >>= fun c => (fun r => (r.1, r.2, [(i, s, p)])) <$> (T.simulate (s, c) u).via hashing) ∧
      tested (Y := Y) ([] : List (Fin U × S.St × S.T.Path)) (0, g) = pure none ∧ tested (Y := Y) [(i, s, p)] (1, g) = pure none ∧
      tested (Y := Y) [(i, s, p)] (0, g) = .ask (.inr (.inr (i, S.keyOf g))) fun ok : Bool => if ok then
        (fun w => (some w).filter fun w => decide (S.Γ.secret w = g)) <$> world (S.wit s (S.keyOf g) p).prog else pure none) ∧
    ((S.lying U Y).start = sample (unif (Fin U × Option X → V)) ∧ (S.lying U Y).value f e = pure (f e) ∧
      (S.lying U Y).prove i s p f = .ask (.prove s ()) (fun π => .ret (π, f)) ∧
      ∀ (A : L.Player Y U (L.vrf Y).Claim), L.forger d id A = L.plays (S.lying U Y) A >>= fun c => (L.sub c).elim (pure d) fun u =>
        (fun root => (⟨root, u.x, u.m, u.v⟩, u.π)) <$> (S.T.root u.ring).prog.via fun z => .ask (.other (.inl z)) .ret) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
/-- The proof system's games: tests pass at the secret of a kept witness, and fail without witnesses. -/
theorem game_pins {G : Type} {RG : G → Type} (u : T.τ) (ws l z s w t g) :
    T.host (RG := RG) (.hash z) (u, ws) = (·, u, ws) <$> own (T.ask (fun p => ws[p.1]?.filter fun w => decide (S.Γ.secret w = p.2)) u z) ∧
    T.host (RG := RG) (.prove s w) (u, ws) = (S.full s >>= fun x => if S.rel x w then (fun r => (r.1, r.2, ws ++ [w])) <$> own (T.simulate x u)
      else pure (none, u, ws)) ∧
    T.bare (RG := RG) (.hash z) (u, l) = (·, u, l) <$> own (T.ask (fun _ => none) u z) ∧
    T.bare (RG := RG) (.prove s ()) (u, l) = (S.full s >>= fun x => (fun r => (r.1, r.2, s :: l)) <$> own (T.simulate x u)) ∧
    S.proving (RG := RG) (.prove s w) = (S.full s >>= fun x => if S.rel x w then own (S.Γ.prove x w) else pure none) ∧
    S.proving (RG := RG) (.other g) = .ask (.inl g) .ret ∧ S.proving (RG := RG) (.hash z) = .ask (.inr z) .ret ∧
    T.ask t u z = (T.query u z).via fun | .inl z => call z | .inr p => pure (t p) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The judge logs requests and not calls of oracles, and the sum of the two errors. -/
theorem judge_pins [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] (E₀) (c e a l) (A : L.Player Y U Prop) :
    L.noting (Y := Y) (U := U) (.inl c) l = .ask (.inl c) (fun r => .ret (r, l)) ∧
    L.noting (Y := Y) (U := U) (.inr (.output e)) l = .ask (.inr (.output e)) (fun r => .ret (r, ⟨.output e, r⟩ :: l)) ∧
    L.noting (Y := Y) (U := U) (.inr (.act a)) l = .ask (.inr (.act a)) (fun r => .ret (r, ⟨.act a, r⟩ :: l)) ∧
    L.hides T E₀ A = T.gap (outerHash X V Y) E₀ (L.plays (S.asking U Y) A) +
      |tellReal S.F (Core.beside E₀ (outerHash X V Y)) (L.plays (T.telling U Y) A) -
        tellIdeal (Core.beside E₀ (outerHash X V Y)) (L.plays (T.telling U Y) A)| ∧
    (L.One ↔ ∀ ω l l' g g', L.ring l = some g → L.ring l' = some g' → (S.T.root g).val ω = (S.T.root g').val ω → l = l') :=
  ⟨rfl, rfl, rfl, rfl, .rfl⟩
/-- What each mark counts. -/
theorem mark_pins (o : W.Z → Bool) (y : W.Z) (z : S.Z) (a : X × V) (e act) (i : Fin U) (k : K) (b : Option X) (s w) :
    let c : List (L.Call' Y U) := [.inl (.inl (.inl y)), .inl (.inl (.inr z)), .inl (.inr a), .inr (.output e), .inr (.act act)]
    let t : List ((W.Z ⊕ S.Z) ⊕ Fin U × Option X ⊕ Fin U × K) := [.inl (.inl y), .inl (.inr z), .inr (.inl (i, b)), .inr (.inr (i, k))]
    c.map onHash = [false, true, false, false, false] ∧ c.map (onBase o) = [o y, true, false, false, false] ∧
    c.map L.onAct = [false, false, false, false, true] ∧ c.map onOut = [false, false, true, false, false] ∧
    t.map Tell.oracle = [true, true, false, true] ∧ t.map Tell.test = [false, false, false, true] ∧ t.map (onTell o) = [o y, false, false, true] ∧
    (∀ q d h n, Wants.Fits S (RG := Outs X V Y) (I := S.Wit) (.ask (.prove s w) fun _ => .ret ()) q d h n → 1 ≤ n) ∧
    ¬ Wants.Fits S (RG := Outs X V Y) (I := S.Wit) (.ask (.prove s w) fun _ => .ret ()) 0 0 0 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ h => h.2.1, fun h => nomatch h.2.1⟩
end Vrf.Ring.QHonest.Witness
