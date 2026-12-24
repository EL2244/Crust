import Vrf.Hash.Lottery.Statement
/-! # Secrecy with corruption

The attacker of the game on secrecy may also take an owner's seed at any time, before or after a beacon. From then on that
owner refuses all requests. In the ideal game the simulator makes the seed, and sees all candidates of that owner. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Core
namespace Terms
variable {X Z σ I : Type} {V : Z → Type} (T : Terms) (n : ℕ)
/-- A request of the game on secrecy, or the name of an owner to corrupt. -/
abbrev Raid : T.Ask n ⊕ Fin n → Type := Two (T.Reply n) fun _ => Node
abbrev Raider (X : Type) := (Fin n → Node) → Prog (X ⊕ T.Ask n ⊕ Fin n) (Two (fun _ => Node) (T.Raid n)) Prop
variable {T n}
/-- The request goes to an owner in C. -/
def Ask.To (C : List (Fin n)) : T.Ask n → Prop | .beacon _ => False | .value i _ => i ∈ C | .claim i .. => i ∈ C
def Ask.refused : (a : T.Ask n) → T.Reply n a | .beacon _ => () | .value .. => none | .claim .. => none
/-- The host h, where take gives a seed, and a list holds the owners taken. -/
def seize (h : (c : X ⊕ T.Ask n) → σ → Prog Z V (Two (fun _ => Node) (T.Reply n) c × σ)) (take : Fin n → σ → Prog Z V (Node × σ)) :
    (c : X ⊕ T.Ask n ⊕ Fin n) → σ × List (Fin n) → Prog Z V (Two (fun _ => Node) (T.Raid n) c × σ × List (Fin n))
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> h (.inl x) s.1
  | .inr (.inl a), s => if a.To s.2 then pure (a.refused, s) else (fun r => (r.1, r.2, s.2)) <$> h (.inr a) s.1
  | .inr (.inr i), s => (fun r => (r.1, r.2, i :: s.2)) <$> take i s.1
def seized (G : Code (Fin n → Node) (Two (fun _ : X => Node) (T.Reply n)) Prop I V Prop) (take : Fin n → G.σ → Prog Z V (Node × G.σ)) :
    Code (Fin n → Node) (Two (fun _ : X => Node) (T.Raid n)) Prop I V Prop :=
  ⟨G.σ × List (Fin n), fun x => (fun y => (y.1, y.2, [])) <$> G.first x, seize G.host take, fun a _ => pure a⟩
variable (T) (e : Point Node Node Draw ↪ X) (account : Fin n → Node)
/-- **The real game.** -/
def raid := seized (T.game e account) fun i s => pure ((s.1 i).2, s)
def raided (A : T.Raider n X) : ℝ := (rom X).Pr ((T.raid e account).run A ())
/-- A simulator that also makes seeds. -/
structure Robbed (X : Type) (n : ℕ) extends Sim X n where
  seed : Fin n → σ → Held n → Prog Z V (Node × σ)
/-- **The ideal game.** -/
def Robbed.game (M : Robbed X n) := seized (M.toSim.game T) fun i s =>
  let upto j k := if j = i then T.slots else s.2.2.2 j k
  (fun y => (y.1, y.2, s.2.1, s.2.2.1, upto)) <$> M.seed i s.1 (T.below s.2.2.1 upto)
def Robbed.ideal (M : Robbed X n) (A : T.Raider n X) : ℝ := (Env.random M.ν).Pr ((M.game T).run A ())

/-- n owners of chain trees, who can be corrupted. -/
abbrev prey (n : ℕ) := Secrecy.chainSystem e T.shape n true
/-- The code of the layer, on these owners. -/
def relay : Code (Fin n → Node) (Two (fun _ : X => Node) (T.Reply n)) Prop
    (Fin n → Node) (Two (fun _ : X => Node) (T.prey e n).Reply) Prop :=
  let out (i : Fin n) (x : T.shape.Pos × Draw) : Prog _ (Two (fun _ : X => Node) (T.prey e n).Reply) Node :=
    .ask (.inr (.output (i, x))) fun y => .ret (y.getD fun _ => 0)
  { σ := List Node, first := fun k => pure (k, []), last := fun a _ => pure a, host := fun
    | .inl x, l => (·, l) <$> .ask (.inl x) .ret
    | .inr (.beacon b), l => pure ((), l ++ [b])
    | .inr (.value i t), l => if T.Due l t then
        (fun c => (c.map (·.output), l)) <$> T.candidate (out i) (account i) (known l) t else pure (none, l)
    | .inr (.claim i t r), l => if T.Due l t then do
        match ← T.candidate (out i) (account i) (known l) t with
        | some c => if T.allows r ∧ T.admits r c.output then
            .ask (.inr (.act (T.opening e account (known l) i c))) fun π => .ret (π.1.map (c.output, ·), l) else pure (none, l)
        | none => pure (none, l)
      else pure (none, l) }
/-- **The reduction** also passes corruptions on. -/
def raidLayer := seized (T.relay e account) fun i l => .ask (.inr (.act (.corrupt i))) fun s => .ret (s.getD fun _ => 0, l)
/-- The chain tree's simulator with corruption, at the type that the lottery's simulator takes. -/
def tamed (n : ℕ) : (T.trees e n).Sim := let M := (Secrecy.chainLayout e T.shape n true).sim
  ⟨M.τ, M.Z, M.V, M.ν, M.start, M.oracle, M.defined, M.agrees, M.act, M.peek, fun a t => by cases a <;> exact M.keeps _ t⟩
/-- **The simulator.** -/
def robber : Robbed X n := { T.sim e account (T.tamed e n) with
  seed := fun i s L => let l := (.corrupt i, true) :: s.2.1
    (fun r => (r.1.getD fun _ => 0, r.2, l, s.2.2)) <$> T.under e account _ l s.2.2 L ((T.tamed e n).act (.corrupt i) true s.1) }
end Terms

/-- **Secrecy with corruption** has the bound of secrecy. The reduction keeps the counts, and the simulator answers a hash by
one call. -/
def Raided : Prop := ∀ (X : Type) (T : Terms) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node),
  let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
  Law.Pointwise Sum.isLeft (fun _ => true) 1 ((T.robber e account).game T).host ∧ ∀ A q d h, Delay.Plays Sum.isLeft q d h A →
    Delay.Plays Sum.isLeft q d h ((T.raidLayer e account).run A) ∧ |T.raided e account A - (T.robber e account).ideal T A| ≤
      2 * √(q * d * δ) + h * δ + (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip
/-- The rows of the table, with up to 2^40 owners. -/
def RaidedPage : Prop := ∀ T ∈ [oneBeacon, oneChain, eightChains, sixteenChains], ∀ (X : Type) (n : ℕ) (e : Point Node Node Draw ↪ X)
  (account : Fin n → Node), n ≤ 2 ^ 40 → ∀ A q d h, Delay.Plays Sum.isLeft q d h A →
    |T.raided e account A - (T.robber e account).ideal T A| ≤ 2 * √(q * d) / 2 ^ 64 + h / 2 ^ 128 + 2 ^ (-140 : ℤ)
end Vrf.Hash.Lottery
