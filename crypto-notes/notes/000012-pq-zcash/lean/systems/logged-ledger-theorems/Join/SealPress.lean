import Join.SealGame
/-! G' beside presses: lazy sampling of G' for the parties and the game, a step towards theft with the seal test run and no premise on readers. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger Prog
namespace Prover
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {P : Prover S} {Gb O O' A Pos Col Str : Type} [Fintype Gb]
  [Fintype A] [Inhabited Col] {V : Wires A Pos Col Str} {D : V.Tab → O' → Prop} {ts : V.Tab} {n : ℕ}
theorem loop_lazy {h stop msg} {k : _ → _ → Pg S Gb O'} (d : D ts stop) (hk : ∀ τ c, V.Lazy D (k τ c) ts n) (ms) :
    ∀ prev τ c, V.Lazy D (P.loop h stop msg k ms prev τ c) ts (n + ms.length) := by
  induction ms with
  | nil => exact fun _ => hk
  | cons m ms ih =>
    refine fun _ _ _ => .peek fun b => ?_
    split_ifs
    · exact .done d
    all_goals refine .ask (Nat.lt_succ_self _) fun a => ?_
    all_goals split_ifs
    all_goals first | exact .done d | exact ih _ _ _
theorem chals_lazy (m) : ∀ i (k : _ → Pg S Gb O'), (∀ l, l.length = m → V.Lazy D (k l) ts n) → V.Lazy D (P.chals m i k) ts n := by
  induction m with
  | zero => exact fun _ _ h => h _ rfl
  | succ m ih => exact fun _ _ h => .coin fun _ => ih _ _ fun _ e => h _ (congrArg (· + 1) e)
theorem sim_lazy {e stop} {k : _ → _ → Pg S Gb O'} (d : ∀ rt, D ts (stop rt)) (hk : ∀ rt r, V.Lazy D (k rt r) ts n) :
    V.Lazy D (P.sim e stop k) ts (n + (S.last P.id + 1)) :=
  chals_lazy _ _ _ fun l x => .coin fun _ => .coin fun _ => .coin fun _ => .coin fun _ => by
    simpa only [List.length_map, x] using loop_lazy (P := P) (d _) (fun _ _ => hk _ _) (l.map some) _ _ _
variable (V) in
/-- As Wires.Lazy, for the parties beside the devices. -/
inductive Adv.Lazy (D : V.Tab → O → Prop) : P.Adv Gb O → V.Tab → ℕ → Prop
  | done {o ts n} : D ts o → Lazy D (.done o) ts n
  | coin {k μ nx ts n} : (∀ i, Lazy D (nx i) ts n) → Lazy D (.coin k μ nx) ts n
  | query {q nx ts n n'} : n < n' → (∀ a, Lazy D (nx a) ts n) → Lazy D (.query q nx) ts n'
  | press {e nx ts n n'} : n + (S.last P.id + 1) ≤ n' → (∀ a, Lazy D (nx a) ts n) → Lazy D (.press e nx) ts n'
  | call {nx : A → _} {ts n n'} (w) : ts w = none → n < n' → (∀ a, Lazy D (nx a) (Function.update ts w (some a)) n) →
      Lazy D (.coin _ (V.ν.map (Fintype.equivFin A)) fun i => nx ((Fintype.equivFin A).symm i)) ts n'
theorem Adv.Lazy.run {D0 : V.Tab → O → Prop} {fin : Option O → _ → O'} (d1 : ∀ ts o hs, D0 ts o → D ts (fin (some o) hs))
    (d0 : ∀ ts hs, D ts (fin none hs)) {a : P.Adv Gb O} (h : a.Lazy V D0 ts n) : ∀ hs, V.Lazy D (a.run fin P.sim hs) ts n := by
  induction h with
  | done x => exact fun _ => .done (d1 _ _ _ x)
  | coin _ ih => exact fun _ => .coin fun i => ih i _
  | query lt _ ih => exact fun _ => .ask lt fun a => ih a _
  | press le _ ih => exact fun _ => (sim_lazy (fun _ => d0 _ _) fun _ r => ih r _).mono le
  | @call nx _ _ _ w x lt _ ih => exact fun hs => .call (nx := fun a => (nx a).run fin P.sim hs) w x lt fun a => ih a _
variable (P Gb O V) in
/-- The parties with their calls to G' written out. -/
inductive Two where
  | done (o : O)
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Two)
  | query (q : S.Qry) (next : Option Gb × S.Ans → Two)
  | press (e : P.Req) (next : P.Resp → Two)
  | call (w : V.W) (next : A → Two)
/-- G' is sampled lazily; g is the last step, on its table. -/
noncomputable def Two.on (g : V.Tab → O → O') : Two P Gb O V → V.Tab → P.Adv Gb O'
  | .done o, ts => .done (g ts o)
  | .coin n μ nx, ts => .coin n μ fun i => (nx i).on g ts
  | .query q nx, ts => .query q fun a => (nx a).on g ts
  | .press e nx, ts => .press e fun a => (nx a).on g ts
  | .call w nx, ts => (ts w).elim (.coin _ (V.ν.map (Fintype.equivFin A)) fun i => (nx ((Fintype.equivFin A).symm i)).on g
      (Function.update ts w (some ((Fintype.equivFin A).symm i)))) fun a => (nx a).on g ts
end Prover
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
theorem World.lazy (X : World is P) {A : Type} [Fintype A] {ε} (Λ : Seals X.toReads A ε) (o0 : X.o0.moves = []) {T}
    (h : ∀ Ys, (X.A Ys).Lazy Λ.V Λ.Done (fun _ => none) T) : Λ.V.Lazy Λ.Done X.game.p (fun _ => none) T :=
  .coin fun _ => (h _).run (fun _ _ _ => id) (fun _ _ b m => by simp [Out.sealed, World.fin, o0] at m) _
end
end LoggedLedger
