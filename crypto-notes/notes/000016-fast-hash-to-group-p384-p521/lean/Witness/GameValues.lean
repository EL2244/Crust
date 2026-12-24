import Spec.Composition
import Spec.Separation
import Spec.Tries

/-! # Values of the definitions of the games on small cases

Each statement is closed, and `evaluate` unfolds the definitions and computes. -/
namespace HashToGroup.Game.Values
open Function

theorem mass_uniform {α β : Type} [Fintype α] [Nonempty α] (u : α → PMF β) (b : β) :
    ((PMF.uniformOfFintype α).bind u b).toReal = (∑ a, (u a b).toReal) / Fintype.card α := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  · exact fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem mass_pure (a b : Bool) : (PMF.pure a b).toReal = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp

theorem mean_uniform {α β : Type} [Fintype α] [Nonempty α] (u : α → PMF β) (g : β → ENNReal) :
    ∑' b, (PMF.uniformOfFintype α).bind u b * g b = (∑ a, ∑' b, u a b * g b) / Fintype.card α := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  simp only [mul_assoc, ENNReal.tsum_mul_left, PMF.uniformOfFintype_apply]

theorem mean_pure {β : Type} (a : β) (g : β → ENNReal) : ∑' b, PMF.pure a b * g b = g a := by
  rw [tsum_eq_single a fun b hb => by simp [hb]]; simp

theorem map_eq {α β : Type} (f : α → β) (p : PMF α) : p.map f = p.bind fun a => PMF.pure (f a) := rfl

/-- The simulators that pass on the answer of their oracle, and that draw a coin instead. -/
noncomputable abbrev echo : Simulator Bool Bool Bool := samplerSim fun y (_ : Bool) => y
noncomputable abbrev toss : Simulator Bool Bool Bool := samplerSim fun _ ω => ω

macro "evaluate" : tactic => `(tactic| (
  (try dsimp only [win, advantage, echo, toss, samplerSim, Adversary.compose])
  simp only [Prog.accept, advantage, win, against, Adversary.serve, Adversary.compose, Prog.run, Prog.bind, Prog.via,
    Prog.rename, Prog.Asks, Prog.Cost, Respects, weights, realWorld, idealWorld, gameWorld, sharedWorld, beside,
    samplerSim, randomOracle, targetGame, logGame, logSolver, tries, tryOracle, meanTries, mean_uniform, mean_pure, jointDist, map_eq, PMF.bind_bind, PMF.pure_bind,
    update_apply, Bool.cond_true, Bool.cond_false, Bool.forall_bool, Bool.exists_bool, Option.forall, Option.exists, Option.isSome_some, Option.isSome_none,
    ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true, mass_uniform, mass_pure, Finset.card_filter, Fintype.sum_bool, Fin.sum_univ_three,
    Fintype.card_bool, Fintype.card_fin] <;> (try simp [ENNReal.toReal_add, ENNReal.div_eq_top]) <;> (try norm_num) <;> decide))

abbrev Bit (α : Type) := Prog Bool (fun _ => Bool) α
noncomputable abbrev coin := PMF.uniformOfFintype Bool
abbrev empty {M X : Type} : M → Option X := fun _ => none

/-! ## Budgets -/

abbrev stop : Bit Bool := .ret true
abbrev once : Bit Bool := .ask true fun _ => stop
abbrev onceOrTwice : Bit Bool := .ask true fun b => bif b then stop else once
noncomputable abbrev neverOrOnce : Bit Bool := .rand coin fun b => bif b then stop else once

theorem asks : stop.Asks 0 ∧ ¬once.Asks 0 ∧ once.Asks 1 ∧ ¬onceOrTwice.Asks 1 ∧ onceOrTwice.Asks 2 ∧
    ¬neverOrOnce.Asks 0 ∧ neverOrOnce.Asks 1 := by evaluate

theorem cost : stop.Cost (fun _ => 2) 0 ∧ ¬once.Cost (fun _ => 2) 1 ∧ once.Cost (fun _ => 2) 2 ∧
    once.Cost (fun _ => 2) 3 ∧ ¬onceOrTwice.Cost (fun _ => 2) 3 ∧ onceOrTwice.Cost (fun _ => 2) 4 ∧
    ¬neverOrOnce.Cost (fun _ => 2) 1 ∧ neverOrOnce.Cost (fun _ => 2) 2 := by evaluate

/-! ## Programs and the random oracle -/

theorem accept_ret : stop.accept randomOracle empty = 1 ∧ (Prog.ret false : Bit Bool).accept randomOracle empty = 0 := by
  evaluate

theorem accept_coins : (Prog.rand coin fun a => .rand coin fun b => .ret (a && b) : Bit Bool).accept
    randomOracle empty = 1 / 4 := by evaluate

theorem oracle_new : (Prog.ask true .ret : Bit Bool).accept randomOracle empty = 1 / 2 := by evaluate

theorem oracle_stored : (Prog.ask true .ret : Bit Bool).accept randomOracle (fun _ => some true) = 1 := by evaluate

theorem oracle_repeats : (Prog.ask true fun a => .ask true fun b => .ret (a == b) : Bit Bool).accept
    randomOracle empty = 1 := by evaluate

theorem oracle_independent : (Prog.ask true fun a => .ask false fun b => .ret (a == b) : Bit Bool).accept
    randomOracle empty = 1 / 2 := by evaluate

theorem oracle_keeps : (Prog.ask true fun a => .ask false fun _ => .rand coin fun _ => .ask true fun b =>
    .ret (a == b) : Bit Bool).accept randomOracle empty = 1 := by evaluate

/-! ## The two worlds -/

abbrev Test := Distinguisher Bool Bool Bool
abbrev primitive : Test := .ask (.inl true) .ret
abbrev construction : Test := .ask (.inr true) .ret
abbrev thenConstruction : Test := .ask (.inl true) fun x => .ask (.inr true) fun y => .ret (x == y)
abbrev thenPrimitive : Test := .ask (.inr true) fun y => .ask (.inl true) fun x => .ret (x == y)
abbrev elsewhere : Test := .ask (.inr true) fun y => .ask (.inl false) fun x => .ret (x == y)
abbrev primitiveTwice : Test := .ask (.inl true) fun x => .ask (.inr false) fun _ => .ask (.inl true) fun x' =>
  .ret (x == x')
abbrev constructionTwice : Test := .ask (.inr true) fun y => .ask (.inl false) fun _ => .ask (.inr true) fun y' =>
  .ret (y == y')

theorem real : primitive.accept (realWorld fun _ => true) empty = 1 / 2 ∧
    construction.accept (realWorld fun _ => true) empty = 1 ∧
    thenConstruction.accept (realWorld not) empty = 0 ∧ thenPrimitive.accept (realWorld not) empty = 0 ∧
    elsewhere.accept (realWorld not) empty = 1 / 2 := by evaluate

/-- A simulator that answers whether it has run before. -/
abbrev counter : Simulator Bool Bool Bool := ⟨Bool, false, fun _ s => .ret (s, true)⟩

theorem ideal : primitive.accept (idealWorld toss) (empty, empty) = 1 / 2 ∧
    construction.accept (idealWorld echo) (empty, empty) = 1 / 2 ∧
    thenConstruction.accept (idealWorld echo) (empty, empty) = 1 ∧
    thenPrimitive.accept (idealWorld echo) (empty, empty) = 1 ∧
    elsewhere.accept (idealWorld echo) (empty, empty) = 1 / 2 ∧
    constructionTwice.accept (idealWorld echo) (empty, empty) = 1 ∧
    thenConstruction.accept (idealWorld toss) (empty, empty) = 1 / 2 ∧
    primitiveTwice.accept (idealWorld toss) (empty, empty) = 1 := by evaluate

/-- The simulator keeps its state and does not learn of questions to the construction. -/
theorem ideal_state : primitiveTwice.accept (idealWorld counter) (false, empty) = 0 ∧
    (Prog.ask (.inr true) fun _ => primitive : Test).accept (idealWorld counter) (false, empty) = 0 := by evaluate

theorem advantages : advantage (fun _ => true) echo construction = 1 / 2 ∧
    advantage (fun _ => false) echo construction = 1 / 2 ∧ advantage not echo thenConstruction = 1 ∧
    advantage id echo thenConstruction = 0 ∧ advantage id counter primitive = 1 / 2 ∧
    advantage (fun _ => false) counter thenConstruction = 0 := by evaluate

theorem distances : jointDist (fun x : Fin 3 => decide (x = 0)) (fun y (ω : Fin 3) => bif y then 0 else ω) = 1 / 3 ∧
    jointDist (fun _ : Bool => true) (fun _ (ω : Bool) => ω) = 1 / 2 ∧
    jointDist (id : Bool → Bool) (fun y (_ : Bool) => y) = 0 := by evaluate

/-! ## Games with an adversary -/

abbrev Play := SecurityGame (fun _ : Bool => Bool) Bool Bool

/-- The adversary that returns the answer of its oracle, and the one that says whether it has been called. -/
abbrev relay : Adversary (fun _ : Bool => Bool) Bool Bool := ⟨Unit, (), fun m _ => .ask m fun x => .ret (x, ())⟩
abbrev memory : Adversary (fun _ : Bool => Bool) Bool Bool := ⟨Bool, false, fun _ s => .ret (s, true)⟩
abbrev callThenAsk : Play := .ask (.inl true) fun x => .ask (.inr true) fun y => .ret (x == y)
abbrev askThenCall : Play := .ask (.inr true) fun y => .ask (.inl true) fun x => .ret (x == y)
abbrev callTwice : Play := .ask (.inl true) fun x => .ask (.inr false) fun _ => .ask (.inl true) fun x' =>
  .ret (x == x')

theorem wins : win not callThenAsk relay = 0 ∧ win id askThenCall relay = 1 ∧ win id callTwice relay = 1 ∧
    win id callTwice memory = 0 ∧ win (fun _ => false) callThenAsk memory = 1 := by evaluate

theorem composed : win id callThenAsk (relay.compose echo) = 1 ∧ win id callThenAsk (relay.compose toss) = 1 / 2 ∧
    win id callTwice (relay.compose toss) = 1 ∧ win id callTwice (relay.compose counter) = 0 ∧
    win id callTwice (memory.compose echo) = 0 ∧ win (fun _ => false) callThenAsk (relay.compose counter) = 1 := by
  evaluate

theorem together : (against callTwice relay).Cost (weights 1 0) 2 ∧ ¬(against callTwice relay).Cost (weights 1 0) 1 ∧
    (against callTwice relay).Cost (weights 0 1) 1 ∧ ¬(against callTwice relay).Cost (weights 0 1) 0 ∧
    (against callTwice memory).accept (realWorld id) empty = 0 ∧
    (against callThenAsk relay).accept (realWorld not) empty = 0 := by evaluate

/-- The adversary that names its first message on a hit, and another one otherwise. -/
abbrev search : Adversary (fun _ : Unit => Bool) Bool Bool :=
  ⟨Unit, (), fun _ _ => .ask true fun x => .ret (x, ())⟩

theorem target : win id (targetGame {true}) search = 3 / 4 ∧ win id (targetGame {false}) search = 1 / 4 ∧
    win id (targetGame {true, false}) search = 1 ∧ win id (targetGame ∅) search = 0 := by evaluate

/-- An adversary with a coin, and a game that serves the query of the adversary and calls it again. -/
noncomputable abbrev gambler : Adversary (fun _ : Bool => Bool) Bool Bool :=
  ⟨Unit, (), fun _ _ => .rand coin fun b => .ret (b, ())⟩
abbrev client : Adversary (fun _ : Bool => Bool) Bool Bool :=
  ⟨Bool, false, fun y s => bif s then .ask true fun x => .ret (x == y, s) else .ret (true, true)⟩
abbrev server : Play := .ask (.inl true) fun m => .ask (.inr m) fun y => .ask (.inl y) .ret

theorem coins_and_queries : win id (.ask (.inl true) .ret : Play) gambler = 1 / 2 ∧
    win id (.ask (.inl true) .ret : Play) (gambler.compose echo) = 1 / 2 ∧
    (against (.ask (.inl true) .ret : Play) gambler).accept (realWorld id) empty = 1 / 2 ∧
    (against (.rand coin .ret : Play) gambler).accept (realWorld id) empty = 1 / 2 ∧
    win id server client = 1 ∧ win not server client = 0 ∧ win id server (client.compose toss) = 1 / 2 := by evaluate

/-- The adversary that names the number k, and the one that names the answer of its oracle. -/
abbrev names (k : ℤ) : Adversary (fun _ : Unit => Bool × ℤ) Bool Bool := ⟨Unit, (), fun _ _ => .ret ((true, k), ())⟩
abbrev parrot : Adversary (fun _ : Unit => Bool × ℤ) Bool ℤ :=
  ⟨Unit, (), fun _ _ => .ask true fun z => .ret ((true, z), ())⟩

theorem logarithms : win (fun _ => (6 : ℤ)) (logGame 2) (names 3) = 1 ∧
    win (fun _ => (5 : ℤ)) (logGame 2) (names 3) = 0 ∧ win (fun _ => (0 : ℤ)) (logGame 2) (names 0) = 1 ∧
    win (fun _ => (-2 : ℤ)) (logGame 2) (names (-1)) = 1 ∧
    ((logSolver 3 1 5 parrot).bind fun k => .ret (k == 5)).accept randomOracle empty = 1 ∧
    ((logSolver 3 2 5 parrot).bind fun k => .ret (k == 6)).accept randomOracle empty = 1 / 3 := by evaluate

theorem respects : Respects (fun _ _ => True) (.ask (.inl true) fun a => .rand coin fun b =>
      .ask (.inr true) fun _ => .ask (.inr a) fun _ => .ask (.inl b) .ret : Play) ∧
    Respects (fun _ _ => True) (.ask (.inr true) fun _ => .ret true : Play) ∧
    ¬Respects (fun _ _ => True) (.ask (.inr true) .ret : Play) ∧ Respects Eq (.ask (.inr true) .ret : Play) ∧
    ¬Respects (fun _ _ => True) (.ask (.inl true) fun b => bif b then .ret true else .ask (.inr true) .ret : Play) ∧
    ¬Respects (fun _ _ => True) (.rand coin fun b => bif b then .ret true else .ask (.inr true) .ret : Play) ∧
    ¬Respects (fun a b => a = !b) (.ask (.inr true) fun _ => .ask (.inr true) .ret : Play) := by evaluate

/-- After every answer, not only after some. -/
theorem respects_all : ¬Respects (fun a b : Option Bool => a.isSome ∧ b.isSome) (.ask (.inr true) fun z =>
    bif z.isSome then .ask (.inr true) fun z => .ret (z == some true) else .ret true :
      SecurityGame (fun _ : Bool => Bool) Bool _) := by evaluate

/-! ## Two purposes -/

abbrev Shared := Prog ((Unit ⊕ Unit) ⊕ Unit) (Both (Answer Unit Bool Bool) fun _ => Bool) Bool
abbrev across : Shared := .ask (.inl (.inl ())) fun x => .ask (.inr ()) fun x' => .ret (x == x')
abbrev within : Shared := .ask (.inl (.inl ())) fun x => .ask (.inr ()) fun _ => .ask (.inl (.inr ())) fun y =>
  .ret (x == y)
abbrev other : Shared := .ask (.inr ()) fun x => .ask (.inl (.inr ())) fun _ => .ask (.inr ()) fun x' => .ret (x == x')

/-- Domains that share an input are not independent. -/
theorem shared : across.accept (sharedWorld not (fun _ => true) fun _ => false) empty = 1 / 2 ∧
    across.accept (sharedWorld not (fun _ => true) fun _ => true) empty = 1 ∧
    within.accept (sharedWorld not (fun _ => true) fun _ => false) empty = 0 ∧
    other.accept (sharedWorld not (fun _ => true) fun _ => false) empty = 1 ∧
    (Prog.ask (.inl (.inr ())) fun y => .ask (.inl (.inl ())) fun x => .ret (x == y) : Shared).accept
      (sharedWorld not (fun _ => true) fun _ => false) empty = 0 := by evaluate

theorem independent : across.accept (beside (realWorld not) randomOracle) (empty, empty) = 1 / 2 ∧
    within.accept (beside (realWorld not) randomOracle) (empty, empty) = 0 ∧
    other.accept (beside (realWorld not) randomOracle) (empty, empty) = 1 := by evaluate

/-! ## Tries -/

abbrev heads (b : Bool) : Option Unit := bif b then some () else none

theorem tries_values : ((tries 2).bind fun o => .ret o.isSome).accept (tryOracle heads) 0 = 3 / 4 ∧
    (meanTries heads 0).toReal = 0 ∧ (meanTries heads 1).toReal = 1 ∧ (meanTries heads 2).toReal = 3 / 2 := by
  evaluate

end HashToGroup.Game.Values
