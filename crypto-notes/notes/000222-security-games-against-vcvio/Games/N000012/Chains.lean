import ChainIndiffStatements
import Games.N000012.Plans
/-! Note 000012 on chains over a random function; the two worlds against the quantum programs of note 000005. -/
open Sylvanite Sylvanite.Quantum ChainIndiff Matrix ENNReal Finset Classical Games.N000012.Sponge
open SpongeIndiff (Plan pr atAddr nm atAddr_mul atAddr_pm nm_sq)
open QueryEngine (pm UniM)
open QueryEngine.IdealPermModel (Bits)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Chains

section worlds
variable {M X R C W N : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Fintype R] [DecidableEq R] [AddCommGroup C] [Fintype C]
  [DecidableEq C] [Fintype W] [Fintype N] {c : Chain M X C} {J : ℕ} {i : Ket (Regs W R C J)} {n : N}

/-- The inputs of a construction query. -/
def inputs {j : ℕ} (on : W → Bool) (str : W → Fin (j + 1) → c.Inp) (a : W) (k : Fin J) : Option c.Inp :=
  if h : on a ∧ k < j + 1 then some (str a ⟨k, h.2⟩) else none

/-- One standard query into the output register. -/
def intoZ {Q₀ : Type} [Fintype Q₀] [DecidableEq Q₀] (a : W → N → Option Q₀) : Prog (fun _ => R × C) (reg Q₀ i n) Q₀ (fun _ => R × C) Unit :=
  Sponge.ask (X := W × (Fin J → R × C) × N) rfl
    ⟨fun x => ((x.1.1, x.1.2.2, x.2), x.1.2.1), fun x => ((x.1.1, x.2, x.1.2.1), x.1.2.2), fun _ => rfl, fun _ => rfl⟩
    (fun x => a x.1 x.2.2) fun _ y => Equiv.addRight y

theorem acts_intoZ {Q₀ I P : Type} [Fintype Q₀] [DecidableEq Q₀] (H : Q₀ → R × C) (at' : I → Q₀) (ad : W → P) (name : P → N → Option I) :
    Acts H (intoZ (i := i) (n := n) fun a s => (name (ad a) s).map at') (atAddr ad fun q => query (fun w => H (at' w)) (name q)) := by
  have := atAddr_pm (Y := Fin J → R × C) ad fun q (x : (R × C) × N) => (x.1 + ((name q x.2).map fun w => H (at' w)).getD 0, x.2)
  refine Eq.subst (motive := Acts _ _) this.symm (acts_ask rfl _ _ _ _ fun x => ?_)
  cases e : name (ad x.1.1) x.2 <;> simp [e]

/-- In the real world the oracles are the function and the chain over it. -/
def realCall : Query c W J → Prog (fun _ => R × C) (reg (X ⊕ c.Inp) i ()) (X ⊕ c.Inp) (fun _ => R × C) Unit
  | .prim ad => intoZ fun a _ => (ad a).map .inl
  | .cons _ _ on str _ _ => outputs .inr (fun _ r => r) (inputs on str) (List.finRange J)

theorem acts_real (h : X → R × C) (q : Query c W J) :
    Acts (Sum.elim h (c.hash h)) (realCall (i := i) q) (q.mat (c.hash h) fun ad => atAddr ad fun q => query h fun _ => q) := by
  cases q with
  | prim ad => exact acts_intoZ (Sum.elim h (c.hash h)) .inl ad fun q _ => q
  | cons k j on str short same =>
    exact acts_outputs _ _ (inputs on str) _
      (g := fun a k => if e : on a ∧ k < j + 1 then c.hash h (str a ⟨k, e.2⟩) else 0) fun a j => by unfold inputs; split <;> rfl

variable (name : Option X → N → Option c.Inp) {V : Option X → Matrix ((R × C) × N) ((R × C) × N) ℂ} (hV : ∀ q, UniM (V q))

/-- In the ideal world a primitive query goes to the simulator: a unitary, then a standard query. -/
def idealCall : Query c W J → Prog (fun _ => R × C) (reg c.Inp i n) c.Inp (fun _ => R × C) Unit
  | .prim ad => (Comp.query (.inl (.act (@unitary _ _ (_) _ (atAddr_unitary (fun q => (hV q).1) ad _)))) fun _ => .pure ()).bind fun _ =>
      intoZ fun a s => (name (ad a) s).map id
  | .cons _ _ on str _ _ => outputs id (fun _ r => r) (inputs on str) (List.finRange J)

theorem acts_ideal (F : c.Inp → R × C) (q : Query c W J) :
    Acts F (idealCall (i := i) (n := n) name hV q) (q.mat F fun ad => atAddr ad fun q => query F (name q) * V q) := by
  cases q with
  | prim ad =>
    have a := (Acts.unitary (M := reg c.Inp i n) (H := F) (atAddr_unitary (fun q => (hV q).1) ad _)).seq (acts_intoZ F id ad name)
    exact Eq.subst (motive := Acts _ _) (atAddr_mul ad (fun q => query F (name q)) V) a
  | cons k j on str short same =>
    exact acts_outputs _ _ (inputs on str) _
      (g := fun a k => if e : on a ∧ k < j + 1 then F (str a ⟨k, e.2⟩) else 0) fun a j => by unfold inputs; split <;> rfl

/-- The chance of true in the real world. -/
def real (i : Ket (Regs W R C J)) (d : Judge (Regs W R C J) (Query c W J)) : ℝ≥0∞ :=
  chance (realCall (i := i)) (fun h => Sum.elim h (c.hash h)) d

/-- The chance of true in the ideal world, where the oracle is the random oracle of note 000005. -/
def ideal (n : N) (i : Ket (Regs W R C J)) (d : Judge (Regs W R C J) (Query c W J)) : ℝ≥0∞ :=
  rom (unif _) (den Comp.ask (prog (idealCall (i := i) (n := n) name hV) d)) true

theorem ideal_eq (d : Judge (Regs W R C J) (Query c W J)) :
    ideal name hV n i d = chance (idealCall (i := i) (n := n) name hV) (fun F => F) d := by
  rw [ideal, rom_eq_table, table_unif]; unfold chance; congr!

/-- A plan has in both worlds the probabilities of the distinguisher `up E p`. -/
theorem worlds_up (p : Plan (Regs W R C J) (Query c W J)) (E) :
    pr (world p i.1 c.hash (fun h q => query h fun _ => q) ()) E = (real i (up E p)).toReal ∧
    pr (world p i.1 (fun F => F) (fun F q => query F (name q) * V q) n) E = (ideal name hV n i (up E p)).toReal :=
  ⟨(pr_up ..).trans (mean_eq (acts_real (i := i)) _), (pr_up ..).trans
    ((mean_eq (acts_ideal (i := i) name hV) _).trans (congrArg _ (ideal_eq ..).symm))⟩

/-- A distinguisher has in both worlds the probabilities of the plan `back yes no d`. -/
theorem worlds_back {yes no} (ne : no ≠ yes) (d : Judge (Regs W R C J) (Query c W J)) :
    pr (world (back yes no d) i.1 c.hash (fun h q => query h fun _ => q) ()) (· = yes) = (real i d).toReal ∧
    pr (world (back yes no d) i.1 (fun F => F) (fun F q => query F (name q) * V q) n) (· = yes) = (ideal name hV n i d).toReal :=
  ⟨(pr_back _ ne ..).trans (mean_eq (acts_real (i := i)) _), (pr_back _ ne ..).trans
    ((mean_eq (acts_ideal (i := i) name hV) _).trans (congrArg _ (ideal_eq ..).symm))⟩

/-- The simulator makes one standard query for each primitive query. -/
theorem sim_cost (ad : W → Option X) : (idealCall (c := c) (i := i) (n := n) name hV (.prim ad)).Cost (weight 1 fun _ => 1) 1 :=
  cost_query.2 ⟨Nat.zero_le _, fun _ => .query _ _ 0 fun _ => .pure _ _⟩
end worlds

/-- Indifferentiability of chains, run as quantum programs of note 000005, with the budget `s` in the weights of the note. -/
theorem indifferentiable {o c : ℕ} {M X : Type} [Fintype X] [DecidableEq X] {ch : Chain M X (Bits c)} (c1 : 1 ≤ c) :
    ∃ (N : Type) (_ : Fintype N) (n : N) (name : Option X → N → Option ch.Inp) (V : Option X → _) (hV : ∀ q, UniM (V q)),
    (name none = fun _ => none) ∧ V none = 1 ∧ ∀ (W : Type) [Fintype W] (J : ℕ) (i : Ket (Regs W (Bits o) (Bits c) J)) (d : Judge _ (Query ch W J)) (s : ℕ),
      (dice d).Cost (Sum.elim (fun _ => 0) (Query.cost ch)) s →
      |(real i d).toReal - (ideal name hV n i d).toReal| ≤ 22 * √s ^ 3 / √(2 ^ c) := by
  obtain ⟨N, _, n, name, V, hV, idle, idle', h⟩ := ChainIndiffResults.chain_simulator (o := o) (ch := ch) c1
  refine ⟨N, _, n, name, V, hV, idle, idle', fun W _ J i d s hs => ?_⟩
  obtain ⟨⟨w, -⟩⟩ : Nonempty (Regs W (Bits o) (Bits c) J) := not_isEmpty_iff.1 fun _ => by simpa using i.2
  have ne : ((w, (0, 1), 0) : Regs W (Bits o) (Bits c) J) ≠ (w, 0, 0) := fun e => by
    simpa using congrFun (congrArg (·.2.1.2) e) ⟨0, c1⟩
  have u : nm i.1 = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((nm_sq _).trans i.2)
  obtain ⟨a, b⟩ := worlds_back (i := i) (n := n) name hV ne d
  rw [← a, ← b]
  refine ((h W J _ i.1 u).2 _).2.trans ?_
  have := (cost_back (w, 0, 0) (w, (0, 1), 0) _ d s).2 hs
  gcongr

end Games.N000012.Chains
