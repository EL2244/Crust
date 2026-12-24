import SpongeIndiffStatements
import Games.N000012.Plans
/-! The two sponge worlds of note 000012 against the quantum programs of note 000005. -/
open Sylvanite Sylvanite.Quantum SpongeIndiff Matrix ENNReal Finset Classical
open QueryEngine (pm UniM)
open QueryEngine.IdealPermModel (Bits)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Sponge

section worlds
variable {R C W : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [AddCommGroup C] [Fintype C] [DecidableEq C]
  [Fintype W] {ℓ : ℕ} [NeZero ℓ] {i : Ket (Regs W R C ℓ)}

/-- The selected prefixes of the string. -/
def prefixes (str : W → Str R ℓ) (sel : W → Fin ℓ → Bool) (a : W) (j : Fin ℓ) : Option (Str R ℓ) :=
  if sel a j ∧ j < (str a).1.length then some ((str a).pre j) else none

/-- The oracles of the real world: the permutation in both directions, and the sponge. -/
abbrev Points (R C : Type) (ℓ : ℕ) := (Bool × (R × C)) ⊕ Str R ℓ
abbrev Values (R C : Type) (ℓ : ℕ) : Points R C ℓ → Type := SumR (fun _ => R × C) fun _ => R
instance (q : Points R C ℓ) : Nonempty (Values R C ℓ q) := by cases q <;> exact ⟨0⟩
def oracles (π : Equiv.Perm (R × C)) : ∀ q, Values R C ℓ q
  | .inl p => ans π (some p)
  | .inr w => sponge π w

/-- In the real world a primitive query is one standard query. -/
def realCall : Query W R C ℓ → Prog (Values R C ℓ) (reg (Points R C ℓ) i ()) (Points R C ℓ) (Values R C ℓ) Unit
  | .prim ad => ask (X := W × (Fin ℓ → R)) rfl
      ⟨fun x => ((x.1.1, x.1.2.2), x.1.2.1), fun x => ((x.1.1, x.2, x.1.2), ()), fun _ => rfl, fun _ => rfl⟩
      (fun x => (ad x.1).map .inl) fun | .inl _, y => Equiv.addRight y | .inr _, _ => Equiv.refl _
  | .cons _ str _ sel => outputs .inr (fun | .inl _, _ => 0 | .inr _, r => r) (prefixes str sel) (List.finRange ℓ)

theorem acts_real (π : Equiv.Perm (R × C)) (q : Query W R C ℓ) :
    Acts (oracles π) (realCall (i := i) q) (q.mat (sponge π) fun ad => atAddr ad (perm π)) := by
  cases q with
  | prim ad =>
    have := atAddr_pm (Y := Fin ℓ → R) ad fun q (x : (R × C) × Unit) => (x.1 + ans π q, x.2)
    refine Eq.subst (motive := Acts _ _) this.symm (acts_ask rfl _ _ _ _ fun x => ?_)
    cases c : ad x.1.1 <;> simp [c, oracles, ans]
  | cons k str short sel =>
    exact acts_outputs _ _ (prefixes str sel) _
      (g := fun a j => if sel a j ∧ j < (str a).1.length then sponge π ((str a).pre j) else 0) fun a j => by unfold prefixes; split <;> rfl

variable {K O : Type} [Fintype K] [Fintype O] {k : K} {o : O} (name : Addr R C → K → O → Option (Str R ℓ))
  {V : Addr R C → Matrix ((R × C) × K × O × R) ((R × C) × K × O × R) ℂ} (hV : ∀ q, UniM (V q))

/-- The simulator's query to the random function. -/
def simAsk (ad : W → Addr R C) : Prog (fun _ : Str R ℓ => R) (reg (Str R ℓ) i (k, o, (0 : R))) (Str R ℓ) (fun _ => R) Unit :=
  ask (X := Regs W R C ℓ × K × O) rfl
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2), fun _ => rfl, fun _ => rfl⟩
    (fun x => name (ad x.1.1) x.2.1 x.2.2) fun _ r => Equiv.addRight r

/-- In the ideal world a primitive query goes to the simulator: a standard query, a unitary, a standard query. -/
def idealCall : Query W R C ℓ → Prog (fun _ : Str R ℓ => R) (reg (Str R ℓ) i (k, o, (0 : R))) (Str R ℓ) (fun _ => R) Unit
  | .prim ad => ((simAsk name ad).bind fun _ =>
      .query (.inl (.act (@unitary _ _ (_) _ (atAddr_unitary (fun q => (hV q).1) ad _)))) fun _ => .pure ()).bind fun _ => simAsk name ad
  | .cons _ str _ sel => outputs id (fun _ r => r) (prefixes str sel) (List.finRange ℓ)

theorem acts_ideal (F : Str R ℓ → R) (q : Query W R C ℓ) : Acts F (idealCall (i := i) (k := k) (o := o) name hV q)
    (q.mat F fun ad => atAddr ad fun q => query F (name q) * V q * query F (name q)) := by
  cases q with
  | prim ad =>
    have a : Acts F (simAsk (i := i) (k := k) (o := o) name ad) (atAddr ad fun q => query F (name q)) := by
      have := atAddr_pm (Y := Fin ℓ → R) ad fun q (x : (R × C) × K × O × R) =>
        (x.1, x.2.1, x.2.2.1, x.2.2.2 + ((name q x.2.1 x.2.2.1).map F).getD 0)
      refine Eq.subst (motive := Acts _ _) this.symm (acts_ask rfl _ _ _ _ fun x => ?_)
      cases c : name (ad x.1.1) x.2.1 x.2.2.1 <;> simp [c]
    refine Eq.subst (motive := Acts _ _) ?_ ((a.seq (Acts.unitary (M := reg (Str R ℓ) i (k, o, (0 : R))) (atAddr_unitary (fun q => (hV q).1) ad _))).seq a)
    exact ((congrArg _ (atAddr_mul ..)).trans (atAddr_mul ..)).trans (by simp only [Query.mat, Matrix.mul_assoc])
  | cons k str short sel =>
    exact acts_outputs _ _ (prefixes str sel) _
      (g := fun a j => if sel a j ∧ j < (str a).1.length then F ((str a).pre j) else 0) fun a j => by unfold prefixes; split <;> rfl

/-- The chance of true in the real world. -/
def real (i : Ket (Regs W R C ℓ)) (d : Judge (Regs W R C ℓ) (Query W R C ℓ)) : ℝ≥0∞ := chance (realCall (i := i)) oracles d

/-- The chance of true in the ideal world, where the oracle is the random oracle of note 000005. -/
def ideal (k : K) (o : O) (i : Ket (Regs W R C ℓ)) (d : Judge (Regs W R C ℓ) (Query W R C ℓ)) : ℝ≥0∞ :=
  rom (unif _) (den Comp.ask (prog (idealCall (i := i) (k := k) (o := o) name hV) d)) true

theorem ideal_eq (d : Judge (Regs W R C ℓ) (Query W R C ℓ)) :
    ideal name hV k o i d = chance (idealCall (i := i) (k := k) (o := o) name hV) (fun F => F) d := by
  rw [ideal, rom_eq_table, table_unif]; unfold chance; congr!

/-- A plan has in both worlds the probabilities of the distinguisher `up E p`. -/
theorem worlds_up (p : Plan (Regs W R C ℓ) (Query W R C ℓ)) (E) :
    pr (world p i.1 sponge perm ()) E = (real i (up E p)).toReal ∧
    pr (world p i.1 (fun F => F) (fun F q => query F (name q) * V q * query F (name q)) (k, o, 0)) E = (ideal name hV k o i (up E p)).toReal :=
  ⟨(pr_up ..).trans (mean_eq (acts_real (i := i)) _), (pr_up ..).trans 
    ((mean_eq (acts_ideal (i := i) name hV) _).trans (congrArg _ (ideal_eq ..).symm))⟩

/-- A distinguisher has in both worlds the probabilities of the plan `back yes no d`. -/
theorem worlds_back {yes no} (ne : no ≠ yes) (d : Judge (Regs W R C ℓ) (Query W R C ℓ)) :
    pr (world (back yes no d) i.1 sponge perm ()) (· = yes) = (real i d).toReal ∧
    pr (world (back yes no d) i.1 (fun F => F) (fun F q => query F (name q) * V q * query F (name q)) (k, o, 0)) (· = yes) =
      (ideal name hV k o i d).toReal :=
  ⟨(pr_back _ ne ..).trans (mean_eq (acts_real (i := i)) _), (pr_back _ ne ..).trans 
    ((mean_eq (acts_ideal (i := i) name hV) _).trans (congrArg _ (ideal_eq ..).symm))⟩

/-- The simulator makes two standard queries for each primitive query. -/
theorem sim_cost (ad : W → Addr R C) : (idealCall (i := i) (k := k) (o := o) name hV (.prim ad)).Cost (weight 1 fun _ => 1) 2 :=
  .query _ _ 1 fun _ => cost_query.2 ⟨Nat.zero_le _, fun _ => .query _ _ 0 fun _ => .pure _ _⟩
end worlds

/-- Indifferentiability of the sponge on at most `ℓ` blocks, run as quantum programs of note 000005. The budget `s` is in the weights of
the note, and the simulator is idle when no query is made. -/
theorem indifferentiable {r c ℓ : ℕ} [NeZero ℓ] (c1 : 1 ≤ c) : ∃ (K O : Type) (_ : Fintype K) (_ : Fintype O) (k : K) (o : O)
    (name : Addr (Bits r) (Bits c) → K → O → Option (Str (Bits r) ℓ)) (V : Addr (Bits r) (Bits c) → _) (hV : ∀ q, UniM (V q)),
    (name none = fun _ _ => none) ∧ V none = 1 ∧ ∀ (W : Type) [Fintype W] (i : Ket (Regs W (Bits r) (Bits c) ℓ)) (d : Judge _ (Query W (Bits r) (Bits c) ℓ)) (s : ℕ),
      (dice d).Cost (Sum.elim (fun _ => 0) Query.cost) s →
      |(real i d).toReal - (ideal name hV k o i d).toReal| ≤ SpongeIndiffResults.delta 22 r c s := by
  obtain ⟨K, O, _, _, k, o, name, V, hV, idle, idle', h⟩ := SpongeIndiffResults.sponge_simulator (r := r) (ℓ := ℓ) c1
  refine ⟨K, O, _, _, k, o, name, V, hV, idle, idle', fun W _ i d s hs => ?_⟩
  obtain ⟨⟨w, -⟩⟩ : Nonempty (Regs W (Bits r) (Bits c) ℓ) := not_isEmpty_iff.1 fun _ => by simpa using i.2
  have ne : ((w, (0, 1), 0) : Regs W (Bits r) (Bits c) ℓ) ≠ (w, 0, 0) := fun e => by
    simpa using congrFun (congrArg (·.2.1.2) e) ⟨0, c1⟩
  have n : nm i.1 = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((nm_sq _).trans i.2)
  obtain ⟨a, b⟩ := worlds_back (i := i) (k := k) (o := o) name hV ne d
  rw [← a, ← b]
  refine (((h W _ i.1 n).1 22 (.inl rfl)).2 _).2.trans ?_
  have := (cost_back (w, 0, 0) (w, (0, 1), 0) _ d s).2 hs
  unfold SpongeIndiffResults.delta
  gcongr

end Games.N000012.Sponge
