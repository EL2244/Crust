import Vrf.Ring.Quantum.Statement.Games
/-! # Theorem 1, parts 1 and 2, against quantum queries: keys made by the attacker

The attacker calls all oracles in superposition. The errors are an accepted statement with no witness (lies) and a listed value
that two keys fit (twin). No reduction extracts a key. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)

/-! ## Messages and coins -/
section Talk
variable {Q V N B α : Type} {R : Q → Type}
/-- A message shows a list of keys with a note, and the answer is a coin. -/
abbrev Talks (R : Q → Type) (V N B : Type) := Prog (Q ⊕ List V × N) (Two R fun _ => B)
/-- The messages with their coins, the newest first. -/
abbrev Said (V N B : Type) := List ((List V × N) × B)
def coining (β : PMF B) : (c : Q ⊕ List V × N) → Said V N B → Prog Q R (Two R (fun _ => B) c × Said V N B)
  | .inl z, s => (·, s) <$> call z
  | .inr m, s => (fun b => (b, (m, b) :: s)) <$> sample β
/-- The run with coins of law β. -/
def Talks.run (β : PMF B) (A : Talks R V N B α) : Prog Q R (α × Said V N B) := A.serve (coining β) []
/-- Marks the calls of the last family of oracles. -/
def onLast {G P E : Type} : (G ⊕ P) ⊕ E → Bool | .inl (.inr _) => true | _ => false
end Talk
/-- A goal judges the messages, the coins and the accepted outputs. -/
abbrev QGoal (X V Y N B : Type) := Said V N B → List (Output X V Y) → Prop

/-! ## The trial game -/
section Trial
variable {G X V Y N B : Type} {RG : G → Type}
/-- A player calls a side world and one random function O of public key and input, both in superposition. -/
abbrev QPlayer (RG : G → Type) (X V Y N B : Type) := Talks (Two RG fun _ : V × X => Y) V N B (List (Output X V Y))
/-- The output is O(pk, x) for a listed key pk. -/
def Output.fair (o : Output X V Y) : Prog (G ⊕ V × X) (Two RG fun _ => Y) Prop :=
  Core.anyOf o.keys fun pk => (· = o.y) <$> call (R := Two RG fun _ => Y) (.inr (pk, o.x))
/-- The chance that the player reaches the goal with fair outputs alone. -/
def qtrial [Fintype Y] [Nonempty Y] (E : Env G RG) (β : PMF B) (Φ : QGoal X V Y N B) (P : QPlayer RG X V Y N B) : ℝ :=
  (Core.beside E (.random fun _ => unif Y)).Pr do
    let r ← P.run β
    let bad ← Core.anyOf r.1 fun o => Not <$> o.fair
    pure (¬ bad ∧ Φ r.2 r.1)
/-- One key's outputs on `j` fixed inputs all lie in their target sets. -/
def qhitsAll {j : ℕ} (x : Fin j → X) (A : Fin j → Finset Y) : QGoal X V Y N B := fun _ l =>
  ∃ pk, ∀ i, ∃ o ∈ l, (∀ a ∈ o.keys, a = pk) ∧ o.x = x i ∧ o.y ∈ A i
/-- The coin for the message that follows the first `m` names an input. At most `c` keys were shown up to that message, and an output
on that input, in a ring of such keys, lies in the target set that the coin and the messages up to it fix. -/
def qsteers (m c : ℕ) (input : B → X) (A : Said V N B → Finset Y) : QGoal X V Y N B := fun s l =>
  ∃ late e early, s = late ++ e :: early ∧ early.length = m ∧ let shown := ((e :: early).flatMap (·.1.1)).toFinset
    shown.card ≤ c ∧ ∃ o ∈ l, (∀ a ∈ o.keys, a ∈ shown) ∧ o.x = input e.2 ∧ o.y ∈ A (e :: early)
end Trial
/-- One key hits `j` distinct fixed inputs' sets of density `p` with chance at most W p^j. -/
def QTrialHits : Prop := ∀ (G X V Y N B : Type) (RG : G → Type) [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] (E : Env G RG)
    (β : PMF B) (j : ℕ) (x : Fin j → X) (A : Fin j → Finset Y) (p : ℝ) (P : QPlayer RG X V Y N B) (q d h : ℕ),
  Tabled E all → Injective x → (∀ i, ((A i).card : ℝ) ≤ p * Fintype.card Y) → Counted first onLast 1 q d h P →
  qtrial E β (qhitsAll x A) P ≤ Core.work q d (h + 1) * p ^ j
/-- If no input is named with a chance above `ε`, then `c` keys reach a set of density `p` with chance at most c p + √(W ε). -/
def QTrialSteers : Prop := ∀ (G X V Y N B : Type) (RG : G → Type) [Fintype Y] [Nonempty Y] (E : Env G RG) (β : PMF B)
    (m c : ℕ) (input : B → X) (A : Said V N B → Finset Y) (p ε : ℝ) (P : QPlayer RG X V Y N B) (q d h : ℕ),
  Tabled E all → (∀ s, ((A s).card : ℝ) ≤ p * Fintype.card Y) → Core.Spread (β.map input) ε → Counted first onLast 1 q d h P →
  qtrial E β (qsteers m c input A) P ≤ c * p + √(Core.work q d h * ε)

/-! ## The reductions -/
namespace Scheme
variable {W : Ideal.World} {K X M V Y N B α : Type} {S : Scheme W K X M V} (L : S.Listed)
/-- The proof system's oracles and the outer hash, as one side world. -/
abbrev Side (S : Scheme W K X M V) (Y : Type) : S.Z ⊕ X × V → Type := Two S.RZ fun _ => Y
/-- The oracles in the order of `lies`, with the outer hash as side world. -/
def toWide : (c : (W.Z ⊕ S.Z) ⊕ X × V) → S.Wide (fun _ : X × V => Y) (S.Hashes Y c)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inl (.inr z) => .ask (.inr z) .ret | .inr a => .ask (.inl (.inr a)) .ret
/-- The oracles in the order of `twin`. -/
def toSide : (c : (W.Z ⊕ S.Z) ⊕ X × V) → Prog _ (Two W.R (S.Side Y)) (S.Hashes Y c)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => .ask (.inr (.inl z)) .ret | .inr a => .ask (.inr (.inr a)) .ret
variable [Fintype K] [Nonempty K]
/-- The first claim that is accepted and has no witness, or `u₀`. -/
def Listed.pick (u₀ : S.St × S.Pf) (l : List (L.vrf Y).Claim) : S.Base (S.St × S.Pf) :=
  (l.filterMap L.sub).foldr (fun u w => do
    let s : S.St := ⟨← up (S.T.root u.ring).prog, u.x, u.m, u.v⟩
    let c ← up (S.inst s).prog
    if (← own (S.Γ.verify (s, c) u.π)) = true ∧ ¬ ∃ w, S.rel (s, c) w then pure (s, u.π) else w) (pure u₀)
/-- **The liar.** -/
def Listed.liar (u₀ : S.St × S.Pf) (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : S.Wide (fun _ : X × V => Y) (S.St × S.Pf) :=
  (A >>= fun l => up (L.pick u₀ l)).via toWide
/-- The keys of the claims' rings, at the label none. Lists that are no ring are left out. -/
def Listed.rings (l : List (L.vrf Y).Claim) : List (Option X × V) := (l.filterMap L.sub).flatMap fun u => (S.T.keys u.ring).map (none, ·)
/-- **The lister** of these keys. -/
def Listed.keysOf (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : Prog _ (Two W.R (S.Side Y)) (List (Option X × V)) :=
  L.rings <$> A.via toSide
/-- The same, with the claimed values at their inputs. -/
def Listed.pairsOf (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : Prog _ (Two W.R (S.Side Y)) (List (Option X × V)) :=
  (fun l => L.rings l ++ (l.filterMap L.sub).map fun u => (some u.x, u.v)) <$> A.via toSide

/-- An owner makes all keys, sends messages, and ends with claims. -/
abbrev Listed.QOwner (Y N B : Type) := Talks (S.Hashes Y) V N B (List (L.vrf Y).Claim)
/-- The accepted outputs. -/
def Listed.outputs (l : List (L.vrf Y).Claim) : Prog _ (S.Hashes Y) (List (Output X V Y)) :=
  List.filterMap id <$> forEach l fun c => Option.map (⟨c.1, c.2.1, ·⟩) <$> (L.vrf Y).check c
/-- The owner and then the verifier. -/
def Listed.judged (A : L.QOwner Y N B) : Talks (S.Hashes Y) V N B (List (Output X V Y)) := A >>= fun l => up (L.outputs l)
/-- The chosen key κ(pk) of a string pk. -/
def chosen (S : Scheme W K X M V) (ω : W.Ω) (pk : V) : Option K := (anyLabeller S.F).label ω [] none pk
/-- A string pk whose chosen key has the value `v` on `x`. -/
def holder (S : Scheme W K X M V) (ω : W.Ω) (a : X × V) : Option V :=
  if h : ∃ pk, ∃ k ∈ S.chosen ω pk, (S.F k (some a.1)).val ω = a.2 then some h.choose else none
/-- The player holds the tables ω. It answers H′(x, v) by O(pk, x) if pk holds the value, and else by the side world. -/
def asPlayer (ω : W.Ω) : (c : ((W.Z ⊕ S.Z) ⊕ X × V) ⊕ List V × N) →
    Talks (Two (S.Side Y) fun _ : V × X => Y) V N B (Two (S.Hashes Y) (fun _ => B) c)
  | .inl (.inl (.inl z)) => .ret (W.g ω z)
  | .inl (.inl (.inr z)) => .ask (.inl (.inl (.inl z))) .ret
  | .inl (.inr a) => (S.holder ω a).elim (.ask (.inl (.inl (.inr a))) .ret) fun pk => .ask (.inl (.inr (pk, a.1))) .ret
  | .inr m => .ask (.inr m) .ret
/-- **The player.** -/
def Listed.player (A : L.QOwner Y N B) : QPlayer (S.Side Y) X V Y N B := show Prog _ _ _ from do
  let ω ← sample W.μ
  (L.judged A).via (asPlayer ω)
variable [Fintype Y] [Nonempty Y] (E₀ : Env S.Z S.RZ)
/-- The side world of `twin` and of the trial game. -/
def side : Env _ (S.Side Y) := Core.beside E₀ (outerHash X V Y)
/-- **Bias:** the chance of a goal. -/
def Listed.reaches (β : PMF B) (Φ : QGoal X V Y N B) (A : L.QOwner Y N B) : ℝ :=
  (S.upon E₀ Y).Pr ((fun r => Φ r.2 r.1) <$> (L.judged A).run β)
/-- Marks calls of the public oracles that `o` marks, and calls of the proof system's oracles. -/
def onWorld (o : W.Z → Bool) : (W.Z ⊕ S.Z) ⊕ X × V → Bool | .inl (.inl z) => o z | _ => false
def onProof : (W.Z ⊕ S.Z) ⊕ X × V → Bool | .inl (.inr _) => true | _ => false
end Scheme

section Claims
open Scheme
/-- What parts 1 and 2 ask of the scheme. -/
structure AnyKey (W : Ideal.World) (K X M V : Type) where
  (S : Scheme W K X M V) (L : S.Listed) (E₀ : Env S.Z S.RZ) (read : L.Read) (plain : S.Plain) (tabled : Tabled E₀ all)
/-- **Part 1,** against the true output and by count. -/
def QUnique : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (T : AnyKey W K X M V) (u₀) (A : Unit → Prog _ (T.S.Hashes Y) (List (T.L.vrf Y).Claim)),
  let ε := T.S.lies (outerHash X V Y) T.E₀ (T.L.liar u₀ (A ())) + twin T.S.F (side T.E₀) (T.L.keysOf (A ()))
  (T.L.vrf Y).wrong (T.S.upon T.E₀ Y) (T.S.truth Y T.plain.F) A ≤ ε ∧ (T.L.vrf Y).exceeds (T.S.upon T.E₀ Y) A ≤ ε
/-- **Part 2:** an owner does no better than the named player of the trial game. -/
def QUnbiased : Prop := ∀ (W : Ideal.World) (K X M V Y N B : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (T : AnyKey W K X M V) (u₀) (β : PMF B) (Φ : QGoal X V Y N B) (A : T.L.QOwner Y N B), let A' := Prod.fst <$> A.run β
  T.L.reaches T.E₀ β Φ A ≤ qtrial (side T.E₀) β Φ (T.L.player A) +
    T.S.lies (outerHash X V Y) T.E₀ (T.L.liar u₀ A') + twin T.S.F (side T.E₀) (T.L.pairsOf A')
/-- The reductions keep the slots and layers. The liar checks `n` claims with `nv` calls each, the listers add no call and list the keys
of `n` rings of `c` keys with `n` values, and the player makes one query of O for a query of H′, and one call for each claim. A run with coins keeps all counts. -/
def QLifts : Prop := ∀ (W : Ideal.World) (K X M V Y N B : Type) [Fintype K] [Nonempty K] (S : Scheme W K X M V) (L : S.Listed)
    (j q d h n nv c : ℕ),
  (∀ A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim),
    (∀ u₀, (∀ s π, Law.Calls all (S.Γ.verify s π) nv) → Leaves (·.length ≤ n) A → Counted all onProof j q d h A →
      Counted all second j q d (h + n * nv) (L.liar u₀ A)) ∧
    ∀ o, (∀ l, ∀ g ∈ L.ring l, (S.T.keys g).length ≤ c) → Leaves (·.length ≤ n) A → Counted all (onWorld o) j q d h A →
      Lists (L.keysOf A) o j q d h (n * c) ∧ Lists (L.pairsOf A) o j q d h (n * (c + 1))) ∧
  ∀ A : L.QOwner Y N B, (Leaves (·.length ≤ n) A → Counted first onLast j q d h A → Counted first onLast j q d (h + n) (L.player A)) ∧
    ∀ β o, (Counted first (Sum.elim o fun _ => false) j q d h A → Counted all o j q d h (Prod.fst <$> A.run β)) ∧
      (Leaves (·.length ≤ n) A → Leaves (·.length ≤ n) (Prod.fst <$> A.run β))
/-- **Parts 1 and 2 on a sound proof system.** The attacker makes `q` queries in `d` layers and `h` calls to the proof system's oracles,
and `q'`, `d'`, `h'` to H′. -/
def AnyKey.Bounds {W : Ideal.World} {K X M V : Type} [Fintype K] [Nonempty K] (T : AnyKey W K X M V) (b : (q d h : ℕ) → ℝ) (nv : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (q d h n : ℕ), let ε := b q d (h + n * nv); let P := T.L.vrf Y; let E := T.S.upon T.E₀ Y
  (∀ A, Core.Short n A → Counted all onProof 1 q d h (A ()) → let t := twin T.S.F (side T.E₀) (T.L.keysOf (A ()))
    P.wrong E (T.S.truth Y T.plain.F) A ≤ ε + t ∧ P.exceeds E A ≤ ε + t) ∧
  ∀ (N B : Type) (β : PMF B) (A : T.L.QOwner Y N B) (q' d' h' : ℕ) (p : ℝ), Leaves (·.length ≤ n) A →
    Counted first (Sum.elim onProof fun _ => false) 1 q d h A → Counted first onLast 1 q' d' h' A →
    let t := twin T.S.F (side T.E₀) (T.L.pairsOf (Prod.fst <$> A.run β))
    (∀ Φ, T.L.reaches T.E₀ β Φ A ≤ qtrial (side T.E₀) β Φ (T.L.player A) + ε + t) ∧
    (∀ [Fintype X] [Fintype V] (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * Fintype.card Y) →
      T.L.reaches T.E₀ β (qhitsAll x D) A ≤ Core.work q' d' (h' + n + 1) * p ^ j + ε + t) ∧
    ∀ (m c : ℕ) (input : B → X) (D : Said V N B → Finset Y) (η : ℝ), (∀ s, ((D s).card : ℝ) ≤ p * Fintype.card Y) →
      Core.Spread (β.map input) η → T.L.reaches T.E₀ β (qsteers m c input D) A ≤ c * p + √(Core.work q' d' (h' + n) * η) + ε + t
def QAnyKey : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] (T : AnyKey W K X M V) b nv,
  Nonempty (T.S.St × T.S.Pf) → T.S.QSound T.E₀ b → (∀ s π, Law.Calls all (T.S.Γ.verify s π) nv) → T.Bounds b nv
/-- **Bias by choice of key,** under any proof system: a set of density `p` is hit with chance at most W p. -/
def QHits : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (L : S.Listed) (E₀ : Env S.Z S.RZ) (D : X → Set Y) (p : ℝ) (A : Unit → Prog _ (S.Hashes Y) (L.vrf Y).Claim) q d h,
  Tabled E₀ all → 0 ≤ p → (∀ x, Core.mass (unif Y) (D x) ≤ p) → Counted all second 1 q d h (A ()) →
  (L.vrf Y).hits (S.upon E₀ Y) D A ≤ Core.work q d (h + 1) * p
/-- With random oracles for the proof system the games stand in the environment of the classical theorems. -/
def UponRandom : Prop := ∀ (W : Ideal.World) (K X M V Y α : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V)
  (p : Prog _ (S.Hashes Y) α), (S.upon (.random S.ν) Y).law p = (S.hashes Y).law p
end Claims

end Vrf.Ring
