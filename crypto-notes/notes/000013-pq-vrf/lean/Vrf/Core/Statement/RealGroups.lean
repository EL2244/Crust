import Vrf.Core.Statement.Groups
/-! # A tag with δ, and a committee with a threshold below its size

Both are made of the table of hashed seeds (`Table`), with random oracles alone. -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Quantum
variable (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]

/-! ## The tag -/
/-- The simulator for one owner is that of the table, and keeps the links. -/
@[reducible] def tagSim : ((tag N K C Y).system 1).Sim where
  τ := ((Fin N → C) × (Fin N → K)) × List Unit
  Z := Empty
  V := Nothing
  ν _ := .pure ()
  start := (fun t => (fun _ => t.1, t, [])) <$> sample (unif _)
  oracle z t := (·, t) <$> (tied N K C Y t.1 z).elim (left (left (call z))) fun u => do
    (← right (call (0, u.1))).elim (left (left (call z))) fun y => pure (u.2 y)
  defined _ _ := pure true
  agrees | .reply .., t => pure (true, t) | .prove _ j .., t => pure (t.2[j]?.isSome, t)
  act | .reply .., _, t => pure ((some (), ()), t.1, t.2 ++ [()])
      | .prove _ j x _, _, t => pure (t.2[j]?.map fun _ => (some (t.1.2 x), ()), t)
  keeps | .reply .., _ => rfl | .prove _ j .., t => by show (_ || false) = _; cases t.2[j]? <;> rfl
/-- δ is at most `e`, the advantage against pseudorandomness `2 e`, and the chance of `m` guesses `2 e + m/|Y|`, against quantum
attackers with any number of requests. -/
def Secrecy {Q : Type} {R : Q → Type} {S : System Q R} [Fintype S.Out] [Nonempty S.Out]
    (M : S.Sim) (E : Env Q R) (q d h : ℕ) (e : ℝ) : Prop :=
  (∀ A : Attacker _ _ _ Prop, A.Caps Sum.isLeft 1 q d h → M.delta E (fun _ => unif _) A.shadow ≤ e) ∧
  (∀ A : Attacker _ _ S.Tests Prop, A.Caps Sum.isLeft 1 q d h → |S.pseudorandom E (fun _ => unif _) A.shadow| ≤ 2 * e) ∧
  ∀ m (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → S.chance E (S.predicts m) A.shadow ≤ 2 * e + m / Fintype.card S.Out
/-- **Secrecy for one owner,** with any number of links. -/
def TagHidden : Prop := (tagSim N K C Y).Still (fun _ => unif Y) 2 ∧
  ∀ q d h : ℕ, Secrecy (tagSim N K C Y) (rom N K C Y) q d h √(work q d h / Fintype.card K)

/-! ## The committee -/
/-- The table's inputs are *cells*. Each cell belongs to an input in `X` and is held by some members. A set of members holds
all cells of an input exactly if it has `t` members or more. -/
structure Layout (n t N : ℕ) (X : Type) where
  (inp : Fin N → X) (holds : Fin n → Fin N → Prop)
  quorum : ∀ x (I : Set (Fin n)), t ≤ I.ncard ↔ ∀ y, inp y = x → ∃ i ∈ I, holds i y
/-- The sets of `t - 1` members. -/
abbrev Few (n t : ℕ) := {B : Finset (Fin n) // B.card = t - 1}
/-- **One cell for each input and set of `t - 1` members,** held by all members outside the set. -/
def replicated (n t : ℕ) (X : Type) [Fintype X] (h : 0 < t ∧ t ≤ n) : Layout n t (Fintype.card (X × Few n t)) X where
  inp y := ((Fintype.equivFin _).symm y).1
  holds i y := i ∉ ((Fintype.equivFin (X × Few n t)).symm y).2.1
  quorum x I := ⟨fun u y _ => by_contra fun w => by
      have := Set.ncard_le_ncard (t := ↑((Fintype.equivFin (X × Few n t)).symm y).2.1) fun i m => by_contra fun a => w ⟨i, m, a⟩
      rw [Set.ncard_coe_finset, ((Fintype.equivFin (X × Few n t)).symm y).2.2] at this; omega,
    fun u => by_contra fun w => by
      obtain ⟨B, s, e⟩ := Finset.exists_superset_card_eq (s := I.toFinset) (n := t - 1) (by rw [← Set.ncard_eq_toFinset_card']; omega)
        (by rw [Fintype.card_fin]; omega)
      obtain ⟨i, m, a⟩ := u (Fintype.equivFin _ (x, ⟨B, e⟩)) (by simp)
      exact a (by simpa using s (Set.mem_toFinset.2 m))⟩
variable {n t N K C Y} {X : Type} (Λ : Layout n t N X)
/-- The seeds at the cells in `P`. -/
def part (P : Fin N → Prop) (s : Fin N → K) (y : Fin N) : Option K := if P y then some (s y) else none
/-- The sum of the parts at the cells of `x`, if none is missing. -/
def Layout.sum {Q : Type} {R : Q → Type} [AddCommGroup Y] (x : X) (f : Fin N → Prog Q R (Option Y)) : Prog Q R (Option Y) :=
  total <$> each N fun y => if Λ.inp y = x then f y else pure (some 0)
variable (K C Y) [AddCommGroup Y] [NeZero n]
/-- **Replicated sharing.** A dealer makes one key of the table and hands each member the seeds of its cells. A vote holds those
of the input, and the output is the sum of the table's outputs at the cells of the input.
The tools keep the dealer's seeds for `truth` alone. -/
@[reducible] def shared : Threshold (Point N K C) (Answer N K C Y) n :=
  { PK := Fin N → C, In := X, Out := Y, Proof := Fin N → K, Pub := Fin N → C, St := (Fin N → C) × (Fin N → Option K),
    World := (Fin N → C) × (Fin N → K), Vote := Fin N → Option K, Msg := Unit, Leak := Unit,
    verify := fun k x p => Λ.sum x fun y => (vrf N K C Y).verify k y (p y),
    setup := (fun k => (fun i => (k.1, part (Λ.holds i) k.2), k)) <$> (vrf N K C Y).keygen,
    board := Prod.fst, step := fun _ s w _ => pure ((), s, w), use := fun _ w _ => pure ((), w), key := fun s => some s.1,
    vote := fun s w x => pure ((some fun y => if Λ.inp y = x then s.2 y else none, ()), s, w),
    valid := fun _ k i x v => (fun b => decide (∀ y, b y)) <$> each N fun y => if Λ.inp y = x ∧ Λ.holds i y then
      (v y).elim (pure false) fun p => Option.isSome <$> (vrf N K C Y).verify k y p else pure true,
    combine := fun _ _ _ v => pure (some fun y =>
      ((v (epsilon fun i => Λ.holds i y ∧ v i ≠ none)).bind (· y)).getD (Classical.arbitrary K)) }
/-- An input is open once `t` members are corrupt or voted on it. The attacker may corrupt any member at any time. -/
@[reducible] def sharedRules : (shared K C Y Λ).Rules :=
  ⟨fun s k x => Λ.sum x fun y => (vrf N K C Y).eval k s.world.2 y, Threshold.atLeast t, fun _ _ => False, fun _ _ => True⟩
abbrev quorums := Threshold.system (sharedRules K C Y Λ)
def sharedTruth : (shared K C Y Λ).Truth := ⟨fun k x => Λ.sum x ((truth N K C Y).at' k),
  fun k _ => Hop.noDraw_map _ (Hop.noDraw_each fun y => by split; exacts [(truth N K C Y).plain k y, trivial])⟩
/-- **Keys and votes never fail, valid votes of `t` members give the output, and outputs are unique,** against all programs. -/
def SharedSound : Prop := let T := shared K C Y Λ; let E := rom N K C Y; let ρ := sharedRules K C Y Λ; let S := quorums K C Y Λ
  let ε := clash N K C
  (∀ due A, S.chance E (Threshold.unkeyed ρ due) A = 0) ∧ (∀ A, S.chance E (Threshold.differs ρ) A = 0) ∧
  (∀ due A, S.chance E (Threshold.mutes ρ due) A = 0) ∧ (∀ A, S.chance E (Threshold.stalls ρ (t ≤ ·.ncard)) A ≤ ε) ∧
  (∀ A, S.chance E (Threshold.lies ρ) A ≤ ε) ∧ (∀ A, S.chance E (Threshold.parts ρ) A ≤ ε) ∧
  (∀ A, T.wrong E (sharedTruth K C Y Λ) A ≤ ε) ∧ ∀ A, T.forks E A ≤ ε
/-- **Rare sets under any key,** against quantum attackers. -/
def SharedRare : Prop := ∀ (q d h : ℕ) T ε (A : Attacker Unit _ (Answer N K C Y) _), 0 ≤ ε → (∀ c x, mass (unif Y) (T c x) ≤ ε) →
  A.Caps (fun _ => true) 1 q d h → (shared K C Y Λ).hits (rom N K C Y) T A.shadow ≤ work q d (h + (N + 1)) * ε + clash N K C
abbrev Acts := List ((shared K C Y Λ).Act × Bool)
variable {K C Y}
/-- A member that holds the cell is corrupt, or voted on the cell's input. -/
def Layout.shown (l : Acts K C Y Λ) (y : Fin N) : Prop := ∃ i, Λ.holds i y ∧ ((.corrupt i, true) ∈ l ∨ (.vote i (Λ.inp y), true) ∈ l)
/-- A cell of `x` that is not shown, or once all are shown, one that was shown last. -/
def Layout.last [Nonempty (Fin N)] (x : X) : Acts K C Y Λ → Fin N
  | [] => epsilon fun y => Λ.inp y = x
  | a :: l => if ∃ y, Λ.inp y = x ∧ ¬ Λ.shown (a :: l) y then epsilon fun y => Λ.inp y = x ∧ ¬ Λ.shown (a :: l) y else Layout.last x l
/-- The sum at the cells of `y`'s input other than `y`. -/
def Layout.others (m : Fin N → Y) (y : Fin N) : Y := ∑ y' with Λ.inp y' = Λ.inp y ∧ y' ≠ y, m y'
variable (K C Y) [Nonempty (Fin N)]
/-- The simulator draws hashes, seeds and a part of the output for each cell. It ties them at the cells that are shown. At the last
cell of an input the part is the output less the other parts. -/
@[reducible] def sharedSim : (quorums K C Y Λ).Sim where
  τ := (((Fin N → C) × (Fin N → K)) × (Fin N → Y)) × Acts K C Y Λ
  Z := Empty
  V := Nothing
  ν _ := .pure ()
  start := (fun u => (u.1.1, u, [])) <$> sample (unif _)
  oracle z u := (·, u) <$> (tied N K C Y u.1.1 z).elim (left (left (call z))) fun w =>
    if ¬ Λ.shown u.2 w.1 then left (left (call z)) else if w.1 = Λ.last (Λ.inp w.1) u.2 then
      (fun v => w.2 (v.getD 0 - Λ.others u.1.2 w.1)) <$> right (call (u.1.1.1, Λ.inp w.1)) else pure (w.2 (u.1.2 w.1))
  defined e u := pure (decide (e.1 = u.1.1.1 ∧ ∃ i, (.corrupt i, true) ∉ u.2))
  agrees _ u := pure (true, u)
  act a _ u := pure (match a with
    | .send .. | .use _ => ()
    | .vote i x => (some (part (fun y => Λ.inp y = x ∧ Λ.holds i y) u.1.1.2), ())
    | .corrupt i => some (u.1.1.1, part (Λ.holds i) u.1.1.2), u.1, (a, true) :: u.2)
  keeps | .send .., _ | .use _, _ | .vote .., _ | .corrupt _, _ => rfl
/-- **Secrecy,** with any number of corruptions. -/
def SharedHidden : Prop := (sharedSim K C Y Λ).Still (fun _ => unif Y) 1 ∧
  ∀ q d h : ℕ, Secrecy (sharedSim K C Y Λ) (rom N K C Y) q d h √(work q d h / Fintype.card K)
/-- Control: with one seed, a call at each cell predicts an output. -/
def SharedNeeds : Prop := ∀ x, (quorums Unit C Y Λ).chance (rom N Unit C Y) ((quorums Unit C Y Λ).predicts 1) (fun c =>
  (fun v => [((c, x), ∑ y, if Λ.inp y = x then v y else 0)]) <$> each N fun y => left (right (call ((c, y), ())))) = 1
end Vrf.Core.Table
