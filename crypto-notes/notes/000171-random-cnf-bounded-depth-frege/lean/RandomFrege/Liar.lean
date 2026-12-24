import RandomFrege.Labeling.Circuit
/-!
# Nothing points to a lie (Sections 6 and 11.4)

As long as the answers have noticed nothing, the search would be in the same state after any one violated clause is
resampled. So the lists of the gate that it asks next are mere guesses. When they all miss, that gate is correct and its
answer again notices nothing. The output is one more guess.

The argument goes round by round, as in Section 6, where Section 11.4 gathers all the rounds into one predictor.
-/
noncomputable section
namespace RandomFrege
open Finset
variable {κ : Constants}

section
variable {Φ : SparseCNF κ} {G α β β' : Type}

/-- The inputs of the gate that the search asks next. -/
def Search.nextInputs (Γ : OrCircuit Φ.Var G) : Search G α → List (Wire Φ.Var G)
  | .output _ => []
  | .query g _ => Γ.inputs g

/-- What remains of the search after one answer. -/
def Search.after : Search G α → Bool × ℕ → Search G α
  | .output a, _ => .output a
  | .query _ next, answer => next answer

/-- On the labeling of `x`, the search meets only correct gates and does not output a violated clause. -/
def Search.FailsAt (T : Search G (Option Φ.Clause)) (Γ : OrCircuit Φ.Var G) (x : Point Φ.Var) : Prop :=
  T.MeetsNoLie Γ (Γ.labeling x) ∧ ∀ C, T.run Γ (Γ.labeling x) = some C → ¬ Violated x C

/-- If a state `σ` notices nothing, and neither do the two parts of the answer to its question, then they notice nothing
jointly. -/
theorem NoticesNothing.with_answer {σ : Point Φ.Var → α} {F : α → Point Φ.Var → β} {Q : α → Point Φ.Var → β'}
    {x : Point Φ.Var} (hσ : NoticesNothing σ 1 x) (hF : NoticesNothing (F (σ x)) 1 x) (hQ : NoticesNothing (Q (σ x)) 1 x)
    (evades : Evades x (sensitiveClauses fun y => (σ y, F (σ y) y, Q (σ y) y))) :
    NoticesNothing (fun y => (σ y, F (σ y) y, Q (σ y) y)) 1 x := by
  intro J few violated
  obtain ⟨u, settles⟩ := limit_exists evades violated (few.trans κ.R_pos)
  -- The joint limit is attained together with each of the three separate ones.
  obtain ⟨_, _, _⟩ := (WhenSpared.and settles (hσ J few violated)).exists
  obtain ⟨_, _, _⟩ := (WhenSpared.and settles (hF J few violated)).exists
  obtain ⟨_, _, _⟩ := (WhenSpared.and settles (hQ J few violated)).exists
  obtain rfl : u = (σ x, F (σ x) x, Q (σ x) x) := by grind
  exact settles.hasLimit

end

variable {ι : Type*} {Φ : ι → SparseCNF κ}

/-- **A choice that notices nothing is a guess.** Let a simple function `σ` choose one of the long lists `Z`. It is
unlikely that `σ` notices nothing and yet the chosen list predicts a clause, because `σ` takes few values near the
resampled point. -/
theorem guess_misses {α : ι → Type} {σ : ∀ i, Point (Φ i).Var → α i} (simple : SimpleFun Φ σ)
    (Z : ∀ i, α i → Predictor (Φ i)) (long : Long (fun p : Σ i, α i => Φ p.1) fun p => Z p.1 p.2) :
    Unlikely Φ fun i x => NoticesNothing (σ i) 1 x ∧ ¬ Evades x (Z i (σ i x)) := by
  obtain ⟨R, size, range⟩ := simple.range
  obtain ⟨X, few, length⟩ := long.length
  let choice (i x) : Finset (R i) := {⟨σ i x, range i x⟩}
  have candidates : Quasipoly Φ fun i => Fintype.card (R i) := by simpa using size
  have small : Small Φ choice := ⟨candidates, (simple.eq.at fun p : Σ i, R i => p.2.1).congr fun p x => by
    simp [choice, Subtype.ext_iff, eq_comm], .of_le 1 (by simp [choice])⟩
  have longest := Few.sup (X := fun i (u : R i) => X ⟨i, u⟩) candidates (few.reindex fun p : Σ i, R i => ⟨p.1, p.2⟩)
  -- Pool the lists of all the choices that are made nearby.
  have all : Long Φ fun i y => (nearby κ.ρ (choice i) y).biUnion fun u => Z i u y :=
    ⟨.biUnion candidates (small.nearby κ.ρ).mem (fun i (u : R i) => Z i u)
        (Simple.reindex long.mem fun p : Σ p : Σ i, R i, (Φ p.1).Clause => ⟨⟨p.1.1, p.1.2⟩, p.2⟩),
      _, (small.nearby κ.ρ).few.mul longest, fun i y => (card_biUnion_le_card_mul _ _ _ fun u _ => (length ⟨i, u.1⟩ y).trans
        (Nat.mul_le_mul_left _ (le_sup (f := fun u : R i => X ⟨i, u⟩ y) (mem_univ u)))).trans_eq (mul_left_comm ..)⟩
  refine Rare.mono all.unlikely fun i x ⟨quiet, lucky⟩ evades => lucky fun C violated listed => ?_
  have one := allViolated_singleton.2 violated
  obtain ⟨y, same, -, near⟩ :=
    (WhenSpared.and (quiet {C} (by simp) one) (whenSpared_near one ((card_singleton C).trans_le κ.R_pos))).exists
  exact evades C violated (mem_biUnion.2 ⟨⟨σ i x, range i x⟩,
    mem_nearby.2 ⟨y, near C (by simp), by simp [choice, same]⟩, listed⟩)

variable {G : ι → Type} {σ : ∀ i, Point (Φ i).Var → Search (G i) (Option (Φ i).Clause)}

/-- The output is a list of length one. -/
theorem output_misses (simple : SimpleFun Φ σ) :
    Unlikely Φ fun i x => NoticesNothing (σ i) 1 x ∧ ∃ C, σ i x = .output (some C) ∧ Violated x C := by
  classical
  refine Rare.mono (guess_misses simple (fun i T _ => {C ∈ univ | T = .output (some C)})
      (Small.long ⟨.clauses, .const, .of_le 1 fun _ _ => ?_⟩))
    fun i x ⟨quiet, C, named, violated⟩ => ⟨quiet, fun evades => evades C violated (by simpa)⟩
  exact card_le_one.2 (by simp +contextual)

variable [∀ i, Fintype (G i)] {Γ : ∀ i, OrCircuit (Φ i).Var (G i)}

/-- From a state that has noticed nothing, a search with `t` queries left is unlikely to find a fault. -/
theorem search_fails (bounded : ∀ i, (Γ i).Bounded (2 ^ (κ.γ * (Φ i).k)) (Φ i).fanIn κ.L) (t : ℕ) (simple : SimpleFun Φ σ)
    (within : ∀ i x, (σ i x).Within t) : Unlikely Φ fun i x => NoticesNothing (σ i) 1 x ∧ ¬ (σ i x).FailsAt (Γ i) x := by
  induction t generalizing σ with
  | zero =>
    refine Rare.mono (output_misses simple) fun i x => And.imp_right ?_
    have ends := within i x
    generalize σ i x = T at ends
    cases ends
    simp [Search.FailsAt, Search.MeetsNoLie, Search.run]
  | succ t ih =>
    -- The gate that is asked next, and the state together with its answer.
    let gate (i) (T : Search (G i) (Option (Φ i).Clause)) := (T.nextInputs (Γ i)).map (Γ i).signal
    have tame : TameInputs (fun p : Σ i, Search (G i) (Option (Φ i).Clause) => Φ p.1) fun p => gate p.1 p.2 :=
      OrCircuit.tameInputs (fun p : Σ i, Search (G i) (Option (Φ i).Clause) => bounded p.1) _ (by
        rintro ⟨i, _ | _⟩
        exacts [Nat.zero_le _, (bounded i).fanIn _])
    have answered := simple.bind (fun i T x => (T, repaired (gate i T) x, firstTrue (gate i T) x))
      ((tame.repaired.pair tame.firstTrue).map fun p answer => (p.2, answer))
    -- Five things can go wrong, and each is unlikely.
    have exceptional := (OrCircuit.exceptional_rare bounded).unlikely
    have luckyOutput := output_misses simple
    have luckyGate := guess_misses simple (fun i T y => longList (gate i T) y ∪ shortList (gate i T) y)
      (tame.longList.union tame.shortList.long)
    have noLimit := answered.small.rare_lucky.unlikely
    have later := ih (answered.map fun _ p => p.1.after p.2) fun i x => by
      have ends := within i x
      generalize σ i x = T at ends
      cases ends with
      | output => exact .output
      | query next => exact next _
    refine (Rare.or exceptional (.or luckyOutput (.or luckyGate (.or noLimit later)))).mono fun i x ⟨quiet, caught⟩ => ?_
    by_contra! good
    obtain ⟨usual, missed, evades, limit, fails⟩ := good
    cases state : σ i x with
    | output o => exact caught (state ▸ ⟨trivial, fun C (named : o = _) => missed quiet C (named ▸ state)⟩)
    | query g next =>
      have asked : gate i (σ i x) = (Γ i).signalsInto g := by rw [state]; rfl
      obtain ⟨correct, value, position⟩ := (Γ i).quiet_gate ((bounded i).levels g) usual (asked ▸ evades quiet)
      have fails := fails ((quiet.with_answer (F := fun T => repaired (gate i T)) (Q := fun T => firstTrue (gate i T))
        (asked ▸ value) (asked ▸ position) limit).map fun p => p.1.after p.2)
      rw [asked, ← OrCircuit.answer_labeling, state] at fails
      exact caught (state ▸ ⟨⟨correct, fails.1⟩, fails.2⟩)

/-- A CNF, a circuit and a search as in Proposition 8.2. -/
structure Challenge (κ : Constants) (t : ℕ) where
  Φ : SparseCNF κ
  Gate : Type
  [finiteGate : Fintype Gate]
  Γ : OrCircuit Φ.Var Gate
  bounded : Γ.Bounded (2 ^ (κ.γ * Φ.k)) Φ.fanIn κ.L
  search : Search Gate (Option Φ.Clause)
  within : search.Within t

attribute [instance] Challenge.finiteGate

/-- **The liar gets away.** It labels the circuit from a uniform point, without knowing the search, and is unlikely to be
caught. -/
theorem liar_gets_away (κ : Constants) (t : ℕ) :
    Unlikely (fun c : Challenge κ t => c.Φ) fun c x => ¬ c.search.FailsAt c.Γ x :=
  Rare.mono (search_fails (σ := fun (c : Challenge κ t) _ => c.search) (·.bounded) t .const fun c _ => c.within)
    fun _ _ caught => ⟨noticesNothing_const _, caught⟩

/-- **Proposition 8.2.** If the width is large, there is a labeling on which every gate that the search queries is
correct, and any clause that it outputs is satisfied. -/
theorem exists_liar (κ : Constants) (t : ℕ) : ∃ k₀, ∀ c : Challenge κ t, k₀ ≤ c.Φ.k → ∃ ℓ,
    c.search.MeetsNoLie c.Γ ℓ ∧ ∀ C, c.search.run c.Γ ℓ = some C → ∃ v ∈ c.Φ.vars C, ℓ.var v ≠ c.Φ.falsifying C v := by
  obtain ⟨k₀, avoid⟩ := (liar_gets_away κ t).avoid
  refine ⟨k₀, fun c large => ?_⟩
  obtain ⟨x, fails⟩ := avoid c large
  rw [not_not] at fails
  exact ⟨c.Γ.labeling x, fails.1, fun C named => by simpa [Violated, OrCircuit.labeling] using fails.2 C named⟩

end RandomFrege
