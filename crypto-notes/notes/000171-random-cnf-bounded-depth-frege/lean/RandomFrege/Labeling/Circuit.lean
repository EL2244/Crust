import RandomFrege.Search
import RandomFrege.Labeling.ShortLists
import RandomFrege.Labeling.Chains
/-!
# The labeling of a point (Sections 11.1 to 11.3)

The liar works its way up the circuit. By induction on the level, every wire is tame, and satisfies the invariant at all
points but a few exceptional ones.
-/
noncomputable section
namespace RandomFrege.OrCircuit
open Finset
variable {κ : Constants}

section
variable {Φ : SparseCNF κ} {G : Type} (Γ : OrCircuit Φ.Var G)

/-- The value `F_e` and the short list `W_e` of a wire. -/
def signal : Wire Φ.Var G → Signal Φ
  | .const b => ⟨fun _ => b, fun _ => ∅⟩
  | .var v sign => ⟨fun x => x v 0 == sign, fun _ => ∅⟩
  | .gate g sign => ⟨fun x => repaired ((Γ.inputs g).map signal) x == sign, shortList ((Γ.inputs g).map signal)⟩
termination_by e => e.level Γ.rank
decreasing_by all_goals exact Nat.lt_succ_of_le (Γ.below g _ ‹_›)

/-- The signals on the inputs of a gate. -/
abbrev signalsInto (g : G) : List (Signal Φ) := (Γ.inputs g).map Γ.signal

/-- What the liar writes down at the point `x`. -/
def labeling (x : Point Φ.Var) : Labeling Φ.Var G := ⟨fun v => x v 0, fun g => repaired (Γ.signalsInto g) x⟩

/-- The set `X_ℓ`: some gate has a chain at some point nearby. -/
def Exceptional (ℓ : ℕ) (x : Point Φ.Var) : Prop :=
  ∃ y ∈ ball (ℓ * (κ.ρ + κ.ρ)) x, ∃ g, HasChain (longList (Γ.signalsInto g)) y

theorem value_labeling (x : Point Φ.Var) : (Γ.labeling x).value = (·.value x) ∘ Γ.signal :=
  funext fun e => by cases e <;> simp only [Function.comp, signal] <;> rfl

theorem answer_labeling (x : Point Φ.Var) (g : G) :
    Γ.answer (Γ.labeling x) g = (repaired (Γ.signalsInto g) x, firstTrue (Γ.signalsInto g) x) := by
  rw [answer, value_labeling, firstTrue, List.findIdx_map]
  rfl

theorem correct_labeling (x : Point Φ.Var) (g : G) :
    Γ.Correct (Γ.labeling x) g ↔ repaired (Γ.signalsInto g) x = honest (Γ.signalsInto g) x := by
  rw [Correct, value_labeling, honest, List.any_map]
  rfl

/-- **Proposition 11.5.** The invariant holds for every wire. Each level costs `r` of the clauses that may be resampled
together. -/
theorem invariant {ℓ s : ℕ} {x : Point Φ.Var} (usual : ¬ Γ.Exceptional ℓ x) (room : s + (ℓ + 1) * κ.r ≤ κ.R) :
    ∀ e : Wire Φ.Var G, e.level Γ.rank ≤ ℓ → (Γ.signal e).Invariant s x
  | .const b, _ => by rw [signal]; exact fun _ => noticesNothing_const b
  | .var v sign, _ => by rw [signal]; exact fun _ => (noticesNothing_var v).map (· == sign)
  | .gate g sign, level => by
    obtain ⟨m, eq⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt level)
    rw [eq] at room level usual
    have usualNearby (y) (near : y ∈ ball (κ.ρ + κ.ρ) x) : ¬ Γ.Exceptional m y := fun ⟨z, near', chain⟩ =>
      usual ⟨z, Nat.succ_mul .. ▸ ball_trans near near', chain⟩
    rw [signal]
    refine fun evades => (repaired_noticesNothing (fun y near => List.forall_mem_map.2 fun e he => ?_)
      (by linarith [Nat.zero_le (m * κ.r)])
      (fun y near chain => usualNearby y (ball_mono near (by omega)) ⟨y, self_mem_ball, g, chain⟩) evades).map (· == sign)
    exact invariant (usualNearby y near) (by linarith) e ((Γ.below g e he).trans (Nat.le_of_succ_le_succ level))
termination_by ℓ

/-- Lemma 11.6 and Proposition 11.5 together. Unless one of its two lists makes a lucky guess, a gate is correct, and
both parts of its answer notice nothing. -/
theorem quiet_gate {x : Point Φ.Var} {g : G} (level : Γ.rank g < κ.L) (usual : ¬ Γ.Exceptional κ.L x)
    (evades : Evades x fun y => longList (Γ.signalsInto g) y ∪ shortList (Γ.signalsInto g) y) :
    Γ.Correct (Γ.labeling x) g ∧ NoticesNothing (repaired (Γ.signalsInto g)) 1 x ∧
      NoticesNothing (firstTrue (Γ.signalsInto g)) 1 x := by
  have wires := Γ.invariant (s := κ.r) usual (by unfold Constants.R; linarith)
  have position := firstTrue_noticesNothing (List.forall_mem_map.2 fun e he => wires e ((Γ.below g e he).trans level.le))
    (by have := κ.two_mul_r_le_R; omega) evades.left
  have value := wires (.gate g true) level
  simp only [signal, Signal.Invariant, beq_true] at value
  exact ⟨(Γ.correct_labeling x g).2 (repaired_eq_honest position.honest), (value evades.right).mono κ.r_pos,
    position.mono κ.r_pos⟩

end

open Classical in
/-- The signal of a wire, if it comes from a constant or a variable. -/
def sourceSignal {Φ : SparseCNF κ} {G : Type} (e : Wire Φ.Var G) : Signal Φ :=
  ⟨fun x => decide (e = .const true ∨ ∃ v b, e = .var v b ∧ x v 0 = b), fun _ => ∅⟩

theorem source_or_gate {Φ : SparseCNF κ} {G : Type} (Γ : OrCircuit Φ.Var G) {e : Wire Φ.Var G} {ℓ : ℕ}
    (level : e.level Γ.rank ≤ ℓ) :
    Γ.signal e = sourceSignal e ∨ ∃ g sign, e = .gate g sign ∧ Γ.rank g < ℓ := by
  rcases e with b | ⟨v, _ | _⟩ | ⟨g, sign⟩
  iterate 3 simp [signal, sourceSignal]
  exact .inr ⟨g, sign, rfl, level⟩

variable {ι : Type*} {Φ : ι → SparseCNF κ} {G : ι → Type} {Γ : ∀ i, OrCircuit (Φ i).Var (G i)}

theorem tame_source (e : ∀ i, Wire (Φ i).Var (G i)) : Tame Φ fun i => sourceSignal (e i) := by
  classical
  exact ⟨.of_bool (Simple.congr (.or .const (.ex .vars (.ex (.const _) (.and .const .bit)))) fun _ _ =>
    decide_eq_true_iff), .empty⟩

/-- Wires of constant level have simple values and small lists. -/
theorem tame (ℓ : ℕ) (fanIn : ∀ i g, ((Γ i).inputs g).length ≤ (Φ i).fanIn) (e : ∀ i, Wire (Φ i).Var (G i))
    (level : ∀ i, (e i).level (Γ i).rank ≤ ℓ) : Tame Φ fun i => (Γ i).signal (e i) := by
  induction ℓ generalizing ι with
  | zero => exact (tame_source e).either (tame_source e) fun i => .inl (by simpa using (Γ i).source_or_gate (level i))
  | succ ℓ ih =>
    have parts (i) : ∃ (l : List (Wire (Φ i).Var (G i))) (sign : Bool),
        l.length ≤ (Φ i).fanIn ∧ (∀ e ∈ l, e.level (Γ i).rank ≤ ℓ) ∧
        ((Γ i).signal (e i) = sourceSignal (e i) ∨
          (Γ i).signal (e i) = ⟨fun x => repaired (l.map (Γ i).signal) x == sign, shortList (l.map (Γ i).signal)⟩) := by
      obtain eq | ⟨g, sign, eq, rank⟩ := (Γ i).source_or_gate (level i)
      · exact ⟨[], true, by simp, by simp, .inl eq⟩
      · exact ⟨_, sign, fanIn i g, fun e he => ((Γ i).below g e he).trans (by omega), .inr (by rw [eq, signal])⟩
    choose l sign length lower shape using parts
    have inputs : TameInputs Φ fun i => (l i).map (Γ i).signal := ⟨by simpa using length, by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact ih (fun p => fanIn p.1) _ fun p => lower p.1 _ (List.getElem_mem _)⟩
    refine (tame_source e).either ?_ shape
    exact ⟨inputs.repaired.map fun i b => b == sign i, inputs.shortList⟩

variable [∀ i, Fintype (G i)] {N : ι → ℕ}

/-- Any `K` wires of a circuit of constant depth can be the inputs of a gate. -/
theorem tameInputs (bounded : ∀ i, (Γ i).Bounded (N i) (Φ i).fanIn κ.L) (l : ∀ i, List (Wire (Φ i).Var (G i)))
    (length : ∀ i, (l i).length ≤ (Φ i).fanIn) : TameInputs Φ fun i => (l i).map (Γ i).signal := by
  refine ⟨by simpa using length, ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  exact tame κ.L (fun p => (bounded p.1).fanIn) _ fun p => (bounded p.1).level_le _

/-- **Lemma 11.4.** A point is exceptional with probability at most about `2⁻ᵏ`. -/
theorem exceptional_rare (bounded : ∀ i, (Γ i).Bounded (2 ^ (κ.γ * (Φ i).k)) (Φ i).fanIn κ.L) :
    Rare Φ (fun i => (Φ i).k) fun i => (Γ i).Exceptional κ.L := by
  have gates := tameInputs (fun p : Σ i, G i => bounded p.1) (fun p => (Γ p.1).inputs p.2) fun p => (bounded p.1).fanIn p.2
  have rare : Rare Φ (fun i => (Φ i).k) fun i x => ∃ g, HasChain (longList ((Γ i).signalsInto g)) x :=
    Rare.ex (t' := fun i => (κ.γ + 1) * (Φ i).k) (fun i => (bounded i).size) (rare_hasChain gates.long_nearby)
      fun _ => (Nat.succ_mul ..).ge
  exact rare.near .width
    (.ex (((Polylog.const κ.γ).mul .width).two_pow.mono fun i => (bounded i).size) (simple_hasChain gates.longList.mem)) _

end RandomFrege.OrCircuit
