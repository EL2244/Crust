import LargeCoefficients.Game.Formula
import LargeCoefficients.Background.Renaming
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.Matrix
/-!
# The formula and the winner are computed in polynomial time

The circuit of the game is written down in polynomial time. From any such circuit the formula is written down clause by
clause, and the circuit is evaluated by recomputing all gates until their values have settled.
-/
noncomputable section
namespace LargeCoefficients
open ProofSystems Complexity Finset

instance : Fintype Op := derive_fintype% Op

instance : Coded Op := .comap (fun | .add => 0 | .min => 1 | .max => (2 : ℕ)) (by decide)

def Register.fields : Register → ℕ × Bool
  | .value => (0, false)
  | .difference side => (1, side)
  | .carry side => (2, side)
  | .selector => (3, false)

instance : Coded Register := .comap Register.fields (by decide)

/-! ## Writing down the clauses

`PTime e f` says that `f a` is computed in time polynomial in the code `e a`, and `Listed e ι` that the type `ι a` can be
listed in that time. -/

section
variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] {K : α → ℕ} {A B S : ∀ a, Word (V a) (K a)}

@[ptime] theorem ptime_fullAdder {p q r s d : ∀ a, V a} (_ : PTime e p) (_ : PTime e q) (_ : PTime e r) (_ : PTime e s)
    (_ : PTime e d) : PTime e fun a => fullAdder (p a) (q a) (r a) (s a) (d a) := by polytime

@[ptime] theorem ptime_adder {d : ∀ a, Word (V a) (K a + 1)} (_ : PTime e K) (_ : PTime e A) (_ : PTime e B) (_ : PTime e S)
    (_ : PTime e d) : PTime e fun a => adder (A a) (B a) (S a) (d a) := by polytime

@[ptime] theorem ptime_zeroIf {σ : ∀ a, V a} {t : α → Bool} (_ : PTime e K) (_ : PTime e σ) (_ : PTime e t) (_ : PTime e A) :
    PTime e fun a => zeroIf (σ a) (t a) (A a) := by polytime

@[ptime] theorem ptime_constant {n : α → ℕ} (_ : PTime e K) (_ : PTime e A) (_ : BTime e n) :
    PTime e fun a => constant (A a) (n a) := by polytime

@[ptime] theorem ptime_bitwiseLE {b : α → ℕ} (_ : PTime e K) (_ : PTime e b) (_ : PTime e A) (_ : PTime e B) :
    PTime e fun a => bitwiseLE (b a) (A a) (B a) := by polytime

@[ptime] theorem ptime_ofBits {digit : ∀ a, Fin (K a) → Bool} (_ : PTime e K) (_ : PTime e digit) :
    BTime e fun a => Nat.ofBits (digit a) := by
  simp only [ofBits_eq_sum]
  polytime

theorem ptime_rename [∀ a, Finite (V a)] {number : ∀ a, V a ≃ Fin (K a)} {Φ : ∀ a, CNF (V a)}
    (h : PTime e fun a v => number a v) (_ : PTime e Φ) : PTime e fun a => rename (number a) (Φ a) := by
  have := h.unlam
  polytime

end

/-! ## Any circuit that can be written down -/

namespace NumberCircuit

section
variable {ι Γ : Type} (C : NumberCircuit ι Γ) {K : ℕ}

/-- Recompute every gate from a table of words. -/
def recompute (c : ι → ℕ) (table : ι ⊕ Γ → Fin K → Bool) : ι ⊕ Γ → Fin K → Bool
  | .inl e, i => (c e).testBit i
  | .inr g, i => ((C.op g).apply (Nat.ofBits (table (C.arg g false))) (Nat.ofBits (table (C.arg g true)))).testBit i

theorem iterate_recompute [Fintype ι] [Fintype Γ] {c : ι → ℕ} (fits : ∀ g, C.value c g < 2 ^ K)
    (table : ι ⊕ Γ → Fin K → Bool) (g) : Nat.ofBits ((C.recompute c)^[Fintype.card (ι ⊕ Γ) + 1] table g) = C.value c g := by
  suffices ∀ rounds g, #{g' | C.rank g' < C.rank g} < rounds →
      Nat.ofBits ((C.recompute c)^[rounds] table g) = C.value c g from
    this _ g (Nat.lt_succ_of_le (card_le_univ _))
  intro rounds
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rintro g below
    rw [Function.iterate_succ_apply', ← ofBits_testBit_of_lt (fits g)]
    obtain e | g := g
    · rw [value_input]; rfl
    · have settled (side) := ih (C.arg g side) <| lt_of_lt_of_le (card_lt_card <| by
        have := C.acyclic g side
        exact (ssubset_iff_of_subset (by grind)).2 ⟨C.arg g side, by simpa, by simp⟩) (Nat.le_of_lt_succ below)
      rw [value_gate, ← settled, ← settled]; rfl

end

variable {α : Type} {e : α → Tree} {ι Γ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (Γ a)] [∀ a, Fintype (ι a)]
  [∀ a, Fintype (Γ a)] {C : ∀ a, NumberCircuit (ι a) (Γ a)} {K b T : α → ℕ}

/-- The circuit `C a` is written down in time polynomial in the code `e a`. -/
structure Uniform (e : α → Tree) (C : ∀ a, NumberCircuit (ι a) (Γ a)) : Prop where
  inputs : Listed e ι
  gates : Listed e Γ
  op : PTime (ext e Γ) fun p => (C p.1).op p.2
  arg : PTime (ext e fun a => Γ a × Bool) fun p => (C p.1).arg p.2.1 p.2.2
  out : PTime e fun a => (C a).out

theorem Uniform.formula (h : Uniform e C) (hK : PTime e K) (hb : PTime e b) (hT : BTime e T) :
    PTime e fun a => (C a).formula (K a) (b a) (T a) := by
  obtain ⟨_, _, _, _, _⟩ := h
  polytime

theorem Uniform.output (h : Uniform e C) (hK : PTime e K) {c : ∀ a, ι a → ℕ} (hc : BTime (ext e ι) fun p => c p.1 p.2)
    (fits : ∀ a g, (C a).value (c a) g < 2 ^ K a) : BTime e fun a => (C a).value (c a) (C a).out := by
  obtain ⟨_, _, _, _, _⟩ := h
  simp only [← fun a => (C a).iterate_recompute (fits a) fun _ _ => false]
  polytime

end NumberCircuit

/-! ## The game -/

namespace Game
variable {α : Type} {e : α → Tree} {G : α → Game}

/-- The dimensions of the game `G a` are computed, in unary, in time polynomial in the code `e a`. -/
structure Uniform (e : α → Tree) (G : α → Game) : Prop where
  w : PTime e fun a => (G a).w
  k : PTime e fun a => (G a).k
  n : PTime e fun a => (G a).n
  L : PTime e fun a => (G a).L

theorem uniform_standard {w : α → ℕ} (hw : PTime e w) : Uniform e fun a => standard (w a) := by
  constructor <;> simp only [standard] <;> polytime

theorem Uniform.weights (h : Uniform e G) : Listed e fun a => (G a).Weight := by
  obtain ⟨_, _, _, _⟩ := h
  exact .of_surjective
    (f := fun a => Sum.elim (fun p : (G a).Turn × _ => (G a).collected p.1 p.2) fun p : _ × _ => .finish p.1 p.2)
    (by polytime) (by polytime) fun a => (Weight.equiv (G a)).symm.surjective

theorem Uniform.inputBits (h : Uniform e G) : Listed e fun a => (G a).InputBit := by
  have := h.weights
  have := h.k
  polytime

theorem Uniform.variables (h : Uniform e G) : Listed e fun a => (G a).Variable := by
  have := h.weights
  obtain ⟨_, _, _, _⟩ := h
  polytime

variable [∀ a, NeZero (G a).n] [∀ a, NeZero (G a).L]

theorem Uniform.circuit (h : Uniform e G) : NumberCircuit.Uniform e fun a => (G a).circuit := by
  have := h.weights
  obtain ⟨_, _, _, _⟩ := h
  constructor <;> (try simp only [Game.circuit]) <;> polytime

theorem Uniform.formula (h : Uniform e G) : PTime e fun a => (G a).formula := by
  have ⟨_, _, _, _⟩ := h
  exact h.circuit.formula (by polytime) (by polytime) (by polytime)

theorem Uniform.win (h : Uniform e G) {x : ∀ a, (G a).InputBit → Bool} (hx : PTime e x) :
    PTime e fun a => (G a).win (x a) := by
  have ⟨_, _, _, _⟩ := h
  have := h.circuit.output (K := fun a => (G a).K) (c := fun a => (G a).numbers (x a)) (by polytime) (by polytime)
    fun a => value_lt (x a)
  refine PTime.congr (f := fun a => decide ((G a).T ≤ (G a).circuit.value ((G a).numbers (x a)) (G a).circuit.out)) ?_
    fun a => by simp only [← win_iff_le_value, Bool.decide_eq_true]
  polytime

end Game
end LargeCoefficients
