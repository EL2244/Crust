import TwoWeak.Circuits.Approximation
import TwoWeak.Programs.Code
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Unitaries that run in polynomial time

The paper takes for granted that uniform quantum algorithms can call one another. This folder proves it. `Runs e E U` says that a
polynomial-time machine writes a circuit for the unitary `U a`. The circuit may query oracles, may have a small error, and may
leave its ancillas in any state. The rules for `Runs` then build large circuits from small ones, with no mention of ancillas,
errors or machines.

The machine is given only the code `e a` of the parameters `a`, and that code need not determine them. So an element that is
hidden behind an oracle is simply a parameter that the code does not show.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum

/-- The environment of a circuit: the oracles that it may query, and an error that it may make polynomially many times. -/
structure Env (Name : Type) : Type where
  oracle : Name → QGate
  unitary : ∀ m, IsUnitary (oracle m).matrix
  error : ℝ
  error_nonneg : 0 ≤ error

variable {α α' Name : Type} [Coded Name] {ι κ : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]

/-- A machine writes a circuit for `U` that has `s` ancillas and makes the tolerated error at most `s` times. -/
def RunsWith (e : α → Tree) (E : α → Env Name) (s : α → ℕ) (U : ∀ a, Op (ι a → Bool)) : Prop :=
  ∃ C : ∀ a, Code Name (ι a ⊕ Fin (s a)), PTime e C ∧ ∀ a, Approximates (s a * (E a).error) (run (E a).oracle (C a)) (U a)

/-- Given the code `e a`, a polynomial-time machine writes a circuit that applies the unitary `U a` in the environment `E a`. -/
structure Runs (e : α → Tree) (E : α → Env Name) (U : ∀ a, Op (ι a → Bool)) : Prop where
  listed : Listed e ι
  unitary : ∀ a, IsUnitary (U a)
  circuit : ∃ s, PTime e s ∧ RunsWith e E s U

variable {e : α → Tree} {e' : α' → Tree} {E : α → Env Name} {U V : ∀ a, Op (ι a → Bool)} {s t : α → ℕ}

theorem RunsWith.mono (h : RunsWith e E s U) (le : ∀ a, s a ≤ t a) : RunsWith e E t U := by
  obtain ⟨C, written, close⟩ := h
  refine ⟨fun a => relabel ((Embedding.refl _).sumMap (Fin.castLEEmb (le a))) (C a),
    ptime_relabel_sumMap written .var (PTime.var (ι := fun a => Fin (s a))), fun a => ?_⟩
  rw [run_relabel, ← onWires_refl (U a)]
  exact ((close a).relabel _ _).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le a)) (E a).error_nonneg)

namespace Runs

/-- The ancillas may have any names. -/
theorem of_code {C : ∀ a, Code Name (ι a ⊕ κ a)} (written : PTime e C) (hι : Listed e ι) (hκ : Listed e κ) (hs : PTime e s)
    (unitary : ∀ a, IsUnitary (U a)) (close : ∀ a, Approximates (s a * (E a).error) (run (E a).oracle (C a)) (U a)) :
    Runs e E U := by
  obtain ⟨u, hu⟩ := hκ.exists_embedding (κ := fun a => Fin (Nat.card (κ a) + s a)) (by ptime) fun a => by simp
  refine ⟨hι, unitary, _, .addNat (.natCard hκ) hs, fun a => relabel ((Embedding.refl _).sumMap (u a)) (C a),
    ptime_relabel_sumMap written .var hu.unlam, fun a => ?_⟩
  rw [run_relabel, ← onWires_refl (U a)]
  exact ((close a).relabel _ _).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left _ _)) (E a).error_nonneg)

protected theorem congr (h : Runs e E U) (eq : ∀ a, V a = U a) : Runs e E V := funext eq ▸ h

/-- The parameters may be computed from other parameters. -/
protected theorem pull (h : Runs e E U) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Runs e' (fun a => E (φ a)) fun a => U (φ a) :=
  let ⟨_, hs, _, written, close⟩ := h.circuit
  ⟨h.listed.pull φ hφ, fun _ => h.unitary _, _, hs.pull φ hφ, _, written.pull φ hφ, fun a => close (φ a)⟩

/-! ## Single gates -/

/-- A circuit that the machine writes itself. -/
theorem exactly {C : ∀ a, Code Name (ι a)} (written : PTime e C) (hι : Listed e ι) :
    Runs e E fun a => run (E a).oracle (C a) := by
  refine ⟨hι, fun a => isUnitary_run (E a).unitary _, fun _ => 0, .const 0, fun a => relabel Embedding.inl (C a),
    ptime_relabel written PTime.var.inl, fun a => ?_⟩
  rw [run_relabel, Nat.cast_zero, zero_mul]
  exact .of_implements (implements_onWires_inl _)

/-- A standard gate or an oracle, by its name. -/
theorem instruction {name : α → ℕ ⊕ Name} (hname : PTime e name)
    (arity : PTime e fun a => (Sum.elim numberedGate (E a).oracle (name a)).arity) :
    Runs e E fun a => (Sum.elim numberedGate (E a).oracle (name a)).matrix :=
  (exactly (C := fun a => [(name a, List.ofFn fun i => i)]) (by ptime) (.fin arity)).congr fun a => by
    rw [run_cons, run_nil, one_mul]
    exact ((placed_ofFn _ (.refl _)).trans (onWires_refl _)).symm

protected theorem gate {k : α → ℕ} (hk : PTime e k) : Runs e E fun a => (numberedGate (k a)).matrix :=
  instruction hk.inl <| .congr (f := fun a => if k a = 1 then 2 else if k a = 2 then 3 else 1) (by ptime) fun a => by
    rcases k a with _ | _ | _ | _ | _ <;> rfl

protected theorem oracle (m : Name) (arity : PTime e fun a => ((E a).oracle m).arity) :
    Runs e E fun a => ((E a).oracle m).matrix := instruction (.const (.inr m)) arity

/-! ## Composing circuits -/

/-- A circuit may act on some of the qubits of a larger one. -/
protected theorem onWires (h : Runs e E U) (w : ∀ a, ι a ↪ κ a) (hw : PTime (ext e ι) fun p => w p.1 p.2) (hκ : Listed e κ) :
    Runs e E fun a => onWires (w a) (U a) := by
  obtain ⟨s, hs, C, written, close⟩ := h.circuit
  refine ⟨hκ, fun a => (h.unitary a).onWires _, s, hs, fun a => relabel ((w a).sumMap (.refl _)) (C a),
    ptime_relabel_sumMap written hw .var, fun a => ?_⟩
  rw [run_relabel]
  exact (close a).relabel _ _

protected theorem one (hι : Listed e ι) : Runs e E fun a => (1 : Op (ι a → Bool)) := exactly .nil hι

protected theorem mul (hU : Runs e E U) (hV : Runs e E V) : Runs e E fun a => U a * V a := by
  obtain ⟨s, hs, C, written, close⟩ := hU.circuit
  obtain ⟨t, ht, D, written', close'⟩ := hV.circuit
  refine of_code (κ := fun a => Fin (s a) ⊕ Fin (t a))
    (C := fun a => relabel ((Embedding.refl _).sumMap .inr) (D a) ++ relabel ((Embedding.refl _).sumMap .inl) (C a))
    ?_ hU.listed (by ptime) (hs.addNat ht) (fun a => (hU.unitary a).mul (hV.unitary a)) fun a => ?_
  · exact .append (ptime_relabel_sumMap written' .var PTime.var.inr) (ptime_relabel_sumMap written .var PTime.var.inl)
  · rw [run_append, run_relabel, run_relabel, Nat.cast_add, add_mul]
    exact (close a).mul (close' a) (isUnitary_run (E a).unitary _) (hV.unitary a)

/-- Qubits that start in |0⟩, and end in a state that does not depend on the others, may be counted as ancillas. -/
theorem hide {W : ∀ a, Op (ι a ⊕ κ a → Bool)} (h : Runs e E W) (unitary : ∀ a, IsUnitary (U a))
    (applies : ∀ a, Approximates 0 (W a) (U a)) : Runs e E U := by
  obtain ⟨s, hs, C, written, close⟩ := h.circuit
  refine of_code (κ := fun a => κ a ⊕ Fin (s a)) (C := fun a => relabel (Equiv.sumAssoc _ _ _).toEmbedding (C a))
    ?_ h.listed.of_sum_left (h.listed.of_sum_right.sum (.fin hs)) hs unitary fun a => ?_
  · change PTime e fun a => relabel (Sum.elim (Sum.elim Sum.inl fun k => .inr (Sum.inl k)) fun i => .inr (.inr i)) (C a)
    polytime
  · rw [run_relabel]
    exact ((close a).trans (applies a)).mono (add_zero _).le

/-! ## Choosing a circuit -/

/-- The machine may test a condition before it writes the circuit. -/
theorem branch {c : α → Prop} (hc : PDec e c) (yes : Runs (sub e c) (fun a => E a.1) fun a => U a.1)
    (no : Runs (sub e fun a => ¬c a) (fun a => E a.1) fun a => U a.1) : Runs e E U := by
  classical
  obtain ⟨s, hs, ifYes⟩ := yes.circuit
  obtain ⟨t, ht, ifNo⟩ := no.circuit
  let size a := if h : c a then s ⟨a, h⟩ else t ⟨a, h⟩
  obtain ⟨C, written, close⟩ := ifYes.mono (t := fun a => size a.1) fun a => by simp [size, a.2]
  obtain ⟨D, written', close'⟩ := ifNo.mono (t := fun a => size a.1) fun a => by simp [size, a.2]
  refine ⟨hc.branch yes.listed no.listed, fun a => if h : c a then yes.unitary ⟨a, h⟩ else no.unitary ⟨a, h⟩,
    size, .dite hc hs ht, fun a => if h : c a then C ⟨a, h⟩ else D ⟨a, h⟩, .dite hc written written', fun a => ?_⟩
  by_cases h : c a
  · simpa only [dite_eq_left h] using close ⟨a, h⟩
  · simpa only [dite_eq_right h] using close' ⟨a, h⟩

protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hU : Runs e E U) (hV : Runs e E V) :
    Runs e E fun a => if c a then U a else V a :=
  branch hc ((hU.pull Subtype.val ptree_sub).congr fun a => ite_eq_left a.2)
    ((hV.pull Subtype.val ptree_sub).congr fun a => ite_eq_right a.2)

end Runs

end TwoWeak.Programs
