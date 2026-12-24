import EitherKEM.Programs.ReversibleGates
/-!
# Answering and checking queries in superposition

The solver keeps its own qubits beside those of the attacker, and returns them to zero after each use. An adder then
answers a query. It also measures a function of a query: add the function to two spare qubits, measure these, and add it
again.
-/
noncomputable section
namespace EitherKEM.Reversible
open Classical Sum Function ShannonKEM.KEM Shared.Quantum
open ShannonKEM (Bits)
variable {I : QuantumInterface} {W Q X A B C Spare : Type} {m n k : ℕ}

/-- The state `ψ`, beside qubits `X` that are zero. -/
abbrev padded (X : Type) (ψ : Ket (Bits Q)) : Ket (Bits (Q ⊕ X)) := beside .inl (blank .inl) ψ

theorem padded_clean (ψ : Ket (Bits Q)) {z : Bits (Q ⊕ X)} (clean : z ∘ inr = 0) : padded X ψ z = ψ (z ∘ inl) := by
  refine (congrArg (_ * ·) (ite_eq_left ?_)).trans (mul_one _)
  rintro (q | x) other
  exacts [(other q rfl).elim, congrFun clean x]

theorem padded_dirty (ψ : Ket (Bits Q)) {z : Bits (Q ⊕ X)} (dirty : z ∘ inr ≠ 0) : padded X ψ z = 0 :=
  (congrArg (_ * ·) (ite_eq_right fun clean => dirty (funext fun x => clean (inr x) fun _ => inl_ne_inr))).trans (mul_zero _)

/-- The part of a state in which the function `v` has the value `o`. -/
def part (v : Bits Q → Bits (Fin k)) (o : Bits (Fin k)) (ψ : Ket (Bits Q)) : Ket (Bits Q) :=
  fun z => if v z = o then ψ z else 0

variable [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

/-- An adder answers a layer of queries, one after another. -/
theorem Adds.exists_layer {δ : I.Oracles → Bits C → Bits (A ⊕ Spare) → Bits B} (adds : Adds δ m) (c : C → W)
    (spare : Spare ↪ X) (registers : Fin n × (A ⊕ B) ↪ Q) :
    ∃ l : List (Instruction I W (Q ⊕ X)), work l ≤ m * n ∧ ∀ O f rest s ψ, mean O f (l ++ rest) s (padded X ψ) =
      mean O f rest s (padded X (applyQueries (fun x => δ O (s.wires ∘ c) (x ⧺ 0)) registers ψ)) := by
  let one (j : Fin n) : A ⊕ Spare ↪ Fin n × A ⊕ Spare := .sumMap (.sectR j A) (.refl _)
  have all : Adds (fun O c x (p : Fin n × B) => δ O c (x ∘ one p.1) p.2) _ :=
    .pieces (.refl _) fun j => adds.restrict (one j)
  let inputs : Fin n × A ↪ Q := ((Embedding.refl _).prodMap .inl).trans registers
  let outputs : Fin n × B ↪ Q := ((Embedding.refl _).prodMap .inr).trans registers
  obtain ⟨l, cheap, permutes⟩ := all c (inputs.sumMap spare) (outputs.trans .inl) (by
    rintro (i | i) j same
    exacts [inl_ne_inr (congrArg Prod.snd (registers.injective (inl.inj same))), inr_ne_inl same])
  refine ⟨l, by simpa using cheap, fun O f rest s ψ => (permutes ..).trans (congrArg _ (funext fun z => ?_))⟩
  have kept (v) : addAt (outputs.trans .inl) v z ∘ inr = z ∘ inr := addAt_comp (fun _ _ => inr_ne_inl) v z
  by_cases clean : z ∘ inr = 0
  swap
  · exact (padded_dirty ψ (by rwa [kept])).trans (padded_dirty _ clean).symm
  refine (padded_clean ψ (by rwa [kept])).trans (Eq.trans ?_ (padded_clean _ clean).symm)
  rw [applyQueries_apply, answered_eq]
  refine congrArg (fun v => ψ (z ∘ inl + v)) ?_
  refine (extend_comp_embedding .inl outputs _ 0).trans (congrArg (extend outputs · 0) (funext fun p => ?_))
  exact congrArg (δ O _ · p.2) (funext fun | inl _ => rfl | inr i => congrFun clean (spare i))

/-- An adder measures a function of some qubits. -/
theorem Adds.exists_measurement {δ : I.Oracles → Bits C → Bits (A ⊕ Spare) → Bits (Fin k)} (adds : Adds δ m) (c : C → W)
    (spare : Fin k ⊕ Spare ↪ X) (outcomes : Fin k → W) (unread : ∀ i j, outcomes j ≠ c i) (input : A ↪ Q) :
    ∃ l : List (Instruction I W (Q ⊕ X)), work l ≤ 2 * (m + k) ∧ ∀ O f rest s ψ, mean O f (l ++ rest) s (padded X ψ) =
      ∑ o, mean O f rest (s.write outcomes o) (padded X (part (fun z => δ O (s.wires ∘ c) (z ∘ input ⧺ 0)) o ψ)) := by
  let a : A ⊕ Spare ↪ Q ⊕ X := input.sumMap (Embedding.inr.trans spare)
  let b : Fin k ↪ Q ⊕ X := (Embedding.inl.trans spare).trans .inr
  have apart : ∀ i j, a i ≠ b j
    | inl _, _, same => inl_ne_inr same
    | inr _, _, same => inr_ne_inl (spare.injective (inr.inj same))
  obtain ⟨l, cheap, permutes⟩ := adds c a b apart
  refine ⟨l ++ .measure k b outcomes :: l, ?_, fun O f rest s ψ => ?_⟩
  · simp only [work_append, work_cons, Instruction.classicalCost, Instruction.gateCount]
    omega
  rw [List.append_assoc, permutes, List.cons_append, mean_measure]
  refine Finset.sum_congr rfl fun o _ => (permutes ..).trans (congrArg _ (funext fun z => ?_))
  have controls : (s.write outcomes o).wires ∘ c = s.wires ∘ c := funext fun i => extend_outside _ _ (unread i)
  simp only [comp_apply, controls, collapse, addAt_comp apart, addAt_twice]
  by_cases clean : z ∘ inr = 0
  swap
  · simp only [padded_dirty _ clean, ite_self]
  have reads : z ∘ a = (z ∘ inl) ∘ input ⧺ 0 := funext fun | inl _ => rfl | inr _ => congrFun clean _
  have holds (v) : addAt b v z ∘ b = v := funext fun j =>
    (addAt_self b.injective v z j).trans ((congrArg (· + v j) (congrFun clean _)).trans (zero_add _))
  simp only [padded_clean _ clean, holds, reads, part]

end EitherKEM.Reversible
