import ConstantDepthEncryption.SparseKeys.PlantedSum.Sensitivity
import Shared.Complexity.Boolean.GateSets

/-!
# A gate that is affected by half of the switches

This is Step 2 of Section 12.4, which follows Rossman. An input bit is affected by at most one switch. If we break each wide gate
into a chain of gates with two inputs, the number of switches can at most double from the inputs of a gate to the gate. So it
cannot get from 1 to `2 t - 1` without stopping between `t` and `2 t - 2`. A link of a chain is the AND of some inputs of an
original gate, so it still has constant depth.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

variable {V J : Type} [DecidableEq V] {F : (J → Bool) → Bool} {B : GateSet} {s m d : ℕ}

/-- The inputs of a gate are computed one level below the top of the circuit. -/
theorem gate_inputs_inSizeDepth {C : Circuit J Unit} (kinds : C.Over B) (depth : C.DepthAtMost (d + 1)) (j : Fin C.size) :
    MapInSizeDepth B (fun x a => C.wire x (C.arg j a)) C.size d := by
  classical
  obtain ⟨level, low, below⟩ := Circuit.depthAtMost_iff.1 depth
  let gates := univ.image fun j x => C.value x j
  have inputs : ∀ j a, InNetwork B ↑gates (level j) fun x => C.wire x (C.arg j a) := C.gate_induction fun j ih a => by
    cases source : C.arg j a with
    | input i => exact .input _ i
    | const b => exact .const _ b
    | gate i =>
      have eq : (fun x => C.wire x (.gate i)) = _ := funext fun x => C.value_eq x i
      rw [eq]
      exact (InNetwork.gate (kinds i) (ih a i source) (mem_image.2 ⟨i, mem_univ i, eq⟩)).mono subset_rfl (below j a i source)
  exact mapInSizeDepth_iff_network.2
    ⟨gates, card_image_le.trans (by simp), fun a => (inputs j a).mono subset_rfl (Nat.le_of_lt_succ (low j))⟩

/-- Link `k` of the chain for the gate `j` compares the first `k` inputs of the gate with the string `sign`. -/
def chainLink (C : Circuit J Unit) (j : Fin C.size) (sign : Fin (C.gate j).arity → Bool) (k : ℕ) (x : J → Bool) : Bool :=
  ∀ a : Fin (C.gate j).arity, a.val < k → C.wire x (C.arg j a) = sign a

theorem chainLink_succ (C : Circuit J Unit) (j : Fin C.size) (sign : Fin (C.gate j).arity → Bool) (a : Fin (C.gate j).arity)
    (x : J → Bool) : chainLink C j sign (a + 1) x = (chainLink C j sign a x && C.wire x (C.arg j a) == sign a) := by
  rw [Bool.eq_iff_iff]
  simp only [chainLink, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, or_imp, forall_and, forall_eq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]

theorem chainLink_inSizeDepth {C : Circuit J Unit} (kinds : C.Over .andOr) (depth : C.DepthAtMost (d + 1)) (j : Fin C.size)
    (sign : Fin (C.gate j).arity → Bool) (k : ℕ) : InSizeDepth .andOr (chainLink C j sign k) (C.size + 1) (d + 1) :=
  ((inSizeDepth_forall (fun a : {a : Fin _ // a.val < k} => sign a) false).comp
    ((gate_inputs_inSizeDepth kinds depth j).reindex Subtype.val)).congr fun x => by simp [chainLink]

/-- **The middle gate.** A circuit has a short list of links, each of constant depth, with the following property. Let its input
`x` depend on `2 t - 1` switches, with each bit affected by at most one. If all the switches affect the output, then some link is
fully sensitive on at least `t` switches but not on all. -/
theorem exists_middle_gate (V : Type) [DecidableEq V] (hF : InSizeDepth (.fanIn .andOr m) F s d) :
    ∃ links : Finset ((J → Bool) → Bool), #links ≤ s * m ∧ (∀ link ∈ links, InSizeDepth .andOr link (s + 1) d) ∧
      ∀ (t : ℕ) (W : Finset V) (x : Finset V → J → Bool), 2 ≤ t → #W = 2 * t - 1 → (∀ i, #(sensitiveSet W (x · i)) ≤ 1) →
        FullySensitive (fun T => F (x T)) W → ∃ link ∈ links, ∃ S ⊂ W, t ≤ #S ∧ FullySensitive (fun T => link (x T)) S := by
  classical
  obtain ⟨C, kinds, size, depth, eval⟩ := hF
  choose sign negated gate_eq using fun j => GateSet.andOr_iff.1 (kinds j).1
  refine ⟨univ.image fun p : Fin C.size × Fin m => chainLink C p.1 (sign p.1) (p.2 + 1), ?_, forall_mem_image.2 fun p _ => ?_, ?_⟩
  · exact card_image_le.trans (by simpa using Nat.mul_le_mul_right m size)
  · obtain _ | d := d
    · exact (depth.choose p.1).elim0
    · exact (chainLink_inSizeDepth (fun j => (kinds j).1) depth _ _ _).mono (by omega) le_rfl
  intro t W x two switches inputs output
  by_contra! noMiddle
  let count (g : (J → Bool) → Bool) : ℕ := #(sensitiveSet W fun T => g (x T))
  -- If no link stops in between, then no chain ever reaches `t`.
  have chain (j : Fin C.size) (low : ∀ a, count (C.wire · (C.arg j a)) < t) (k : ℕ) (le : k ≤ (C.gate j).arity) :
      count (chainLink C j (sign j) k) < t := by
    induction k with
    | zero => simp [count, chainLink]; omega
    | succ k ih =>
      let a : Fin (C.gate j).arity := ⟨k, le⟩
      have double : count (chainLink C j (sign j) (a + 1)) ≤ count (chainLink C j (sign j) k) + count (C.wire · (C.arg j a)) := by
        simpa only [count, chainLink_succ] using card_sensitiveSet_gate_le (fun u v => u && v == sign j a) _ _
      have notAll : count (chainLink C j (sign j) (k + 1)) < #W :=
        double.trans_lt (by have := ih (by omega); have := low a; omega)
      exact not_le.1 fun many => noMiddle _ (mem_image_of_mem _ (mem_univ (j, ⟨k, le.trans (kinds j).2⟩))) _
        (sensitiveSet_subset.ssubset_of_ne fun eq => notAll.ne (congrArg card eq)) many fullySensitive_sensitiveSet
  -- Then no wire of the circuit reaches `t`, not even the output.
  have wires : ∀ wire, count (C.wire · wire) < t :=
    depth.induction (P := fun _ wire => count (C.wire · wire) < t) (fun _ i => (inputs i).trans_lt two)
      (fun _ b => by simp [count]; omega) fun _ j low => by
        refine lt_of_le_of_lt ?_ (chain j low _ le_rfl)
        have eq (y : J → Bool) : C.wire y (.gate j) = (negated j ^^ chainLink C j (sign j) (C.gate j).arity y) :=
          (C.value_eq y j).trans ((gate_eq j _).trans (by simp only [chainLink, Fin.is_lt, forall_const]))
        simpa only [count, eq, sensitiveSet_const, card_empty, zero_add] using
          card_sensitiveSet_gate_le (W := W) xor (fun _ => negated j) fun T => chainLink C j (sign j) (C.gate j).arity (x T)
  have top : F = (C.wire · (C.out ())) := funext fun y => by rw [← C.eval_eq, eval]
  have all : count F = #W := congrArg card output.sensitiveSet_eq
  have := top ▸ wires (C.out ())
  omega

/-- An AND gains nothing by reading a literal twice. So the fan-in may be taken to be at most the number of literals. -/
theorem inSizeDepth_fanIn [Fintype J] (hF : InSizeDepth .andOr F s d) (literals : 2 * (Fintype.card J + 2 + s) ≤ m) :
    InSizeDepth (.fanIn .andOr m) F s d := by
  classical
  obtain ⟨C, kinds, size, depth, eval⟩ := hF
  have gates (j : Fin C.size) :
      InSizeDepth (.fanIn .andOr m) (fun y : Source J C.size → Bool => (C.gate j).fn fun a => y (C.arg j a)) 1 1 := by
    obtain ⟨sign, negated, gate_eq⟩ := GateSet.andOr_iff.1 (kinds j)
    let read := univ.image fun a => (C.arg j a, sign a)
    let g : Gate := ⟨#read, fun y => negated ^^ decide (∀ a, y a = (read.equivFin.symm a).1.2)⟩
    have narrow : #read ≤ m := (card_le_univ read).trans (by rw [Fintype.card_prod, Source.card, Fintype.card_bool]; omega)
    refine ((InSizeDepth.gate (B := .fanIn .andOr m) (g := g) ⟨GateSet.andOr_iff.2 ⟨_, _, fun _ => rfl⟩, narrow⟩).rename
      fun a => (read.equivFin.symm a).1.1).congr fun y => (gate_eq _).trans (congrArg _ (decide_eq_decide.2 ?_))
    refine Iff.trans ?_ (read.equivFin.symm.surjective.forall (p := fun literal => y literal.1.1 = literal.1.2))
    simp only [Subtype.forall, read, forall_mem_image, mem_univ, forall_const]
  exact (eval ▸ C.replace_gates depth gates : MapInSizeDepth _ _ _ _).mono (by omega) (by omega)

end ConstantDepthEncryption
