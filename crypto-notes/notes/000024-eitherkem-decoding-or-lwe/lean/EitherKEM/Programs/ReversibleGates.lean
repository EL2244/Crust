import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Quantum.Programs.Embedding
/-!
# Adding a function of some qubits to others

All the quantum work of the LWE solver, apart from the attacker's own, has this form: it maps the basis state `|x, y⟩`
to `|x, y + δ x⟩`. This file has the two basic cases, gates and queries, and the rule that computes an intermediate
value, uses it and erases it again. The depth is not limited, so the gates are issued one at a time.
-/
noncomputable section
namespace EitherKEM.Reversible
open Classical Sum Function ShannonKEM.KEM Shared.Quantum
open ShannonKEM (Bit Bits)
variable {I : QuantumInterface} {W Q A B C M N : Type} {m n k : ℕ}

/-- The classical steps and the quantum gates together. -/
def work (l : List (Instruction I W Q)) : ℕ := (l.map fun i => i.classicalCost + i.gateCount).sum

@[simp] theorem work_nil : work ([] : List (Instruction I W Q)) = 0 := rfl

@[simp] theorem work_cons (i : Instruction I W Q) (l) : work (i :: l) = i.classicalCost + i.gateCount + work l := rfl

@[simp] theorem work_append (l l' : List (Instruction I W Q)) : work (l ++ l') = work l + work l' := by
  simp [work]

theorem work_eq (l : List (Instruction I W Q)) :
    work l = (l.map Instruction.classicalCost).sum + (l.map Instruction.gateCount).sum := List.sum_map_add

/-! ## Registers -/

/-- The basis state `z`, with `v` added to the qubits `b`. -/
def addAt (b : B → Q) (v : Bits B) (z : Bits Q) : Bits Q := z + extend b v 0

theorem addAt_self {b : B → Q} (distinct : Injective b) (v : Bits B) (z : Bits Q) (j : B) :
    addAt b v z (b j) = z (b j) + v j := congrArg (z (b j) + ·) (distinct.extend_apply v 0 j)

theorem addAt_other {b : B → Q} (v : Bits B) (z : Bits Q) {q : Q} (other : ∀ j, q ≠ b j) : addAt b v z q = z q :=
  (congrArg (z q + ·) (extend_outside v 0 fun j => (other j).symm)).trans (add_zero _)

theorem addAt_comp {a : A → Q} {b : B → Q} (apart : ∀ i j, a i ≠ b j) (v : Bits B) (z : Bits Q) :
    addAt b v z ∘ a = z ∘ a := funext fun i => addAt_other v z (apart i)

/-- Adding a value twice erases it, whatever is added in between. -/
theorem addAt_erase (a : A → Q) (b : B → Q) (u v z) : addAt a u (addAt b v (addAt a u z)) = addAt b v z := by
  rw [addAt, addAt, addAt, add_right_comm z, add_assoc, ZModModule.add_self, add_zero]
  rfl

theorem addAt_twice (b : B → Q) (v z) : addAt b v (addAt b v z) = z := by
  rw [addAt, addAt, add_assoc, ZModModule.add_self, add_zero]

/-- A basis state is determined by its bits inside and outside a register. -/
theorem eq_addAt {b : B → Q} (distinct : Injective b) {v : Bits B} {y z : Bits Q}
    (inside : ∀ j, y (b j) = z (b j) + v j) (outside : ∀ q, (∀ j, q ≠ b j) → y q = z q) : y = addAt b v z := by
  funext q
  by_cases used : ∃ j, q = b j
  · obtain ⟨j, rfl⟩ := used
    rw [inside, addAt_self distinct]
  · rw [outside q (not_exists.1 used), addAt_other _ _ (not_exists.1 used)]

/-- A layer of queries adds the answers to their registers. -/
theorem answered_eq (H : Bits A → Bits B) (registers : M × (A ⊕ B) ↪ Q) (z : Bits Q) :
    answered H registers z =
      addAt (fun p : M × B => registers (p.1, inr p.2)) (fun p => H (queryInput registers z p.1) p.2) z := by
  refine eq_addAt (fun p p' same => by simpa [Prod.ext_iff] using same)
    (fun p => addAt_self registers.injective _ z (p.1, inr p.2)) fun q other => ?_
  by_cases used : ∃ p, q = registers p
  · obtain ⟨⟨m, i | j⟩, rfl⟩ := used
    exacts [(addAt_self registers.injective _ z (m, inl i)).trans (add_zero _), (other (m, j) rfl).elim]
  · exact addAt_other _ z (not_exists.1 used)

/-- One gate adds any function of two qubits to a third. -/
theorem exists_gate [DecidableEq Q] (few : k ≤ 2) (reads : Fin k → Q) (target : Q) (apart : ∀ j, reads j ≠ target)
    (op : Bits (Fin k) → Bit) : ∃ g : Gate Q, ∀ ψ z, g.apply ψ z = ψ (update z target (z target + op (z ∘ reads))) := by
  obtain ⟨n, small, e, t, r, rfl, rfl⟩ : ∃ n ≤ 3, ∃ (e : Fin n ↪ Q) (t : Fin n) (r : Fin k → Fin n),
      e t = target ∧ e ∘ r = reads := by
    let T := insert target (Finset.univ.image reads)
    have image := Finset.card_image_le (s := Finset.univ) (f := reads)
    rw [Finset.card_univ, Fintype.card_fin] at image
    exact ⟨T.card, (Finset.card_insert_le ..).trans (by omega), T.equivFin.symm.toEmbedding.trans (.subtype _),
      T.equivFin ⟨target, by simp [T]⟩, fun j => T.equivFin ⟨reads j, by simp [T]⟩,
      congrArg Subtype.val (T.equivFin.symm_apply_apply _),
      funext fun _ => congrArg Subtype.val (T.equivFin.symm_apply_apply _)⟩
  let p (x : Bits (Fin n)) := update x t (x t + op (x ∘ r))
  have twice : Involutive p := fun x => by
    have unread : p x ∘ r = x ∘ r := funext fun j => update_of_ne (fun same => apart j (congrArg e same)) ..
    show update (p x) t (p x t + op (p x ∘ r)) = x
    rw [unread]
    simp only [p, update_self, update_idem, CharTwo.add_cancel_right, update_eq_self]
  refine ⟨⟨n, small, e, basisMap p, isIsometry_basisMap twice.injective⟩, fun ψ z => ?_⟩
  refine (Finset.sum_eq_single (p (z ∘ e)) (fun x _ other => ?_) (by simp)).trans ?_
  · exact (congrArg (· * _) (ite_eq_right fun same : z ∘ e = p x => other (by rw [same, twice]))).trans (zero_mul _)
  refine ((congrArg (· * _) (ite_eq_left (twice (z ∘ e)).symm)).trans (one_mul _)).trans (congrArg ψ (funext fun q => ?_))
  by_cases inside : ∃ j, e j = q
  · obtain ⟨j, rfl⟩ := inside
    refine (e.injective.extend_apply _ _ j).trans ?_
    simp only [p, update_apply, e.injective.eq_iff]
    rfl
  · exact (extend_apply' _ _ _ inside).trans (update_of_ne (fun same => inside ⟨t, same.symm⟩) ..).symm

/-! ## Instructions that permute the basis -/

section
variable [Fintype Q] [DecidableEq Q]

/-- With work `n`, some instructions replace each state `ψ` by `ψ ∘ π`, where `π` depends on the oracles and the
wires. -/
def Permutes (π : I.Oracles → Bits W → Bits Q → Bits Q) (n : ℕ) : Prop :=
  ∃ l : List (Instruction I W Q), work l ≤ n ∧
    ∀ O f rest s ψ, mean O f (l ++ rest) s ψ = mean O f rest s (ψ ∘ π O s.wires)

variable {π π' : I.Oracles → Bits W → Bits Q → Bits Q}

theorem Permutes.id : Permutes (I := I) (fun _ (_ : Bits W) (z : Bits Q) => z) 0 := ⟨[], le_rfl, fun _ _ _ _ _ => rfl⟩

theorem Permutes.congr (h : Permutes π m) (le : m ≤ n) (same : ∀ O c z, π O c z = π' O c z) : Permutes π' n := by
  obtain rfl : π = π' := by funext O c z; exact same ..
  exact h.imp fun _ => And.imp_left (·.trans le)

theorem Permutes.comp (h : Permutes π m) (h' : Permutes π' n) : Permutes (fun O c z => π O c (π' O c z)) (m + n) := by
  obtain ⟨l, cheap, first⟩ := h
  obtain ⟨l', cheap', second⟩ := h'
  exact ⟨l ++ l', by rw [work_append]; omega, fun O f rest s ψ => by rw [List.append_assoc, first, second]; rfl⟩

end

/-! ## Adders -/

/-- Wherever the wires `C` and the qubits `A` and `B` lie, work `n` adds the function `δ` of the first two to the
third. -/
def Adds (δ : I.Oracles → Bits C → Bits A → Bits B) (n : ℕ) : Prop :=
  ∀ ⦃W Q : Type⦄ [Fintype Q] [DecidableEq Q] (c : C → W) (a : A ↪ Q) (b : B ↪ Q), (∀ i j, a i ≠ b j) →
    Permutes (fun O wires z => addAt b (δ O (wires ∘ c) (z ∘ a)) z) n

theorem Adds.mono {δ : I.Oracles → Bits C → Bits A → Bits B} (h : Adds δ m) (le : m ≤ n) : Adds δ n :=
  fun _ _ _ _ c a b apart => (h c a b apart).congr le fun _ _ _ => rfl

/-- An adder may ignore some qubits. -/
theorem Adds.restrict {δ : I.Oracles → Bits C → Bits A → Bits B} (h : Adds δ n) (e : A ↪ M) :
    Adds (fun O c (x : Bits M) => δ O c (x ∘ e)) n := fun _ _ _ _ c a b apart => h c (e.trans a) b fun _ => apart _

/-- The pieces of a string are added one after another. -/
theorem Adds.pieces [Fintype M] {δ : I.Oracles → Bits C → Bits A → Bits B} (e : M × N ≃ B)
    (h : ∀ j, Adds (fun O c x i => δ O c x (e (j, i))) n) : Adds δ (n * Fintype.card M) := by
  intro W Q _ _ c a b apart
  have some (t : Finset M) : Permutes
      (fun O wires z => addAt b (fun p => if (e.symm p).1 ∈ t then δ O (wires ∘ c) (z ∘ a) p else 0) z)
      (n * t.card) := by
    induction t using Finset.induction_on with
    | empty => exact Permutes.id.congr le_rfl fun _ _ z => eq_addAt b.injective (by simp) fun _ _ => rfl
    | insert j t new ih =>
      let piece : N ↪ Q := (Embedding.sectR j N).trans (e.toEmbedding.trans b)
      refine ((h j c a piece fun _ _ => apart _ _).comp ih).congr
        (by rw [Finset.card_insert_of_notMem new, Nat.mul_succ, Nat.add_comm]) fun O wires z => ?_
      rw [addAt_comp apart]
      refine eq_addAt b.injective (e.surjective.forall.2 fun ⟨j', i⟩ => ?_) fun q other =>
        (addAt_other _ _ fun _ => other _).trans (addAt_other _ _ other)
      by_cases same : j' = j
      · subst same
        exact (addAt_self (b := fun i => b (e (j', i))) piece.injective _ _ i).trans
          (by simp [addAt_self b.injective, new])
      · exact (addAt_other _ _ fun _ h => same (Prod.mk.inj (e.injective (b.injective h))).1).trans
          (by simp [addAt_self b.injective, same])
  exact (some .univ).congr le_rfl fun _ _ _ => by simp only [Finset.mem_univ, ite_true]

/-- Each bit is a function of two qubits, and is added only if its control wire holds 1. -/
theorem adds_gates [Fintype B] (few : k ≤ 2) (control : B → Option C) (reads : B → Fin k → A)
    (op : B → Bits (Fin k) → Bit) :
    Adds (I := I) (fun _ c x j => if ∀ w ∈ control j, c w = 1 then op j (x ∘ reads j) else 0) (3 * Fintype.card B) := by
  refine .pieces (Equiv.prodPUnit B) fun j W Q _ _ c a b apart => ?_
  obtain ⟨g, applies⟩ := exists_gate few (a ∘ reads j) (b ()) (fun _ => apart _ _) (op j)
  refine ⟨[.gates [((control j).toList.map c, g)] (by simp)], ?_, fun O f rest s ψ => congrArg (mean O f rest s) ?_⟩
  · simp only [work_cons, work_nil, Instruction.classicalCost, Instruction.gateCount]
    cases control j <;> simp
  have controls : (∀ w ∈ (control j).toList.map c, s.wires w = 1) ↔ ∀ w ∈ control j, s.wires (c w) = 1 := by
    cases control j <;> simp
  funext z
  by_cases lit : ∀ w ∈ control j, s.wires (c w) = 1
  · refine (congrFun (ite_eq_left (controls.2 lit)) z).trans ((applies ψ z).trans (congrArg ψ ?_))
    exact eq_addAt b.injective (fun _ => (update_self ..).trans (congrArg (_ + ·) (ite_eq_left lit).symm))
      fun q other => update_of_ne (other ()) ..
  · refine (congrFun (ite_eq_right (mt controls.1 lit)) z).trans (congrArg ψ ?_)
    exact eq_addAt b.injective (fun _ => ((congrArg (_ + ·) (ite_eq_right lit)).trans (add_zero _)).symm) fun _ _ => rfl

/-- A query in superposition. -/
theorem adds_query : Adds (I := I) (fun O (_ : Bits C) => O I.hash) (1 + I.cost I.hash) := by
  intro W Q _ _ c a b apart
  let registers : Fin 1 × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q :=
    ⟨fun p => (a ⧺ b) p.2, fun _ _ same => Prod.ext (Subsingleton.elim ..) (a.injective.sumElim b.injective apart same)⟩
  refine ⟨[.queries 1 registers], by simp [Instruction.classicalCost, Instruction.gateCount],
    fun O f rest s ψ => congrArg (mean O f rest s) (funext fun z => congrArg ψ ?_)⟩
  refine (answered_eq (O I.hash) registers z).trans (eq_addAt b.injective (fun j => ?_) fun q other => ?_)
  · exact addAt_self (b := fun p : Fin 1 × _ => b p.2)
      (fun _ _ same => Prod.ext (Subsingleton.elim ..) (b.injective same))
      _ z (0, j)
  · exact addAt_other _ z fun p => other p.2

/-- **Compute, use, erase.** The first adder writes on the spare qubits `M`, the second reads them, and the first runs
again. -/
theorem Adds.around {δ : I.Oracles → Bits C → Bits A → Bits M} {δ' : I.Oracles → Bits C → Bits ((A ⊕ M) ⊕ N) → Bits B}
    (first : Adds δ m) (second : Adds δ' n) :
    Adds (fun O c (x : Bits (A ⊕ M ⊕ N)) => δ' O c ((x ∘ inl ⧺ (x ∘ inr ∘ inl + δ O c (x ∘ inl))) ⧺ x ∘ inr ∘ inr))
      (n + 2 * m) := by
  intro W Q _ _ c a b apart
  let input : A ↪ Q := Embedding.inl.trans a
  let spare : M ↪ Q := (Embedding.inl.trans Embedding.inr).trans a
  have distinct (i j) : input i ≠ spare j := fun same => inl_ne_inr (a.injective same)
  have compute := first c input spare distinct
  have use := second c ((Equiv.sumAssoc A M N).toEmbedding.trans a) b fun _ => apart _
  refine (compute.comp (use.comp compute)).congr (by omega) fun O wires z => ?_
  rw [addAt_comp (a := input) fun _ => apart _, addAt_comp distinct, addAt_erase]
  refine congrArg (fun x => addAt b (δ' O _ x) z) (funext ?_)
  rintro ((i | j) | k)
  · exact addAt_other _ _ (distinct i)
  · exact addAt_self spare.injective _ z j
  · exact addAt_other (q := a (inr (inr k))) _ _ fun _ same => inr_ne_inl (inr.inj (a.injective same))

end EitherKEM.Reversible
