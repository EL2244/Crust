import RigidMatrices.SparseProgram.Computes

/-!
# Writing a program down

For the verifier, the inputs and the results of a program are numbered, and each is given a level that exceeds the
levels of its two operands.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset

variable {V : Type}

/-- A small set is listed, with a default value in the places left over. -/
theorem exists_enumeration (S : Finset V) (default : V) {k : ℕ} (card : #S < k) :
    ∃ f : Fin k → V, ∀ x, (∃ i, f i = x) ↔ x = default ∨ x ∈ S := by
  refine ⟨fun i => S.toList[i.val]?.getD default, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    cases h : S.toList[i.val]? with
    | none => simp [h]
    | some x => exact .inr (by simpa [h] using List.mem_of_getElem? h)
  · rintro (rfl | mem)
    · exact ⟨⟨#S, card⟩, by simp⟩
    · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (mem_toList.2 mem)
      exact ⟨⟨i, by rw [length_toList] at lt; omega⟩, by simp [List.getElem?_eq_getElem lt]⟩

/-- A value that is neither zero nor an input is the result of an instruction. -/
theorem Reaches.last_step [AddCommMonoid V] {ops : Set (V → V)} {A S : Set V} {t : ℕ} {x : V} (h : Reaches ops A S t x)
    (new : ¬ (x = 0 ∨ x ∈ A)) :
    x ∈ S ∧ ∃ t' < t, ∃ f ∈ ops, ∃ y z, Reaches ops A S t' y ∧ Reaches ops A S t' z ∧ x = f y + z := by
  cases h with
  | zero => exact absurd (.inl rfl) new
  | input mem => exact absurd (.inr mem) new
  | step op hy hz mem => exact ⟨mem, _, Nat.lt_succ_self _, _, op, _, _, hy, hz, rfl⟩

/-- A program can be written with any larger numbers of inputs and steps. -/
theorem Computes.exists_listing [AddCommMonoid V] {ops : Set (V → V)} {U outputs : Set V} {inputs : Finset V}
    {few steps size depth : ℕ} (h : Computes ops U inputs outputs size depth) (identity : id ∈ ops) (zero : 0 ∈ U)
    (allowed : ∀ x ∈ inputs, x ∈ U) (card : #inputs < few) (short : size < steps) :
    ∃ (value : Fin few ⊕ Fin steps → V) (level : Fin few ⊕ Fin steps → Fin (depth + 2)),
      (∀ a, value a ∈ U) ∧ (∀ x ∈ outputs, ∃ a, value a = x) ∧ ∀ i, ∃ a b, level a < level (.inr i) ∧
        level b < level (.inr i) ∧ ∃ f ∈ ops, value (.inr i) = f (value a) + value b := by
  classical
  obtain ⟨S, small, allowedS, reaches⟩ := h
  obtain ⟨input, inputs_iff⟩ := exists_enumeration inputs 0 card
  obtain ⟨result, results_iff⟩ := exists_enumeration {x ∈ S | Reaches ops inputs S depth x} 0
    (((card_filter_le ..).trans small).trans_lt short)
  have reached (i) : Reaches ops inputs S depth (result i) :=
    ((results_iff _).1 ⟨i, rfl⟩).elim (fun h => by rw [h]; exact .zero) fun h => (mem_filter.1 h).2
  -- The level of a result is one more than the least depth at which it is reached.
  have least (i) : ∃ t, Reaches ops inputs S t (result i) ∧ ∀ t', Reaches ops inputs S t' (result i) → t ≤ t' :=
    have some : ∃ t, Reaches ops inputs S t (result i) := ⟨_, reached i⟩
    ⟨Nat.find some, Nat.find_spec some, fun _ => Nat.find_min' some⟩
  choose time at_time earliest using least
  let level : Fin few ⊕ Fin steps → Fin (depth + 2) :=
    Sum.elim (fun _ => 0) fun i => ⟨time i + 1, by have := earliest i _ (reached i); omega⟩
  have given {x} (h : x = 0 ∨ x ∈ inputs) : ∃ a, Sum.elim input result a = x ∧ (level a).val = 0 :=
    let ⟨i, hi⟩ := (inputs_iff x).2 h
    ⟨.inl i, hi, rfl⟩
  have listed {t x} (h : Reaches ops inputs S t x) (le : t ≤ depth) :
      ∃ a, Sum.elim input result a = x ∧ (level a).val ≤ t + 1 := by
    by_cases old : x = 0 ∨ x ∈ inputs
    · exact (given old).imp fun _ h => ⟨h.1, by omega⟩
    have mem : x ∈ S := (h.last_step old).1
    obtain ⟨i, rfl⟩ := (results_iff x).2 (.inr (mem_filter.2 ⟨mem, h.mono subset_rfl subset_rfl subset_rfl le⟩))
    exact ⟨.inr i, rfl, Nat.succ_le_succ (earliest i t h)⟩
  refine ⟨Sum.elim input result, level, ?_, fun x hx => (listed (reaches x hx) le_rfl).imp fun _ h => h.1, fun i => ?_⟩
  · rintro (i | i)
    · exact ((inputs_iff _).1 ⟨i, rfl⟩).elim (fun h => by rwa [Sum.elim_inl, h]) (allowed _)
    · exact ((results_iff _).1 ⟨i, rfl⟩).elim (fun h => by rwa [Sum.elim_inr, h]) fun h => allowedS _ (mem_filter.1 h).1
  -- A step that only repeats an input adds zero to it.
  have operands {t x} (h : Reaches ops inputs S t x) (le : t ≤ depth) : ∃ a b, (level a).val < t + 1 ∧
      (level b).val < t + 1 ∧ ∃ f ∈ ops, x = f (Sum.elim input result a) + Sum.elim input result b := by
    by_cases old : x = 0 ∨ x ∈ inputs
    · obtain ⟨a, ha, _⟩ := given old
      obtain ⟨b, hb, _⟩ := given (.inl rfl)
      exact ⟨a, b, by omega, by omega, id, identity, by rw [ha, hb, add_zero, id]⟩
    obtain ⟨-, t', earlier, f, op, y, z, hy, hz, rfl⟩ := h.last_step old
    obtain ⟨a, ha, _⟩ := listed hy (by omega)
    obtain ⟨b, hb, _⟩ := listed hz (by omega)
    exact ⟨a, b, by omega, by omega, f, op, by rw [ha, hb]⟩
  exact operands (at_time i) (earliest i _ (reached i))

end RigidMatrices.SparseProgram
