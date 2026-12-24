import RigidMatrices.Claims.Blocks

/-!
# Reducing the number of claims

The matrices of many vanishing claims are laid out as the blocks of some banded matrices. The membership test, which
inspects fewer blocks than there are, shows that these are codewords. The norm test, which inspects very few, then shows
that they are zero. Each matrix needs a short claim as its promise, but short claims are cheap in bulk. So any list of
claims can be shortened, until fewer are left than one step takes.
-/

noncomputable section

namespace RigidMatrices.Claims

open RankCode

variable {K α : Type} [Field K] [Fintype K] {κ : Constants K}

/-- **One step.** A vanishing claim for each slot reduces to a short claim for each slot, and the claims of the
tests. -/
theorem costs_step {F : κ.grid.Slot → Quantity κ α} (h : ∀ i, Computed (F i)) :
    Costs (fun r => ∀ i, r.HasValue (F i r) 0) (Fintype.card κ.grid.Slot) κ.grid.inspected := by
  -- The promise is that each `F i` is a matrix of functions. Its values are zero exactly if `y i` is.
  let P (r : Run κ α) := ∀ i, ∃ y, r.HasValue (F i r) y
  choose y approximated value using fun i => (h i).exists_value (P := P) fun _ p => p i
  have blocks (e) := BlocksApproximated.layout (approximated · e) (κ.codeLevel_le .short)
  have members := ReducesUnder.all_lt (m := 2 ^ κ.grid.depth) fun t _ => (blocks 0 t).test_syndrome le_rfl
  have norm := BlocksApproximated.test_norm (blocks _)
  have tests : CostsUnder P (fun r => ∀ i, r.HasValue (F i r) 0) κ.grid.inspected := by
    refine (members.and norm).imp (fun r p zero => ?_) fun r p h i => (value i r p).2 (Code.layout_test h.1 h.2 i)
    simp only [fun i => (value i r p).1 (zero i), Grid.layout_zero]
    exact ⟨fun _ _ => r.code.noSyndrome_zero, r.code.norm_zero⟩
  simpa only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] using
    tests.keep (Reduces.all fun i => (h i).short) fun _ zero i => ⟨0, zero i⟩

/-- A step leaves fewer vanishing claims than it takes, and the batches of short claims are long enough to pay for its
promises. -/
structure Constants.Contracts (κ : Constants K) : Prop where
  step : κ.grid.inspected < Fintype.card κ.grid.Slot
  batch : κ.σ.merged + (Fintype.card κ.grid.Slot + 1) * (κ.σ.merged * κ.σ.steps) < κ.σ.batch

/-- A long list begins with a family on any given finite type. -/
theorem exists_family {β : Type*} (ι : Type) [Fintype ι] {l : List β} (long : Fintype.card ι ≤ l.length) :
    ∃ (f : ι → β) (rest : List β), l.length = Fintype.card ι + rest.length ∧
      ∀ p : β → Prop, (∀ x ∈ l, p x) ↔ (∀ i, p (f i)) ∧ ∀ x ∈ rest, p x := by
  have length := List.length_take_of_le long
  let e := Fintype.equivFinOfCardEq length.symm
  refine ⟨fun i => (l.take _).get (e i), l.drop (Fintype.card ι), by rw [List.length_drop]; omega, fun p => ?_⟩
  rw [e.forall_congr_right (q := fun i => p ((l.take _).get i)), ← List.forall_mem_iff_get, ← List.forall_mem_append,
    List.take_append_drop]

/-- **Any number of claims reduces to a fixed number.** We count a vanishing claim as more than all the promises of a
step. -/
theorem Reduces.bounded (contracts : κ.Contracts) {P Q : Run κ α → Prop} {s v : ℕ} (h : Reduces P Q s v) :
    Reduces P Q κ.σ.batch (Fintype.card κ.grid.Slot) := by
  obtain ⟨step, batch⟩ := contracts
  induction weight : s + (Fintype.card κ.grid.Slot + 1) * v using Nat.strong_induction_on generalizing P Q s v with
  | _ w ih =>
  obtain ⟨S, Z, C, hS, hZ, h⟩ := h
  refine Reduces.imp_of_small ?_ C (fun r => (h r).1) fun r => (h r).2
  have := Nat.mul_le_mul_left (Fintype.card κ.grid.Slot + 1) hZ
  by_cases manyShort : κ.σ.batch ≤ S.length
  · obtain ⟨F, rest, length, split⟩ := exists_family (Fin κ.σ.batch) (l := S) (by simpa)
    refine ih _ ?_ (((costs_batch fun l => (F l).2).and (Costs.lists rest Z)).of_iff fun r => ?_) rfl
    · rw [Fintype.card_fin] at length
      rw [mul_add]
      omega
    · rw [Run.Satisfies, split, and_assoc, Run.Satisfies]
  by_cases manyVanishing : Fintype.card κ.grid.Slot ≤ Z.length
  · obtain ⟨F, rest, length, split⟩ := exists_family κ.grid.Slot manyVanishing
    refine ih _ ?_ (((costs_step fun i => (F i).2).and (Costs.lists S rest)).of_iff fun r => ?_) rfl
    · have := Nat.mul_le_mul_left (Fintype.card κ.grid.Slot + 1)
        (show κ.grid.inspected + rest.length + 1 ≤ Z.length by omega)
      rw [Nat.mul_succ] at this
      omega
    · rw [Run.Satisfies, split, and_left_comm, Run.Satisfies]
  exact (Costs.lists S Z).mono (by omega) (by omega)

end RigidMatrices.Claims
