import UniqueSink.Construction.Runs

/-!
# One phase

A phase writes its string one block at a time. It is *passed* at the first light block, and the run goes on with the
coordinates that are left. If it is *failed*, with every block heavy, the run goes on with the decoy (steps R3 and R4).

This file describes the run in both cases, counts the persistent coordinates that each case yields (the two cases of
Lemma 5.3), and shows that a decoy which spares enough witnesses hides the phase completely (Lemma 5.4).
-/

namespace UniqueSink
open Finset

/-- A string and an ordered partition. The blocks are counted down: `rest j` is the union of the last `j` of them. -/
structure Phase (n : ℕ) where
  string : Vertex n
  rest : ℕ → Finset (Fin n)
  rest_zero : rest 0 = ∅
  rest_mono : Monotone rest

namespace Phase
variable {n h j k f : ℕ} (φ : Phase n) {v : Vertex n} {i : Fin n} {pass : ℕ → Script n} {decoy : Script n}
  {sets : List (Block n)} {τ : Trace n} {W : Finset (Fin n)}

/-- The block that has `j` more after it. -/
def block (j : ℕ) : Block n := ⟨φ.rest (j + 1) \ φ.rest j, φ.string⟩

/-- Write and test `k` blocks. If one is light and `j` are left, go on with `pass j`. If none is light, go on with `decoy`. -/
def script (pass : ℕ → Script n) (decoy : Script n) : (k : ℕ) → Script n
  | 0 => decoy
  | j + 1 => .block (φ.block j) fun heavy => if heavy then script pass decoy j else pass j

theorem mem_block : i ∈ (φ.block j).coords ↔ i ∈ φ.rest (j + 1) ∧ i ∉ φ.rest j := mem_sdiff

theorem rest_succ (j : ℕ) : φ.rest j ⊆ φ.rest (j + 1) := φ.rest_mono j.le_succ

theorem script_congr {pass' : ℕ → Script n} (same : ∀ j < k, pass j = pass' j) :
    φ.script pass decoy k = φ.script pass' decoy k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [script, script, ih fun j hj => same j (by omega), same k (by omega)]

theorem script_within (blocks : ∀ j, φ.rest j ⊆ W) (hpass : ∀ j < k, (pass j).Within (φ.rest j)) (hdecoy : decoy.Within W) :
    (φ.script pass decoy k).Within W := by
  induction k with
  | zero => exact hdecoy
  | succ k ih =>
    exact ⟨sdiff_subset.trans (blocks _),
      Bool.forall_bool.2 ⟨(hpass k (by omega)).mono (blocks k), ih fun j hj => hpass j (by omega)⟩⟩

theorem script_keepsLightBlocks (within : ∀ j < k, (pass j).Within (φ.rest j)) (hpass : ∀ j < k, (pass j).KeepsLightBlocks)
    (hdecoy : decoy.KeepsLightBlocks) : (φ.script pass decoy k).KeepsLightBlocks := by
  induction k with
  | zero => exact hdecoy
  | succ k ih =>
    rw [Nat.forall_lt_succ_right] at within hpass
    exact ⟨within.2.mono fun i left => mem_compl.2 fun inB => (φ.mem_block.1 inB).2 left,
      Bool.forall_bool.2 ⟨hpass.2, ih within.1 hpass.1⟩⟩

theorem depth_script_le {d : ℕ} (hpass : ∀ j < k, (pass j).depth ≤ j + d) (hdecoy : decoy.depth ≤ d) :
    (φ.script pass decoy k).depth ≤ k + d := by
  induction k with
  | zero => simpa [script] using hdecoy
  | succ k ih =>
    have := ih fun j hj => hpass j (by omega)
    have := hpass k (by omega)
    show max (pass k).depth (φ.script pass decoy k).depth + 1 ≤ _
    omega

/-! ## Passing and failing -/

/-- All `k` blocks are heavy for `v`. -/
def Fails (h : ℕ) (v : Vertex n) (k : ℕ) : Prop := ∀ j < k, (φ.block j).Heavy h v

/-- Block `j` is light for `v`, and the `f` blocks before it are heavy. -/
def Passes (h : ℕ) (v : Vertex n) (j f : ℕ) : Prop := ¬(φ.block j).Heavy h v ∧ ∀ g < f, (φ.block (j + 1 + g)).Heavy h v

theorem fails_or_passes (h : ℕ) (v : Vertex n) (k : ℕ) : φ.Fails h v k ∨ ∃ j f, k = j + 1 + f ∧ φ.Passes h v j f := by
  induction k with
  | zero => exact .inl nofun
  | succ k ih =>
    by_cases heavy : (φ.block k).Heavy h v
    · rcases ih with fails | ⟨j, f, rfl, light, before⟩
      · exact .inl (Nat.forall_lt_succ_right.2 ⟨fails, heavy⟩)
      · exact .inr ⟨j, f + 1, rfl, light, Nat.forall_lt_succ_right.2 ⟨before, heavy⟩⟩
    · exact .inr ⟨k, 0, rfl, heavy, nofun⟩

/-- The writes of a run that fails. -/
def failing : (k : ℕ) → Trace n
  | 0 => []
  | j + 1 => (φ.block j, true) :: failing j

/-- The writes of a run that passes at block `j`, after `f` heavy blocks. -/
def passing (j : ℕ) : (f : ℕ) → Trace n
  | 0 => [(φ.block j, false)]
  | g + 1 => (φ.block (j + 1 + g), true) :: passing j g

theorem history_failing : history (φ.failing k) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (true :: ·) ih

theorem writes_failing : Writes (φ.failing k) i ↔ i ∈ φ.rest k := by
  induction k with
  | zero => simp [failing, φ.rest_zero]
  | succ k ih =>
    have : i ∈ φ.rest k → i ∈ φ.rest (k + 1) := fun hi => φ.rest_succ k hi
    rw [failing, writes_cons, ih, mem_block]
    tauto

theorem writes_passing : Writes (φ.passing j f) i ↔ i ∈ φ.rest (j + 1 + f) ∧ i ∉ φ.rest j := by
  induction f with
  | zero => simp [passing, mem_block]
  | succ f ih =>
    have : i ∈ φ.rest (j + 1 + f) → i ∈ φ.rest (j + 1 + f + 1) := fun hi => φ.rest_succ _ hi
    have : i ∈ φ.rest j → i ∈ φ.rest (j + 1 + f) := fun hi => φ.rest_mono (by omega) hi
    rw [passing, writes_cons, ih, mem_block, ← add_assoc]
    tauto

/-- Witness sets that are heavy and lie outside the last `k` blocks, as those of the earlier blocks do. -/
private def Aside (h : ℕ) (v : Vertex n) (k : ℕ) (sets : List (Block n)) : Prop :=
  ∀ S ∈ sets, S.Heavy h v ∧ ∀ i ∈ S.coords, i ∉ φ.rest k

variable {φ}

private theorem Aside.pred (aside : φ.Aside h v (k + 1) sets) : φ.Aside h v k sets :=
  fun S hS => ⟨(aside S hS).1, fun i inS later => (aside S hS).2 i inS (φ.rest_succ k later)⟩

private theorem Aside.cons (aside : φ.Aside h v (k + 1) sets) (heavy : (φ.block k).Heavy h v) :
    φ.Aside h v k (φ.block k :: sets) :=
  List.forall_mem_cons.2 ⟨⟨heavy, fun _ hi => (φ.mem_block.1 hi).2⟩, aside.pred⟩

/-- Such witness sets let the next block through, and are unchanged by it. -/
private theorem Aside.run_succ (aside : φ.Aside h v (k + 1) sets) :
    run h v (φ.script pass decoy (k + 1)) sets =
      if (φ.block k).Heavy h v then (φ.block k, true) :: run h v (φ.script pass decoy k) (φ.block k :: sets)
      else (φ.block k, false) :: run h v (pass k) sets := by
  have unchanged (S) (hS : S ∈ sets) : (φ.block k).leaves S = S :=
    Block.leaves_of_disjoint fun i inS inB => (aside S hS).2 i inS (φ.mem_block.1 inB).1
  have allowed : Allowed h v sets (φ.block k) := fun S hS => by rw [unchanged S hS]; exact (aside S hS).1
  rw [script, run_of_allowed allowed rfl, afterWrite, List.map_congr_left unchanged]
  by_cases heavy : (φ.block k).Heavy h v <;> simp [heavy]

/-- A run that fails enters the decoy with all the blocks as witness sets. -/
theorem Fails.run_eq (fails : φ.Fails h v k) :
    run h v (φ.script pass decoy k) [] = φ.failing k ++ run h v decoy ((List.range k).map φ.block) := by
  suffices ∀ sets, φ.Aside h v k sets →
      run h v (φ.script pass decoy k) sets = φ.failing k ++ run h v decoy ((List.range k).map φ.block ++ sets) by
    simpa using this [] nofun
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro sets aside
    obtain ⟨later, heavy⟩ := Nat.forall_lt_succ_right.1 fails
    rw [aside.run_succ, ite_eq_left heavy, ih later _ (aside.cons heavy)]
    simp [failing, List.range_succ]

/-- A run that passes starts afresh on the coordinates that are left. -/
theorem Passes.run_eq (passes : φ.Passes h v j f) (within : (pass j).Within (φ.rest j)) :
    run h v (φ.script pass decoy (j + 1 + f)) [] = φ.passing j f ++ run h v (pass j) [] := by
  suffices ∀ sets, φ.Aside h v (j + 1 + f) sets →
      run h v (φ.script pass decoy (j + 1 + f)) sets = φ.passing j f ++ run h v (pass j) [] from this [] nofun
  induction f with
  | zero =>
    intro sets (aside : φ.Aside h v (j + 1) sets)
    rw [add_zero, aside.run_succ, ite_eq_right passes.1]
    exact congrArg (_ :: ·) (run_append_of_survives (sets := []) fun S hS =>
      (aside S hS).1.survives fun i inS => within.not_writes ((aside.pred S hS).2 i inS))
  | succ f ih =>
    intro sets (aside : φ.Aside h v (j + 1 + f + 1) sets)
    obtain ⟨later, heavy⟩ := Nat.forall_lt_succ_right.1 passes.2
    rw [← add_assoc, aside.run_succ, ite_eq_left heavy, ih ⟨passes.1, later⟩ _ (aside.cons heavy)]
    rfl

/-! ## Every heavy block yields `h` persistent coordinates -/

private theorem card_persistent_cons (φ : Phase n) (v : Vertex n) (τ : Trace n) (k : ℕ) (o : Bool) :
    #(persistent v τ (φ.rest k)) + #(persistent v τ ((φ.block k).witnesses v)) ≤
      #(persistent v ((φ.block k, o) :: τ) (φ.rest (k + 1))) := by
  rw [← card_union_of_disjoint (disjoint_left.2 fun i later now =>
    (φ.mem_block.1 (Block.mem_witnesses.1 (mem_persistent.1 now).1).1).2 (mem_persistent.1 later).1)]
  refine card_le_card fun i => ?_
  have : i ∈ φ.rest k → i ∈ φ.rest (k + 1) := fun hi => φ.rest_succ k hi
  simp only [mem_union, mem_persistent, Block.mem_witnesses, List.forall_mem_cons, mem_block]
  generalize (∀ e ∈ τ, i ∈ e.1.coords → e.1.bits i ≠ v i) = later
  tauto

/-- **Lemma 5.3, first case.** Whatever the decoy does, a run that fails keeps `h` persistent coordinates in every block. -/
theorem Fails.many_persistent (fails : φ.Fails h v k) :
    h * k ≤ #(persistent v (run h v (φ.script pass decoy k) []) (φ.rest k)) := by
  have survive : ∀ j < k, (φ.block j).Survives h v (run h v decoy ((List.range k).map φ.block)) :=
    fun j hj => survives_run decoy (List.mem_map_of_mem (List.mem_range.2 hj)) (fails j hj)
  rw [fails.run_eq]
  generalize run h v decoy _ = τ at survive
  clear fails
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨later, now⟩ := Nat.forall_lt_succ_right.1 survive
    replace now : (φ.block k).Survives h v (φ.failing k ++ τ) :=
      now.append fun i hi => mt φ.writes_failing.1 (φ.mem_block.1 hi).2
    exact (Nat.add_le_add (ih later) now).trans (φ.card_persistent_cons ..)

/-- **Lemma 5.3, second case.** A run that passes gains `h` persistent coordinates from each heavy block that it sets aside. -/
theorem Passes.many_persistent (passes : φ.Passes h v j f) (within : (pass j).Within (φ.rest j)) :
    #(persistent v (run h v (pass j) []) (φ.rest j)) + h * f ≤
      #(persistent v (run h v (φ.script pass decoy (j + 1 + f)) []) (φ.rest (j + 1 + f))) := by
  rw [passes.run_eq within]
  induction f with
  | zero => exact (Nat.le_add_right _ _).trans (φ.card_persistent_cons v _ j false)
  | succ f ih =>
    obtain ⟨later, heavy⟩ := Nat.forall_lt_succ_right.1 passes.2
    have now : (φ.block (j + 1 + f)).Survives h v (φ.passing j f ++ run h v (pass j) []) := heavy.survives fun i hi => by
      replace hi := (φ.mem_block.1 hi).2
      rw [writes_append, writes_passing, not_or]
      exact ⟨fun writes => hi writes.1, within.not_writes fun left => hi (φ.rest_mono (by omega) left)⟩
    rw [Nat.mul_succ, ← add_assoc]
    exact (Nat.add_le_add (ih ⟨passes.1, later⟩) now).trans (φ.card_persistent_cons ..)

/-! ## A decoy hides its phase -/

/-- **Lemma 5.4.** Suppose that the decoy, run alone, overwrites all the blocks and yet spares `h` witnesses in each. Then
the run of the phase shows `k` heavy blocks followed by the history of the decoy, and has the same effect as the decoy.
Neither the string nor the partition can be seen. -/
theorem hidden (covers : ∀ i ∈ φ.rest k, Writes (run h v decoy []) i)
    (spread : ∀ j < k, (φ.block j).Survives h v (run h v decoy [])) :
    history (run h v (φ.script pass decoy k) []) = List.replicate k true ++ history (run h v decoy []) ∧
      result (run h v (φ.script pass decoy k) []) = result (run h v decoy []) := by
  have fails : φ.Fails h v k := fun j hj => (spread j hj).heavy
  have alone : run h v decoy ((List.range k).map φ.block) = run h v decoy [] :=
    run_append_of_survives (sets := []) (List.forall_mem_map.2 fun j hj => spread j (List.mem_range.1 hj))
  rw [fails.run_eq, alone, history_append, history_failing]
  refine ⟨rfl, funext fun z => funext fun i => ?_⟩
  rw [result_append]
  exact result_congr fun untouched => result_of_not_writes fun writes => untouched (covers i (φ.writes_failing.1 writes))

end Phase
end UniqueSink
