import OneInstance.Cost.Programs

/-!
# A cheap program reads little of its input

An instruction of cost `c` reads at most `2c` wires. So whatever a program has computed or stored depends on few input bits.
-/

namespace OneInstance
open Complexity

variable {X Y Z : Type} [Bits X] {s t : State X} {I J : Finset (Idx X)} {c : ℕ}

/-- The value of `f` is determined by the input bits `I`. Unlike in `DependsOn`, the input need not be a tuple. -/
def DependsOnBits (f : X → Z) (I : Finset (Idx X)) : Prop := ∀ x x', (∀ i ∈ I, bit i x = bit i x') → f x = f x'

theorem DependsOnBits.mono {f : X → Z} (h : DependsOnBits f I) (more : I ⊆ J) : DependsOnBits f J :=
  fun x x' agree => h x x' fun i mem => agree i (more mem)

/-- Apart from the input wires themselves, everything in the state is determined by the input bits `I`. -/
structure State.HasRead (s : State X) (I : Finset (Idx X)) : Prop where
  wires : ∀ w ∈ s.wires, w ∈ Set.range bit ∨ DependsOnBits w I
  memories : DependsOnBits s.memories I

theorem State.start_hasRead : (State.start X).HasRead ∅ :=
  ⟨fun _ mem => Or.imp_right (by rintro ⟨c, rfl⟩ _ _ _; rfl) mem, fun _ _ _ => rfl⟩

theorem State.HasRead.mono (read : s.HasRead I) (more : I ⊆ J) : s.HasRead J :=
  ⟨fun w mem => (read.wires w mem).imp_right (·.mono more), read.memories.mono more⟩

/-- Each wire that is used adds at most one input bit. -/
theorem State.HasRead.use (read : s.HasRead I) (used : List (X → F2)) (mem : ∀ w ∈ used, w ∈ s.wires) :
    ∃ J : Finset (Idx X), I ⊆ J ∧ J.card ≤ I.card + used.length ∧ s.HasRead J ∧ ∀ w ∈ used, DependsOnBits w J := by
  classical
  induction used with
  | nil => exact ⟨I, subset_rfl, le_rfl, read, by simp⟩
  | cons w others before =>
    rw [List.forall_mem_cons] at mem
    obtain ⟨J, grows, few, read, depend⟩ := before mem.2
    simp only [List.forall_mem_cons, List.length_cons]
    obtain ⟨i, rfl⟩ | old := read.wires w mem.1
    · have more := Finset.subset_insert i J
      exact ⟨insert i J, grows.trans more, (Finset.card_insert_le _ _).trans (by omega), read.mono more,
        fun _ _ agree => agree i (Finset.mem_insert_self _ _), fun w mem => (depend w mem).mono more⟩
    · exact ⟨J, grows, by omega, read, old, depend⟩

theorem Step.hasRead (step : Step s c t) (read : s.HasRead I) :
    ∃ J : Finset (Idx X), I ⊆ J ∧ J.card ≤ I.card + 2 * c ∧ t.HasRead J := by
  have values {l : List (X → F2)} {J} (depend : ∀ w ∈ l, DependsOnBits w J) (x x') (agree : ∀ i ∈ J, bit i x = bit i x') :
      l.map (· x) = l.map (· x') := List.map_congr_left fun w mem => depend w mem x x' agree
  cases step with
  | @gate op a b left right =>
    obtain ⟨J, grows, few, read, depend⟩ := read.use [a, b] (by simp [left, right])
    refine ⟨J, grows, few, ?_, read.memories⟩
    rintro w (rfl | mem)
    · exact .inr fun x x' agree => congrArg₂ op (depend a (by simp) x x' agree) (depend b (by simp) x x' agree)
    · exact read.wires w mem
  | store m address word mem =>
    obtain ⟨J, grows, few, read, depend⟩ := read.use _ mem
    rw [List.length_append] at few
    rw [List.forall_mem_append] at depend
    refine ⟨J, grows, by omega, read.wires, fun x x' agree => ?_⟩
    dsimp only
    rw [read.memories x x' agree, values depend.1 x x' agree, values depend.2 x x' agree]
  | load m address width mem =>
    obtain ⟨J, grows, few, read, depend⟩ := read.use _ mem
    refine ⟨J, grows, by omega, ?_, read.memories⟩
    rintro w (mem | ⟨i, rfl⟩)
    · exact read.wires w mem
    · refine .inr fun x x' agree => ?_
      dsimp only
      rw [read.memories x x' agree, values depend x x' agree]

/-- A part `g` of the output of a program of cost `c` depends on at most `2c` input bits, and on one more for each bit of
that part, which may be an input wire. -/
theorem HasProgram.dependsOnBits [Bits Y] [Bits Z] [Faithful Z] {f : X → Y} {g : Y → Z} (program : HasProgram f c)
    (part : IsProj g) : ∃ I : Finset (Idx X), I.card ≤ 2 * c + len Z ∧ DependsOnBits (fun x => g (f x)) I := by
  suffices ∀ s c, Reaches (fun x => g (f x)) s c → ∀ I, s.HasRead I →
      ∃ J : Finset (Idx X), J.card ≤ I.card + 2 * c + len Z ∧ DependsOnBits (fun x => g (f x)) J by
    simpa using this _ c (program.call (d := 0) (input := fun x => x) State.start_ready bit_mem_inputs
      fun _ ready _ done => .stop (done.rewire ready part)) ∅ State.start_hasRead
  intro s c reaches
  induction reaches with intro I read
  | stop done =>
    have := Fintype.ofFinite (Idx Z)
    obtain ⟨J, -, few, -, depend⟩ := read.use (Finset.univ.toList.map fun j x => bit j (g (f x)))
      (List.forall_mem_map.2 fun j _ => done j)
    rw [List.length_map, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card, ← len] at few
    exact ⟨J, by omega, fun x x' agree =>
      Faithful.inj (funext fun j => List.forall_mem_map.1 depend j (by simp) x x' agree)⟩
  | step step _ rest =>
    obtain ⟨J, -, few, read⟩ := step.hasRead read
    obtain ⟨J', few', depends⟩ := rest J read
    exact ⟨J', by omega, depends⟩

end OneInstance
