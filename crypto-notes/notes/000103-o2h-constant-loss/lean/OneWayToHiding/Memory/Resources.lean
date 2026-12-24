import OneWayToHiding.Memory.CrossBlocks
import OneWayToHiding.Memory.CrossQueries
import OneWayToHiding.Memory.Ends

/-! # Counting gates and entries

Look-ups come in pairs that share an array, and all steps use the same arrays. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m h n : ℕ} {I Q α : Type}

/-- `P` gives no output and has at most this cost at the prices `p`. Its arrays, other than that of the access `hers`, have at most
this many entries. -/
structure Within (p : Prices) (hers : Access I) (P : Program a b I) (cost entries : ℕ) : Prop where
  silent : ∀ q register, .outputIf q register ∉ P
  cost_le : P.cost p ≤ cost
  arrays : ∃ L : List (Access I), (∀ t, .apply (.access t) ∈ P → t = hers ∨ t ∈ L) ∧ (L.map fun t => 2 ^ t.bits).sum ≤ entries

namespace Within
variable {p : Prices} {hers : Access I} {P P' : Program a b I} {c c' e e' : ℕ}

theorem nil : Within p hers ([] : Program a b I) 0 0 := ⟨by simp, le_rfl, [], by simp⟩

theorem mono (h : Within p hers P c e) (hc : c ≤ c') (he : e ≤ e') : Within p hers P c' e' :=
  ⟨h.silent, h.cost_le.trans hc, h.arrays.imp fun _ hL => ⟨hL.1, hL.2.trans he⟩⟩

theorem append (h : Within p hers P c e) (h' : Within p hers P' c' e') : Within p hers (P ++ P') (c + c') (e + e') := by
  obtain ⟨L, mem, le⟩ := h.arrays
  obtain ⟨L', mem', le'⟩ := h'.arrays
  refine ⟨by simp [h.silent, h'.silent], by simpa using add_le_add h.cost_le h'.cost_le, L ++ L', fun t ht => ?_,
    by simpa using add_le_add le le'⟩
  rcases List.mem_append.1 ht with ht | ht
  exacts [(mem t ht).imp_right (List.mem_append_left _), (mem' t ht).imp_right (List.mem_append_right _)]

/-- Repeating instructions takes no new arrays. -/
theorem of_subset (h : Within p hers P c e) (sub : ∀ i ∈ P', i ∈ P) (cost : P'.cost p ≤ c') : Within p hers P' c' e :=
  ⟨fun q r mem => h.silent q r (sub _ mem), cost, h.arrays.imp fun _ hL => ⟨fun t ht => hL.1 t (sub _ ht), hL.2⟩⟩

theorem replicate (h : Within p hers P c e) (t : ℕ) : Within p hers (List.replicate t P).flatten (t * c) e := by
  refine h.of_subset (fun i hi => ?_) ?_
  · obtain ⟨P', hP, hi⟩ := List.mem_flatten.1 hi
    exact List.eq_of_mem_replicate hP ▸ hi
  · simpa [Program.cost] using Nat.mul_le_mul_left t h.cost_le

theorem gates {ι : Type} (L : List ι) (g : ι → PlacedGate (gatesOn 3) I) :
    Within p hers (L.map fun i => .apply (.gate (g i)) : Program a b I) L.length 0 :=
  ⟨by simp, by simp [Program.cost, Instruction.cost, Operation.cost, comp_def], [], by simp⟩

theorem outputs_append [Fintype I] [DecidableEq I] (h : Within p hers P c e) (O side : Oracle a b) (S goal : Set (Bits a))
    (q : I) (register : Fin a → I) (ψ : Ket (I → Bool)) : Program.outputs O side S goal (P ++ [.outputIf q register]) ψ =
      outcomeProb (P.op O side S *ᵥ ψ) fun z => z q = true ∧ z ∘ register ∈ goal := by
  have silent := h.silent
  clear h
  induction P generalizing ψ with
  | nil => simp [Program.outputs]
  | cons i P ih =>
    rw [List.cons_append, Program.outputs_cons, ih _ fun q r mem => silent q r (.tail _ mem), mulVec_mulVec]
    cases i with
    | outputIf q r => exact (silent q r (.head _)).elim
    | _ => exact zero_add _

theorem memory_le (h : Within p hers P c e) (q : I) (register : Fin a → I) :
    Program.memory (P ++ [.outputIf q register]) ≤ 2 ^ hers.bits + e := by
  classical
  obtain ⟨L, mem, le⟩ := h.arrays
  have distinct (L : List (Access I)) : ∑ t ∈ L.toFinset, 2 ^ t.bits ≤ (L.map fun t => 2 ^ t.bits).sum :=
    (L.dedup_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
  exact (Program.memory_le_sum _ (hers :: L).toFinset id fun t ht =>
    ⟨t, by simpa using mem t (by simpa using ht), rfl⟩).trans ((distinct _).trans (Nat.add_le_add_left le _))

end Within

/-! ## Look-ups -/

section Fetch
variable {C K ι : Type} [Fintype ι] {p : Prices} {hers : Access (Q ⊕ Ancilla C K)} (F : Fetch Q C K α ι) {k c e : ℕ}

theorem Fetch.within_program (few : Fintype.card ι ≤ k) : Within p hers (F.program : Program a b _) k (k * 2 ^ F.address.bits) := by
  refine ⟨by simp [program], ?_, Finset.univ.toList.map F.lookUp, by simp [program], ?_⟩
  · simpa [program, Program.cost, Instruction.cost, Operation.cost, comp_def] using few
  · simpa [lookUp, comp_def] using few

theorem Fetch.within_around (few : Fintype.card ι ≤ k) {body : Program a b _} (h : Within p hers body c e) :
    Within p hers (F.around body) (2 * k + c) (k * 2 ^ F.address.bits + e) := by
  have fetch := F.within_program (a := a) (b := b) (p := p) (hers := hers) few
  refine (fetch.append h).of_subset (fun i hi => (List.mem_append.1 hi).elim id (List.mem_append_left _)) ?_
  simp only [Fetch.around, Program.cost_append]
  linarith [fetch.cost_le, h.cost_le]

end Fetch

/-! ## The pieces -/

section Pieces
variable [Fintype Q] [DecidableEq Q] {p : Prices} {hers : Access (Q ⊕ Work a b m)} {address : Address (Control m) α}

theorem within_gate {M : Op (Q ⊕ Work a b m → Bool)} : Within p hers ([.gate M] : Program a b _) 1 0 :=
  Within.gates [()] fun _ => gateOf M

theorem within_applyIf {φ : α → Bool} {t : Control m} {M : Op Bool} : Within p hers (applyIf address φ t M) 3 (2 ^ address.bits) :=
  (Fetch.within_around _ (k := 1) (by simp) within_gate).mono le_rfl (one_mul _).le

theorem within_signIf {φ : α → Bool} {q : Q} : Within p hers (signIf address φ q) 3 (2 ^ address.bits) :=
  (Fetch.within_around _ (k := 1) (by simp) within_gate).mono le_rfl (one_mul _).le

theorem within_flipClock {mask : α → Bits m} : Within p hers (flipClock address mask) (3 * m) (m * 2 ^ address.bits) :=
  (Fetch.within_around _ (k := m) (by simp) (Within.gates (List.finRange m) _)).mono (by simp; omega) le_rfl

omit [Fintype Q] [DecidableEq Q] in
theorem within_testInput : Within p hers testInput p.test 0 := ⟨by simp [testInput], le_rfl, [], by simp [testInput]⟩

omit [Fintype Q] [DecidableEq Q] in
theorem within_ask (isSide : Bool) {register : α → Option (Fin b ↪ Q)} :
    Within p hers (ask address isSide register) (2 * b + bif isSide then p.side else p.query) (b * 2 ^ address.bits) :=
  Fetch.within_around _ (k := b) (e := 0) (by simp) (by cases isSide <;> exact ⟨by simp, le_rfl, [], by simp⟩)

theorem within_prepare {r : Registers a m} : Within p hers (prepare r) (2 * (a + b) + 3 * m + 11) 0 :=
  (Within.gates _ _).mono ((Finset.length_toList _).trans card_work).le le_rfl

theorem within_placeGate {g : SmallGate} {wires : α → Option (Fin g.arity ↪ Q)} :
    Within p hers (placeGate address g wires) 12 (4 * 2 ^ address.bits) :=
  (((within_gate.append (Fetch.within_around _ (k := 3) (by simpa using g.mem.1) within_gate)).append within_gate).append
    within_applyIf).mono le_rfl (by simp only [fetchRegister]; omega)

/-- The number of gates that one of hers becomes. -/
def Repertoire.gates (R : Repertoire Q) : ℕ := 11 + 12 * R.others.length

/-- The number of tables that they look up. -/
def Repertoire.tables (R : Repertoire Q) : ℕ := 4 + 4 * R.others.length

theorem within_chosenAmong (R : Repertoire Q) (L : List SmallGate) (U : α → Op (Q → Bool)) :
    Within p (herAccess a b m R.array) (chosenAmong R address L U)
      (11 + 12 * L.length) ((4 + 4 * L.length) * 2 ^ address.bits) := by
  induction L generalizing U with
  | nil => exact Fetch.within_around _ (c := 3) (e := 0) Role.card.le ⟨by simp [allShapes], le_rfl, [], by simp [allShapes]⟩
  | cons g L ih => rw [List.length_cons]; exact (within_placeGate.append (ih _)).mono (by omega) (by linarith)

theorem within_chosenCircuit (R : Repertoire Q) (h : ℕ) (C : α → Circuit a b Q) :
    Within p (herAccess a b m R.array) (chosenCircuit R address h C) (R.gates * h) (R.tables * h * 2 ^ address.bits) := by
  induction h generalizing C with
  | zero => exact Within.nil.mono le_rfl (Nat.zero_le _)
  | succ h ih =>
    exact ((within_chosenAmong R _ _).append (ih _)).mono (by rw [Repertoire.gates]; linarith) (by rw [Repertoire.tables]; linarith)

end Pieces

/-! ## The two parts of a step -/

variable {A : Attacker a b} (B : Blocks A h n) (code : ClockCode n m) (p : Prices)

theorem ClockCode.entries_short : 2 ^ code.short.bits = 2 ^ m * 2 := pow_succ 2 m

theorem ClockCode.entries_long : 2 ^ code.long.bits = 2 ^ m * 4 := pow_add 2 m 2

theorem within_crossBlocks (R : Repertoire A.Qubit) :
    Within p (herAccess a b m R.array) (crossBlocks B code R) (R.gates * h + 3 * m) (2 ^ m * (2 * (R.tables * h) + 4 * m)) :=
  ((within_chosenCircuit R h _).append within_flipClock).mono le_rfl (by rw [code.entries_short, code.entries_long]; linarith)

theorem within_crossQueries (hers : Access (A.Qubit ⊕ Work a b m)) (u : ℝ) (raise : Bool) :
    Within p hers (crossQueries B code u raise) (2 * a + 4 * b + 3 * m + 15 + (p.query + p.side + 2 * p.test))
      (2 ^ m * (2 * a + 8 * b + 4 * m + 18)) := by
  have reflect : Within p hers (reflectInactive B code u) _ _ := (within_applyIf.append within_applyIf).append within_applyIf
  have query : Within p hers (atQuery B code u raise) _ _ := (fetchAdjacent B code).within_around (k := a) (by simp) <|
    (((((within_testInput.append (within_ask false)).append (within_ask true)).append within_applyIf).append
      within_flipClock).append reflect).append within_testInput
  refine (within_signIf.append query).mono ?_ ?_
  · simp only [Bool.cond_true, Bool.cond_false]; omega
  · rw [show (fetchAdjacent B code).address = code.short from rfl, code.entries_short, code.entries_long]; linarith

end OneWayToHiding.Memory
