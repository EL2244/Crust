import RamLinearTime.Replay.Knowledge
import RamLinearTime.Replay.Loops
import RamLinearTime.Replay.Program
import Shared.Complexity.WordRAM.Compile

/-! # On an honest script the replayer is right, and fast

One lemma for each part of the program, from the innermost loop outwards (Lemmas 6.2 and 6.3). -/

namespace RamLinearTime.Replay

open Complexity.WordRAM Finset
open Compile (address)

variable {M : Automaton}

/-- The arrays of the state `s` meet the invariant for the replay of the block `q`. -/
abbrev Computation.Holds (P : Computation M) (q i limit : ℕ) (s : State Name) : Prop :=
  P.Knows (P.rerun q) i limit (s.arr .memory) (s.arr .count) (s.arr .buffer) (s.arr .log)

/-- The buffer has the packets of the blocks that were rerun before the block `p`. -/
def Computation.Leftovers (P : Computation M) (q p : ℕ) (buffer : ℕ → ℕ) : Prop :=
  ∀ e ∈ P.packets, P.writer e ∈ P.rerun q → P.writer e < p → ∀ f, buffer (address e f) = (P.content e).getD f 0

namespace Reader

/-- The input `x` gives an honest script for the block `q`, and all numbers have `b` bits. -/
structure Serves (R : Reader) (P : Computation M) (q b : ℕ) (x : List ℕ) : Prop extends (R.script x).Honest P q where
  base_le : P.base * P.base ≤ 2 ^ b
  steps_le : P.steps ≤ 2 ^ b
  names_le : P.names ≤ 2 ^ b

variable {R : Reader} {P : Computation M} {q b p e f i j limit : ℕ} {s : State Name} (h : R.Serves P q b s.input)
include h

/-! ## Receiving -/

/-- Cancelling the leftovers in an XOR, one at a time, leaves the record that is wanted. -/
theorem cancel_takes (packet : e ∈ P.packets) (needed : P.reader e ∈ P.rerun q) (lt : f < P.packetLength)
    (he : s.var .packet = e) (hf : s.var .slot = f) (leftovers : P.Leftovers q (P.reader e) (s.arr .buffer)) :
    Takes R.cancel (2 ^ b) s P.terms fun s' => s'.var .record = (P.content e).getD f 0 := by
  obtain ⟨coded, leftover, length⟩ := h.recovers e packet needed
  generalize eq : (R.script s.input).terms e = terms at coded leftover length
  have := h.names_le
  refine .after_set (n := P.xorAt f (e :: terms)) (by rw [eval_expr, he, hf, coded f lt]) (P.xorAt_lt h.base_le ..).le ?_
  refine .for (fun z s' => s'.var .record = P.xorAt f (e :: terms.drop z)) (fun _ => 0) terms.length (by omega)
    (fun s' keeps => by simp [keeps.input, same_var keeps .packet, he, eq]) rfl ?_
    (fun s' record => by simpa [Computation.xorAt] using record) (by simp; omega)
  intro z lt s' keeps hz record
  obtain ⟨packet', rerun, earlier⟩ := leftover _ (List.getElem_mem lt)
  have cancels : P.xorAt f (e :: terms.drop z) ^^^ (P.content terms[z]).getD f 0 = P.xorAt f (e :: terms.drop (z + 1)) := by
    simp only [List.drop_eq_getElem_cons lt, Computation.xorAt]
    rw [Nat.xor_assoc, Nat.xor_comm (_ ^^^ P.xorAt _ _), ← Nat.xor_assoc _ _ (P.xorAt _ _), Nat.xor_self, Nat.zero_xor]
  simp only [Takes, Cmd.ends_set, eval_expr, keeps.input, same_var keeps .packet, same_var keeps .slot, same_array keeps .buffer,
    State.set, reduceCtorEq, ↓reduceIte]
  rw [he, hf, hz, eq, record, ← List.getElem_eq_getD (h := lt), leftovers _ packet' rerun earlier, cancels]
  exact ⟨(P.xorAt_lt h.base_le ..).le, le_rfl, rfl⟩

/-- Afterwards the table is right wherever it was right before, and at the cells that the records of the packet name. -/
theorem receivePacket_takes (block : p < P.blocks) (rerun : p ∈ P.rerun q) (name : e < P.names) (hp : s.var .block = p)
    (he : s.var .packet = e) (leftovers : P.Leftovers q p (s.arr .buffer)) :
    Takes R.receivePacket (2 ^ b) s ((P.inbox p e).length * (P.terms + 1)) fun s' =>
      ∀ α, s.arr .memory α = M.memory (p * P.blockLength) α ∨ (∃ r ∈ P.inbox p e, r / P.base = α) →
        s'.arr .memory α = M.memory (p * P.blockLength) α := by
  refine .for (fun f s' => ∀ α, s.arr .memory α = M.memory (p * P.blockLength) α ∨ (∃ r ∈ (P.inbox p e).take f, r / P.base = α) →
      s'.arr .memory α = M.memory (p * P.blockLength) α) (fun _ => P.terms) _ ((P.length_inbox_le p e).trans h.steps_le)
    (fun s' keeps => ?_) (by simp) (fun f lt s₁ keeps hf entered => ?_) (fun _ entered => by rwa [List.take_length] at entered)
    (by simp [Nat.mul_add_one])
  · rw [eval_expr, keeps.input, same_var keeps .block, same_var keeps .packet, hp, he, h.inbox p block e name]
  obtain ⟨⟨packet, rfl⟩, -⟩ := List.mem_ite_nil_right.1 (List.getElem_mem lt)
  have inbox : P.inbox (P.reader e) e = P.content e := ite_eq_left ⟨packet, rfl⟩
  refine .seq (τ' := 0) (cancel_takes (keeps.input ▸ h) packet rerun ((inbox ▸ lt).trans_le (P.length_content_le packet))
    ((same_var keeps .packet).trans he) hf (same_array keeps .buffer ▸ leftovers)) ?_
  intro s₂ keeps' record
  rw [← inbox, ← List.getElem_eq_getD (h := lt)] at record
  simp only [Takes, Cmd.ends_put, eval_expr, keeps'.input, keeps.input, h.base, record, P.inbox_current (List.getElem_mem lt)]
  refine ⟨(P.below.memory ..).le.trans ((Nat.le_mul_self _).trans h.base_le), le_rfl, fun α => ?_⟩
  have := entered α
  simp only [State.put, same_array keeps' .memory, List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton]
  grind only

/-- With all its packets received, a block can be rerun to its end. -/
theorem receive_takes (block : p < P.blocks) (rerun : p ∈ P.rerun q) (hp : s.var .block = p)
    (holds : P.Holds q (p * P.blockLength) limit s) :
    Takes R.receive (2 ^ b) s (∑ e ∈ range P.names, (P.inbox p e).length * (P.terms + 1) + P.names)
      (P.Holds q (p * P.blockLength) ((p + 1) * P.blockLength)) := by
  let Entered (k : ℕ) (s' : State Name) := ∀ α,
    s.arr .memory α = M.memory (p * P.blockLength) α ∨ (∃ e < k, ∃ r ∈ P.inbox p e, r / P.base = α) →
      s'.arr .memory α = M.memory (p * P.blockLength) α
  refine .mono (Q := Entered P.names) (.for Entered (fun e => (P.inbox p e).length * (P.terms + 1)) P.names h.names_le
    (fun s' keeps => by rw [eval_expr, keeps.input, h.names]) (by simp [Entered]) (fun e lt s₁ keeps he entered => ?_)
    (fun _ => id) le_rfl) le_rfl fun s' keeps entered => ?_
  · refine (receivePacket_takes (keeps.input ▸ h) block rerun lt ((same_var keeps .block).trans hp) he
      (same_array keeps .buffer ▸ fun _ => holds.leftover block)).mono le_rfl fun s₂ _ entered' α => ?_
    have := entered α
    have := entered' α
    grind only
  · rw [Computation.Holds, same_array keeps .count, same_array keeps .buffer, same_array keeps .log]
    exact holds.receive block entered

/-! ## Rerunning -/

theorem runStep_takes (time : s.var .block * P.blockLength + s.var .step = i) (lt : i < limit) (within : i < P.steps)
    (state : s.var .state = M.state i) (holds : P.Holds q i limit s) :
    Takes R.runStep (2 ^ b) s 0 fun s' => s'.var .state = M.state (i + 1) ∧ P.Holds q (i + 1) limit s' := by
  have word {n : ℕ} (lt : n < P.base) : n ≤ 2 ^ b := lt.le.trans ((Nat.le_mul_self _).trans h.base_le)
  have found : s.arr .memory (M.address i (M.state i)) = M.found i := holds.found lt
  simp only [Takes, runStep, Computation.Holds, Cmd.ends_seq, Cmd.ends_set, Cmd.ends_put, eval_expr, State.set, State.put, reduceCtorEq,
    ↓reduceIte, false_and, true_and, h.machine, h.base, h.blockLength, time, state, found, h.tag i within]
  exact ⟨within.le.trans h.steps_le, word (P.below.address ..), word (P.below.memory ..), word (P.below.store ..),
    word (P.below.store ..), (P.report_lt i).le.trans h.base_le, word (P.below.next ..), (P.tag_lt i).le.trans h.names_le,
    (P.record_lt i).le.trans h.base_le, ((holds.count_le _).trans_lt within).trans_le h.steps_le, le_rfl, rfl, holds.step⟩

theorem runBlock_takes (block : p < P.blocks) (hp : s.var .block = p)
    (holds : P.Holds q (p * P.blockLength) ((p + 1) * P.blockLength) s) :
    Takes R.runBlock (2 ^ b) s P.blockLength (P.Holds q ((p + 1) * P.blockLength) ((p + 1) * P.blockLength)) := by
  have := P.block_le_steps block
  have := h.steps_le
  have next := Nat.add_one_mul p P.blockLength
  refine .after_set (n := M.state (p * P.blockLength)) (by rw [eval_expr, hp, h.start p block])
    ((P.below.state _).le.trans ((Nat.le_mul_self _).trans h.base_le)) ?_
  refine .for (fun j s' => s'.var .state = M.state (p * P.blockLength + j) ∧
      P.Holds q (p * P.blockLength + j) ((p + 1) * P.blockLength) s')
    (fun _ => 0) P.blockLength (by omega) (fun s' keeps => by rw [eval_expr, keeps.input]; exact h.blockLength) ⟨rfl, holds⟩ ?_
    (fun s' inv => by simpa only [next] using inv.2) (by simp)
  rintro j lt s' keeps hj ⟨state, holds'⟩
  have hp' : s'.var .block = p := (same_var keeps .block).trans hp
  exact runStep_takes (i := p * P.blockLength + j) (keeps.input ▸ h) (by rw [hp', hj]) (by omega) (by omega) state holds'

theorem runAll_takes (holds : P.Holds q 0 0 s) :
    Takes R.runAll (2 ^ b) s (2 * (P.work q + P.names ^ 2)) (P.Holds q P.steps P.steps) := by
  refine .for (fun p => P.Holds q (p * P.blockLength) (p * P.blockLength)) (P.cost q) P.blocks (P.blocks_le.trans h.names_le)
    (fun s' keeps => by rw [eval_expr, keeps.input, h.blocks]) (by rwa [Nat.zero_mul]) (fun p block s₁ keeps hp holds => ?_)
    (fun _ => id) (P.sum_cost_le q)
  replace h := keeps.input ▸ h
  rw [Takes, Cmd.ends_ite, eval_expr, hp, ← not_ne_iff, h.rerun p block, Computation.cost]
  refine ⟨fun rerun => ?_, fun out => Cmd.ends_skip.2 ⟨Nat.le_add_right .., holds.skip block out⟩⟩
  rw [ite_eq_left rerun]
  exact (receive_takes h block rerun hp holds).seq fun s₂ keeps' =>
    runBlock_takes (keeps'.input ▸ h) block ((same_var keeps' .block).trans hp)

omit h

/-- **The replayer reports on any step of the block that it replays.** -/
theorem replay_ends {x : List ℕ} (h : R.Serves P (i / P.blockLength) b x) (goal : (R.script x).goal = i) (within : i < P.steps) :
    R.replay.Ends (2 ^ b) (.init x []) fun s => s.output = [P.report i] ∧ s.time ≤ 2 * (P.work (i / P.blockLength) + P.names ^ 2) := by
  refine Cmd.ends_seq.2 <| (Cmd.Ends.keeps (runAll_takes (s := .init x []) h (P.knows_zero _))).mono ?_
  rintro s ⟨⟨time, holds⟩, keeps⟩
  rw [Cmd.ends_print, eval_expr, show s.input = x from keeps.input, goal, keeps.output rfl,
    holds.log_eq i within (P.replayable _ ((P.lt_block_iff within).2 within)).1]
  exact ⟨rfl, time.trans_eq (Nat.zero_add _)⟩

/-- The replayer as a word RAM. The number `V` bounds the input and all that is computed. -/
theorem exists_program (R : Reader) : ∃ (replayer : Program) (K : ℕ), ∀ {M : Automaton} (P : Computation M) {x : List ℕ} {i V w : ℕ},
    (R.script x).Honest P (i / P.blockLength) → (R.script x).goal = i → i < P.steps →
    x.length ≤ V → (∀ a ∈ x, a ≤ V) → P.base * P.base + P.steps + P.names ≤ V → (2 * V) ^ K ≤ 2 ^ w →
      replayer.Outputs w x [] [P.report i] (K * (2 * (P.work (i / P.blockLength) + P.names ^ 2) + 1)) := by
  obtain ⟨replayer, K, compiled⟩ := R.replay.exists_program (ν := Name.ctorIdx) fun a b eq => by
    rw [← Name.ofNat_ctorIdx a, eq, Name.ofNat_ctorIdx]
  refine ⟨replayer, K, fun {M} P {x i V w} honest goal within length entries large words => ?_⟩
  obtain ⟨b, fits, tight⟩ := exists_bits (n := V) (by omega)
  have ends := replay_ends (b := b) ⟨honest, by omega, by omega, by omega⟩ goal within
  obtain ⟨_, outputs, rfl⟩ := compiled (r := []) (Q := (· = [P.report i])) (by omega) words (by omega)
    (fun a mem => (entries a mem).trans (by omega)) (ends.of_le tight)
  exact outputs

end Reader

end RamLinearTime.Replay
