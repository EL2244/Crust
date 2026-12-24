import Mathlib
import Shared.Complexity.Definitions.WordRAM
/-!
# Code without jumps on the word RAM

A piece of code leaves its result in register 0, consumes a known part of the stream, and keeps the memory below some
address `top` as it was. The only loop that we need is unrolled: `fill` computes many words and stores them in a fresh block.
-/
namespace Toolkit.RAM
open Complexity.WordRAM
variable {w : ℕ} {input : List ℕ}

abbrev Code := List Instr
abbrev Memory (w : ℕ) := BitVec w → BitVec w

/-- From the configuration `c`, the code runs straight through and ends in a configuration that satisfies `Q`. -/
def Ends (input : List ℕ) : Code → Config w → (Config w → Prop) → Prop
  | [], c, Q => Q c
  | i :: code, c, Q => (i.exec input c).pc = c.pc + 1 ∧ Ends input code (i.exec input c) Q

theorem Ends.append {first second : Code} {c : Config w} {P Q : Config w → Prop} (h : Ends input first c P)
    (next : ∀ c', P c' → Ends input second c' Q) : Ends input (first ++ second) c Q := by
  induction first generalizing c with
  | nil => exact next c h
  | cons i code ih => exact ⟨h.1, ih h.2⟩

theorem Ends.mono {code : Code} {c : Config w} {P Q : Config w → Prop} (h : Ends input code c P) (hPQ : ∀ c', P c' → Q c') :
    Ends input code c Q := code.append_nil ▸ h.append (second := []) hPQ

/-- Such code halts in as many steps as it has instructions. -/
theorem Ends.halts {machine : Program} {stream : List ℕ} {time : ℕ} {Q : Config w → Prop}
    (h : Ends input machine (machine.run w input stream 0) Q) (enough : machine.length ≤ time) :
    machine.length ≤ (machine.run w input stream time).pc ∧ Q (machine.run w input stream time) := by
  have invariant (t : ℕ) : (machine.run w input stream t).pc = min t machine.length ∧
      Ends input (machine.drop t) (machine.run w input stream t) Q := by
    induction t with
    | zero => exact ⟨(Nat.zero_min _).symm, h⟩
    | succ t ih =>
      obtain ⟨pc, rest⟩ := ih
      rw [Program.run]
      by_cases running : t < machine.length
      · rw [List.drop_eq_getElem_cons running] at rest
        rw [min_eq_left running.le] at pc
        simp only [pc, List.getElem?_eq_getElem running]
        exact ⟨by rw [rest.1, pc]; omega, rest.2⟩
      · rw [List.drop_eq_nil_of_le (by omega)] at rest ⊢
        simp only [List.getElem?_eq_none (show machine.length ≤ (machine.run w input stream t).pc by omega)]
        exact ⟨by omega, rest⟩
  obtain ⟨pc, done⟩ := invariant time
  rw [List.drop_eq_nil_of_le enough] at done
  exact ⟨by omega, done⟩

/-- So it has only one output. -/
theorem Ends.outputs {machine : Program} {stream y : List ℕ} {time : ℕ}
    (h : Ends input machine (machine.run w input stream 0) (·.output = y)) (enough : machine.length ≤ time) (y' : List ℕ) :
    machine.Outputs w input stream y' time ↔ y = y' := by
  obtain ⟨halted, printed⟩ := h.halts enough
  rw [Program.Outputs, printed]
  exact and_iff_right halted

/-- The two memories are the same below the address `top`. -/
def Agree (top : ℕ) (M M' : Memory w) : Prop := ∀ a < top, M' (.ofNat w a) = M (.ofNat w a)

theorem Agree.trans {top top' : ℕ} {M M' M'' : Memory w} (h : Agree top M M') (h' : Agree top' M' M'') (le : top ≤ top') :
    Agree top M M'' := fun a ha => (h' a (by omega)).trans (h a ha)

/-- Started with the memory `M`, the code consumes `words` from the stream, prints nothing and keeps the memory below `top`.
Afterwards register 0 and the memory satisfy `Q`. -/
def Runs (input : List ℕ) (code : Code) (words : List ℕ) (top : ℕ) (M : Memory w) (Q : BitVec w → Memory w → Prop) : Prop :=
  ∀ pc reg rest output, Ends input code ⟨pc, reg, M, words ++ rest, output⟩ fun c =>
    c.stream = rest ∧ c.output = output ∧ Agree top M c.mem ∧ Q (c.reg 0) c.mem

/-- The code computes the word `v`. -/
abbrev Yields (input : List ℕ) (code : Code) (words : List ℕ) (top : ℕ) (M : Memory w) (v : ℕ) : Prop :=
  Runs input code words top M fun result _ => result = .ofNat w v

/-- Runs an explicit list of instructions. -/
macro "execute" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro _ _ _ _; simp [Ends, Instr.exec, Config.assign, Op.eval, Agree, $facts,*]))

namespace Runs
variable {code code' : Code} {words words' : List ℕ} {top top' : ℕ} {M : Memory w} {P Q : BitVec w → Memory w → Prop}

theorem nil (h : ∀ v, Q v M) : Runs input [] [] top M Q := fun _ _ _ _ => ⟨rfl, rfl, fun _ _ => rfl, h _⟩

theorem append (h : Runs input code words top M P) (le : top ≤ top')
    (next : ∀ v M', Agree top M M' → P v M' → Runs input code' words' top' M' Q) :
    Runs input (code ++ code') (words ++ words') top M Q := fun pc reg rest output => by
  rw [List.append_assoc]
  refine (h pc reg _ output).append ?_
  rintro ⟨pc, reg, M', _, _⟩ ⟨rfl, rfl, agree, hP⟩
  exact (next _ M' agree hP pc reg rest _).mono fun c ⟨stream, printed, agree', hQ⟩ =>
    ⟨stream, printed, agree.trans agree' le, hQ⟩

theorem mono (h : Runs input code words top' M P) (le : top ≤ top') (hPQ : ∀ v M', Agree top' M M' → P v M' → Q v M') :
    Runs input code words top M Q := fun pc reg rest output =>
  (h pc reg rest output).mono fun _ ⟨stream, printed, agree, hP⟩ =>
    ⟨stream, printed, fun a ha => agree a (by omega), hPQ _ _ agree hP⟩

end Runs

/-! ## Filling a block -/

theorem address_inj {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : BitVec.ofNat w a = .ofNat w b ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Store register 0 at the address `a`. -/
def store (a : ℕ) : Code := [.const 1 a, .store 1 0]

/-- Computing a word and storing it changes no other word below `top'`. -/
theorem Runs.store {code : Code} {words : List ℕ} {top top' a v : ℕ} {M : Memory w} (h : Yields input code words top' M v)
    (above : top ≤ a) (below : a < top') (room : top' ≤ 2 ^ w) :
    Runs input (code ++ store a) words top M fun _ M' =>
      ∀ b < top', M' (.ofNat w b) = if b = a then .ofNat w v else M (.ofNat w b) := fun pc reg rest output => by
  refine (h pc reg rest output).append fun c ⟨stream, printed, agree, result⟩ => ?_
  have stored (b : ℕ) (hb : b < top') : (if BitVec.ofNat w b = .ofNat w a then c.reg 0 else c.mem (.ofNat w b))
      = if b = a then .ofNat w v else M (.ofNat w b) :=
    if_congr (address_inj (by omega) (by omega)) result (agree b hb)
  exact ⟨rfl, rfl, stream, printed, fun b hb => (stored b (by omega)).trans (ite_eq_right (by omega)), stored⟩

variable {J : Type} [Fintype J]

/-- The lists `f j` one after another, in a fixed order. -/
noncomputable def forEach {α : Type} (f : J → List α) : List α := Finset.univ.toList.flatMap f

@[simp] theorem forEach_nil {α : Type} : forEach (fun _ : J => ([] : List α)) = [] := by simp [forEach]

theorem length_flatMap_le {ι α : Type} {f : ι → List α} {L : ℕ} (h : ∀ j, (f j).length ≤ L) (l : List ι) :
    (l.flatMap f).length ≤ l.length * L := by
  induction l with
  | nil => simp
  | cons j l ih => rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; have := h j; omega

/-- For each `j`, run `code j` and store the result at `top + offset j`. -/
noncomputable def fill (code : J → Code) (top : ℕ) (offset : J → ℕ) : Code :=
  forEach fun j => code j ++ store (top + offset j)

theorem length_fill {code : J → Code} {L : ℕ} (h : ∀ j, (code j).length ≤ L) (top : ℕ) (offset : J → ℕ) :
    (fill code top offset).length ≤ Fintype.card J * (L + 2) :=
  (length_flatMap_le (L := L + 2) (fun j => by simpa [store] using h j) _).trans (by simp)

theorem Runs.fill {code : J → Code} {words : J → List ℕ} {v offset : J → ℕ} {top size : ℕ} {M : Memory w}
    (distinct : Function.Injective offset) (inside : ∀ j, offset j < size) (room : top + size ≤ 2 ^ w)
    (h : ∀ j M', Agree top M M' → Yields input (code j) (words j) (top + size) M' (v j)) :
    Runs input (fill code top offset) (forEach words) top M fun _ M' =>
      ∀ j, M' (.ofNat w (top + offset j)) = .ofNat w (v j) := by
  have some (l : List J) : Runs input (l.reverse.flatMap fun j => code j ++ RAM.store (top + offset j))
      (l.reverse.flatMap words) top M fun _ M' => ∀ j ∈ l, M' (.ofNat w (top + offset j)) = .ofNat w (v j) := by
    induction l with
    | nil => exact .nil nofun
    | cons j l ih =>
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
      refine ih.append le_rfl fun _ M' agree earlier => ?_
      refine (Runs.store (top := top) (h j M' agree) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (inside j) _) room).mono le_rfl
        fun _ M'' _ stored k hk => ?_
      rw [stored _ (Nat.add_lt_add_left (inside k) _)]
      by_cases same : k = j
      · rw [same, ite_eq_left rfl]
      · rw [ite_eq_right fun e => same (distinct (by omega))]
        exact earlier k (List.mem_of_ne_of_mem same hk)
  have all := some Finset.univ.toList.reverse
  rw [List.reverse_reverse] at all
  exact all.mono le_rfl fun _ _ _ stored j => stored j (by simp)

/-- The same, for code that does not read the stream. -/
theorem Runs.fill_pure {code : J → Code} (v : J → ℕ) {offset : J → ℕ} {top size : ℕ} {M : Memory w}
    (distinct : Function.Injective offset) (inside : ∀ j, offset j < size) (room : top + size ≤ 2 ^ w)
    (h : ∀ j M', Agree top M M' → Yields input (code j) [] (top + size) M' (v j)) :
    Runs input (RAM.fill code top offset) [] top M fun _ M' => ∀ j, M' (.ofNat w (top + offset j)) = .ofNat w (v j) := by
  simpa only [forEach_nil] using Runs.fill distinct inside room h

end Toolkit.RAM
