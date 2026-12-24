import EKEX.Statements.Processors
import EKEX.Sanity.Leaky
import EKEX.Processor.Selector
import EKEX.Sanity.ClassicalInside

/-! # A processor can win its game

Against the protocol in which Bob sends his bits, a processor asks for a session, reads 18 cells of it, makes one query, and compares one bit of
the answer with the key. Its address register is also its clock: after `s` steps it holds `s` ones. The data register and the input of the query
form one *tape*, which moves on by 64 bits in every step. -/

noncomputable section
namespace EKEX.Leaky
open Complexity Function Unrolling
set_option maxRecDepth 4000

/-- The wires of an access and of a query, then a zero, the request for a session, and the output. -/
abbrev Register : Type := Port 260 ⊕ (Fin 1088 ⊕ Fin 1088) ⊕ Option Bool

def tape (q : ℕ) : Register := if h : q < 64 then .inl (.inr (.inr ⟨q, h⟩)) else .inr (.inl (.inl ⟨(q - 64) % 1088, by omega⟩))

/-- The one gate that gives each wire its new value. -/
def gate : Register → (Bool → Bool → Bool) × Register × Register
  | .inl (.inl i) => (fun b _ => i.val = 0 || b, .inl (.inl ⟨i - 1, by omega⟩), tape 0)
  | .inr (.inl (.inl i)) => (fun b _ => b, tape i, tape 0)
  | .inr (.inr (some false)) => (fun b _ => !b, .inl (.inl 0), tape 0)
  | .inr (.inr (some true)) => (xor, tape 0, .inr (.inl (.inr ⟨512, by omega⟩)))
  | _ => (fun _ _ => false, tape 0, tape 0)

section
variable {In : Type} [Bits In] {N cells : ℕ} (e : Register ≃ Fin N) (format : In → Delivery cells) (room : cells ≤ 2 ^ 57 + 2 ^ 10)
  (efficient : HasCirc format (2 ^ 80))

def next (z : Fin N → Bool) (w : Fin N) : Bool := (gate (e.symm w)).1 (z (e (gate (e.symm w)).2.1)) (z (e (gate (e.symm w)).2.2))

include e in
theorem few_registers : N ≤ 2 ^ 40 := by
  have := Fintype.card_congr e
  simp at this; omega

@[reducible] def reader : ClassicalProcessor 260 In where
  wires := N
  few := few_registers e
  table _ _ := false
  port := Embedding.inl.trans e.toEmbedding
  hash := Embedding.inl.trans (Embedding.inr.trans e.toEmbedding)
  session := e (.inr (.inr (some false)))
  query := e (.inl (.inl 18))
  alice := e (.inr (.inr none))
  start _ := e (.inr (.inr none))
  stop := e (.inr (.inr none))
  output := e (.inr (.inr (some true)))
  cells := cells
  format := format
  room := room
  efficient := efficient
  step x := next e x.1
  small := (HasCirc.pi_const (s := 0 + 0 + 1) fun w => by
    refine .boolOp (s := 0) (t := 0) (gate (e.symm w)).1 ?_ ?_ <;> exact IsProj.hasCirc (by fun_prop)).mono (by simpa using few_registers e)

theorem reader_plain : (reader e format room efficient).Plain := by
  have few : N ≤ 2 ^ 36 := by
    have := Fintype.card_congr e
    simp at this; omega
  refine ⟨few, fun _ _ same => Sum.inl_ne_inr (e.injective same), next e, ?_, fun _ => rfl, fun z j => ?_⟩
  · exact (HasCirc.pi_const (s := 0 + 0 + 1) fun w => by
      refine .boolOp (s := 0) (t := 0) (gate (e.symm w)).1 ?_ ?_ <;> exact IsProj.hasCirc (by fun_prop)).mono (by simpa using few)
  · change next e z (e (.inr (.inl (.inr j)))) = false
    simp [next, gate]

/-- The registers after a step that reads. -/
def fetched (m : Memory 260) (z : Fin N → Bool) : Fin N → Bool :=
  setData (Embedding.inl.trans e.toEmbedding) (next e z) (m fun i => next e z (e (.inl (.inl i))))

theorem fetched_other (m z) {w : Register} (other : ∀ b, w ≠ .inl (.inr (.inr b))) : fetched e m z (e w) = next e z (e w) :=
  Shared.Quantum.overwrite_of_notMem _ _ _ fun ⟨b, same⟩ => other b (e.injective same).symm

/-- After `s` steps the tape holds the end of the string `σ`. -/
def After (σ : ℕ → Bool) (s : ℕ) (z : Fin N → Bool) : Prop :=
  (∀ i, z (e (.inl (.inl i))) = decide (i.val < s)) ∧ ∀ q < 64 * (s - 1), z (e (tape q)) = σ (64 * (19 - s) + q)

variable {e} {σ : ℕ → Bool} {m : Memory 260} (stored : ∀ s ≤ 19, (m fun i => decide (i.val < s)) = fun b => σ (64 * (19 - s) + b.val))

theorem After.clock {s z} (h : After e σ s z) (i : Fin 260) : next e z (e (.inl (.inl i))) = decide (i.val < s + 1) := by
  simp only [next, Equiv.symm_apply_apply, gate, h.1, ← Bool.decide_or, decide_eq_decide]; omega

include stored

theorem After.succ {s z} (h : After e σ s z) (early : s < 19) : After e σ (s + 1) (fetched e m z) := by
  refine ⟨fun i => (fetched_other e m z (by simp)).trans (h.clock i), fun q filled => ?_⟩
  unfold tape
  split_ifs with new
  · refine (congrFun (dataOf_setData (Embedding.inl.trans e.toEmbedding) _ _) ⟨q, new⟩).trans ?_
    simp only [h.clock, stored _ early]
  · rw [fetched_other e m z (by simp)]
    simp only [next, Equiv.symm_apply_apply, gate]
    rw [h.2 _ (by omega)]
    exact congrArg σ (by omega)

theorem After.run (H : Hash) (deliver) {r : ℕ} (le : r ≤ 17) {z} (h : After e σ (18 - r) z) :
    (reader e format room efficient).run H deliver (1025 + r) 1 (z, m) =
      if σ 0 ^^ H (fun i => σ (i + 64)) ⟨512, by omega⟩ then 1 else 0 := by
  have reads (t) (z : Fin N → Bool) (started : z (e (.inl (.inl 0)))) : (reader e format room efficient).run H deliver (t + 1) 1 (z, m) =
      (reader e format room efficient).run H deliver (if next e z (e (.inl (.inl 18))) then t - 1023 else t) 1
        (if next e z (e (.inl (.inl 18))) ∧ 1023 ≤ t then
          extend (fun i => e (.inr (.inl (.inr i)))) (H fun i => fetched e m z (e (.inr (.inl (.inl i))))) (fetched e m z)
        else fetched e m z, m) := by
    have zero (w) : next e z (e (.inl (.inr w))) = false := by simp [next, gate]
    have access : accessAt (Embedding.inl.trans e.toEmbedding) (next e z, m) = (fetched e m z, m) := by simp [accessAt, Memory.access, zero]; rfl
    have flags : next e z (e (.inr (.inr (some false)))) = false ∧ next e z (e (.inr (.inr none))) = false := by simp [next, gate, started]
    rw [ClassicalProcessor.run]
    simp [Processor.timeLeft, Processor.queries, flags, access, Law.ex_const, comp_def]
  induction r generalizing z with
  | succ r ih =>
    have waits : next e z (e (.inl (.inl 18))) = false := (h.clock 18).trans (decide_eq_false (by omega))
    rw [← add_assoc, reads _ _ ((h.1 0).trans (decide_eq_true (by omega)))]
    simp only [waits, Bool.false_eq_true, false_and, ite_false]
    exact ih (by omega) ((by omega : 18 - (r + 1) + 1 = 18 - r) ▸ h.succ stored (by omega))
  | zero =>
    obtain ⟨clock, filled⟩ := h.succ stored (by omega)
    have input (i : Fin 1088) : fetched e m z (e (.inr (.inl (.inl i)))) = σ (i + 64) := by
      simpa [tape, Nat.mod_eq_of_lt i.2] using filled (i + 64) (by omega)
    have kept (v : Block) (y : Fin N → Bool) (w) : extend (fun i => e (.inr (.inl (.inr i)))) v y (e (.inl w)) = y (e (.inl w)) :=
      extend_apply' _ _ _ (by simp)
    have answer := Injective.extend_apply (f := fun i => e (.inr (.inl (.inr i)))) (γ := Bool) (fun _ _ h => by simpa using h)
    rw [reads 1024 _ (h.1 0), h.clock, ite_eq_left (by decide), ite_eq_left (by decide), reads 0 _ ((kept ..).trans (clock 0))]
    simp only [Nat.zero_sub, ite_self, ClassicalProcessor.run, show ¬1023 ≤ 0 by decide, and_false, ite_false, input]
    refine congrArg (fun b : Bool => if b then (1 : ℝ) else 0) ((fetched_other e m _ (by simp)).trans ?_)
    simp only [next, Equiv.symm_apply_apply, gate, answer]
    rw [show tape 0 = .inl _ from dite_eq_left (by decide), kept, ← show fetched e m z (e (tape 0)) = σ 0 from filled 0 (by decide)]; rfl

end

/-- Any input and bit that a small circuit computes from a session can be read, hashed and compared. -/
theorem exists_reader {In : Type} [Bits In] {input : In → Block} {extra : In → Bool} (first : HasCirc input (2 ^ 40)) (second : HasCirc extra (2 ^ 40)) :
    ∃ E : ClassicalProcessor 260 In, E.Plain ∧ E.cells = 2 ^ 19 ∧ (∀ x i, (E.format x i).isSome) ∧ E.table.used = 0 ∧ ∀ H shown,
      E.strategy 1043 1 H shown = if extra (shown 0 false) ^^ (H (input (shown 0 false))).key 0 then 1 else 0 := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Register
  obtain ⟨cells, size⟩ : ∃ cells : ℕ, cells = 2 ^ 19 := ⟨_, rfl⟩
  let σ (x : In) (q : ℕ) : Bool := if q < 64 then extra x else input x ⟨(q - 64) % 1088, by omega⟩
  have bits (q) : HasCirc (fun x => σ x q) (2 ^ 40) := by
    by_cases h : q < 64 <;> simp only [σ, h, ite_true, ite_false]
    exacts [second, Circuit.entry first _]
  have ends (x) : σ x 0 = extra x ∧ (fun i : Fin 1088 => σ x (i + 64)) = input x := ⟨rfl, funext fun i => by simp [σ, Nat.mod_eq_of_lt i.2]⟩
  clear_value σ
  refine ⟨reader e (fun x (i : Fin cells) => some fun b => σ x (64 * (19 - (i.val + 1).log2) + b)) (by omega) (by circuit), reader_plain .., size, fun _ _ => rfl,
    by simp [Memory.used], fun H shown => ?_⟩
  have flags : next e (fun _ => false) (e (.inr (.inr (some false)))) = true ∧ next e (fun _ => false) (e (.inr (.inr none))) = false := by
    simp [next, gate]
  rw [ClassicalProcessor.strategy, ClassicalProcessor.run]
  have started : After e (σ (shown 0 false)) 0 fun _ => false := ⟨by simp, by simp⟩
  simp only [Law.ex_const, Processor.timeLeft, Processor.queries, flags, started.clock, show decide ((18 : Fin 260).val < 0 + 1) = false by decide,
    Bool.false_and, Bool.false_eq_true, ite_true, ite_false, comp_def]
  refine (After.run (σ := σ (shown 0 false)) (r := 17) _ _ _ (fun s le => ?_) H _ le_rfl ⟨started.clock, by simp⟩).trans
    (by simp only [ends]; rfl)
  have number : (Nat.ofBits fun i : Fin 260 => decide (i.val < s)) = 2 ^ s - 1 := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_ofBits, Nat.testBit_two_pow_sub_one]
    split_ifs
    exacts [rfl, (decide_eq_false (by omega)).symm]
  have inside : 2 ^ s - 1 < cells := by have := Nat.pow_le_pow_right two_pos le; omega
  have zero (k) : (Nat.ofBits fun _ : Fin k => false) = 0 := by simpa [Nat.zero_mod] using Nat.ofBits_testBit 0 k
  simp [Delivery.write, Delivery.cell, Processor.deliveries, number, zero, inside, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.log2_two_pow]

theorem exists_breaker : ∃ E : ClassicalProcessor 260 (implementation.Transcript × Option Key),
    E.Plain ∧ implementation.Compact E.format ∧ E.table.used = 0 ∧ sessionAdvantage implementation (E.strategy 1043 1) = 1 / 2 := by
  have hashed : HasCirc (fun y : Salt × (Fin 256 → Bool) => keyInput 0 y.1 y.2) 0 := by
    have : HasCirc (fun y : Salt × (Fin 256 → Bool) => Fin.append (Fin.append ![false, false, false, false] y.1)
      fun i : Fin 828 => if h : i < 256 then y.2 ⟨i, h⟩ else false) 0 := by circuit
    exact this
  obtain ⟨E, plain, size, written, table, compares⟩ := exists_reader (In := implementation.Transcript × Option Key)
    (input := fun x => keyInput 0 (((x.1 0).getD default).2.getD default).1 ((x.1 0).getD default).1) (extra := fun x => x.2.getD default 0)
    (by circuit) (Circuit.entry (f := fun x : implementation.Transcript × Option Key => x.2.getD default) (by circuit) 0)
  refine ⟨E, plain, fun _ _ => ⟨E.cells, fun i => iff_of_true (written ..) i.2, by split_ifs <;> omega⟩, table, ?_⟩
  refine Eq.trans ?_ (Compares.advantage (eve := fun H t keys => E.strategy 1043 1 H fun j _ => (t j, keys j true))
    fun H t keys x salt tags key shown tested => by simp only [compares, shown, tested, Option.getD_some])
  simp only [sessionAdvantage, Implementation.advantage, sessionGame, Implementation.game, compares]
  simp

/-- **A processor of 1043 steps breaks the protocol in which Bob sends his bits.** -/
theorem _root_.EKEX.processor_breaks_leaky : ∃ E : ClassicalProcessor 260 (implementation.Transcript × Option Key),
    implementation.Compact E.format ∧ E.table.used = 0 ∧ sessionAdvantage implementation (E.strategy 1043 1) = 1 / 2 :=
  exists_breaker.imp fun _ h => h.2

/-- **So does a quantum processor,** over any gate set. -/
theorem _root_.EKEX.quantum_processor_breaks_leaky (G : EKEX.GateSet) : ∃ E : QuantumProcessor G 260 (implementation.Transcript × Option Key),
    implementation.Compact E.format ∧ E.table.used = 0 ∧ sessionAdvantage implementation (E.strategy .classical 1043 1) = 1 / 2 := by
  obtain ⟨E, plain, compact, table, wins⟩ := exists_breaker
  obtain ⟨Q, same, format, runs⟩ := plain.exists_quantum G
  refine ⟨Q, ?_, same ▸ table, (congrArg _ (funext₂ (runs .classical 1043 1))).trans wins⟩
  exact (congrArg (fun d : Σ c, implementation.Transcript × Option Key → Delivery c => implementation.Compact d.2) format).mpr compact

end EKEX.Leaky
