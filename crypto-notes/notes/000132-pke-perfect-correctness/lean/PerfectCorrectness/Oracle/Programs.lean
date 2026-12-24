import PerfectCorrectness.Oracle.ShortLists
import PerfectCorrectness.Relativized
import Shared.Cryptography.ExtraGates.Rules
import Shared.Cryptography.Ideal.Simulation

/-!
# There are few small attackers

The paper's set `𝒟_ℓ` consists of the small oracle circuits, each together with a short list of changes to the oracle. To
count them, we write a circuit as a list of instructions.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography

/-- A gate with two arguments, or a question to the oracle whose bits are wires, each negated or not. -/
abbrev Instruction (V : Type) (Q : ℕ) : Type := (F2 → F2 → F2) × V × V ⊕ Short (V × F2) Q

/-- A wire is an input, a constant or one of `Q` registers. -/
abbrev Wire (X : Type) [Bits X] (Q : ℕ) : Type := Idx X ⊕ F2 ⊕ Fin Q

variable {V X : Type} [Bits X] {Q : ℕ}

def Instruction.eval (value : V → F2) (O : Oracle) : Instruction V Q → F2
  | .inl (op, a, b) => op (value a) (value b)
  | .inr question => if O (question.1.map fun p => value p.1 + p.2 = 1) then 1 else 0

/-- The values of the wires after a program. The head of the list is the last instruction, with the register that it
writes. -/
def execute (x : X) (O : Oracle) : List (Fin Q × Instruction (Wire X Q) Q) → Wire X Q → F2
  | [] => Sum.elim (bit · x) (Sum.elim id 0)
  | (r, I) :: rest => open Classical in Function.update (execute x O rest) (.inr (.inr r)) (I.eval (execute x O rest) O)

theorem hasQueries_execute (x : X) (program : List (Fin Q × Instruction (Wire X Q) Q)) :
    HasQueries (execute x · program) program.length := by
  induction program with
  | nil => exact .const (execute x default [])
  | cons head rest ih =>
    obtain ⟨r, I⟩ := head
    have last (value : Wire X Q → F2) : HasQueries (I.eval value) 1 := by
      obtain ⟨op, a, b⟩ | question := I
      exacts [.const (op (value a) (value b)), (HasQueries.query _).map fun b : Bool => if b then (1 : F2) else 0]
    exact open Classical in ih.bind fun value => (last value).map (Function.update value (.inr (.inr r)))

/-- The program for a circuit of size `n` only asks about strings of at most `n` bits. -/
theorem exists_program {O O' : Oracle} {n : ℕ} {S : Set (X → F2)}
    (circuit : AddGatesWith O.gates (inputs X) n S) (small : n ≤ Q)
    (same : ∀ w, w.length ≤ n → O' w = O w) : ∃ program : List (Fin Q × Instruction (Wire X Q) Q), program.length ≤ n ∧
      ∀ f ∈ S, ∃ v, (∀ r : Fin Q, v = .inr (.inr r) → r < n) ∧ ∀ x, execute x O' program v = f x := by
  let Computed (n : ℕ) (program) (f : X → F2) : Prop :=
    ∃ v : Wire X Q, (∀ r : Fin Q, v = .inr (.inr r) → r < n) ∧ ∀ x, execute x O' program v = f x
  have step {n n' S program f} (I : Instruction (Wire X Q) Q) (lt : n < n') (small : n' ≤ Q) (short : program.length ≤ n)
      (old : ∀ f ∈ (S : Set (X → F2)), Computed n program f) (new : ∀ x, I.eval (execute x O' program) O' = f x) :
      ∃ program, program.length ≤ n' ∧ ∀ g ∈ insert f S, Computed n' program g := by
    refine ⟨(⟨n, by omega⟩, I) :: program, short.trans_lt lt, ?_⟩
    rintro g (rfl | hg)
    · exact ⟨.inr (.inr ⟨n, by omega⟩), by rintro _ ⟨⟩; exact lt, fun x => by simp [execute, new]⟩
    · obtain ⟨v, early, value⟩ := old g hg
      have kept : v ≠ .inr (.inr ⟨n, by omega⟩) := fun h => lt_irrefl n (early _ h)
      exact ⟨v, fun r h => (early r h).trans lt, fun x => by simp [execute, kept, value]⟩
  induction circuit with
  | start =>
    refine ⟨[], le_rfl, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨.inl i, by simp, fun _ => rfl⟩, ⟨.inr (.inl c), by simp, fun _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨program, short, old⟩ := ih (by omega) fun w h => same w (by omega)
    obtain ⟨a, -, ha⟩ := old _ ha
    obtain ⟨b, -, hb⟩ := old _ hb
    exact step (.inl (op, a, b)) (Nat.lt_succ_self _) small short old fun x => by rw [Instruction.eval, ha, hb]
  | extra _ k g a neg earlier asks ha ih =>
    obtain ⟨program, short, old⟩ := ih (by omega) fun w h => same w (by omega)
    obtain ⟨rfl, asks⟩ := asks
    obtain rfl | pos := k.eq_zero_or_pos
    · -- A gate without inputs is free, but it is a constant.
      refine ⟨program, short, ?_⟩
      rintro f (rfl | hf)
      exacts [old _ (earlier.subset (.inr ⟨g 0, funext fun _ => congrArg g (Subsingleton.elim _ _)⟩)), old f hf]
    choose v _ hv using fun i => old _ (ha i)
    refine step (.inr ⟨List.ofFn fun i => (v i, neg i), by rw [List.length_ofFn]; omega⟩)
      (by omega) small short old fun x => ?_
    rw [Instruction.eval, asks, same _ (by simp)]
    simp only [List.map_ofFn, Function.comp_def, hv]

/-- On the strings of at most `S` bits, `O` differs from `B` in at most `k` places. -/
def FewChanges (B O : Oracle) (S k : ℕ) : Prop :=
  ∃ Δ : Finset (List Bool), Δ.card ≤ k ∧ ∀ w, w.length ≤ S → O w ≠ B w → w ∈ Δ

theorem FewChanges.exists_list {B O : Oracle} {S : ℕ} (h : FewChanges B O S Q) (small : S ≤ Q) :
    ∃ flips : Short (Short Bool Q) Q, ∀ w, w.length ≤ S → (B w ^^ decide (w ∈ flips.1.map Subtype.val)) = O w := by
  obtain ⟨Δ, few, covers⟩ := h
  let changed := Δ.toList.filter fun w => w.length ≤ S ∧ O w ≠ B w
  refine ⟨⟨changed.attachWith _ fun w hw => (of_decide_eq_true (List.mem_filter.1 hw).2).1.trans small, ?_⟩, fun w hw => ?_⟩
  · rw [List.length_attachWith]
    exact (List.length_filter_le _ _).trans (by simpa using few)
  · have mem : w ∈ changed ↔ O w ≠ B w := by simpa [changed, hw] using covers w hw
    simp only [List.attachWith_map_subtype_val, mem]
    cases O w <;> cases B w <;> rfl

/-- A circuit of size `Q` whose oracle has been changed in `Q` places is one of `2 ^ poly(Q)` algorithms, each of which asks
the unchanged oracle `Q` questions. -/
theorem exists_descriptions (large : 16 ≤ Q) (narrow : len X ≤ Q) :
    ∃ (Z : Type) (_ : Finite Z) (run : Z → X → Oracle → F2), Fits Q 11 Z ∧ (∀ z x, HasQueries (run z x) Q) ∧
      ∀ B O, ∀ S ≤ Q, FewChanges B O S Q → ∀ D, HasCircWith O.gates D S → ∃ z, ∀ x, run z x B = D x := by
  have two : 2 ≤ Q := by omega
  have bit : Fits Q 1 F2 := .of_card_le (by simpa using two)
  have register : Fits Q 1 (Fin Q) := .of_card_le (by simp)
  have wire : Fits Q 3 (Wire X Q) := (Fits.of_card_le narrow).sum two (bit.sum two register)
  have instruction : Fits Q 7 (Instruction (Wire X Q) Q) :=
    ((Fits.of_card_le (by simpa using large)).prod two (wire.prod two wire)).sum two ((wire.prod two bit).short two)
  have flips : Fits Q 5 (Short (Short Bool Q) Q) := ((Fits.of_card_le (by simpa using two)).short two).short two
  refine ⟨Short (Fin Q × Instruction (Wire X Q) Q) Q × Wire X Q × Short (Short Bool Q) Q, inferInstance,
    fun z x B => execute x (fun w => B w ^^ decide (w ∈ z.2.2.1.map Subtype.val)) z.1.1 z.2.1,
    ((register.prod two instruction).short two).prod two (wire.prod two flips),
    fun z x => ?_, fun B O S small changes D hD => ?_⟩
  · exact (((hasQueries_execute x z.1.1).map (· z.2.1)).comp fun w =>
      (HasQueries.query w).map (· ^^ decide (w ∈ z.2.2.1.map Subtype.val))).mono (by simpa using z.1.2)
  · obtain ⟨flips, same⟩ := changes.exists_list small
    obtain ⟨n, hn, wires, circuit, mem⟩ := hasCircWith_F2.1 hD
    obtain ⟨program, short, computes⟩ := exists_program circuit (hn.trans small) fun w hw => same w (hw.trans hn)
    obtain ⟨v, -, value⟩ := computes D mem
    exact ⟨(⟨program, by omega⟩, v, flips), value⟩

end PerfectCorrectness.Separation
