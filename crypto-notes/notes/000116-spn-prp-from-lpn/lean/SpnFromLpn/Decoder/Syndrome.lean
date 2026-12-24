import SpnFromLpn.Decoder.Replay
import SpnFromLpn.Decoder.Segments
import SpnFromLpn.Decoder.Shares

/-!
# The syndrome (Step 3)

There are `T` segments of `Λ` intervals, and each interval has `L` positions. Every position is labeled with an instruction.
The syndrome gives the target, and it answers questions of the form "Does some error lie in an interval that passes this
test, and have that property?". These answers take the place of the paper's records.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset

/-- What can be asked about an error. -/
inductive Question (ρ : Type) (T L : ℕ)
  /-- Is `v` the `b`th digit of the number of its interval? -/
  | digit (b : Fin T) (v : Bool)
  /-- Is it in the segment `k`? -/
  | segment (k : Fin T)
  /-- In its interval, does the label of the position `o` have a 1 as its `b`th digit? -/
  | label (o : Fin L) (b : Fin T)
  /-- Is it the error of the `i`th parity at the position `o` of its interval? -/
  | error (o : Fin L) (i : ρ)

/-- The bits of the syndrome: one for each possible target, and one for each question, test of intervals and test of
errors. -/
abbrev Entry (Γ ρ : Type) (T L : ℕ) : Type := Γ ⊕ Question ρ T L × Test T × Test T

/-- The bits that the programs read. Each has an extra sample of its own. -/
abbrev Wire (Γ ρ : Type) (T L : ℕ) : Type := Entry Γ ρ T L × Copy T

/-- An interval, a position in it and one of its parities. -/
abbrev Coordinate (ρ : Type) (T Λ L : ℕ) : Type := Fin (T * Λ) × Fin L × ρ

/-- An instruction for each position of each interval. -/
abbrev Labels (Γ ρ : Type) (T Λ L : ℕ) : Type := Fin (T * Λ) → Fin L → Instruction Γ ρ (Wire Γ ρ T L)

variable {Γ ρ ι : Type} {T Λ L : ℕ}

/-! ## Sizes -/

theorem Question.exists_surjective (ρ : Type) (T L : ℕ) :
    ∃ f : Fin T × Bool ⊕ Fin T ⊕ Fin L × Fin T ⊕ Fin L × ρ → Question ρ T L, Function.Surjective f :=
  ⟨Sum.elim (fun p => .digit p.1 p.2) (Sum.elim .segment (Sum.elim (fun p => .label p.1 p.2) fun p => .error p.1 p.2)), fun
    | .digit b v => ⟨.inl (b, v), rfl⟩
    | .segment k => ⟨.inr (.inl k), rfl⟩
    | .label o b => ⟨.inr (.inr (.inl (o, b))), rfl⟩
    | .error o i => ⟨.inr (.inr (.inr (o, i))), rfl⟩⟩

/-- An instruction is a triple. -/
def Instruction.equiv : Instruction Γ ρ ι ≃ Γ × (ρ → F2) × Option ι :=
  ⟨fun a => (a.order, a.cut, a.reads), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

variable [Fintype Γ] [Fintype ρ]

instance : Fintype (Question ρ T L) :=
  @Fintype.ofFinite _ ((Question.exists_surjective ρ T L).elim fun f hf => .of_surjective f hf)

instance [Finite ι] : Finite (Instruction Γ ρ ι) := .of_equiv _ Instruction.equiv.symm

/-! ## Contents -/

/-- The answer to a question about an error at the coordinate `z`. -/
def Question.Holds (labels : Labels Γ ρ T Λ L) (z : Coordinate ρ T Λ L) : Question ρ T L → Prop
  | .digit b v => z.1.val.testBit b = v
  | .segment k => block z.1 = k
  | .label o b => (number (labels z.1 o)).testBit b
  | .error o i => z.2 = (o, i)

open Classical in
/-- The syndrome of the errors `e`, with the target `g`. It is affine in `e`. -/
def syndrome (g : Γ) (labels : Labels Γ ρ T Λ L) (e : Coordinate ρ T Λ L → F2) : Entry Γ ρ T L → F2
  | .inl γ => if g = γ then 1 else 0
  | .inr (q, y, y') => parity (fun z => Passes y z.1 ∧ q.Holds labels z) e y'

/-- The intervals that contain an error. -/
def damaged (e : Coordinate ρ T Λ L → F2) : Finset (Fin (T * Λ)) := image Prod.fst {z | e z ≠ 0}

theorem mem_damaged {e : Coordinate ρ T Λ L → F2} {I : Fin (T * Λ)} : I ∈ damaged e ↔ ∃ c, e (I, c) ≠ 0 := by
  simp only [damaged, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨z, h, eq⟩ => eq ▸ ⟨z.2, h⟩, fun ⟨c, h⟩ => ⟨(I, c), h, rfl⟩⟩

theorem card_damaged_le (e : Coordinate ρ T Λ L → F2) : #(damaged e) ≤ hammingNorm e := card_image_le

/-- The syndrome depends on the labels of the damaged intervals only. -/
theorem syndrome_congr (g : Γ) {labels labels' : Labels Γ ρ T Λ L} {e : Coordinate ρ T Λ L → F2}
    (same : ∀ I ∈ damaged e, labels I = labels' I) : syndrome g labels e = syndrome g labels' e := by
  funext p
  obtain γ | ⟨q, y, y'⟩ := p
  · rfl
  · refine parity_congr (fun z hz => and_congr_right' ?_) y'
    cases q <;> simp only [Question.Holds, same z.1 (mem_damaged.2 ⟨z.2, hz⟩)]

/-- The string `w` answers yes to the question `q` about the intervals that pass the test `y`. -/
def Yes (w : Wire Γ ρ T L → F2) (q : Question ρ T L) (y : Test T) : Prop := ∃ y', ReadsOne fun c => w (.inr (q, y, y'), c)

/-- The alarm of the segment `k` sounds. -/
def Alarm (w : Wire Γ ρ T L → F2) (k : Fin T) : Prop := ∃ y, Yes w (.segment k) y

/-- What a decoder may face: fewer than `T` errors, any labels, and a noisy encoding of the syndrome. -/
structure Situation (Γ ρ : Type) [Fintype Γ] [Fintype ρ] (T Λ L : ℕ) where
  target : Γ
  labels : Labels Γ ρ T Λ L
  errors : Coordinate ρ T Λ L → F2
  word : Wire Γ ρ T L → F2
  few : hammingNorm errors < T
  encodes : ∀ p, ReadsOne (fun c => word (p, c)) ↔ syndrome target labels errors p = 1

/-- `T` digits are enough for everything that has to be numbered. -/
structure Numbered (Γ ρ : Type) (T Λ L : ℕ) : Prop where
  intervals : T * Λ ≤ 2 ^ T
  coordinates : Nat.card (Coordinate ρ T Λ L) ≤ 2 ^ T
  instructions : Nat.card (Instruction Γ ρ (Wire Γ ρ T L)) ≤ 2 ^ T

namespace Situation
variable (s : Situation Γ ρ T Λ L)

/-- The effect on the cards of the position `o` of the interval `I`: its errors are added to its instruction. -/
def factor [Group Γ] (τ : (ρ → F2) → Γ) (I : Fin (T * Λ)) (o : Fin L) : Γ :=
  exchange τ (s.labels I o).order ((fun i => s.errors (I, o, i)) + (s.labels I o).switch s.word)

theorem yes_iff (small : Numbered Γ ρ T Λ L) (q : Question ρ T L) (y : Test T) :
    Yes s.word q y ↔ Found y (damaged s.errors) fun I => ∃ c, s.errors (I, c) ≠ 0 ∧ q.Holds s.labels (I, c) := by
  simp only [Yes, s.encodes, syndrome, exists_parity_iff small.coordinates s.few.le]
  exact ⟨fun ⟨z, hz, passes, h⟩ => ⟨z.1, mem_damaged.2 ⟨z.2, hz⟩, passes, z.2, hz, h⟩,
    fun ⟨I, _, passes, c, hz, h⟩ => ⟨(I, c), hz, passes, h⟩⟩

/-- An alarm sounds exactly if its segment has an error. -/
theorem alarm_iff (small : Numbered Γ ρ T Λ L) (k : Fin T) : Alarm s.word k ↔ ¬Clean (damaged s.errors) k := by
  simp only [Alarm, s.yes_iff small]
  refine ⟨fun ⟨_, I, hI, _, _, _, h⟩ clean => clean I hI h, fun hit => by_contra fun silent => hit fun I hI h => ?_⟩
  obtain ⟨y, -, alone⟩ := exists_isolates ((Nat.card_fin _).le.trans small.intervals) ((card_damaged_le _).trans s.few.le) hI
  obtain ⟨c, hc⟩ := mem_damaged.1 hI
  exact silent ⟨y, I, hI, (alone I hI).2 rfl, c, hc, h⟩

end Situation
end SpnFromLpn.Decoder
