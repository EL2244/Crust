import Vrf.Symmetric.Sharp.Main
import Vrf.Symmetric.ManyIdeal.Witness.Games
/-! # The premises hold together, for the 136-bit key and the 128-bit form -/
noncomputable section
namespace Vrf.Symmetric.Sharp.Witness
open Classical Vrf.Core Vole AsconVrf
open Common hiding right Block
section
variable {Q α : Type} {A : Q → Type}
/-- The calls of l in turn, and then the result a. -/
def visits (a : α) : List Q → Prog Q A α | [] => .ret a | c :: l => .ask c fun _ => visits a l
theorem calls_visits {o : Q → Bool} {a : α} {l : List Q} {n} (h : (l.map fun c => (o c).toNat).sum ≤ n) : Law.Calls o (visits (A := A) a l) n := by
  induction l generalizing n with
  | nil => trivial
  | cons c l ih => exact ⟨(Nat.le_add_right ..).trans h, fun _ => ih (Nat.le_sub_of_add_le' h)⟩
theorem ends_visits {T : α → Prop} {a : α} (h : T a) (l : List Q) : Ends T (visits (A := A) a l) := by
  induction l with
  | nil => exact h
  | cons c l ih => exact fun _ => ih
theorem leaves_visits {T : α → Prop} {a : α} (h : T a) (l : List Q) : Leaves T (visits (A := A) a l) := by
  induction l with
  | nil => exact h
  | cons c l ih => exact fun _ => ih
end
abbrev In := Bits (Fin 256)
/-- A side world with one further random oracle. -/
abbrev Side : In → Type := fun _ => In
abbrev side : Env In Side := .random fun _ => unif In
abbrev long := mode (V := Side) direct In (·.elim)
abbrev keyed := keyedOn (V := Side) direct In (·.elim)
/-- The general bounds at the 136-bit key, for one owner and for two: the mode, and players with a call of P, a hash, a request, and a guess or a test. -/
def Modes : Prop := long.Ok (law _ In) ∧ long.Apart ∧ Whole side ∧ long.Load 3 2 load ∧ long.LoadAny 3 2 3 2 loadAny ∧ long.Guess (1 / 2 ^ 128) ∧
  (let B : long.keyed.values.guessing.Player (List (Bits (Fin 128))) := fun pk =>
      visits [0] [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk, 0)))), .inr (.output 0), .inr (.act (.inr (1, 0)))];
    Ideal.Mode.Spends B 1 2 1 ∧ (∀ pk, Law.Calls Ideal.Mode.guesses (B pk) 1) ∧ ∀ pk, Leaves (·.length ≤ 1) (B pk)) ∧
  (let B : long.keyed.tested.Player Prop := fun pk =>
      visits True [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk, 0)))), .inr (.output 0), .inr (.peek 0)];
    Ideal.Mode.Spends B 2 2 1) ∧
  (let B : (long.keyed.crowd 2).values.guessing.Player (List (Fin 2 × Bits (Fin 128))) := fun pk =>
      visits [(1, 0)] [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk 0, 0)))), .inr (.output (0, 0)), .inr (.act (.inr ((1, 0), 0)))];
    Ideal.Mode.Spends B 1 2 1 ∧ (∀ pk, Law.Calls Ideal.Mode.guesses (B pk) 1) ∧ ∀ pk, Leaves (·.length ≤ 1) (B pk)) ∧
  let B : (long.keyed.testedAny 2).Player Prop := fun pk =>
    visits True [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk 0, 0)))), .inr (.output (0, 0)), .inr (.peek (1, 0))];
  Ideal.Mode.Spends B 2 2 1
theorem modes : Modes := by
  obtain ⟨a, b, c, d⟩ := Ideal.Many.Witness.meets In _ Side
  refine ⟨a, b, Proof.whole_random _, (loads In).1, c, d, ⟨⟨?_, ?_, ?_⟩, ?_, fun _ => leaves_visits (by exact le_rfl) _⟩, ⟨?_, ?_, ?_⟩,
    ⟨⟨?_, ?_, ?_⟩, ?_, fun _ => leaves_visits (by exact le_rfl) _⟩, ?_, ?_, ?_⟩ <;> exact fun _ => calls_visits le_rfl
/-- The same players in the games of the Ascon VRF and of the 128-bit form, where three keys rarely share an image. -/
def Figures : Prop := Whole side ∧ fat direct In (·.elim) side ≤ 1 / 2 ^ 234 ∧
  (let B : keyed.values.guessing.Player (List (Bits (Fin 128))) := fun pk =>
      visits [0] [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk, 0)))), .inr (.output 0), .inr (.act (.inr (1, 0)))];
    ∀ pk, Law.Calls onP (B pk) 1 ∧ Law.Calls onH (B pk) 2 ∧ Law.Calls requests (B pk) 1 ∧ Law.Calls guesses (B pk) 1 ∧ Leaves (·.length ≤ 1) (B pk)) ∧
  (let B : keyed.tested.Player Prop := fun pk =>
      visits True [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk, 0)))), .inr (.output 0), .inr (.peek 0)];
    ∀ pk, Law.Calls onP (B pk) 2 ∧ Law.Calls onH (B pk) 2 ∧ Law.Calls requests (B pk) 1) ∧
  (let B : (keyed.crowd 2).values.guessing.Player (List (Fin 2 × Bits (Fin 128))) := fun pk =>
      visits [(1, 0)] [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk 0, 0)))), .inr (.output (0, 0)), .inr (.act (.inr ((1, 0), 0)))];
    Classic B 1 2 1 1 1) ∧
  (let B : (keyed.testedAny 2).Player Prop := fun pk =>
      visits True [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk 0, 0)))), .inr (.output (0, 0)), .inr (.peek (1, 0))];
    ∀ pk, Law.Calls onP (B pk) 2 ∧ Law.Calls onH (B pk) 2 ∧ Law.Calls requests (B pk) 1) ∧
  let B : (AsconVrf.short In Side).keyed.values.guessing.Player (List (Ascon.Key Math.F2)) := fun pk =>
    visits [0] [.inl (.inr (true, 0)), .inl (.inl (.inl (.inr (pk, 0)))), .inr (.output 0), .inr (.act (.inr (1, 0)))];
  Ideal.Mode.Spends B 1 2 1 ∧ (∀ pk, Law.Calls Ideal.Mode.guesses (B pk) 1) ∧ ∀ pk, Leaves (·.length ≤ 1) (B pk)
theorem figures : Figures :=
  ⟨Proof.whole_random _, (Ideal.Main.thin In).1 _ _ _,
    fun _ => ⟨calls_visits le_rfl, calls_visits le_rfl, calls_visits le_rfl, calls_visits le_rfl, leaves_visits (by exact le_rfl) _⟩,
    fun _ => ⟨calls_visits le_rfl, calls_visits le_rfl, calls_visits le_rfl⟩,
    fun _ => ⟨calls_visits le_rfl, calls_visits le_rfl, calls_visits le_rfl, calls_visits le_rfl, leaves_visits (by exact le_rfl) _⟩,
    fun _ => ⟨calls_visits le_rfl, calls_visits le_rfl, calls_visits le_rfl⟩,
    ⟨fun _ => calls_visits le_rfl, fun _ => calls_visits le_rfl, fun _ => calls_visits le_rfl⟩, fun _ => calls_visits le_rfl,
    fun _ => leaves_visits (by exact le_rfl) _⟩
/-- A mode with no key added at the end: the 128-bit form, with the key on the input alone. -/
theorem unmasked : ∃ M : Ideal.Mode (Z := Math.Bits 128 ⊕ (Math.Bits 128 × Block) × In) (fun _ => Block) Side (Ascon.Key Math.F2),
    M.Ok (fun _ => unif Block) ∧ M.out = 0 ∧ Nonempty M.In ∧ Whole side :=
  have ok := (Ideal.Main.short In _ Side side).1
  ⟨{ AsconVrf.short In Side with out := 0 }, ⟨ok.inn, ok.inputs, ok.seeds, ok.hashes, ok.plain, ok.onto, ok.commits⟩, rfl, ⟨0⟩, Proof.whole_random _⟩
end Vrf.Symmetric.Sharp.Witness
