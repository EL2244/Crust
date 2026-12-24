import PathHiding.CodeLengths
import PathHiding.Statements.Steps
import PathHiding.Trees.Renaming
import Shared.Complexity.PolyTime.Bridge

/-!
# Theorem 11.1 for any tree program that runs in small time

This is the form in which the theorem is applied. The program's states may be tuples, and its circuits need not be named.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

/-- The obfuscator compresses, and it takes circuits as large as the `k`-th power of the other parameters. -/
structure Primitives.Suffice (I : Primitives) (k : ℕ) : Prop where
  large : (I.l + I.N + I.G.1 + 2) ^ k ≤ I.s
  compressing : I.s * I.O.work ≤ 2 ^ I.l

theorem Primitives.Suffice.mono {I : Primitives} {j k : ℕ} (h : I.Suffice k) (le : j ≤ k) : I.Suffice j :=
  ⟨(Nat.pow_le_pow_right (by omega) le).trans h.large, h.compressing⟩

/-- `E` encodes `P`, with size and loss `B`, as correctly and securely as the primitives allow. -/
structure Primitives.Encode {State Out : Type} [Bits State] [Bits Out] {d : ℕ} (I : Primitives) (B : ℕ)
    (E : Encoding State Out d) (P : TreeProgram State Out) : Prop where
  size : E.HasSize B
  correct : I.O.Correct → E.Correct P
  hides : ∀ S ε, Pseudorandom (law I.G.run) (S + B) ε → I.O.Hides (S + B) ε → E.HidesPath P S (B * ε)

theorem Primitives.Encode.mono {State Out : Type} [Bits State] [Bits Out] {d B B' : ℕ} {I : Primitives}
    {E : Encoding State Out d} {P : TreeProgram State Out} (h : I.Encode B E P) (le : B ≤ B') : I.Encode B' E P :=
  ⟨h.size.mono le, h.correct, fun S ε generator obfuscator z a a' agree =>
    (h.hides S ε (Indist.mono generator (by omega) le_rfl) (fun c c' eq => (obfuscator c c' eq).mono (by omega) le_rfl)
      z a a' agree).mono le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (Indist.nonneg generator))⟩

variable {α : Type} {small e : α → Tree} {I : α → Primitives} {d : α → ℕ} {State Out : α → Type}
  [∀ a, Bits (State a)] [∀ a, Coded (State a)] [∀ a, Coded (Idx (State a))] [∀ a, AddCommGroup (State a)]
  [∀ a, LinearBits (State a)] [∀ a, Bits (Out a)] [∀ a, Coded (Out a)] [∀ a, Coded (Idx (Out a))]
  [∀ a, AddCommGroup (Out a)] [∀ a, LinearBits (Out a)] {P : ∀ a, TreeProgram (State a) (Out a)}

/-- Let the programs run in time polynomial in a code `small`, whose length does not depend on the size of the obfuscator.
Then they have encodings that run in time polynomial in that code and the primitives. -/
theorem PathHidingFromObfuscator.exists_encodings (h : PathHidingFromObfuscator) (hP : TreeProgram.Computed small P)
    (hd : PTime small d) (states : PSpace small State) (outputs : PSpace small Out)
    (short : PBound (fun a => enc ((I a).l + (I a).N + (I a).G.1)) fun a => (small a).size) (known : PTree e small)
    (hI : PTime e I) : ∃ E : ∀ a, Encoding (State a) (Out a) (d a), Encoding.Computed e E ∧
      ∃ k, ∀ a, (I a).Suffice k → (I a).Encode ((I a).bound k) (E a) (P a) := by
  obtain ⟨k, E, written, -, good⟩ := h
  obtain ⟨m, ψ, hm, hψ⟩ := outputs.exists_rename
  obtain ⟨C, φ, hC, hφ, same⟩ := hP.exists_circuits states hm hψ.fwd d
  obtain ⟨j₀, program⟩ := exists_atMost (n := fun a => (C a).size) (by unfold ProgramCircuits.size; ptime) short
  have depth (a) : d a ≤ (C a).size := by unfold ProgramCircuits.size; omega
  obtain ⟨j, needed⟩ : ∃ j, ∀ a, AtMost ((I a).l + (I a).N + (I a).G.1) j
      (((C a).size + (I a).l + (I a).N + (I a).G.1 + 2) ^ k + 4 * (d a + 1)) := by small
  let J (a : α) : Ingredients := ⟨I a, d a, m a, C a⟩
  obtain ⟨F, hF, eq⟩ : ∃ F : ∀ a, EncodingCircuits (C a).stateLength (d a) (m a), PTime e F ∧ ∀ a, F a = E (J a) :=
    ⟨_, written.ptime.pull J (hI.pair ((hd.pair (hm.pair hC)).pull id known)), fun _ => rfl⟩
  refine ⟨fun a => (F a).encoding.pullback (φ a) (ψ a), ?_, j + k, fun a suffice => ?_⟩
  · replace hφ := (hφ.pull (fun a => a) known).fwd
    replace hψ := (hψ.pull (fun a => a) known).bwd
    unfold Encoding.pullback EncodingCircuits.encoding
    constructor <;> ptime
  · have large := (needed a).le.trans (suffice.mono (j.le_add_right k)).large
    obtain ⟨size, correct, hides⟩ := good (J a) ((Nat.le_add_right ..).trans large)
      ((Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans large)).trans suffice.compressing)
    beta_reduce
    rw [eq]
    exact .mono ⟨((E (J a)).hasSize.mono size).pullback (hφ.isRenaming a).proj (hψ.isRenaming a).proj_symm,
      fun h => Encoding.Correct.pullback (same a ▸ correct h),
      fun S ε hG hO => Encoding.HidesPath.pullback (same a ▸ hides S ε hG hO)⟩ ((I a).bound_mono (k.le_add_left j))

end PathHiding
