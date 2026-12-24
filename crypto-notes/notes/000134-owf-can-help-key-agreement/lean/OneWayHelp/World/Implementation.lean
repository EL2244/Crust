import OneWayHelp.Definitions.Helper
import Shared.Probability.Uniform

/-!
# The random implementation

Section 9.1 of the paper. A secret key points to an *address*, at which every session stores an *entry*.

There is one simplification. In the paper each index is safe with probability one half. Here the indices come in pairs,
and a random one of each pair is safe. All the data of a session are then independent and uniform.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

theorem Param.large (κ : Param) : 1024 ≤ κ.val := by
  obtain ⟨k, hk, h⟩ := κ.2
  exact h ▸ Nat.pow_le_pow_right Nat.two_pos hk

theorem Param.two_pow_log2 (κ : Param) : 2 ^ κ.val.log2 = κ.val := by
  obtain ⟨k, -, h⟩ := κ.2
  rw [h, Nat.log2_two_pow]

theorem Param.two_dvd (κ : Param) : 2 ∣ κ.val := by
  obtain ⟨k, hk, h⟩ := κ.2
  exact h ▸ dvd_pow_self 2 (by omega)

/-- Each power of the parameter is at least 1024 times the one before. -/
theorem Param.pow_succ_ge (κ : Param) (i : ℕ) : 1024 * κ.val ^ i ≤ κ.val ^ (i + 1) :=
  pow_succ' κ.val i ▸ Nat.mul_le_mul_right _ κ.large

section Types
variable (κ : Param)

/-- The pairs of indices. -/
abbrev Pair : Type := Fin (κ.val ^ 8 / 2)

instance : NeZero (κ.val ^ 8 / 2) :=
  ⟨by have := Nat.le_self_pow (n := 8) (by omega) κ.val; have := κ.large; omega⟩

/-- A block for each pair: either a codeword, which fills the safe places, or the noise that fills the others. -/
abbrev Word : Type := Pair κ → Block κ
/-- The name of a codeword. -/
abbrev Label : Type := Str (κ.val ^ 10)
/-- One bit of a codeword. -/
abbrev Position : Type := Pair κ × Fin (κ.val ^ 3)
/-- The positions from which Bob computes his reply. -/
abbrev Positions : Type := Fin (κ.val ^ 5) → Position κ
/-- The part of Alice's key that randomizes her unsafe passwords. -/
abbrev Masks : Type := Index κ → Password κ
abbrev AddressA : Type := Str (κ.val ^ 10 - κ.val)
/-- An address of Bob begins with his column index. -/
abbrev AddressB : Type := Line κ × Str (κ.val ^ 5 - κ.val - 4 * κ.val.log2)
/-- What Alice's secret key determines besides her public key: an address, a row index and masks. -/
abbrev SecretA : Type := AddressA κ × Line κ × Masks κ
/-- An entry of Alice is a label and noise. -/
abbrev EntryA : Type := Label κ × Word κ
/-- An entry of Bob is a sequence of positions and a pad. -/
abbrev EntryB : Type := Positions κ × Reply κ
/-- Alice's list. -/
abbrev Listing : Type := Index κ → Password κ × Block κ
/-- A session shows Alice her row and her list. -/
abbrev AnswerA : Type := (Line κ → Option (Password κ)) × Listing κ
/-- It shows Bob his column, the index and password of the block in which each of his positions lies, and his entry. -/
abbrev AnswerB : Type := (Line κ → Option (Password κ)) × (Fin (κ.val ^ 5) → Index κ × Password κ) × EntryB κ

/-- A fixed way to pair up the indices. -/
@[irreducible] def pairing : Index κ ≃ Pair κ × Bool := Fintype.equivOfCardEq <| by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [Nat.div_mul_cancel (dvd_pow κ.two_dvd (by omega)), ← pow_add]

theorem card_str (n : ℕ) : Fintype.card (Str n) = 2 ^ n := by simp

theorem card_addressB : Fintype.card (AddressB κ) = 2 ^ (κ.val ^ 5 - κ.val) := by
  have h1 : κ.val.log2 ≤ κ.val := Nat.log2_le_self _
  have h2 : 1024 * κ.val ^ 4 ≤ κ.val ^ 5 := κ.pow_succ_ge 4
  have h3 := Nat.le_self_pow (n := 4) (by omega) κ.val
  have line : κ.val ^ 4 = 2 ^ (4 * κ.val.log2) := by rw [pow_mul', κ.two_pow_log2]
  rw [Fintype.card_prod, Fintype.card_fin, card_str]
  calc _ = 2 ^ (4 * κ.val.log2) * 2 ^ (κ.val ^ 5 - κ.val - 4 * κ.val.log2) := by rw [← line]
    _ = _ := by rw [← pow_add]; congr 1; omega

instance : Nonempty (KeyA κ ≃ PublicKey κ × SecretA κ) := ⟨Fintype.equivOfCardEq <| by
  have h := Nat.le_self_pow (n := 10) (by omega) κ.val
  have line : Fintype.card (Line κ) = 2 ^ (4 * κ.val.log2) := by rw [pow_mul', κ.two_pow_log2, Fintype.card_fin]
  have masks : Fintype.card (Masks κ) = 2 ^ κ.val ^ 9 := by
    rw [Fintype.card_fun, card_str, Fintype.card_prod, Fintype.card_fin, ← pow_mul]; congr 1; ring
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, masks, line, card_str, card_str, card_str,
    ← pow_add, ← pow_add, ← pow_add]
  congr 1; omega⟩

instance : Nonempty (KeyB κ ≃ PublicKey κ × AddressB κ) := ⟨Fintype.equivOfCardEq <| by
  rw [Fintype.card_prod, card_addressB, card_str, card_str, ← pow_add,
    Nat.add_sub_cancel' (Nat.le_self_pow (by omega) κ.val)]⟩

end Types

variable {κ : Param}

/-- The bits of a word at some positions. -/
def bitsAt (w : Word κ) (T : Positions κ) : Reply κ := fun r => w (T r).1 (T r).2

/-! ## Sessions -/

/-- The data of a session apart from its entries. -/
@[ext] structure Frame (κ : Param) where
  /-- Which index of each pair is safe. -/
  safe : Pair κ → Bool
  passwords : Index κ → Password κ
  code : Label κ → Word κ

namespace Frame
variable (F : Frame κ)

/-- The index `j` is safe. -/
abbrev Safe (j : Index κ) : Prop := (pairing κ j).2 = F.safe (pairing κ j).1

/-- The safe index of a pair. -/
def safeIndex (i : Pair κ) : Index κ := (pairing κ).symm (i, F.safe i)

def table : Table κ := fun j => if F.Safe j then some (F.passwords j) else none

/-- The list of the entry `x`, for a key with the masks `δ`. -/
def list (δ : Masks κ) (x : EntryA κ) : Listing κ := fun j =>
  if F.Safe j then (F.passwords j, F.code x.1 (pairing κ j).1) else (F.passwords j + δ j, x.2 (pairing κ j).1)

def answerA (a : SecretA κ) (x : EntryA κ) : AnswerA κ := (fun c => F.table (a.2.1, c), F.list a.2.2 x)

def answerB (b : AddressB κ) (y : EntryB κ) : AnswerB κ :=
  (fun r => F.table (r, b.1), fun r => (F.safeIndex (y.1 r).1, F.passwords (F.safeIndex (y.1 r).1)), y)

end Frame

/-- Bob's reply to the blocks `x` is his pad plus the bits at his positions. -/
def replyTo (y : AnswerB κ) (x : Index κ → Block κ) : Reply κ := fun r => x (y.2.1 r).1 (y.2.2.1 r).2 + y.2.2.2 r

/-- The blocks that Bob requires, with their passwords. -/
def required (y : AnswerB κ) : Table κ :=
  Function.extend (fun r => (y.2.1 r).1) (fun r => some (y.2.1 r).2) fun _ => none

/-- All the data of a session. -/
@[ext] structure SessionData (κ : Param) where
  frame : Frame κ
  entryA : AddressA κ → EntryA κ
  entryB : AddressB κ → EntryB κ

namespace SessionData
variable (D : SessionData κ)

/-- The paper's query `O_A`. -/
def answerA (a : SecretA κ) : AnswerA κ := D.frame.answerA a (D.entryA a.1)

/-- The paper's query `O_B`. -/
def answerB (b : AddressB κ) : AnswerB κ := D.frame.answerB b (D.entryB b)

/-- The first address of Bob whose entry gives the reply `m` to the blocks of `a`. -/
def decode (a : SecretA κ) (m : Reply κ) : Option (AddressB κ) :=
  (allOf (AddressB κ)).find? fun b => replyTo (D.answerB b) (fun j => ((D.answerA a).2 j).2) = m

def putA (a : AddressA κ) (x : EntryA κ) : SessionData κ := { D with entryA := Function.update D.entryA a x }

def putB (b : AddressB κ) (y : EntryB κ) : SessionData κ := { D with entryB := Function.update D.entryB b y }

end SessionData

/-! ## The implementation -/

/-- The random choices at one security parameter. -/
@[ext] structure Layer (κ : Param) where
  keyA : KeyA κ ≃ PublicKey κ × SecretA κ
  keyB : KeyB κ ≃ PublicKey κ × AddressB κ
  session : Session κ → SessionData κ

namespace Layer
variable (Z : Layer κ)

def answerA (a : KeyA κ) (pk : PublicKey κ) : AnswerA κ := (Z.session ((Z.keyA a).1, pk)).answerA (Z.keyA a).2

def answerB (b : KeyB κ) (pk : PublicKey κ) : AnswerB κ := (Z.session (pk, (Z.keyB b).1)).answerB (Z.keyB b).2

/-- The eight functions of the helper. -/
def toHelper : Helper κ where
  genA a := ((Z.keyA a).1, (Z.keyA a).2.2.1)
  row q := (Z.answerA q.1 q.2).1
  list q := (Z.answerA q.1 q.2).2
  dec q := ((Z.session ((Z.keyA q.1).1, q.2.1)).decode (Z.keyA q.1).2 q.2.2).map fun b => Z.keyB.symm (q.2.1, b)
  genB b := ((Z.keyB b).1, (Z.keyB b).2.1)
  col q := (Z.answerB q.1 q.2).1
  req q := required (Z.answerB q.1 q.2)
  reply q := replyTo (Z.answerB q.1 q.2.1) fun j => (q.2.2 j).getD 0

end Layer

/-- The random choices at all security parameters. -/
abbrev World : Type := ∀ κ, Layer κ

def World.toHelper (Z : World) : ∀ κ, Helper κ := fun κ => (Z κ).toHelper

/-! ## Actions -/

/-- An action in a session chooses Alice's codeword and Bob's reply to it. -/
abbrev Action (κ : Param) : Type := Label κ × Reply κ

/-- Everything else about the two new keys is random: an address and noise for Alice, and an address and positions for
Bob. -/
abbrev Outcome (κ : Param) : Type := (AddressA κ × Word κ) × (AddressB κ × Positions κ)

/-- The new entry of Bob, whose pad is set to produce the chosen reply. -/
def Frame.newB (F : Frame κ) (act : Action κ) (T : Positions κ) : EntryB κ := (T, act.2 + bitsAt (F.code act.1) T)

/-- The session in which the two new entries have taken the places of two old ones. -/
def SessionData.replace (D : SessionData κ) (act : Action κ) (o : Outcome κ) : SessionData κ :=
  (D.putA o.1.1 (act.1, o.1.2)).putB o.2.1 (D.frame.newB act o.2.2)

/-- No entry of Alice has the label `k`. -/
def SessionData.Lacks (D : SessionData κ) (k : Label κ) : Prop := ∀ a, (D.entryA a).1 ≠ k

def Layer.replace (Z : Layer κ) (σ : Session κ) (act : Action κ) (o : Outcome κ) : Layer κ :=
  { Z with session := Function.update Z.session σ ((Z.session σ).replace act o) }

/-- A random answer that depends on the implementation is *stable* if, on average, it changes by at most `δ` when two
new keys are put in. This is all that the security of the helper asks of the inverter. -/
def Stable {R : Type} (δ : ℝ) (μ : Layer κ → Law R) : Prop :=
  ∀ (Z : Layer κ) σ (act : Action κ), (Z.session σ).Lacks act.1 →
    (unif (Outcome κ)).ex (fun o => statDist (μ Z) (μ (Z.replace σ act o))) ≤ δ

/-! ## Drawing the data at random -/

def Frame.equiv : (Pair κ → Bool) × (Index κ → Password κ) × (Label κ → Word κ) ≃ Frame κ :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun F => (F.safe, F.passwords, F.code), fun _ => rfl, fun _ => rfl⟩

instance : Finite (Frame κ) := .of_equiv _ Frame.equiv
instance : Nonempty (Frame κ) := .map Frame.equiv inferInstance

def SessionData.equiv : Frame κ × (AddressA κ → EntryA κ) × (AddressB κ → EntryB κ) ≃ SessionData κ :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun D => (D.frame, D.entryA, D.entryB), fun _ => rfl, fun _ => rfl⟩

instance : Finite (SessionData κ) := .of_equiv _ SessionData.equiv
instance : Nonempty (SessionData κ) := .map SessionData.equiv inferInstance

def Layer.equiv : (KeyA κ ≃ PublicKey κ × SecretA κ) × (KeyB κ ≃ PublicKey κ × AddressB κ) ×
    (Session κ → SessionData κ) ≃ Layer κ :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun Z => (Z.keyA, Z.keyB, Z.session), fun _ => rfl, fun _ => rfl⟩

instance : Finite (Layer κ) := .of_equiv _ Layer.equiv
instance : Nonempty (Layer κ) := .map Layer.equiv inferInstance

theorem Frame.ex_unif (φ : Frame κ → ℝ) : (unif (Frame κ)).ex φ =
    (unif _).ex fun safe => (unif _).ex fun passwords => (unif _).ex fun code => φ ⟨safe, passwords, code⟩ := by
  rw [← ex_unif_equiv Frame.equiv]
  simp only [ex_unif_pair]
  rfl

theorem SessionData.ex_unif (φ : SessionData κ → ℝ) : (unif (SessionData κ)).ex φ =
    (unif _).ex fun F => (unif _).ex fun entryA => (unif _).ex fun entryB => φ ⟨F, entryA, entryB⟩ := by
  rw [← ex_unif_equiv SessionData.equiv]
  simp only [ex_unif_pair]
  rfl

end OneWayHelp
