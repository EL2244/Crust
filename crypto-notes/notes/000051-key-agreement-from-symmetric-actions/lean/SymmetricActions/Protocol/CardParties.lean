import SymmetricActions.Protocol.Reading
import SymmetricActions.Definitions

/-! # Parties who exchange cards use the action as a black box

The moves of our parties are written for any action. So they can be run on *formal* objects, which are recipes for the real
ones. As the moves commute with equivariant maps, following the recipes gives the same messages. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity Cryptography

variable {n m : ℕ} {ΩA ΩB O T X Y : Type}

/-- Bob sends `m + 1` requests and Alice replies to each, with one card at each place `O`. Both know which of the claims are
true. At the end, Bob looks whether certain cards show side 0 of these claims, and announces some bits. -/
structure CardParties (n m : ℕ) (ΩA ΩB O T : Type) where
  claim : T → Claim n
  request : ∀ {X : Type} [MulAction (Perm (Fin n)) X], X → ΩB → Fin (m + 1) → (O → Card n X) → O → Card n X
  reply : ∀ {X : Type} [MulAction (Perm (Fin n)) X], ΩA → Fin (m + 1) → (O → Card n X) → O → Card n X
  look : ∀ {X : Type}, ΩB → (O → Card n X) → T → Card n X
  announce : ΩB → (truth seen : T → Bool) → T → F2
  keyA : ΩA → (truth : T → Bool) → (T → F2) → F2
  keyB : ΩB → (truth : T → Bool) → F2

/-- Replaces the object on each card. -/
def mapCards (φ : X → Y) (cards : O → Card n X) : O → Card n Y := fun o => (φ (cards o).1, (cards o).2)

/-- The moves commute with every equivariant map. -/
def CardParties.Natural (C : CardParties n m ΩA ΩB O T) : Prop :=
  ∀ (X Y : Type) [MulAction (Perm (Fin n)) X] [MulAction (Perm (Fin n)) Y] (φ : X → Y),
    (∀ (g : Perm (Fin n)) x, φ (g • x) = g • φ x) → ∀ cards,
      (∀ x b i, C.request (φ x) b i (mapCards φ cards) = mapCards φ (C.request x b i cards)) ∧
      (∀ a i, C.reply a i (mapCards φ cards) = mapCards φ (C.reply a i cards)) ∧
      ∀ b, C.look b (mapCards φ cards) = mapCards φ (C.look b cards)

/-! ## Messages -/

abbrev Message (n : ℕ) (O T X : Type) : Type := (O → Card n X) × (T → F2)

/-- Message number `turn` of a conversation with the given requests and replies, and Bob's last bits. The first message is
blank, because Alice has nothing to say before Bob's first request. -/
def script (x : X) (exchanges : Fin (m + 1) → (O → Card n X) × (O → Card n X)) (bits : T → F2) (turn : ℕ) : Message n O T X :=
  if h : 0 < turn ∧ (turn - 1) / 2 < m + 1 then
    (if turn % 2 = 0 then (exchanges ⟨_, h.2⟩).2 else (exchanges ⟨_, h.2⟩).1, fun _ => 0)
  else (fun _ => face x ∅ 0, fun t => if turn = 0 then 0 else bits t)

section Script
variable (x : X) (exchanges : Fin (m + 1) → (O → Card n X) × (O → Card n X)) (bits : T → F2) (i : Fin (m + 1))

theorem script_request : script x exchanges bits (2 * i + 1) = ((exchanges i).1, fun _ => 0) := by
  rw [script, dite_eq_left (by omega), ite_eq_right (by omega)]
  exact congrArg (fun i => ((exchanges i).1, _)) (Fin.ext (by dsimp only; omega))

theorem script_reply : script x exchanges bits (2 * i + 1 + 1) = ((exchanges i).2, fun _ => 0) := by
  rw [script, dite_eq_left (by omega), ite_eq_left (by omega)]
  exact congrArg (fun i => ((exchanges i).2, _)) (Fin.ext (by dsimp only; omega))

theorem script_last : script x exchanges bits (2 * m + 3) = (fun _ => face x ∅ 0, bits) := dite_eq_right (by omega)

end Script

section Tables
variable {ι β : Type} [Finite ι] [Coded ι]

/-- A table, with its entries numbered. -/
def pack (f : ι → β) (k : Fin (allOf ι).length) : β := f (allOf ι)[k.1]

/-- The table with these numbered entries. -/
def unpack [DecidableEq ι] (f : Fin (allOf ι).length → β) (i : ι) : β :=
  f ⟨(allOf ι).idxOf i, List.idxOf_lt_length_of_mem (mem_allOf i)⟩

@[simp] theorem unpack_pack [DecidableEq ι] (f : ι → β) (i : ι) : unpack (pack f) i = f i := by simp [unpack, pack]

end Tables

variable [Fintype O] [DecidableEq O] [Coded O] [Fintype T] [DecidableEq T] [Coded T]

/-- The bits of a message say which points of which cards have which color or the dot. Bob's bits follow. -/
abbrev Position (n : ℕ) (O T : Type) : Type := (O × Option (Color n) × Fin n) ⊕ T

/-- A message as bits and objects. -/
abbrev Written (n : ℕ) (O T X : Type) [Fintype O] [Coded O] [Fintype T] [Coded T] : Type :=
  Str (allOf (Position n O T)).length × (Fin (allOf O).length → X)

/-- The paint and Bob's bits are sent as bits, and the objects as they are. -/
def write (msg : Message n O T X) : Written n O T X :=
  (pack fun k : Position n O T =>
    k.elim (fun k => if k.2.2 ∈ k.2.1.elim (msg.1 k.1).2.2 (msg.1 k.1).2.1 then 1 else 0) msg.2, pack fun o => (msg.1 o).1)

def read (w : Written n O T X) : Message n O T X :=
  let points (o : O) (l : Option (Color n)) : Finset (Fin n) := {p | unpack w.1 (.inl (o, l, p) : Position n O T) = 1}
  (fun o => (unpack w.2 o, fun l => points o (some l), points o none), fun t => unpack w.1 (.inr t : Position n O T))

@[simp] theorem read_write (msg : Message n O T X) : read (write msg) = msg := by
  have entry (k : Position n O T) : unpack (write msg).1 k =
      k.elim (fun k => if k.2.2 ∈ k.2.1.elim (msg.1 k.1).2.2 (msg.1 k.1).2.1 then 1 else 0) msg.2 := unpack_pack _ k
  have points (o : O) (l : Option (Color n)) :
      ({p | unpack (write msg).1 (.inl (o, l, p) : Position n O T) = 1} : Finset (Fin n)) = l.elim (msg.1 o).2.2 (msg.1 o).2.1 := by
    refine Finset.ext fun p => Finset.mem_filter.trans ⟨fun h => by_contra fun no => ?_, fun h => ⟨Finset.mem_univ p, ?_⟩⟩
    · exact absurd ((h.2.symm.trans (entry _)).trans (ite_eq_right no)) (by decide : (1 : F2) ≠ 0)
    · exact (entry _).trans (ite_eq_left h)
  exact Prod.ext (funext fun o => Prod.ext (unpack_pack (fun o => (msg.1 o).1) o)
    (Prod.ext (funext fun l => points o (some l)) (points o none))) (funext fun t => entry (.inr t))

/-! ## Formal objects -/

/-- Recipes, as objects of the free action. -/
structure Formal (n k : ℕ) where
  recipe : Recipe n k

instance {k : ℕ} : Coded (Formal n k) := .comap Formal.recipe fun _ _ h => congrArg Formal.mk h

instance {k : ℕ} : MulAction (Perm (Fin n)) (Formal n k) where
  smul g y := ⟨g * y.recipe.1, y.recipe.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The common input, or an object of the latest message, as it is. -/
def Formal.given {k : ℕ} (o : Option (Fin k)) : Formal n k := ⟨1, o⟩

/-- The latest message, with formal objects. -/
def latest (t : List (Str (allOf (Position n O T)).length)) : Message n O T (Formal n (allOf O).length) :=
  read (t.getLast?.getD fun _ => 0, fun k => .given (some k))

namespace CardParties
variable (C : CardParties n m ΩA ΩB O T)

/-- The cards that the parties read: side 1 of each claim (`false`), and those at which Bob looks (`true`). -/
def question (x : X) (b : ΩB) (cards : O → Card n X) (q : Bool × T) : Card n X :=
  if q.1 then C.look b cards q.2 else face x (C.claim q.2) 1

/-- The next message. Alice's coins matter only at even turns, and Bob's only at odd ones. -/
def move [MulAction (Perm (Fin n)) X] (x : X) (coins : ΩA × ΩB) (cards : O → Card n X) (verdict : Bool → T → Bool) :
    ℕ → Message n O T X :=
  script x (fun i => (C.request x coins.2 i cards, C.reply coins.1 i cards)) (C.announce coins.2 (verdict false) (verdict true))

/-- One attempt to read one card. -/
def attempt {d : ℕ} (b : ΩB) (t : List (Str (allOf (Position n O T)).length)) (k : (Bool × T) × (Fin d → Fin n)) :
    Card n (Formal n (allOf O).length) :=
  unshuffle (C.claim k.1.2) (C.question (.given none) b (latest t).1 k.1) k.2

/-- A card shows side 0 if some attempt gives the common input with the right paint. -/
def verdict (d : ℕ) (b : ΩB) (t : List (Str (allOf (Position n O T)).length)) (answers : List Bool) (own : Bool) (τ : T) : Bool :=
  ∃ images : Fin d → Fin n, unpack (fun k => answers.getD k.1 false) ((own, τ), images) = true ∧
    (C.attempt b t ((own, τ), images)).2 = (side (C.claim τ) 0, ∅)

/-- The parties in black-box form. They turn fair coins into their own coins by `draw`. -/
@[reducible] def blackBox (d : ℕ) {r : ℕ} (draw : Str r → ΩA × ΩB) : BlackBoxParties n where
  coins := r
  messages := 2 * m + 4
  bits := (allOf (Position n O T)).length
  objects := (allOf O).length
  ask ρ t := (allOf ((Bool × T) × (Fin d → Fin n))).map fun k => (C.attempt (draw ρ).2 t k).1.recipe
  say ρ t answers :=
    let msg := C.move (Formal.given none) (draw ρ) (latest t).1 (C.verdict d (draw ρ).2 t answers) t.length
    write (mapCards Formal.recipe msg.1, msg.2)
  keyA ρ t answers := C.keyA (draw ρ).1 (C.verdict d (draw ρ).2 t answers false) (latest t).2
  keyB ρ t answers := C.keyB (draw ρ).2 (C.verdict d (draw ρ).2 t answers false)

end CardParties
end SymmetricActions.Cards
