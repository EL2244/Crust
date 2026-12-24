import SmallMemory.Parties.Orders
import SmallMemory.Parties.Dialogues

/-!
# Alice and Bob

The two parties of Construction 4.2, for any order of the vertices. Bob sends one row in each round of a table. Alice hashes her
tokens in every round, and decrypts when her row goes by.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography

/-- A word has room for a row of a table, for the offsets of a vertex, and for the names at the top. -/
abbrev Message (n : ℕ) := Output n × (Fin 4 → Str (n + 1)) × (Fin n → Str (n + 1))

variable {n h : ℕ}

/-! ## Alice -/

/-- Alice keeps the rows that she has chosen at leaves, and the names and tokens that she has decrypted. -/
abbrev AliceMemory (n h lastSlot : ℕ) := Slots h lastSlot (Str n) × Slots h lastSlot (Output n)

namespace AliceMemory
variable {lastSlot : ℕ} (s : AliceMemory n h lastSlot)

/-- The name and the token that she holds for child `ℓ` of the vertex `(t, v)`. -/
def child (t v ℓ : ℕ) : Output n := s.2 (slot (t - 1) (4 * v + ℓ))

/-- The row that she is waiting for. -/
def row (t v : ℕ) : ℕ := if t = 0 then num (s.1 (slot 0 v)) else num (s.child t v 0).1

def tokens (t v : ℕ) : List (Word n) := if t = 0 then [] else List.ofFn fun ℓ : Fin 4 => (s.child t v ℓ).2

def offsets (t v : ℕ) (ℓ : Fin 4) : Str (n + 1) :=
  bin _ (num (s.child t v ℓ).1 - num (s.child t v 0).1 : ZMod (size n h t)).val

end AliceMemory

@[reducible] def alice (n h : ℕ) (O : Timetable) : Player n (Message n) (AliceMemory n h O.lastSlot) where
  coins := n
  start := 0
  think H r s :=
    let p := job n r
    H (if p < O.length then rowInput (O.level p) (O.vertex p) (position n r) (s.tokens (O.level p) (O.vertex p))
      else rowInput (h + 1) 0 0 (List.ofFn fun v : Fin n => (s.2 (slot h v)).2))
  say r s _ :=
    let p := job n r
    (0, if O.Does .ready p ∧ O.level p ≠ 0 then s.offsets (O.level p) (O.vertex p) else 0,
      if p = O.length then fun v : Fin n => (s.2 (slot h v)).1 else 0)
  hear r s mask word coins :=
    let p := job n r
    let here := slot (O.level p) (O.vertex p)
    (if O.Does .ready p ∧ position n r = 0 then Function.update s.1 here coins else s.1,
      if O.Does .table p ∧ position n r = s.row (O.level p) (O.vertex p) then Function.update s.2 here (word.1 - mask) else s.2)

/-! ## Bob -/

/-- Bob keeps his seed, and the offsets and the names that Alice has sent. -/
abbrev BobMemory (n h lastSlot : ℕ) := Word n × Slots h lastSlot (Fin 4 → Str (n + 1)) × (Fin n → Str (n + 1))

@[reducible] def bob (n h : ℕ) (O : Timetable) : Player n (Message n) (BobMemory n h O.lastSlot) where
  coins := n ^ 2
  start := 0
  think H r s :=
    let p := job n r
    let S : Secrets n h := .ofSeed H s.1
    if p < O.length then
      S.table H (O.level p) (O.vertex p) (fun ℓ => num (s.2.1 (slot (O.level p) (O.vertex p)) ℓ)) (position n r)
    else H (S.rootInput fun v => num (s.2.2 v))
  say r _ row :=
    let p := job n r
    (if O.Does .table p ∧ position n r < size n h (O.level p) then row else 0, 0, 0)
  hear r s _ word coins :=
    let p := job n r
    (if r = 0 then coins else s.1,
      if O.Does .ready p ∧ position n r = 0 then Function.update s.2.1 (slot (O.level p) (O.vertex p)) word.2.1 else s.2.1,
      word.2.2)

/-- All the jobs, and one round for the root. -/
@[reducible] def dialogue (n h : ℕ) (O : Timetable) :
    Dialogue n (Message n) (AliceMemory n h O.lastSlot) (BobMemory n h O.lastSlot) where
  alice := alice n h O
  bob := bob n h O
  rounds := round n O.length 1
  aliceSpeaks r := O.aliceSpeaks (job n r)

end SmallMemory.Parties
