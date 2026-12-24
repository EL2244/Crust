import Statement.LedgerSpec
/-! What the validator shows of itself. Compiled, strict code. -/
namespace ReadStatement
/-- A proof, inner proof or fold with its statement; a table: 256 limbs a block, then what else the code word holds. -/
abbrev Item := List U
abbrev Table := List U
/-- What an accepted run shows: its kind, one digest above each tree (none: a fold), what pass reads. -/
structure Shown where (kind : Fin 512) (ds : List W) (ctx : List U)
/-- A level's code, fixed in V's text: n places, tables of k limbs, a places must agree. route q leads from the digest (0 chaining value,
1, 2 halves of the block) to the calls of column q; column n is the head. enc q gives the w limbs at q; dec reads them off head and column. -/
structure Code where
  (n k a : Nat) (route : Nat → List (List (Fin 3))) (w : Nat) (enc : Nat → Nat → (Nat → U) → U) (dec : Nat → (Nat → U) → U)
structure Node where (y : Item) (kind : Fin 512) (v : Table)
def Code.at (K : Code) (v : Table) (q : Nat) : List U := (List.range K.w).map (K.enc q · (v.getD · 0))
def Code.col (K : Code) (h s : List U) : List U := (List.range K.w).map (K.dec · ((h ++ s).getD · 0))
/-- BLAKE3 calls, and Keccak inputs of 21 lanes. -/
abbrev Used := List Call × List (List U)
/-- run tests files, with advice ad, and takes blocks: a statement for each proof, and a list of calls (for roots and pair). acc is THE verifier, claims on matrices decided,
over any compression; its first file holds constants. pass tests head and column against the table of the next level. By kind: rows are polynomials in the limbs of item, table
and Keccak outputs; lanes the Keccak inputs; live the blocks that are calls. kids: the items owed below a table; more: calls made from it
beside blocks, for the pair only. -/
structure Validator where
  (run : Cfg → List ByteArray → ByteArray → List (List Str) → Option (List (List U) × Used))
  (acc : Cf → W → List ByteArray → Item → Option Shown) (code : Fin 512 → Nat → Code) (pass : Shown → Nat → Table → Nat → List U → Bool)
  (rows : List ByteArray → Fin 512 → List ((Nat → U) → U)) (lanes : Fin 512 → List (Fin 21 → (Nat → U) → U))
  (live : List ByteArray → Fin 512 → Nat → Bool) (kids : List ByteArray → ByteArray → Fin 512 → Table → List Item)
  (more : List ByteArray → ByteArray → Fin 512 → Table → List Call)
variable (V : Validator) (fl : List ByteArray) (e : Node)
def Validator.ins : List (List U) := (V.lanes e.kind).map fun g => .ofFn (g · (e.v.getD · 0))
def Validator.sat : Prop := let o := (V.ins e).flatMap (kec 12 · |>.take 4); ∀ r ∈ V.rows fl e.kind, r (fun j => [e.y, e.v, o][j % 3]!.getD (j / 3) 0) = 0
/-- The calls that a table spells: limbs 166-179 of each live block whose bit 56 is on. -/
def Validator.calls : List Call := (List.range (e.v.length / 256)).filterMap fun j =>
  let z := e.v.drop (256 * j + 166)
  if V.live fl e.kind j ∧ z[1]!.toNat.testBit 56 then some ⟨z[0]!, z[1]! &&& 0xff000000ff, w4 z 10, w4 z 2, w4 z 6⟩ else none
/-- A program that calls the cipher either way (forward: at states of calls). -/
inductive Pg (α : Type) | done (a : α) | ask (u : Call) (k : Blk → Pg α) | inv (m y : Blk) (k : Blk → Pg α)
end ReadStatement
