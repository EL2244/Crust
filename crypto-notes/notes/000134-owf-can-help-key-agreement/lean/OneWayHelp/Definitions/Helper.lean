import OneWayHelp.Definitions.Standard

/-!
# The helper

The primitive `𝓛` of the paper (Section 8.1). Its security parameter is written `κ`, since `λ` is a keyword of Lean.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-! ## Sizes -/

/-- The security parameters of the helper: the powers of two from `2¹⁰` on. -/
abbrev Param : Type := {κ : ℕ // ∃ k, 10 ≤ k ∧ κ = 2 ^ k}

/-- Other values are rounded up. -/
def Param.ceil (n : ℕ) : Param := ⟨2 ^ max 10 (Nat.clog 2 n), _, le_max_left .., rfl⟩

instance (κ : Param) : NeZero κ.val := ⟨by obtain ⟨k, -, h⟩ := κ.2; simp [h]⟩

section
variable (κ : Param)

/-- Alice's secret key. -/
abbrev KeyA : Type := Str (κ.val ^ 10 + κ.val ^ 9 + 4 * κ.val.log2)
/-- Bob's secret key. -/
abbrev KeyB : Type := Str (κ.val ^ 5)
abbrev PublicKey : Type := Str κ.val
abbrev Password : Type := Str κ.val
abbrev Block : Type := Str (κ.val ^ 3)
abbrev Reply : Type := Str (κ.val ^ 5)
/-- A session is Alice's public key and Bob's. -/
abbrev Session : Type := PublicKey κ × PublicKey κ
/-- A row index or a column index. -/
abbrev Line : Type := Fin (κ.val ^ 4)
/-- The `κ⁸` places in Alice's list, arranged in a square. -/
abbrev Index : Type := Line κ × Line κ
/-- A table has passwords at some of the indices. -/
abbrev Table : Type := Index κ → Option (Password κ)

end

/-! ## Implementations -/

/-- The functions of the helper at one security parameter. Each takes a party's secret key, and all but the two key
generators take the other party's public key. -/
structure Helper (κ : Param) where
  /-- Alice's public key and row index. -/
  genA : KeyA κ → PublicKey κ × Line κ
  /-- That row of the session's table. -/
  row : KeyA κ × PublicKey κ → Line κ → Option (Password κ)
  /-- Alice's list: a password and a block at every index. -/
  list : KeyA κ × PublicKey κ → Index κ → Password κ × Block κ
  /-- Alice recovers Bob's secret key from his reply. -/
  dec : KeyA κ × PublicKey κ × Reply κ → Option (KeyB κ)
  /-- Bob's public key and column index. -/
  genB : KeyB κ → PublicKey κ × Line κ
  /-- That column of the session's table. -/
  col : KeyB κ × PublicKey κ → Line κ → Option (Password κ)
  /-- The indices whose blocks Bob requires, each with a password. -/
  req : KeyB κ × PublicKey κ → Table κ
  /-- Bob's reply, given those blocks. -/
  reply : KeyB κ × PublicKey κ × (Index κ → Option (Block κ)) → Reply κ

variable {κ : Param}

set_option synthInstance.maxSize 512 in
instance : Oracle (Helper κ) :=
  ⟨fun Z => Sum.map (Sum.map Z.genA <| Sum.map Z.row <| Sum.map Z.list Z.dec)
    (Sum.map Z.genB <| Sum.map Z.col <| Sum.map Z.req Z.reply)⟩

namespace Helper
variable (Z : Helper κ)

section Execution
variable (a : KeyA κ) (b : KeyB κ)

/-! In the execution with the secret keys `a` and `b`, the functions are evaluated on each other's outputs. -/

def pkA : PublicKey κ := (Z.genA a).1
def pkB : PublicKey κ := (Z.genB b).1
def session : Session κ := (Z.pkA a, Z.pkB b)
/-- The cell where Alice's row crosses Bob's column. -/
def cell : Index κ := ((Z.genA a).2, (Z.genB b).2)
def password (j : Index κ) : Password κ := (Z.list (a, Z.pkB b) j).1
def block (j : Index κ) : Block κ := (Z.list (a, Z.pkB b) j).2
/-- Bob's reply, when he is given the blocks that he requires and no others. -/
def message : Reply κ := Z.reply (b, Z.pkA a, fun j => (Z.req (b, Z.pkA a) j).map fun _ => Z.block a b j)

end Execution

/-- `Z` is an implementation, and `θ σ` is the table of the session `σ`. The indices at which the table has a password
are the *safe* ones. -/
structure HasTables (θ : Session κ → Table κ) : Prop where
  row : ∀ a b c, Z.row (a, Z.pkB b) c = θ (Z.session a b) ((Z.genA a).2, c)
  col : ∀ a b r, Z.col (b, Z.pkA a) r = θ (Z.session a b) (r, (Z.genB b).2)
  /-- The safe blocks have the passwords of the table. -/
  safe : ∀ a b j p, θ (Z.session a b) j = some p → Z.password a b j = p
  /-- Bob requires only safe blocks, and knows their passwords. -/
  required : ∀ a b j p, Z.req (b, Z.pkA a) j = some p → θ (Z.session a b) j = some p
  /-- Given the session, the row index and the column index are uniform and independent. -/
  uniformIndex :
    law (fun k : KeyA κ × KeyB κ => (Z.session k.1 k.2, Z.cell k.1 k.2)) =
      (law fun k : KeyA κ × KeyB κ => Z.session k.1 k.2).prod (unif (Index κ))
  /-- Given the session, Bob's secret key and all the blocks, the unsafe passwords are uniform. -/
  uniformPasswords :
    law (fun k : KeyA κ × KeyB κ => (Z.session k.1 k.2, k.2, Z.block k.1 k.2, Z.password k.1 k.2)) =
      (unif (KeyA κ × KeyB κ)).bind fun k => law fun fresh : Index κ → Password κ =>
        (Z.session k.1 k.2, k.2, Z.block k.1 k.2, fun j => (θ (Z.session k.1 k.2) j).getD (fresh j))
  /-- Alice recovers Bob's secret key. -/
  correct :
    (unif (KeyA κ × KeyB κ)).pr (fun k => Z.dec (k.1, Z.pkB k.2, Z.message k.1 k.2) ≠ some k.2) ≤ 1 / 2 ^ (κ.val / 2)

/-! ## The security game -/

/-- The challenger's first message is the session and Bob's reply. -/
def challenge (a : KeyA κ) (b : KeyB κ) : Session κ × Reply κ := (Z.session a b, Z.message a b)

/-- Its second message consists of the blocks whose passwords the adversary has guessed. -/
def opened (a : KeyA κ) (b : KeyB κ) (guess : Table κ) : Index κ → Option (Block κ) :=
  fun j => if guess j = some (Z.password a b j) then some (Z.block a b j) else none

end Helper

/-- A strategy in the game: a guess at the passwords, and then a guess at Bob's secret key. -/
structure Attack (κ : Param) where
  passwords : Session κ × Reply κ → Table κ
  key : (Session κ × Reply κ) × (Index κ → Option (Block κ)) → KeyB κ

instance : Oracle (Attack κ) := ⟨fun A => Sum.map A.passwords A.key⟩

/-- The probability that `A` finds Bob's secret key. -/
def Helper.wins (Z : Helper κ) (A : Attack κ) : ℝ :=
  (unif (KeyA κ × KeyB κ)).pr fun k =>
    let c := Z.challenge k.1 k.2
    A.key (c, Z.opened k.1 k.2 (A.passwords c)) = k.2

/-- The helper, as a primitive. To break it is to win the game with non-negligible probability. -/
abbrev helper : Primitive where
  Candidate := ∀ κ, Helper κ
  Implements Z := ∀ κ, ∃ θ, (Z κ).HasTables θ
  Adversary n := Attack (.ceil n)
  Breaks Z A d := Security.ordinary.Violated (fun n => (A n).ex (Z (.ceil n)).wins) d

end OneWayHelp
