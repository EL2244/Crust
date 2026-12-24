import EvaluationWithoutOT.Background.Cells
import Shared.LinearAlgebra.Definitions.Growth

/-!
# The common shape of the two oracles

In both oracles a party draws a secret key for one of two roles, and `gen` hashes it to a public key. Each pair of
secret keys has a *session*, which is a table of independent random cells. A request names a session by its two public
keys, and shows any of its secret keys. The oracle finds the session and serves the request.

So an oracle is given by a `Service` for each security parameter. Everything that concerns keys is proved once, and each
of the two oracles is then studied one session at a time.
-/

noncomputable section
namespace EvaluationWithoutOT
open Shared

/-- The paper's roles 1 and 2 are `false` and `true`. -/
abbrev Role := Bool

/-- A list of tags. -/
abbrev Word := List ℕ

/-- A secret key. -/
@[ext] structure Key where
  κ : ℕ
  role : Role
  val : ℕ

@[ext] structure PublicKey where
  κ : ℕ
  role : Role
  val : ℕ

/-- A public key for each role. -/
@[ext] structure Header where
  κ : ℕ
  pk : Role → ℕ

abbrev Header.key (H : Header) (j : Role) : PublicKey := ⟨H.κ, j, H.pk j⟩

/-- What the oracle offers at one security parameter. A session has a cell for each address. -/
structure Service (Addr Req Ans : Type) where
  /-- The number of secret keys of each role. -/
  keys : ℕ
  /-- The cells that are random. The others are zero. -/
  cells : Finset Addr
  cellLaw : Addr → Law ℕ
  /-- The answer of a session to a request that comes with the secret keys of the given roles. -/
  serve : Set Role → Req → (Addr → ℕ) → Ans
  /-- The length to which a request must be padded. -/
  price : Req → ℕ

/-- There is a cell for the public key of each secret key, and one for each address in each session. -/
inductive Cell (Addr : Type)
  | gen (k : Key)
  | data (κ : ℕ) (sk : Role → ℕ) (a : Addr)

/-- The values of all the cells. They determine the oracle. -/
abbrev Tables (Addr : Type) := Cell Addr → ℕ

inductive Query (Req : Type)
  /-- What is the public key of `k`? -/
  | gen (k : Key)
  /-- Does `p` have a secret key? -/
  | test (p : PublicKey)
  /-- The request `r` to the session of `H`, with the secret keys `shown`. -/
  | ask (H : Header) (shown : Role → Option ℕ) (r : Req)

inductive Answer (Ans : Type)
  | number (v : ℕ)
  | bit (b : Bool)
  /-- The reply is `none` if the header names no session. -/
  | reply (a : Option Ans)

variable {Addr Req Ans : Type}

namespace Service
variable (S : Service Addr Req Ans)

/-- The number of possible public keys. It is so large that there is probably no collision at any `κ`. -/
def publicKeys (κ : ℕ) : ℕ := (S.keys + 1) ^ 4 * 2 ^ (κ + 4)

/-- The law of a fresh session. -/
def sessionLaw : Law (Addr → ℕ) := randomCells S.cells S.cellLaw

end Service

/-- The session of the secret keys `sk`. -/
def session (O : Tables Addr) (κ : ℕ) (sk : Role → ℕ) : Addr → ℕ := fun a => O (.data κ sk a)

variable (S : ℕ → Service Addr Req Ans)

def Key.Valid (k : Key) : Prop := k.val < (S k.κ).keys

/-- `s` is a secret key for `p`. -/
def IsKeyFor (O : Tables Addr) (p : PublicKey) (s : ℕ) : Prop := s < (S p.κ).keys ∧ O (.gen ⟨p.κ, p.role, s⟩) = p.val

open Classical in
/-- The only thing with the property `P`, if there is exactly one. -/
def theOnly {α : Type} (P : α → Prop) : Option α := if h : ∃! a, P a then some h.choose else none

theorem theOnly_eq_some {α : Type} {P : α → Prop} {a : α} : theOnly P = some a ↔ P a ∧ ∀ b, P b → b = a := by
  unfold theOnly
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg some (e.2 _ h.choose_spec.1)⟩
  · exact ⟨by simp, fun e => absurd ⟨a, e⟩ h⟩

/-- The secret keys of a header. -/
def resolve (O : Tables Addr) (H : Header) : Option (Role → ℕ) := theOnly fun sk => ∀ j, IsKeyFor S O (H.key j) (sk j)

open Classical in
/-- The oracle that the tables `O` determine. A key that is shown counts only if it is the right one. -/
def oracle (O : Tables Addr) : Query Req → Answer Ans
  | .gen k => .number (O (.gen k))
  | .test p => .bit (∃ s, IsKeyFor S O p s)
  | .ask H shown r => .reply <| (resolve S O H).map fun sk =>
      (S H.κ).serve {j | shown j = some (sk j)} r (session O H.κ sk)

def Query.κ : Query Req → ℕ
  | .gen k => k.κ
  | .test p => p.κ
  | .ask H _ _ => H.κ

/-- The length to which a query must be padded. It includes the security parameter in unary. -/
def price : Query Req → ℕ
  | .gen k => k.κ
  | .test p => p.κ
  | .ask H _ r => H.κ + (S H.κ).price r

/-- The queries that cost at most `t`. -/
def cheap (t : ℕ) : Set (Query Req) := {q | price S q ≤ t}

/-- No public key with the security parameter `κ` has two secret keys. -/
def CollisionFree (O : Tables Addr) (κ : ℕ) : Prop :=
  ∀ j v s s', IsKeyFor S O ⟨κ, j, v⟩ s → IsKeyFor S O ⟨κ, j, v⟩ s' → s = s'

/-- Keys, addresses and values have polynomially many bits, and a request reads polynomially many cells. -/
def PolySize : Prop :=
  ∃ b, PolyBounded b ∧ ∀ κ, (S κ).keys ≤ 2 ^ b κ ∧ (S κ).cells.card ≤ 2 ^ b κ ∧
    (∀ a ∈ (S κ).cells, ∀ v ∈ ((S κ).cellLaw a).support, v ≤ 2 ^ b κ) ∧
    ∀ r, ∃ F : Finset Addr, F.card ≤ b κ ∧ ∀ J, DependsOn ((S κ).serve J r) F

/-! ## The oracle when some of it has been given away -/

/-- `μ` is the law of the tables when the keys in `known` have been revealed, along with some cells of their common
sessions. This is the paper's `O | h`. Only the security parameters up to `s` matter. -/
structure IsSource (s : ℕ) (μ : Law (Tables Addr)) (known : Finset Key) : Prop where
  indep : IndepCells μ
  /-- The public keys of the known keys are constant, and do not collide. -/
  fixed : ∀ k ∈ known, ∀ O ∈ μ.support, ∀ O' ∈ μ.support, O (.gen k) = O' (.gen k)
  distinct : ∀ O ∈ μ.support, ∀ p a b, ⟨p.κ, p.role, a⟩ ∈ known → ⟨p.κ, p.role, b⟩ ∈ known →
    IsKeyFor S O p a → IsKeyFor S O p b → a = b
  /-- The keys that have not been revealed are interchangeable. -/
  alike : ∀ κ ≤ s, ∀ j, ∀ a < (S κ).keys, ∀ b < (S κ).keys, ⟨κ, j, a⟩ ∉ known → ⟨κ, j, b⟩ ∉ known →
    μ.map (· (.gen ⟨κ, j, a⟩)) = μ.map (· (.gen ⟨κ, j, b⟩))
  /-- A session is untouched unless both its keys are known. -/
  fresh : ∀ κ ≤ s, ∀ sk : Role → ℕ, (∀ j, sk j < (S κ).keys) → (∃ j, ⟨κ, j, sk j⟩ ∉ known) →
    μ.map (session · κ sk) = (S κ).sessionLaw

/-- A source as an attacker has it. Up to the security parameter `Y`, all keys are known wherever there are fewer than
`Y` of them, and the public keys of the others are unpredictable. -/
structure IsSpreadSource (Y : ℕ) (μ : Law (Tables Addr)) (known : Finset Key) : Prop
    extends IsSource S Y μ known where
  spread : ∀ k : Key, k.κ ≤ Y → k.Valid S → k ∉ known →
    Y ≤ (S k.κ).keys ∧ ∀ v, μ.pr (· (.gen k) = v) ≤ 1 / ((S k.κ).keys : ℝ) ^ 4

variable {S} {μ : Law (Tables Addr)} {known : Finset Key} {s s' : ℕ}

theorem Query.κ_le_of_cheap {q : Query Req} (h : q ∈ cheap S s) : q.κ ≤ s := by
  refine le_trans ?_ (show price S q ≤ s from h)
  cases q <;> simp [Query.κ, price]

theorem IsSource.mono (h : IsSource S s μ known) (le : s' ≤ s) : IsSource S s' μ known :=
  ⟨h.indep, h.fixed, h.distinct, fun κ hκ => h.alike κ (hκ.trans le), fun κ hκ => h.fresh κ (hκ.trans le)⟩

theorem IsSpreadSource.mono (h : IsSpreadSource S s μ known) (le : s' ≤ s) : IsSpreadSource S s' μ known :=
  ⟨h.toIsSource.mono le, fun k hκ valid new => (h.spread k (hκ.trans le) valid new).imp_left le.trans⟩

end EvaluationWithoutOT
