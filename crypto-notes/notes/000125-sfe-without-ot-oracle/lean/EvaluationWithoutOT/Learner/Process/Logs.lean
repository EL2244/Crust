import EvaluationWithoutOT.Learner.Learning

/-!
# The views of the parties in the process

In the *process*, a party answers its own queries. It searches for a secret key only among the keys it has, unless the
public key has an owner, and it gives pretended answers to its requests. Each query leaves an `Entry` in its log.
-/

noncomputable section
namespace EvaluationWithoutOT.Process

variable {Addr Req Ans Obs : Type}

/-- All that is fixed while the eavesdropper is constructed. -/
structure Setting (Addr Req Ans Obs : Type) where
  S : ℕ → Service Addr Req Ans
  A : ℕ → Analysis Addr Req Ans Obs
  μ : Law (Tables Addr)
  known : Finset Key
  (s t Y : ℕ)
  s_le : s ≤ t
  t_lt : t < Y
  learnable : Learnable S A μ known s t Y

/-- The secret key with the value `s` that could belong to `p`. -/
abbrev keyOf (p : PublicKey) (s : ℕ) : Key := ⟨p.κ, p.role, s⟩

/-- The query contains the secret key `k`. -/
def Uses : Query Req → Key → Prop
  | .gen k', k => k = k'
  | .test _, _ => False
  | .ask H shown _, k => k.κ = H.κ ∧ shown k.role = some k.val

/-- A query, the marks and the party's keys at that time, and the outcome. -/
@[ext] structure Entry (Req Ans : Type) where
  marks : List Mark
  has : Set Key
  query : Query Req
  /-- The public keys of the secret keys in the query. -/
  gen : Key → Option ℕ
  /-- The outcome of a test. -/
  found : Prop
  /-- The outcome of a request, if its session was found. -/
  call : Option (Call Req Ans)

abbrev Log (Req Ans : Type) := List (Entry Req Ans)

open Classical in
/-- The answer that the party takes from the entry. -/
def Entry.answer (e : Entry Req Ans) : Answer Ans :=
  match e.query with
  | .gen k => .number ((e.gen k).getD 0)
  | .test _ => .bit e.found
  | .ask .. => .reply (e.call.map (·.ans))

/-- The calls that a party has made with the header `H`. -/
def calls (log : Log Req Ans) (H : Header) : Set (Call Req Ans) :=
  {c | ∃ e ∈ log, ∃ shown r, e.query = .ask H shown r ∧ e.call = some c}

namespace Setting
variable (E : Setting Addr Req Ans Obs)

theorem s_le_Y : E.s ≤ E.Y := E.s_le.trans E.t_lt.le

theorem Y_pos : 0 < E.Y := Nat.zero_lt_of_lt E.t_lt

theorem indep : IndepCells E.μ := E.learnable.source.indep

theorem sound {κ : ℕ} (small : κ ≤ E.s) : (E.A κ).Sound (E.S κ) E.t := E.learnable.sound κ small

abbrev knownKeys (M : List Mark) : Set Key := EvaluationWithoutOT.knownKeys E.known M

/-! ## Answering a query -/

/-- Somebody with the keys `has` would take `s` for the secret key of `p`. -/
def Finds (M : List Mark) (has : Set Key) (O : Tables Addr) (p : PublicKey) (s : ℕ) : Prop :=
  IsKeyFor E.S O p s ∧ (owner M p = none → keyOf p s ∈ has)

/-- The request `r` with its pretended answer, if it leads to the session `x` of the keys `sk`. -/
def callOf (M : List Mark) (has : Set Key) (H : Header) (shown : Role → Option ℕ) (r : Req) (sk : Role → ℕ)
    (x : Addr → ℕ) : Call Req Ans :=
  let roles : Set Role := {j | ⟨H.κ, j, sk j⟩ ∈ has}
  let J : Set Role := {j | shown j = some (sk j)}
  ⟨openedWords M H, roles, J, r, (E.A H.κ).pretend (openedWords M H) roles J r x⟩

open Classical in
/-- The entry of a party with the keys `has` who asks `q` when the marks are `M`. -/
def entry (M : List Mark) (has : Set Key) (q : Query Req) (O : Tables Addr) : Entry Req Ans where
  marks := M
  has := has
  query := q
  gen k := if Uses q k then some (O (.gen k)) else none
  found := ∃ p, q = .test p ∧ ∃ s, E.Finds M has O p s
  call := match q with
    | .ask H shown r => (resolveWith E.S M has O H).map fun sk => E.callOf M has H shown r sk (session O H.κ sk)
    | _ => none

/-- The tables `O` would have given the outcomes in the log. -/
def Fits (log : Log Req Ans) (O : Tables Addr) : Prop := ∀ e ∈ log, E.entry e.marks e.has e.query O = e

/-- A party has the keys that Eve knows and the keys that it has used. -/
def has (M : List Mark) (log : Log Req Ans) : Set Key := {k | k ∈ E.knownKeys M ∨ ∃ e ∈ log, Uses e.query k}

/-- The parties may ask `q`. -/
structure Allowed (q : Query Req) : Prop where
  small : q.κ ≤ E.s
  request : ∀ H shown r, q = .ask H shown r → r ∈ (E.A H.κ).allowed

/-- The entry could have been written before the marks were `M` and the party's keys were `K`. -/
structure Earlier (e : Entry Req Ans) (M : List Mark) (K : Set Key) : Prop where
  marks : e.marks <:+ M
  keys : e.has ⊆ K
  used : ∀ k, Uses e.query k → k ∈ e.has
  allowed : E.Allowed e.query

/-- The log could have been written before the marks were `M`. -/
def Before (log : Log Req Ans) (M : List Mark) : Prop := ∀ e ∈ log, E.Earlier e M (E.has M log)

/-! ## Items

Sharing a *fine* item would make the views dependent, so Eve marks these at a very low threshold, as the paper's Eve
publishes cells. Sharing a *coarse* item would only make a pretended answer wrong. These are like the paper's stems. -/

/-- The secret keys in a query, and the words that it presents. -/
def fineOf (q : Query Req) : Set Item :=
  Item.key '' {k | Uses q k} ∪ {x | ∃ H shown r w, q = .ask H shown r ∧ w <+: (E.A H.κ).word r ∧ x = .noted H w}

def fine (log : Log Req Ans) : Set Item := {x | ∃ e ∈ log, x ∈ E.fineOf e.query}

/-- The public keys of the secret keys in an entry, and the words that it presents or obtains. -/
def coarseOf (e : Entry Req Ans) : Set Item :=
  {x | (∃ k v, e.gen k = some v ∧ x = .held ⟨k.κ, k.role, v⟩) ∨ ∃ H shown r w, e.query = .ask H shown r ∧
    (w <+: (E.A H.κ).word r ∨ ∃ c, e.call = some c ∧ w <+: (E.A H.κ).obtained c.ans) ∧ x = .opened H w}

def coarse (log : Log Req Ans) : Set Item := {x | ∃ e ∈ log, x ∈ E.coarseOf e}

/-- The item is marked, or is a key that was known from the start. -/
def Public (M : List Mark) (x : Item) : Prop := Marked M x ∨ ∃ k ∈ E.known, x = .key k

/-! ## Good states -/

/-- The party `p` has no two keys with one public key, and has every key for each public key that it owns. -/
structure Owns (M : List Mark) (p : Party) (has : Set Key) (O : Tables Addr) : Prop where
  distinct : ∀ pk a b, keyOf pk a ∈ has → keyOf pk b ∈ has → IsKeyFor E.S O pk a → IsKeyFor E.S O pk b → a = b
  owned : ∀ pk a, owner M pk = some p → IsKeyFor E.S O pk a → keyOf pk a ∈ has

/-- The parties share only public fine items. -/
def Separate (M : List Mark) (a b : Log Req Ans) : Prop := ∀ x ∈ E.fine a, x ∈ E.fine b → E.Public M x

/-- A state is good if the parties share nothing in private and Eve is right about the owners. -/
structure Good (M : List Mark) (log : Party → Log Req Ans) (O : Tables Addr) : Prop where
  separate : E.Separate M (log alice) (log bob)
  owns : ∀ p, E.Owns M p (E.has M (log p)) O

variable {E} {M : List Mark} {a b : Log Req Ans}

/-- A key that both parties have is known. -/
theorem Separate.known (h : E.Separate M a b) {k : Key} (ha : k ∈ E.has M a) (hb : k ∈ E.has M b) :
    k ∈ E.knownKeys M := by
  rcases ha with ha | ⟨e, he, ha⟩
  · exact ha
  rcases hb with hb | ⟨e', he', hb⟩
  · exact hb
  rcases h (.key k) ⟨e, he, .inl ⟨k, ha, rfl⟩⟩ ⟨e', he', .inl ⟨k, hb, rfl⟩⟩ with h | ⟨k', h, ⟨⟩⟩
  exacts [.inr h, .inl h]

theorem Good.separate_other {log : Party → Log Req Ans} {O : Tables Addr} (h : E.Good M log O) (p : Party) :
    E.Separate M (log p) (log !p) := by
  cases p
  exacts [h.separate, fun x hb ha => h.separate x ha hb]

end Setting
end EvaluationWithoutOT.Process
