import Shared.Cryptography.Definitions.Encodings
import TensorIsomorphism.Definitions.Ladder

/-!
# The walk on a ladder (Construction 7.2), and the eavesdroppers of Proposition 9.1

Each party draws all its coins at the start. The definitions up to the section on sessions are about one run.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Finset

/-! ## Bob's strategies -/

inductive Strategy | stop (j : ℕ) | relay (j : ℕ) | read
  deriving DecidableEq

instance : Coded Strategy :=
  .comap (fun | .stop j => some (false, j) | .relay j => some (true, j) | .read => none)
    (by rintro (_ | _ | _) (_ | _ | _) <;> simp)

/-- Bob draws one of `4 L - 3` tickets. One says Read, and each `j = i + 1` from `1` to `L - 1` has four. -/
def randomStrategy (L : ℕ) : Law Strategy :=
  (unif (Option (Fin (L - 1) × Fin 4))).map fun
    | none => .read
    | some (i, ticket) => ![.stop i, .stop (i + 1), .relay (i + 1), .relay (i + 1)] ticket

/-- In round `i`, the strategy sends the object of Bob's route. -/
def Strategy.onRoute (i : ℕ) : Strategy → Bool
  | .stop j => i ≤ j
  | .relay j => i < j
  | .read => true

/-- The bit `1` if more than half of the bits are `1`, and `0` otherwise. -/
def majority {N : ℕ} (b : Fin N → F2) : F2 := if N < 2 * #{r | b r = 1} then 1 else 0

namespace Ladder
variable (𝓛 : Ladder)

abbrev Round : Type := Fin 𝓛.L
abbrev Coins (j : ℕ) : Type := (𝓛.move j).Coins
abbrev Child (j : ℕ) : Type := (𝓛.move j).Child

/-- Alice's reply in round `j` consists of public coins and one answer for each child. -/
abbrev Reply (j : ℕ) : Type := 𝓛.Coins j × (𝓛.Child j → 𝓛.X (j + 1))

/-! ## Alice -/

/-- Alice's coins, besides her bit `a`: the public coins of each round, and a mask and a fresh sample for each
answer. -/
structure Alice where
  ρ : ∀ j : 𝓛.Round, 𝓛.Coins j
  mask : ∀ j : 𝓛.Round, 𝓛.Child j → 𝓛.G (j + 1)
  fresh : ∀ j : 𝓛.Round, 𝓛.Child j → 𝓛.X (j + 1)

instance : Coded 𝓛.Alice :=
  .comap (fun A => (A.ρ, A.mask, A.fresh)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-- She draws them independently. -/
def alice : Law 𝓛.Alice :=
  (Law.pi fun j : 𝓛.Round => (𝓛.move j).coins).bind fun ρ =>
  (Law.pi fun j : 𝓛.Round => (unif (𝓛.G (j + 1))).iid (𝓛.Child j)).bind fun mask =>
  (Law.pi fun j : 𝓛.Round => (𝓛.μ (j + 1)).iid (𝓛.Child j)).map fun fresh => ⟨ρ, mask, fresh⟩

variable {𝓛} in
/-- She answers the request `y` with its masked children if `a = 1`, and with fresh samples if `a = 0`. -/
def Alice.reply (A : 𝓛.Alice) (a : F2) (j : 𝓛.Round) (y : 𝓛.X j) : 𝓛.Reply j :=
  (A.ρ j, fun u => if a = 1 then 𝓛.mask (j + 1) (A.mask j u) ((𝓛.move j).child u y (A.ρ j)) else A.fresh j u)

/-! ## Bob -/

/-- Bob's coins, besides his strategy: the live pair at the top, and a mask and a fresh sample for each round. -/
structure Bob where
  start : 𝓛.X 0 × 𝓛.W 0
  mask : ∀ j : 𝓛.Round, 𝓛.G j
  fresh : ∀ j : 𝓛.Round, 𝓛.X j

instance : Coded 𝓛.Bob :=
  .comap (fun B => (B.start, B.mask, B.fresh)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-- He draws them independently. -/
def bob : Law 𝓛.Bob :=
  𝓛.top.bind fun start =>
  (Law.pi fun j : 𝓛.Round => unif (𝓛.G j)).bind fun mask =>
  (Law.pi fun j : 𝓛.Round => 𝓛.μ j).map fun fresh => ⟨start, mask, fresh⟩

namespace Bob
variable {𝓛} (B : 𝓛.Bob)

/-- His private route. He takes the correct child for the public coins `ρ`, and masks it together with its witness. -/
def route (ρ : ∀ j : 𝓛.Round, 𝓛.Coins j) : ∀ j, j < 𝓛.L → 𝓛.X j × 𝓛.W j
  | 0, _ => B.start
  | j + 1, h =>
    let (y, w) := route ρ j (by omega)
    let (u, w') := (𝓛.move j).correct y w (ρ ⟨j, by omega⟩)
    let g := B.mask ⟨j + 1, h⟩
    (𝓛.mask (j + 1) g ((𝓛.move j).child u y (ρ ⟨j, by omega⟩)), 𝓛.maskWitness (j + 1) g w')

/-- The index `u_j` of the correct child in round `j`. -/
def choice (ρ : ∀ j : 𝓛.Round, 𝓛.Coins j) (j : 𝓛.Round) : 𝓛.Child j :=
  let (y, w) := B.route ρ j j.2
  ((𝓛.move j).correct y w (ρ j)).1

/-- The answer for the correct child, among Alice's replies `e`. -/
def correctAnswer (e : ∀ j : 𝓛.Round, 𝓛.Reply j) (j : 𝓛.Round) : 𝓛.X (j + 1) :=
  (e j).2 (B.choice (fun i => (e i).1) j)

/-- His request is the object of his route, or the last correct answer under a new mask, or a fresh sample. -/
def request (strategy : Strategy) (e : ∀ j : 𝓛.Round, 𝓛.Reply j) : ∀ j : 𝓛.Round, 𝓛.X j
  | ⟨0, _⟩ => B.start.1
  | ⟨j + 1, h⟩ =>
    if strategy.onRoute (j + 1) then (B.route (fun i => (e i).1) (j + 1) h).1
    else if strategy = .relay (j + 1) then 𝓛.mask (j + 1) (B.mask ⟨j + 1, h⟩) (B.correctAnswer e ⟨j, by omega⟩)
    else B.fresh ⟨j + 1, h⟩

open Classical in
/-- His guess `s` at Alice's bit. Read applies the test to the correct answer of the last round. -/
def guess (strategy : Strategy) (e : ∀ j : 𝓛.Round, 𝓛.Reply j) : F2 :=
  match strategy with
  | .stop _ => 1
  | .relay _ => 0
  | .read => if ∃ j : 𝓛.Round, j + 1 = 𝓛.L ∧ 𝓛.Z (j + 1) (B.correctAnswer e j) then 1 else 0

end Bob

/-! ## Messages -/

/-- All messages of a `Protocol` have one type. Here a message has a box for each thing that is sent in a run, and the
sender fills in the one whose turn it is. -/
structure Message where
  request : ∀ j : 𝓛.Round, Option (𝓛.X j) := fun _ => none
  reply : ∀ j : 𝓛.Round, Option (𝓛.Reply j) := fun _ => none
  last : Option F2 := none

instance : Coded 𝓛.Message :=
  .comap (fun m => (m.request, m.reply, m.last)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

instance : Bits 𝓛.Message :=
  bitsOfInjective (fun m => (m.request, m.reply, m.last)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

section
variable {𝓛}

/-- What has been sent in the messages `t`. A box that has not been filled reads as a default value. -/
def requestIn (t : List 𝓛.Message) (j : 𝓛.Round) : 𝓛.X j := (t[2 * j.val]?.bind (·.request j)).getD default
def replyIn (t : List 𝓛.Message) (j : 𝓛.Round) : 𝓛.Reply j := (t[2 * j.val + 1]?.bind (·.reply j)).getD default
def lastIn (t : List 𝓛.Message) : F2 := (t[2 * 𝓛.L]?.bind (·.last)).getD 0

/-- Bob's next message. The last one is his key bit `κ` plus his guess. -/
def Bob.says (B : 𝓛.Bob) (strategy : Strategy) (κ : F2) (t : List 𝓛.Message) : 𝓛.Message where
  request j := if t.length = 2 * j.val then some (B.request strategy (replyIn t) j) else none
  last := if t.length = 2 * 𝓛.L then some (κ + B.guess strategy (replyIn t)) else none

/-- Alice's next message. -/
def Alice.says (A : 𝓛.Alice) (a : F2) (t : List 𝓛.Message) : 𝓛.Message where
  reply j := if t.length = 2 * j.val + 1 then some (A.reply a j (requestIn t j)) else none

/-- The messages of run `r`, among those of `N` parallel runs. -/
def ofRun {N : ℕ} (r : Fin N) (t : List (Fin N → 𝓛.Message)) : List 𝓛.Message := t.map (· r)

end

/-! ## A session -/

/-- The total weight of Bob's strategies. -/
def Λ : ℕ := 4 * 𝓛.L - 3

/-- The number of runs. The parameter `lam` is the paper's λ. -/
def N (lam : ℕ) : ℕ := 8 * lam * 𝓛.Λ ^ 2

/-- **The walk.** Bob speaks first, so he is the library's party `A`. He outputs his key bit, and Alice takes a majority
over the runs. -/
def walk (lam : ℕ) : Protocol (F2 × (Fin (𝓛.N lam) → Strategy × 𝓛.Bob)) (Fin (𝓛.N lam) → F2 × 𝓛.Alice)
    (Fin (𝓛.N lam) → 𝓛.Message) F2 where
  secretA := (unif F2).prod (((randomStrategy 𝓛.L).prod 𝓛.bob).iid _)
  secretB := ((unif F2).prod 𝓛.alice).iid _
  messages := 2 * 𝓛.L + 1
  sayA := fun (κ, runs) t r => let (strategy, B) := runs r; B.says strategy κ (ofRun r t)
  sayB := fun runs t r => let (a, A) := runs r; A.says a (ofRun r t)
  keyA := fun (κ, _) _ => κ
  keyB := fun runs t => majority fun r => let (a, _) := runs r; lastIn (ofRun r t) + a

/-- The walk on a family of ladders runs in time polynomial in the parameters of the family and in λ. -/
def WalkRunsInPolyTime {α : Type} [Coded α] (𝓛 : α → Ladder) : Prop := RunsInPolyTime fun p : α × ℕ => (𝓛 p.1).walk p.2

/-! ## Communication -/

variable {𝓛} {N : ℕ}

/-- The number of objects in a message. -/
def Message.objects (m : 𝓛.Message) : ℕ :=
  ∑ j, ((if (m.request j).isSome then 1 else 0) + if (m.reply j).isSome then Fintype.card (𝓛.Child j) else 0)

/-- The number of bits in its filled boxes. -/
def Message.bits (m : 𝓛.Message) : ℕ :=
  ∑ j, ((if (m.request j).isSome then len (𝓛.X j) else 0) + if (m.reply j).isSome then len (𝓛.Reply j) else 0) +
    if m.last.isSome then 1 else 0

/-- The sum of such a count over the messages of all runs. -/
def total (count : 𝓛.Message → ℕ) (t : List (Fin N → 𝓛.Message)) : ℕ := ∑ r, ((ofRun r t).map count).sum

/-! ## Eavesdroppers made from a distinguisher -/

variable (i : 𝓛.Round) (u : 𝓛.Child i) (distinguisher : 𝓛.X (i + 1) × 𝓛.X (i + 1) → Law F2)

/-- Eve applies the distinguisher to child `u` of Bob's request in round `i` of run `r`, and to Alice's answer for that
child. She takes the result for Bob's guess, and adds it to the last bit of the run. -/
def oneCall (r : Fin N) (t : List (Fin N → 𝓛.Message)) : Law F2 :=
  let (ρ, e) := replyIn (ofRun r t) i
  (distinguisher ((𝓛.move i).child u (requestIn (ofRun r t) i) ρ, e u)).map (lastIn (ofRun r t) + ·)

/-- She does so in every run, and takes the majority. -/
def manyCalls (t : List (Fin N → 𝓛.Message)) : Law F2 :=
  (Law.pi fun r => oneCall i u distinguisher r t).map majority

end Ladder

/-- The probability that Eve, given all the messages, outputs the key of the party who speaks first. -/
def success {A B M : Type} (P : Protocol A B M F2) (Eve : List M → Law F2) : ℝ :=
  P.session.ex fun (messages, key) => (Eve (List.ofFn messages)).pr (· = key)

end TensorIsomorphism
