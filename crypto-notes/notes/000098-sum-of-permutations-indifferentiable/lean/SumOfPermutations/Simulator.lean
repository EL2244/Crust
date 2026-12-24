import SumOfPermutations.Table
import SumOfPermutations.Procedures
import SumOfPermutations.Simulator.Polynomials

/-!
# The simulator (Procedures 9.2 and 9.4)

The simulator draws a candidate answer and keeps it with probability proportional to a product of weights. It never
computes a weight. With the substitution `α(v) = 1 - 5 θ s_v` and `h(z) = 1 + 2.5 θ s_z`, the equations for the weights
say that each unknown `s` is the mean of a random monomial in the unknowns. The bias of the coin that decides on the
candidate has the same form. To toss that coin, the simulator draws a monomial, and substitutes random monomials for
unknowns until only a sign is left.
-/

noncomputable section
namespace SumOfPermutations.Sim
open Poly

/-- There is an unknown for each vertex and for each color. -/
abbrev Unknown (Γ : Graph) : Type := Γ.V ⊕ Γ.Z

variable {Γ : Graph} {K : Type} (T : List (Entry Γ))

/-! ## Access to the table -/

def lookup (a : Ask Γ) : Option (Entry Γ) := T.find? (·.Answers a)

def isUsed (v : Γ.V) : Bool := (lookup T (.inverse v)).isSome

def randomEntry : Law (Entry Γ) := law fun i : Fin (T.length - 1 + 1) => T.getD i default

/-! ## The equations -/

/-- `128 θ p`, as long as `θ ≤ 1/128`. In a fuller table the simulator goes on, and nothing is claimed but its cost. -/
def sparse (p : Poly (Unknown Γ)) : Poly (Unknown Γ) := scale (128 * T.length / Γ.L) p

/-- Upper bounds on `α` and `h`. -/
abbrev αmax : ℚ := 1 + 5 / 128
@[inherit_doc αmax] abbrev hmax : ℚ := 1 + 5 / 256

/-- `s_v`, which is zero at a used vertex. -/
def sPoly (v : Γ.V) : Poly (Unknown Γ) := if isUsed T v then zero else var (.inl v)

/-- `α(v) / αmax`. -/
def αPoly (v : Γ.V) : Poly (Unknown Γ) := if isUsed T v then zero else blend 1 one (5 / 128) (neg (sparse T (var (.inl v))))

/-- `h(z) / hmax`. -/
def hPoly (z : Γ.Z) : Poly (Unknown Γ) := blend 1 one (5 / 256) (sparse T (var (.inr z)))

/-- The bracket of (9.4): `(2/5) h(z) (2 - 1_U(u^z) - 10 θ s_{u^z} - 25 θ s_v s_{v^z})`. -/
def colorBracket (z : Γ.Z) (u v : Γ.V) : Poly (Unknown Γ) :=
  scale (2 / 5 * hmax * (2 + 35 / 128) : ℚ) <| (hPoly T z).mul <|
    blend 2 (blend 1 one 1 (if isUsed T (Γ.mate u z) then zero else one))
      (35 / 128) (neg (sparse T (blend 10 (sPoly T (Γ.mate u z)) 25 ((sPoly T v).mul (sPoly T (Γ.mate v z))))))

/-- The bracket of (9.5): `(1/5) α(v) (2.5 s_z α(v^z) - 1 - h(z') α(v^{z'}))`. -/
def vertexBracket (v : Γ.V) (z z' : Γ.Z) : Poly (Unknown Γ) :=
  scale (1 / 5 * αmax * (5 / 2 * αmax + (1 + hmax * αmax)) : ℚ) <| (αPoly T v).mul <|
    blend (5 / 2 * αmax) ((var (.inr z)).mul (αPoly T (Γ.mate v z)))
      (1 + hmax * αmax) (neg (blend 1 one (hmax * αmax) ((hPoly T z').mul (αPoly T (Γ.mate v z')))))

/-- The right side of the equation for each unknown. To draw a uniform color we draw a value, and start over if it is no
color. -/
def rule : Unknown Γ → Poly (Unknown Γ)
  | .inr z => (randomEntry T).bind fun e => (unif Γ.V).bind fun v =>
    blend 1 (colorBracket T z e.vertex v) 1 (colorBracket T z (Γ.mate e.vertex e.color) v)
  | .inl v => (unif Γ.Y).bind fun y =>
    if Γ.value (Γ.color y) = y then (randomEntry T).bind fun e => vertexBracket T v (Γ.color y) e.color else var (.inl v)

/-! ## Answering a query -/

/-- `((1 + a p) (1 + b p') - 1) / ((1 + a) (1 + b) - 1)`. -/
def compound (a : ℚ) (p : Poly (Unknown Γ)) (b : ℚ) (p' : Poly (Unknown Γ)) : Poly (Unknown Γ) :=
  blend a p (b + a * b) (blend b p' (a * b) (p.mul p'))

/-- The coin that accepts the edge of color `z` at `v` with probability `(8/9) α(v) α(v^z) h(z)`, if both ends are
unused. -/
def verdict (v : Γ.V) (z : Γ.Z) : Poly (Unknown Γ) :=
  blend 7 one 2 <| scale (8 * (hmax * αmax ^ 2 - 1) : ℚ) <|
    compound (hmax - 1) (sparse T (var (.inr z))) (αmax ^ 2 - 1) <|
      compound (αmax - 1) (neg (sparse T (var (.inl v)))) (αmax - 1) (neg (sparse T (var (.inl (Γ.mate v z)))))

/-- The entry shares nothing with the table. -/
def isOpen (e : Entry Γ) : Bool :=
  !(lookup T (.forward e.input)).isSome && !isUsed T e.vertex && !isUsed T (Γ.mate e.vertex e.color)

/-- A uniform entry among those that answer the query and agree with `F`. -/
def candidate (k : K) : Ask Γ → Proc (K × Γ.X) Γ.Y (Entry Γ)
  | .forward x => do
    let sum ← Proc.query (k, x)
    let v ← Proc.sample (unif Γ.V)
    pure ⟨x, v, Γ.color sum⟩
  | .inverse y => do
    let x ← Proc.sample (unif Γ.X)
    let sum ← Proc.query (k, x)
    let flip ← Proc.sample (unif Bool)
    pure ⟨x, if flip then Γ.mate y (Γ.color sum) else y, Γ.color sum⟩

/-- **Procedure 9.2.** Substitute for unknowns until none is left, or until the credit for calls runs out. -/
def estimate : ℕ → Monomial (Unknown Γ) → Proc (K × Γ.X) Γ.Y (ℕ × Monomial (Unknown Γ)) :=
  Proc.loop (fun m => !m.2.isEmpty) fun m => Proc.sample (m.expand (rule T))

/-- One trial. It earns credit for eight calls, and returns the credit that is left, with the candidate if it is
accepted. -/
def trial (k : K) (a : Ask Γ) (calls : ℕ) : Proc (K × Γ.X) Γ.Y (ℕ × Option (Entry Γ)) := do
  let e ← candidate k a
  let m ← Proc.sample (verdict T e.vertex e.color)
  let r ← estimate T (calls + 8) m
  pure (r.1, if isOpen T e && r.2.1 && r.2.2.isEmpty then some e else none)

/-- Make trials until one accepts, or until the credit for trials runs out. -/
def search (k : K) (a : Ask Γ) (trials calls : ℕ) : Proc (K × Γ.X) Γ.Y (ℕ × ℕ × Option (Entry Γ)) :=
  Proc.loop (fun r => !r.2.isSome) (fun r => trial T k a r.1) trials (calls, none)

/-- A table for each key, and the two credits, which take the place of the abort conditions (i) and (ii). -/
structure Memory (Γ : Graph) (K : Type) where
  tables : K → List (Entry Γ)
  trials : ℕ
  calls : ℕ

open Classical in
/-- **Procedure 9.4.** A new query earns credit for two trials. If the search fails, the answer is arbitrary and is not
recorded. -/
def answer (m : Memory Γ K) (k : K) (a : Ask Γ) : Proc (K × Γ.X) Γ.Y (Entry Γ × Memory Γ K) :=
  match lookup (m.tables k) a with
  | some e => pure (e, m)
  | none => do
    let r ← search (m.tables k) k a (m.trials + 2) m.calls
    match r.2.2 with
    | some e => pure (e, ⟨Function.update m.tables k (m.tables k ++ [e]), r.1, r.2.1⟩)
    | none => pure (default, ⟨m.tables, r.1, r.2.1⟩)

end Sim

/-- The simulator for random perfect matchings. -/
def simulator (Γ : Graph) (K : Type) : Procedure (K × Γ.X) Γ.Y (K × Ask Γ) (Entry Γ) (Sim.Memory Γ K) where
  start := ⟨fun _ => [], Nat.log 2 (Fintype.card Γ.X), 4 * Nat.log 2 (Fintype.card Γ.X)⟩
  answer m q := Sim.answer m q.1 q.2

end SumOfPermutations
