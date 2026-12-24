import CircuitBounds.Masking.EdgeGates
/-!
# The pointers and decoys of the masked circuit (Section 11.1)

Each node of `U` becomes a row of copies. Every index contributes a string of bits for each node on each input, and these
strings determine all pointers and all decoys. Nothing in this file assumes that the strings come from a generator.
-/
noncomputable section
namespace CircuitBounds.Masking
variable {n q m : ℕ} (U : SeededCircuit n)

/-! ## The edges of the circuit -/

/-- A site is a node of `U`, or the sink, which comes last. The sink reads the output and has the pointer 0. -/
abbrev Site := Fin (U.size + 1)

abbrev sink : Site U := Fin.last U.size

/-- The input on which the row of a node is made. A seed bit has one row for all inputs. -/
def home (a : Fin U.size) (α : Input n) : Input n := (U.var α a).1

open Classical in
/-- The node whose row enters a site along the edge `e`. To treat all sites alike, we make the row of a seed bit by an edge
that starts without decoys. Only the result of such an edge is part of the circuit. -/
def source (g : Site U) (e : Fin 2) : Node n U.size :=
  Fin.lastCases (.gate U.output) (fun a => if U.IsSeed a then .const false else U.circuit.arg a e) g

open Classical in
/-- The node whose true value travels along the edge. -/
def carried (g : Site U) (e : Fin 2) : Node n U.size :=
  Fin.lastCases (.gate U.output) (fun a => if U.IsSeed a then .gate a else U.circuit.arg a e) g

open Classical in
/-- A gate is applied to the results of its two edges, at every position. -/
def combine (a : Fin U.size) (arrived : Fin 2 → Bool) : Bool :=
  if U.IsSeed a then arrived 0 else (U.circuit.type a).apply (arrived 0) (arrived 1)

variable {U}

theorem source_lt {g : Site U} {e : Fin 2} {b : Fin U.size} (h : source U g e = .gate b) : b.castSucc < g := by
  induction g using Fin.lastCases with
  | last => exact Fin.castSucc_lt_last b
  | cast a =>
    rw [source, Fin.lastCases_castSucc] at h
    split at h
    · cases h
    · exact U.circuit.acyclic a e b h

/-- At the pointer, applying the gate gives the true value if the constraint of `U` holds. -/
theorem value_eq_combine {f : Input n → Bool} {α : Input n} {a : Fin U.size} {y : U.Var → Bool}
    (holds : U.constraint f (home U a α) a y) :
    U.value f y α a = combine U a fun e => (carried U a.castSucc e).value (home U a α) (U.value f y (home U a α)) := by
  by_cases seed : U.IsSeed a <;> simp only [combine, carried, Fin.lastCases_castSucc, seed, ite_true, ite_false]
  · exact U.value_seed f seed y _ _
  · rw [show home U a α = α from ite_eq_right seed] at holds ⊢
    exact holds seed

/-! ## The pseudorandom strings -/

/-- A string holds a share of the pointer and, for each edge, a row of noise and a pad for each lane. -/
abbrev Bit (q m : ℕ) := Fin m ⊕ Fin 2 × Option (Lane q) × Pos m

/-- A string for each index, site and input. -/
abbrev Strings (U : SeededCircuit n) (q m : ℕ) := Fin q → Site U → Input n × Bit q m → Bool

namespace Strings
variable (R : Strings U q m)

def share (α : Input n) (g : Site U) (l : Fin q) : Pos m := fun b => R l g (α, .inl b)

def noise (α : Input n) (g : Site U) (e : Fin 2) (l : Fin q) (δ : Pos m) : Bool := R l g (α, .inr (e, none, δ))

/-- The pointer is the sum of its shares. The sink ignores its own. -/
def pointer (α : Input n) (g : Site U) : Pos m := ∑ l, R.share α g l

/-- The decoy at distance `δ` from the pointer of `a` comes from the decoys of the arguments at the same distance. -/
def decoys (α : Input n) (a : Fin U.size) (δ : Pos m) : Bool :=
  combine U a fun e =>
    (source U a.castSucc e).value α (fun b => if _earlier : b < a then decoys (home U b α) b δ else false) +
      ∑ l, R.noise α a.castSucc e l δ
termination_by a.val
decreasing_by exact _earlier

/-- A constant or an input bit is not hidden: its shares are 0. -/
def nodeShare (α : Input n) : Node n U.size → Fin q → Pos m
  | .gate b => R.share (home U b α) b.castSucc
  | _ => fun _ => 0

/-- The edge `e` into the site `g`, on the input `α`. -/
def edge (α : Input n) (g : Site U) (e : Fin 2) : Edge q (Pos m) where
  sourceShare := R.nodeShare α (source U g e)
  targetShare l := if g = sink U then 0 else R.share α g l
  oldDecoys δ := (source U g e).value α fun b => R.decoys (home U b α) b δ
  noise := R.noise α g e
  pad l lane σ := R l g (α, .inr (e, some lane, σ))

theorem edge_pointer (α : Input n) (a : Fin U.size) (e : Fin 2) :
    (R.edge α a.castSucc e).pointer = R.pointer α a.castSucc :=
  Finset.sum_congr rfl fun _ _ => ite_eq_right (Fin.castSucc_lt_last a).ne

theorem edge_pointer_sink (α : Input n) (e : Fin 2) : (R.edge α (sink U) e).pointer = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_left rfl

/-- Away from the pointer, the equation of a gate holds automatically. -/
theorem decoys_eq_combine (α : Input n) (a : Fin U.size) (δ : Pos m) :
    R.decoys α a δ = combine U a fun e => (R.edge α a.castSucc e).newDecoys δ := by
  rw [decoys]
  refine congrArg (combine U a) (funext fun e => congrArg (· + ∑ l, R.noise α a.castSucc e l δ) ?_)
  change Node.value α _ (source U a.castSucc e) = Node.value α _ (source U a.castSucc e)
  rcases h : source U a.castSucc e with _ | _ | b
  exacts [rfl, rfl, dite_eq_left (show b < a from source_lt h)]

/-! ## What an edge depends on -/

variable {R} {R' : Strings U q m} {g : Site U}

theorem decoys_congr (same : ∀ l, ∀ g' < g, R' l g' = R l g') (α : Input n) (a : Fin U.size) (lt : a.castSucc < g)
    (δ : Pos m) : R'.decoys α a δ = R.decoys α a δ := by
  have earlier : (fun b => if _ : b < a then R'.decoys (home U b α) b δ else false) =
      fun b => if _ : b < a then R.decoys (home U b α) b δ else false := funext fun b => by
    by_cases before : b < a
    · rw [dite_eq_left before, dite_eq_left before]
      exact decoys_congr same _ b (Fin.lt_def.2 (Nat.lt_trans before lt)) δ
    · rw [dite_eq_right before, dite_eq_right before]
  rw [decoys, decoys, earlier]
  simp only [noise, same _ _ lt]
termination_by a.val
decreasing_by exact before

/-- The row that enters an edge depends only on the strings of earlier sites. -/
theorem source_congr (same : ∀ l, ∀ g' < g, R' l g' = R l g') (α : Input n) (e : Fin 2) :
    (R'.edge α g e).sourceShare = (R.edge α g e).sourceShare ∧ (R'.edge α g e).oldDecoys = (R.edge α g e).oldDecoys := by
  simp only [edge]
  rcases h : source U g e with _ | _ | b
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨funext fun l => funext fun _ => congrFun (same l _ (source_lt h)) _,
      funext (decoys_congr same _ b (source_lt h))⟩

/-- Round `l` uses only strings of the index `l`. -/
theorem usedIn_congr {l : Fin q} (same : R' l = R l) (α : Input n) (g : Site U) (e : Fin 2) :
    (R'.edge α g e).usedIn l = (R.edge α g e).usedIn l := by
  have shares (β g) : R'.share β g l = R.share β g l := by unfold share; rw [same]
  simp only [Edge.usedIn, edge, shares, same]
  cases source U g e <;> simp only [nodeShare, shares]

end Strings
end CircuitBounds.Masking
