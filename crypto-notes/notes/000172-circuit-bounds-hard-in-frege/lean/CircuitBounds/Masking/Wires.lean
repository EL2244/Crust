import CircuitBounds.Masking.Values
import CircuitBounds.Seeded.Realization
/-!
# The wires of the masked circuit (Sections 11.1 and 11.2)

Each index has its own key for each site, and a generator expands that key into a string on every input. We write each wire
as a function of the keys and of the variables of τ_f(U), which gives the circuit and the projection at the same time.
-/
noncomputable section
namespace CircuitBounds.Masking
variable {n q m : ℕ} {U : SeededCircuit n} {Key : Type}

abbrev Keys (U : SeededCircuit n) (q : ℕ) (Key : Type) := Fin q → Site U → Key

/-- A layer of masking around `U`, with `q` shares of each pointer and `2 ^ m` copies of each node. -/
structure Layer (U : SeededCircuit n) (q m : ℕ) (Key : Type) where
  generator : Bit q m → Wire Key n

/-- The true value that travels along an edge. It is not a wire of the masked circuit. -/
def trueValue (g : Site U) (e : Fin 2) : Wire (Situation U (Keys U q Key)) n := fun x α =>
  (carried U g e).value α (x.value α)

namespace Layer
variable (L : Layer U q m Key)

def string (key : Key) (p : Input n × Bit q m) : Bool := L.generator p.2 key p.1

def strings (κ : Keys U q Key) : Strings U q m := fun l g => L.string (κ l g)

theorem strings_update (ω : Keys U q Key) (i : Fin q) (κ : Site U → Key) :
    L.strings (Function.update ω i κ) = Function.update (L.strings ω) i fun g => L.string (κ g) := by
  funext l g
  by_cases own : l = i <;> simp [strings, own]

def edge (g : Site U) (e : Fin 2) (x : Situation U (Keys U q Key)) (α : Input n) : Edge q (Pos m) :=
  (L.strings x.key).edge α g e

/-- The copy `X_a[σ]`. It has the true value of `a` if `σ` is the pointer, and is a decoy otherwise. -/
def copy (a : Fin U.size) (σ : Pos m) : Wire (Situation U (Keys U q Key)) n := fun x α =>
  hide ((L.strings x.key).pointer (home U a α) a.castSucc) (x.value α a) ((L.strings x.key).decoys (home U a α) a) σ

/-- An entry of `Vⱼ` or `Wⱼ` after `t` rounds. -/
def row (g : Site U) (e : Fin 2) (lane : Lane q) (t : ℕ) (σ : Pos m) : Wire (Situation U (Keys U q Key)) n := fun x α =>
  (L.edge g e x α).row (trueValue g e x α) lane t σ

/-- The entry `A_e[σ]`. -/
def result (g : Site U) (e : Fin 2) (σ : Pos m) : Wire (Situation U (Keys U q Key)) n := fun x α =>
  (L.edge g e x α).result (trueValue g e x α) σ

/-- An edge starts from the copies of its source. The hypothesis `real` excludes the edges that only serve to define the row
of a seed bit. -/
theorem first_row_eq {g : Site U} {e : Fin 2} (real : carried U g e = source U g e) (σ : Pos m) :
    L.row g e .main 0 σ = fun x α => (source U g e).value α (L.copy · σ x α) := by
  funext x α
  change hide (∑ l, (L.strings x.key).nodeShare α (source U g e) l) ((carried U g e).value α (x.value α))
    (fun δ => (source U g e).value α fun b => (L.strings x.key).decoys (home U b α) b δ) σ = _
  rw [real]
  cases source U g e
  exacts [ite_self _, ite_self _, rfl]

/-- **Lemma 11.1.** The equation of a copy is a constraint of τ_f(U) at the pointer, and holds automatically elsewhere. -/
theorem copy_eq_combine (a : Fin U.size) (σ : Pos m) (x : Situation U (Keys U q Key)) (α : Input n)
    (holds : σ = (L.strings x.key).pointer (home U a α) a.castSucc → U.constraint x.f (home U a α) a x.y) :
    L.copy a σ x α = combine U a fun e => L.result a.castSucc e σ x (home U a α) := by
  simp only [copy, result, edge, Edge.result_eq, Strings.edge_pointer, hide]
  split
  next free => exact value_eq_combine (holds free)
  next => exact Strings.decoys_eq_combine ..

/-- The output is the entry 0 of the row that arrives at the sink. -/
theorem result_sink (e : Fin 2) (σ : Pos m) (x : Situation U (Keys U q Key)) (α : Input n) :
    L.result (sink U) e σ x α = hide 0 (x.f α) (L.edge (sink U) e x α).newDecoys σ := by
  have output : trueValue (sink U) e x α = x.f α := by
    simp [trueValue, carried, Situation.value, SeededCircuit.value]
  rw [result, Edge.result_eq, output, edge, Strings.edge_pointer_sink]

end Layer
end CircuitBounds.Masking
