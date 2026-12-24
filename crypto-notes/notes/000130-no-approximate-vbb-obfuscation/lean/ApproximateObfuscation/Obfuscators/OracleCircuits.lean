import ApproximateObfuscation.Background.Attackers
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Ideal.Simulation

/-!
# Running a circuit with oracle gates

A circuit with `s` gates is evaluated by updating all of its gates `s` times. Each gate has one query; for a gate that does not
call the oracle this is the zero string, and the answer is ignored.
-/

noncomputable section

namespace ApproximateObfuscation.OracleNetlist

open Complexity Cryptography

section
variable {ℓ a b : ℕ} (C : OracleNetlist ℓ a b) (R : Str ℓ → F2) (x : Str a)

/-- The query of the gate `g`, if the earlier gates have the values `v`. -/
def queryFrom (v : Fin C.1 → F2) (g : Fin C.1) : Str ℓ := fun i => (C.2.2 g).elim 0 fun wires => Gates.read x v g (wires i)

/-- The value of the gate `g`, given the earlier values and the answer to its query. -/
def valueFrom (v : Fin C.1 → F2) (g : Fin C.1) (answer : F2) : F2 :=
  (C.2.2 g).elim (C.2.1.op g (Gates.read x v g (C.2.1.left g)) (Gates.read x v g (C.2.1.right g))) fun _ => answer

/-- The query of the gate `g`, with the oracle `R` and the input `x`. -/
def query (g : Fin C.1) : Str ℓ := C.queryFrom x (C.value R x) g

/-- The values of all gates, if the gate `g` is answered by `answer g`. -/
def replay (answer : Fin C.1 → Str ℓ → F2) : Fin C.1 → F2 :=
  (fun v g => C.valueFrom x v g (answer g (C.queryFrom x v g)))^[C.1] fun _ => 0

theorem value_eq (g : Fin C.1) : C.value R x g = C.valueFrom x (C.value R x) g (R (C.query R x g)) := by
  rw [value]
  unfold valueFrom query queryFrom
  cases C.2.2 g <;> rfl

variable {C R x}

theorem queryFrom_congr {v v' : Fin C.1 → F2} {g : Fin C.1} (h : ∀ g' < g, v g' = v' g') :
    C.queryFrom x v g = C.queryFrom x v' g := by
  unfold queryFrom
  simp only [Gates.read_congr x h]

/-- A gate gets its true value as long as the true queries up to it get the true answers. -/
theorem replay_eq {answer : Fin C.1 → Str ℓ → F2} {g : Fin C.1} (h : ∀ g' ≤ g, answer g' (C.query R x g') = R (C.query R x g')) :
    C.replay x answer g = C.value R x g := by
  suffices ∀ k, ∀ g' ≤ g, g'.val < k →
    (fun v g => C.valueFrom x v g (answer g (C.queryFrom x v g)))^[k] (fun _ => 0) g' = C.value R x g' from this _ g le_rfl g.2
  intro k
  induction k with
  | zero => exact nofun
  | succ k ih =>
    intro g' le lt
    have earlier (g'') (lt' : g'' < g') := ih g'' (lt'.le.trans le) (by omega)
    rw [Function.iterate_succ_apply', queryFrom_congr earlier, ← query, h g' le, value_eq]
    rw [valueFrom, valueFrom, Gates.read_congr x earlier, Gates.read_congr x earlier]

theorem value_eq_replay : C.value R x = C.replay x fun _ => R := funext fun _ => (replay_eq fun _ _ => rfl).symm

/-- A run depends only on the answers to its own queries. -/
theorem value_congr {R' : Str ℓ → F2} (h : ∀ g, R' (C.query R x g) = R (C.query R x g)) : C.value R' x = C.value R x :=
  value_eq_replay.trans (funext fun _ => replay_eq fun g _ => h g)

theorem hasQueries_run (C : OracleNetlist ℓ a b) (x : Str a) : HasQueries (C.run · x) (C.1 * C.1) := by
  have sweep (v) := HasQueries.pi fun g => (HasQueries.query (R := F2) (C.queryFrom x v g)).map (C.valueFrom x v g)
  refine (((HasQueries.iterate sweep (fun _ => 0) C.1).map fun v k => (C.2.1.out k).elim x (Sum.elim id v)).congr
    fun R => ?_).mono (by simp)
  unfold run
  rw [value_eq_replay, replay]

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {ℓ a b : α → ℕ} {C : ∀ c, OracleNetlist (ℓ c) (a c) (b c)} {x : ∀ c, Str (a c)}

@[ptime] theorem ptime_read {s : α → ℕ} {v : ∀ c, Fin (s c) → F2} {g : ∀ c, Fin (s c)} {wire : ∀ c, Fin (a c) ⊕ F2 ⊕ Fin (s c)}
    (hx : PTime e x) (hv : PTime e v) (hg : PTime e g) (hwire : PTime e wire) :
    PTime e fun c => Gates.read (x c) (v c) (g c) (wire c) := by
  simp only [Gates.read, Function.id_def]
  ptime

@[ptime] theorem ptime_queryFrom {v : ∀ c, Fin (C c).1 → F2} {g : ∀ c, Fin (C c).1} (hℓ : PTime e ℓ) (hC : PTime e C)
    (hx : PTime e x) (hv : PTime e v) (hg : PTime e g) : PTime e fun c => (C c).queryFrom (x c) (v c) (g c) := by
  unfold queryFrom
  ptime

@[ptime] theorem ptime_replay {answer : ∀ c, Fin (C c).1 → Str (ℓ c) → F2} (hℓ : PTime e ℓ) (hC : PTime e C) (hx : PTime e x)
    (hanswer : PTime (ext e fun c => Fin (C c).1 × Str (ℓ c)) fun p => answer p.1 p.2.1 p.2.2) :
    PTime e fun c => (C c).replay (x c) (answer c) := by
  unfold replay valueFrom
  ptime

theorem ptime_run {R : ∀ c, Str (ℓ c) → F2} (hℓ : PTime e ℓ) (hb : PTime e b) (hC : PTime e C) (hx : PTime e x)
    (hR : PTime (ext e fun c => Str (ℓ c)) fun p => R p.1 p.2) : PTime e fun c => (C c).run (R c) (x c) := by
  unfold run
  simp only [value_eq_replay, Function.id_def]
  ptime

end ApproximateObfuscation.OracleNetlist
