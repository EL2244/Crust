import DenseCNF.Statements
import Shared.ProofSystems.ParityResolution.Basic
import Shared.ProofSystems.RandomCNF.Unsatisfiable
/-!
# The setting (Section 1)

The known facts with which the paper begins. Nothing else depends on them.
-/
namespace DenseCNF
open ProofSystems
variable {V : Type}

theorem sound_and_complete : SoundAndComplete := by
  refine fun n Φ => ⟨?sound, ?contains, fun unsatisfiable => ?complete⟩
  case sound => exact fun _ ⟨lines, refutes, _⟩ => ParityResolution.refutable_iff.1 ⟨lines, refutes⟩
  case contains =>
    exact fun _ ⟨_, refutes, size⟩ => let ⟨_, linear, same⟩ := refutes.toLinear; ⟨_, linear, same ▸ size⟩
  case complete =>
    obtain ⟨lines, refutes, size⟩ := Resolution.exists_refutation_length_lt unsatisfiable (List.nodup_finRange n)
      fun _ _ l _ => List.mem_finRange l.1
    rw [List.length_finRange, ← pow_succ'] at size
    exact ⟨lines, refutes, mod_cast size.le⟩

theorem unsatisfiable : Unsatisfiable := fun _ dense =>
  RandomCNF.tendsto_unsatisfiable_three (dense.mono fun _ h => by linarith)

/-- Every solution of the system satisfies the equation `g`. -/
private def Implies (system : List (LinearEquation V)) (g : LinearEquation V) : Prop :=
  ∀ x, (∀ e ∈ system, parity x e.1 = e.2) → parity x g.1 = g.2

/-- One step of elimination. If `g` follows from `e` and other equations, then these imply `g`, or `¬e`, or `e + g`.
Otherwise the sum of three counterexamples would satisfy them all and violate `g`. -/
private theorem Implies.eliminate {system : List (LinearEquation V)} {e g : LinearEquation V}
    (h : Implies (e :: system) g) : ∃ f, Implies system f ∧ Implies [e, f] g := by
  by_contra! none
  have counterexample (f : LinearEquation V) (hf : Implies [e, f] g) :
      ∃ x, (∀ e ∈ system, parity x e.1 = e.2) ∧ parity x f.1 ≠ f.2 := by
    simpa only [Implies, not_forall, exists_prop] using mt (none f) (not_not.2 hf)
  simp only [Implies, List.forall_mem_cons] at h counterexample
  obtain ⟨x, hx, x_fails⟩ := counterexample g (by grind)
  obtain ⟨y, hy, y_fails⟩ := counterexample (e.1, !e.2) (by grind)
  obtain ⟨z, hz, z_fails⟩ := counterexample (e.1 ++ g.1, e.2 ^^ g.2) (by grind [parity_append])
  have sum := h fun v => (x v ^^ y v) ^^ z v
  simp +contextual only [parity_xor, hx, hy, hz, Bool.xor_self, Bool.false_xor, implies_true, and_true] at sum
  have at_x : parity x e.1 = (!e.2) ∧ parity x g.1 = !g.2 := by grind
  have at_y : parity y e.1 = e.2 ∧ parity y g.1 = g.2 := by grind
  have at_z : parity z e.1 = (!e.2) ∧ parity z g.1 = g.2 := by
    have := fun holds => h z ⟨holds, hz⟩
    revert this z_fails
    simp only [parity_append]
    cases parity z e.1 <;> cases parity z g.1 <;> cases e.2 <;> cases g.2 <;> decide
  simp [at_x, at_y, at_z] at sum

private theorem Implies.derive {Φ : List (LinearClause V)} {e g : LinearEquation V} {system : List (LinearEquation V)}
    (h : Implies (e :: system) g) (given : ∀ f ∈ e :: system, [f] ∈ Φ) :
    ∃ lines, Derivation (ParityResolution.Infers Φ) ([g] :: lines) ∧ lines.length = 2 * system.length + 1 := by
  induction system generalizing e g with
  | nil =>
    exact ⟨[[e]], (Derivation.nil.cons (.clause (given e (.head _))) (by simp)).cons
      (.implied (A := [e]) (B := [e]) fun x he _ => by simpa using h x (by simpa using he)) (by simp), rfl⟩
  | cons e' system ih =>
    obtain ⟨f, implied, step⟩ := h.eliminate
    obtain ⟨lines, derives, size⟩ := ih implied fun f hf => given f (.tail _ hf)
    refine ⟨[e] :: [f] :: lines, (derives.cons (.clause (given e (.head _))) (by simp)).cons
      (.implied (A := [e]) (B := [f]) fun x he hf => ?_) (by simp), by simp [size]; omega⟩
    simpa using step x (by simp_all)

theorem gaussian_elimination : GaussianElimination := by
  rintro V (_ | ⟨e, system⟩) contradictory
  · simp at contradictory
  obtain ⟨lines, derives, size⟩ := Implies.derive (g := ([], true)) (fun x hx => (contradictory ⟨x, hx⟩).elim)
    fun _ => List.mem_map_of_mem (f := fun e => [e])
  refine ⟨[] :: _, ⟨derives.cons (.implied (A := [([], true)]) (B := [([], true)]) (by simp [parity])) (by simp),
    .head _⟩, ?_⟩
  simp [size]
  linarith

end DenseCNF
