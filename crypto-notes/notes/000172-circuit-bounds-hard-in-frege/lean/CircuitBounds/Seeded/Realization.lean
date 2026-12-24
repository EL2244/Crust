import CircuitBounds.Seeded.Wires
/-!
# From a design to a seeded circuit

Numbering the wires of a program gives a seeded circuit. If the wires are written in the variables of τ_f(U), and each of
them is a constant or a literal, they also give a projection that reduces the new formula to τ_f(U).
-/
noncomputable section
namespace CircuitBounds
variable {X Key : Type} {n c m : ℕ} {D : Design X n}

/-! ## Numbering the wires -/

/-- Each of the first `m` wires of the sequence comes from earlier ones. -/
def Design.IsProgram (D : Design X n) (wire : ℕ → Wire X n) (m : ℕ) : Prop :=
  ∀ g < m, ∃ premises, D.Step premises (wire g) ∧ ∀ p ∈ premises, ∃ a < g, wire a = p

theorem Design.IsProgram.allowed {wire : ℕ → Wire X n} (program : D.IsProgram wire m) {a : ℕ} (lt : a < m) :
    D.Allowed (wire a) := by
  obtain ⟨_, step, -⟩ := program a lt
  generalize wire a = v at step
  cases step <;> assumption

/-- A program that contains the wires `A` can be continued until it contains `B`. -/
theorem Builds.extend {A B : Set (Wire X n)} (h : Builds D.Step A c B) {wire : ℕ → Wire X n} (program : D.IsProgram wire m)
    (has : ∀ w ∈ A, ∃ a < m, wire a = w) :
    ∃ wire' m', D.IsProgram wire' m' ∧ m ≤ m' ∧ m' ≤ m + c ∧ (∀ a < m, wire' a = wire a) ∧
      ∀ w ∈ B, ∃ a < m', wire' a = w := by
  induction h generalizing wire m with
  | done sub => exact ⟨wire, m, program, le_rfl, by omega, fun _ _ => rfl, fun w hw => has w (sub hw)⟩
  | @next A c B premises w step known _ ih =>
    have keeps (a) (lt : a < m) : Function.update wire m w a = wire a := Function.update_of_ne lt.ne ..
    have old {g p} (le : g ≤ m) : (∃ a < g, wire a = p) → ∃ a < g, Function.update wire m w a = p :=
      fun ⟨a, lt, e⟩ => ⟨a, lt, (keeps a (by omega)).trans e⟩
    have longer : D.IsProgram (Function.update wire m w) (m + 1) := fun g lt => by
      obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
      · obtain ⟨premises, step, earlier⟩ := program g lt
        exact ⟨premises, keeps g lt ▸ step, fun p hp => old lt.le (earlier p hp)⟩
      · exact ⟨premises, by simpa using step, fun p hp => old le_rfl (has p (known p hp))⟩
    obtain ⟨wire', m', program', _, _, same, all⟩ := ih longer <| by
      rintro v (rfl | hv)
      · exact ⟨m, by simp⟩
      · exact (old le_rfl (has v hv)).imp fun a h => ⟨by omega, h.2⟩
    exact ⟨wire', m', program', by omega, by omega, fun a lt => (same a (by omega)).trans (keeps a lt), all⟩

/-- The nodes of `U` compute the given wires. Each wire is allowed, that of a seed bit ignores the input, and the equation of
a gate follows from at most one assumption. -/
def SeededCircuit.Realizes (U : SeededCircuit n) (D : Design X n) (wire : Fin U.size → Wire X n) : Prop :=
  ∀ g, D.Allowed (wire g) ∧ (U.IsSeed g → ∀ x α β, wire g x α = wire g x β) ∧
    (¬U.IsSeed g → D.Holds fun x α => U.circuit.CorrectAt α (wire · x α) g)

/-- A program, followed by an output gate that repeats one of its wires, is a seeded circuit. -/
theorem Design.IsProgram.toCircuit {wire : ℕ → Wire X n} (program : D.IsProgram wire m) {out : ℕ} (lt : out < m) :
    ∃ U : SeededCircuit n, U.size = m + 1 ∧ U.Realizes D fun g => wire (if g.val < m then g.val else out) := by
  let w (g : Fin (m + 1)) := wire (if g.val < m then g.val else out)
  have node (g : Fin (m + 1)) : ∃ (isSeed : Prop) (op : Op) (arg : Fin 2 → Node n (m + 1)),
      (∀ i a, arg i = .gate a → a < g) ∧ (isSeed → g.val < m) ∧ D.Allowed (w g) ∧ (isSeed → ∀ x α β, w g x α = w g x β) ∧
      (¬isSeed → D.Holds fun x α => w g x α = op.apply ((arg 0).value α (w · x α)) ((arg 1).value α (w · x α))) := by
    by_cases inner : g.val < m
    · obtain ⟨premises, step, earlier⟩ := program g inner
      rw [show w g = wire g by simp [w, inner]]
      generalize wire g = v at step
      cases step with
      | seed ok ignores => exact ⟨True, .or, fun _ => .const false, by simp, fun _ => inner, ok, fun _ => ignores, by simp⟩
      | input j ok => exact ⟨False, .or, fun _ => .input j, by simp, by simp, ok, by simp, fun _ => .inl (by simp)⟩
      | @gate op u v _ ok e =>
        obtain ⟨a, ha, rfl⟩ := earlier u (by simp)
        obtain ⟨b, hb, rfl⟩ := earlier v (by simp)
        refine ⟨False, op, fun i => if i = 0 then .gate ⟨a, by omega⟩ else .gate ⟨b, by omega⟩, fun i _ h => ?_, by simp, ok,
          by simp, fun _ => e.mono fun x α e => by simp [w, e, ha.trans inner, hb.trans inner]⟩
        dsimp only at h
        split at h <;> cases h <;> assumption
    · refine ⟨False, .or, fun _ => .gate ⟨out, by omega⟩, ?_, by simp, by simpa [w, inner] using program.allowed lt,
        by simp, fun _ => .inl (by simp [w, inner, lt])⟩
      rintro _ _ ⟨⟩
      exact Fin.lt_def.2 (by simp; omega)
  choose isSeed op arg acyclic inner realizes using node
  exact ⟨⟨m + 1, ⟨op, arg, acyclic⟩, isSeed, Fin.last m, rfl, fun h => lt_irrefl _ (inner _ h)⟩, rfl, realizes⟩

theorem Builds.toCircuit {out : Wire X n} (h : Builds D.Step ∅ c {out}) :
    ∃ (U : SeededCircuit n) (wire : Fin U.size → Wire X n), U.size ≤ c + 1 ∧ U.Realizes D wire ∧ wire U.output = out := by
  obtain ⟨wire, m, program, -, le, -, has⟩ := h.extend (wire := fun _ => out) (m := 0) (fun _ h => by omega) (by simp)
  obtain ⟨a, lt, rfl⟩ := has out rfl
  obtain ⟨U, size, realizes⟩ := program.toCircuit lt
  have := U.output_last
  exact ⟨U, _, by omega, realizes, congrArg wire (ite_eq_right (by omega))⟩

/-- On an input where the output is right, the wires satisfy each constraint of τ_f(U), given at most one assumption. -/
theorem SeededCircuit.Realizes.constraint {U : SeededCircuit n} {wire : Fin U.size → Wire X n} (h : U.Realizes D wire)
    (g : Fin U.size) :
    D.Holds fun x α => ∀ f : Input n → Bool, wire U.output x α = f α → U.constraint f α g fun v => wire v.2 x v.1 := by
  by_cases seed : U.IsSeed g
  · exact .inl fun _ _ _ _ gate => (gate seed).elim
  refine ((h g).2.2 seed).mono fun x α correct f right _ => ?_
  have values : U.value f (fun v => wire v.2 x v.1) α = (wire · x α) := funext fun a => by
    unfold value var
    split_ifs with output seed
    exacts [output ▸ right.symm, (h a).2.1 seed _ _ _, rfl]
  rwa [values]

/-! ## A circuit that hides another -/

/-- What the wires of a circuit that hides `U` depend on: its key, and an assignment to the variables of τ_f(U). The
assignment need not satisfy any constraint. -/
structure Situation (U : SeededCircuit n) (Key : Type) where
  key : Key
  f : Input n → Bool
  y : U.Var → Bool

/-- The true value of a node of `U`. -/
def Situation.value {U : SeededCircuit n} (x : Situation U Key) (α : Input n) : Fin U.size → Bool := U.value x.f x.y α

/-- Every wire has the property `P`, and becomes a constant or a literal when the key is fixed. The equation of a gate may
rely on that of one gate of `U`. -/
def SeededCircuit.disguise (U : SeededCircuit n) (P : Wire (Situation U Key) n → Prop) : Design (Situation U Key) n where
  Allowed w := P w ∧ ∀ key f α, IsAtomic fun y => w ⟨key, f, y⟩ α
  assumptions := Set.range fun g x α => U.constraint x.f α g x.y

/-- Such a design, with the output `f α`, gives a circuit `U'` that does not depend on `f`. Fixing its key in any way reduces
τ_f(U') to τ_f(U), and sends each variable to a wire with the property `P`. -/
theorem Builds.toDisguise {U : SeededCircuit n} {P : Wire (Situation U Key) n → Prop}
    (h : Builds (U.disguise P).Step ∅ c {fun x α => x.f α}) :
    ∃ U' : SeededCircuit n, U'.size ≤ c + 1 ∧ ∀ f, ∃ ρ : Key → Projection U'.Var U.Var,
      (∀ key, (ρ key).Reduces (U'.tau f) (U.tau f)) ∧
      ∀ z : U'.Var, ∃ w, P w ∧ ∀ key y, (ρ key).values y z = w ⟨key, f, y⟩ z.1 := by
  obtain ⟨U', wire, size, realizes, output⟩ := h.toCircuit
  refine ⟨U', size, fun f => ?_⟩
  choose ρ hρ using fun key => exists_projection (σ := fun y (z : U'.Var) => wire z.2 ⟨key, f, y⟩ z.1) fun z =>
    (realizes z.2).1.2 key f z.1
  refine ⟨ρ, fun key => ?_, fun z => ⟨wire z.2, (realizes z.2).1.1, fun key y => by rw [hρ]⟩⟩
  rintro _ ⟨α, g, rfl⟩
  rw [hρ]
  obtain always | ⟨_, ⟨a, rfl⟩, implies⟩ := realizes.constraint g
  · exact .inl fun y => always ⟨key, f, y⟩ α f (by rw [output])
  · exact (U.oneImplies_constraint f α a).mono fun y hy => implies ⟨key, f, y⟩ α hy f (by rw [output])

end CircuitBounds
