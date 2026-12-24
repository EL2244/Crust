import CircuitBounds.Seeded.Realization
/-!
# A circuit with one decoy for each gate

Each node of `U` gets two copies. A pseudorandom pair of bits says which copy holds the true value, and what the other one
holds. The pointer is left in the clear. What matters is that a wire which can carry a true value can also be set to 0, or
to 1, by prescribing two of the pairs. The multiplexers are designed so that this holds for their inner gates too.
-/
noncomputable section
namespace CircuitBounds.Algebraic
variable {X Key : Type} {n c : ℕ}

/-! ## Moving a value to a new pointer -/

/-- A pointer and a decoy. -/
abbrev Pair := Bool × Bool

/-- The copy `σ` of a node with the true value `v`. -/
def copy (s : Pair) (v σ : Bool) : Bool := if σ = s.1 then v else s.2

/-- Some choice of the two pairs gives the gate the value 0, and some choice the value 1, whatever the true value is. -/
def Settable (φ : Pair → Pair → Bool → Bool) : Prop := ∀ b, ∃ s t, ∀ v, φ s t v = b

instance (φ) : Decidable (Settable φ) := inferInstanceAs (Decidable (∀ b, ∃ s t, ∀ v, φ s t v = b))

/-- The multiplexer `(c₀ ∧ X[0]) ∨ (c₁ ∧ X[1]) ∨ c₂` turns the copies for the pair `s` into a copy for the pair `t`. -/
theorem build_move {D : Design X n} {A} {s t : X → Input n → Pair} {v : Wire X n} (σ : Bool)
    (controls : ∀ φ : Pair → Pair → Bool, Builds D.Step A c {fun x α => φ (s x α) (t x α)})
    (copies : ∀ j, (fun x α => copy (s x α) (v x α) j) ∈ A)
    (allowed : ∀ φ, Settable φ → D.Allowed fun x α => φ (s x α) (t x α) (v x α)) :
    Builds D.Step A (3 * c + 4) {fun x α => copy (t x α) (v x α) σ} := by
  let control (j : Bool) (s t : Pair) := if σ = t.1 then j == s.1 else j != s.1 && t.2
  let pick (j : Bool) (s t : Pair) (v : Bool) := control j s t && copy s v j
  have picks (j : Bool) : Builds D.Step A (c + 1) {fun x α => pick j (s x α) (t x α) (v x α)} :=
    (controls (control j)).bind fun _ old new =>
      .gate .and (new rfl) (old (copies j)) (allowed (pick j) (by cases σ <;> cases j <;> decide)) fun _ _ => rfl
  have correct : ∀ s t v, copy t v σ = (pick false s t v || pick true s t v || σ != t.1 && t.2) := by cases σ <;> decide
  refine ((Builds.range picks).bind (b := 1 + (c + 1)) fun S₁ s₁ picked => ?_).le (by simp; omega)
  refine (Builds.gate .or (picked ⟨false, rfl⟩) (picked ⟨true, rfl⟩)
    (allowed (fun s t v => pick false s t v || pick true s t v) (by cases σ <;> decide))
    fun _ _ => rfl).bind fun S₂ s₂ both => ?_
  refine ((controls fun _ t => σ != t.1 && t.2).weaken (s₁.trans s₂)).bind fun S₃ s₃ extra => ?_
  exact .gate .or (s₃ (both rfl)) (extra rfl) (allowed (fun _ t v => copy t v σ) (by cases σ <;> decide))
    fun _ _ => correct ..

/-- The pair that the arguments of a gate need, if the gate itself is to have the pair `t`. -/
def feed (op : Op) (t : Pair) : Pair := (t.1, if op = .not then !t.2 else t.2)

theorem feed_feed (op : Op) (t : Pair) : feed op (feed op t) = t := by cases op <;> simp [feed]

theorem copy_apply (op : Op) :
    ∀ t u v σ, copy t (op.apply u v) σ = op.apply (copy (feed op t) u σ) (copy (feed op t) v σ) := by
  cases op <;> decide

/-! ## What every wire satisfies -/

variable {U : SeededCircuit n} (bit : Key → U.Var × Bool → Bool)

def pair (key : Key) (v : U.Var) : Pair := (bit key (v, true), bit key (v, false))

/-- The variable of the argument `i` of the gate of `u`, on the same input, or `u` itself if there is none. -/
def argVar (u : U.Var) (i : Fin 2) : U.Var := match U.circuit.arg u.2 i with
  | .gate a => U.var u.1 a
  | _ => u

/-- The event follows from some values of two pairs: that of `v`, and that of `v` or of a gate that reads it. -/
def CanArrange (v : U.Var) (event : Key → Prop) : Prop :=
  ∃ (u : U.Var) (r : U.Var → Pair), (v = u ∨ ∃ i, v = argVar u i) ∧
    ∀ key, pair bit key v = r v → pair bit key u = r u → event key

/-- On each input, the wire is determined by the key, or it belongs to a variable `v` of τ_f(U): it depends on no other
variable, and the pairs near `v` can set it to either value. -/
def IsDecoyed (w : Wire (Situation U Key) n) : Prop := ∀ f α,
  (∀ key y y', w ⟨key, f, y⟩ α = w ⟨key, f, y'⟩ α) ∨
    ∃ v, (∀ key y y', y v = y' v → w ⟨key, f, y⟩ α = w ⟨key, f, y'⟩ α) ∧
      ∀ b, CanArrange bit v fun key => ∀ y, w ⟨key, f, y⟩ α = b

/-- Constants and input bits are not hidden. -/
def nodePair (a : Node n U.size) (x : Situation U Key) (α : Input n) : Pair := match a with
  | .gate a => pair bit x.key (U.var α a)
  | _ => (false, false)

def copyWire (a : Node n U.size) (σ : Bool) : Wire (Situation U Key) n :=
  fun x α => copy (nodePair bit a x α) (a.value α (x.value α)) σ

variable {bit}

theorem allowed_of_key {w : Wire (Situation U Key) n} (h : ∀ key f y y' α, w ⟨key, f, y⟩ α = w ⟨key, f, y'⟩ α) :
    (U.disguise (IsDecoyed bit)).Allowed w :=
  ⟨fun f α => .inl fun key y y' => h key f y y' α,
    fun key f α => (IsAtomic.const _).congr fun y => h key f (fun _ => false) y α⟩

/-- A function of the value of `a` and of two pairs is allowed, if the pairs can set it. -/
theorem allowed_of_pairs {a g : Fin U.size} (near : ∀ α, U.var α a = U.var α g ∨ ∃ i, U.var α a = argVar (U.var α g) i)
    (φ : Pair → Pair → Bool → Bool) (settable : ∀ b, ∃ r : Fin U.size → Pair, ∀ v, φ (r a) (r g) v = b) :
    (U.disguise (IsDecoyed bit)).Allowed fun x α =>
      φ (nodePair bit (.gate a) x α) (nodePair bit (.gate g) x α) (x.value α a) := by
  refine ⟨fun f α => .inr ⟨U.var α a, fun key y y' same => ?_, fun b => ?_⟩,
    fun key f α => (U.value_isAtomic f α a).comp (φ (pair bit key (U.var α a)) (pair bit key (U.var α g)))⟩
  · simp only [nodePair, Situation.value, SeededCircuit.value, same]
  · obtain ⟨r, sets⟩ := settable b
    exact ⟨U.var α g, fun v => r v.2, near α, fun key ha hg y => by simp only [nodePair, ha, hg]; exact sets _⟩

theorem allowed_copy (a : Fin U.size) (σ : Bool) : (U.disguise (IsDecoyed bit)).Allowed (copyWire bit (.gate a) σ) :=
  allowed_of_pairs (g := a) (fun _ => .inl rfl) (fun s _ v => copy s v σ) fun b => ⟨fun _ => (!σ, b), by simp [copy]⟩

theorem allowed_edge {g : Fin U.size} (gate : ¬U.IsSeed g) (i : Fin 2) (op : Op) {φ} (settable : Settable φ) :
    (U.disguise (IsDecoyed bit)).Allowed fun x α => φ (nodePair bit (U.circuit.arg g i) x α)
      (feed op (nodePair bit (.gate g) x α)) ((U.circuit.arg g i).value α (x.value α)) := by
  cases reads : U.circuit.arg g i with
  | const b => exact allowed_of_key fun _ _ _ _ _ => rfl
  | input j => exact allowed_of_key fun _ _ _ _ _ => rfl
  | gate a =>
    have own (α) : U.var α g = (α, g) := by simp [SeededCircuit.var, gate]
    refine allowed_of_pairs (fun α => .inr ⟨i, by simp [argVar, own, reads]⟩) (fun s t => φ s (feed op t)) fun b => ?_
    obtain ⟨s, t, sets⟩ := settable b
    exact ⟨fun a => if a = g then feed op t else s, by simpa [(U.circuit.acyclic g i a reads).ne, feed_feed] using sets⟩

/-! ## The circuit -/

variable (bit) in
def bitWire (o : Fin U.size × Bool) : Wire (Situation U Key) n := fun x α => bit x.key ((α, o.1), o.2)

variable {S : Set (Wire (Situation U Key) n)}

/-- The pair of a gate comes from the generator. Any other pair is the same on all inputs, so it can be part of the seed. -/
theorem build_controls (bits : Set.range (bitWire bit) ⊆ S) (a b : Node n U.size) (φ : Pair → Pair → Bool) :
    Builds (U.disguise (IsDecoyed bit)).Step S 84 {fun x α => φ (nodePair bit a x α) (nodePair bit b x α)} := by
  let part (a : Node n U.size) (i : Bool) : Wire (Situation U Key) n :=
    fun x α => cond i (nodePair bit a x α).1 (nodePair bit a x α).2
  have build (a i) : Builds (U.disguise (IsDecoyed bit)).Step S 1 {part a i} := by
    have ok : (U.disguise (IsDecoyed bit)).Allowed (part a i) := allowed_of_key fun _ _ _ _ _ => rfl
    rcases a with _ | _ | a
    · exact .seed ok fun _ _ _ => rfl
    · exact .seed ok fun _ _ _ => rfl
    by_cases seed : U.IsSeed a
    · exact .seed ok (by simp [part, nodePair, SeededCircuit.var, seed])
    · exact (Builds.of_mem (bits ⟨(a, i), rfl⟩)).congr fun x α => by
        cases i <;> simp [part, nodePair, SeededCircuit.var, seed, pair, bitWire]
  refine ((Builds.range fun o : Bool × Bool => build (cond o.1 a b) o.2).bind fun _ _ new =>
    Builds.function (fun o : Bool × Bool => part (cond o.1 a b) o.2) (fun o => new ⟨o, rfl⟩)
      (fun _ => allowed_of_key fun _ _ _ _ _ => rfl)
      fun r => φ (r (true, true), r (true, false)) (r (false, true), r (false, false))).le (by simp)

/-- An argument of the gate `g` is moved to the pointer of `g`. -/
theorem build_edge (bits : Set.range (bitWire bit) ⊆ S) {g : Fin U.size} (gate : ¬U.IsSeed g)
    (earlier : ∀ a < g, Set.range (copyWire bit (.gate a)) ⊆ S) (op : Op) (σ : Bool) (i : Fin 2) :
    Builds (U.disguise (IsDecoyed bit)).Step S 258
      {fun x α => copy (feed op (nodePair bit (.gate g) x α)) ((U.circuit.arg g i).value α (x.value α)) σ} := by
  have source (j) : Builds (U.disguise (IsDecoyed bit)).Step S 1 {copyWire bit (U.circuit.arg g i) j} := by
    cases reads : U.circuit.arg g i with
    | const b => exact .seed (allowed_of_key fun _ _ _ _ _ => rfl) fun _ _ _ => rfl
    | input k =>
      cases j
      · exact .input k (allowed_of_key fun _ _ _ _ _ => rfl)
      · exact .seed (allowed_of_key fun _ _ _ _ _ => rfl) fun _ _ _ => rfl
    | gate a => exact .of_mem (earlier a (U.circuit.acyclic g i a reads) ⟨j, rfl⟩)
  refine ((Builds.range source).bind (b := 3 * 84 + 4) fun _ old new => ?_).le (by simp)
  exact build_move (s := nodePair bit (U.circuit.arg g i)) σ
    (fun φ => build_controls (bits.trans old) _ (.gate g) fun s t => φ s (feed op t)) (fun j => new ⟨j, rfl⟩)
    fun _ => allowed_edge gate i op

/-- The gate is applied at both positions. At the pointer its equation is a constraint of τ_f(U). -/
theorem build_copy (bits : Set.range (bitWire bit) ⊆ S) {g : Fin U.size}
    (earlier : ∀ a < g, Set.range (copyWire bit (.gate a)) ⊆ S) (σ : Bool) :
    Builds (U.disguise (IsDecoyed bit)).Step S 517 {copyWire bit (.gate g) σ} := by
  by_cases seed : U.IsSeed g
  · refine (Builds.seed (allowed_copy g σ) fun x α β => ?_).le (by simp)
    simp [copyWire, nodePair, Situation.value, U.value_seed x.f seed x.y α β, SeededCircuit.var, seed]
  refine ((Builds.range (build_edge bits seed earlier (U.circuit.type g) σ)).bind (b := 1) fun _ _ moved => ?_).le (by simp)
  refine .gateAssuming (U.circuit.type g) (moved ⟨0, rfl⟩) (moved ⟨1, rfl⟩) (allowed_copy g σ)
    (.inr ⟨_, ⟨g, rfl⟩, fun x α constraint => ?_⟩)
  exact (congrArg (copy _ · σ) (constraint seed)).trans (copy_apply ..)

/-- **The circuit of Lemma 13.2.** At the end, the output is moved to the pointer 0. -/
theorem build_decoy_circuit
    (generator : HasSeededCircuit (Set.range fun (o : Fin U.size × Bool) key α => bit key ((α, o.1), o.2)) c) :
    Builds (U.disguise (IsDecoyed bit)).Step ∅ (c + (U.size * 1034 + 256)) {fun x α => x.f α} := by
  refine (Builds.subcircuit generator Situation.key fun _ => allowed_of_key fun _ _ _ _ _ => rfl).bind fun S _ bits => ?_
  refine (Builds.inOrder (fun g => Set.range (copyWire bit (.gate g))) fun g _ old earlier => ?_).bind
    fun S' old copies => ?_
  · exact (Builds.range (build_copy (bits.trans old) earlier)).le (by simp)
  have output (x : Situation U Key) (α) : x.value α U.output = x.f α := ite_eq_left rfl
  refine (build_move (v := fun (x : Situation U Key) α => x.value α U.output) false
    (build_controls (bits.trans old) (.gate U.output) (.const false))
    (fun j => copies (Set.mem_iUnion.2 ⟨U.output, j, rfl⟩)) fun φ _ => ?_).congr fun x α => (output x α).symm
  exact allowed_of_key fun _ _ _ _ _ => by simp only [output]; rfl

end CircuitBounds.Algebraic
