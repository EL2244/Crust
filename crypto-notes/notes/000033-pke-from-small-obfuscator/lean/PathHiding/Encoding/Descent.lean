import PathHiding.Encoding.Switching

/-!
# Down the path, one level at a time (Lemma 11.9 and Theorem 11.1(b))

At each node of the path we store an encryption of the next large garbling in the slots, and switch the node from garbling
to decrypting. Then the state of the child occurs only in the stored garbling, which we replace by a simulation. At the
leaf, only the sibling states and the output are left.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

private theorem unif_pair_bind {Ω Ξ α : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] (f : Ω × Ξ → Law α) :
    (unif (Ω × Ξ)).bind f = (unif Ω).bind fun ω => (unif Ξ).bind fun ξ => f (ω, ξ) := by
  rw [← unif_prod_unif]
  rfl

namespace Setting
variable (A : Setting)

/-- The view in which the node of depth `i` on the path is real and has the state `a`, and its ancestors are simulated. -/
def hybrid (i : ℕ) (a : Str A.P.stateLength) : Law A.View :=
  (unif (Str A.N × Str A.N)).bind fun keys => (A.obfuscation (A.nodeProgram (bin _ i, a, keys))).bind fun Θ =>
    (unif A.Slots).bind fun e => A.context i (whole keys.1, Θ, e)

/-- The view in which the whole path is simulated, and the program of its leaf is the constant `output`. -/
def simulation (output : Str A.m) : Law A.View :=
  (unif (Str A.N × Str A.N)).bind fun keys => (A.obfuscation fun _ => (output, 0)).bind fun Θ =>
    (unif A.Slots).bind fun e => A.context A.d (whole keys.1, Θ, e)

theorem hybrid_leaf (a : Str A.P.stateLength) : A.hybrid A.d a = A.simulation (A.P.program.out a) := by
  have program (keys) : A.nodeProgram (bin _ A.d, a, keys) = fun _ => (A.P.program.out a, 0) :=
    funext fun g => by simp only [Plan.nodeProgram, ite_true]
  simp only [hybrid, simulation, program]

section Level
variable {i : ℕ} (inner : i < A.d)

/-- The node of depth `i` garbles the obfuscator for `child` itself. -/
def computing (child : A.Node) (key : Str A.N) : Law A.View :=
  (unif A.ChildKeys).bind fun other => (unif A.Slots).bind fun e =>
    Surroundings.view ⟨i, inner.le, other, child.2.2.1, e⟩ (A.garbling child key)

/-- The node of depth `i` decrypts the garbling `W` from its layer of the slots. -/
def stored (childLabels : Str A.N) (W : A.Gate → GarbledGate A.N) : Law A.View :=
  (unif A.ChildKeys).bind fun other => (unif A.Slots).bind fun e => (unif (Str A.N)).bind fun μ =>
    Surroundings.view ⟨i, inner.le, other, childLabels, A.setLayer e i (W + A.mask μ)⟩ fun j => A.decrypting (A.mask μ j)

include inner in
theorem hybrid_eq_real (a : Str A.P.stateLength) : A.hybrid i a = (law (expand A.G (F2 → A.ChildKeys))).bind fun keys =>
    (unif A.Slots).bind fun e => A.view i (A.realMessages (bin _ i) a keys) e := by
  have program (key seed) : A.nodeProgram (bin _ i, a, key, seed) =
      fun g => A.lock (A.labels key g) (A.realMessages (bin _ i) a (expand A.G _ seed) g) :=
    funext fun g => by simp only [Plan.nodeProgram, ite_eq_right (A.layer_ne inner le_rfl)]
  rw [hybrid, unif_pair_bind, Law.bind_comm]
  simp only [view, innerNode, law_bind, Law.bind_bind, Law.map_bind, program, Law.bind_comm _ (unif A.Slots)]

/-- With uniform keys for the children, a real node is in the first of these two forms. -/
theorem real_eq_computing {a : Str A.P.stateLength} (sibling : A.P.program.next a (A.turn i + 1) = A.siblingState i) :
    ((unif (F2 → A.ChildKeys)).bind fun keys => (unif A.Slots).bind (A.view i (A.realMessages (bin _ i) a keys))) =
      (unif (Str A.N × Str A.N)).bind fun keys =>
        (unif (Str A.N)).bind (A.computing inner (bin _ (i + 1), A.P.program.next a (A.turn i), keys)) := by
  have flip : A.turn i + 1 ≠ A.turn i := succ_ne_self _
  let arrange (p : (Str A.N × Str A.N) × Str A.N × A.ChildKeys × A.Slots × Str A.N) : (F2 → A.ChildKeys) × A.Slots :=
    (fun b => if b = A.turn i then (p.1, p.2.1, p.2.2.2.2) else p.2.2.1, p.2.2.2.1)
  have uniform : law arrange = unif _ := law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun q => ((q.1 (A.turn i)).1, (q.1 (A.turn i)).2.1, q.1 (A.turn i + 1), q.2, (q.1 (A.turn i)).2.2),
      fun p => by simp only [arrange, ite_true, ite_eq_right flip], fun q => Prod.ext (funext fun b => by
        by_cases h : b = A.turn i
        · exact (ite_eq_left h).trans (congrArg q.1 h.symm)
        · exact (ite_eq_right h).trans (congrArg q.1 (F2.add_one_eq_of_ne h))) rfl⟩
  have messages (p) : A.realMessages (bin _ i) a (arrange p).1 = A.pathMessages i p.2.2.1 (A.labels p.1.1)
      (A.shares (A.garbling (bin _ (i + 1), A.P.program.next a (A.turn i), p.1) p.2.1) p.2.2.2.2) := by
    refine congrArg₂ (A.messages _) (funext fun b => ?_) (funext fun b => ?_) <;> by_cases h : b = A.turn i
    · simp only [arrange, ite_eq_left h]
    · simp only [arrange, ite_eq_right h]
    · simp only [arrange, h, ite_true, A.num_layer inner.le]
    · simp only [arrange, ite_eq_right h, A.num_layer inner.le, ← sibling, F2.add_one_eq_of_ne h]
  rw [← unif_pair_bind fun q : (F2 → A.ChildKeys) × A.Slots => A.view i (A.realMessages (bin _ i) a q.1) q.2, ← uniform,
    law_bind, funext fun p => congrArg (A.view i · (arrange p).2) (messages p)]
  iterate 4 refine (unif_pair_bind _).trans (congrArg _ (funext fun _ => ?_))
  rfl

/-- A stored simulation is the next context. -/
theorem stored_simulation (childLabels : Str A.N) (Θ : Str A.O.length) :
    (law (simulate A.G A.nodeObfuscator Θ)).bind (A.stored inner childLabels) =
      (unif A.Slots).bind fun e => A.context (i + 1) (whole childLabels, Θ, e) := by
  have unfolded (e : A.Slots) : A.context (i + 1) (whole childLabels, Θ, e) =
      (unif (A.Gate → GateSecret A.N)).bind fun ω => (unif A.ChildKeys).bind fun other => (unif (Str A.N)).bind fun μ =>
        Surroundings.view ⟨i, inner.le, other, childLabels, A.setLayer e i (simulate A.G A.nodeObfuscator Θ ω + A.mask μ)⟩
          fun j => A.decrypting (A.mask μ j) := by
    simp only [context, countdown, ascend, labelsOf_whole, Law.bind_bind, Law.bind_map]
    iterate 3 refine (unif_pair_bind _).trans (congrArg _ (funext fun _ => ?_))
    rfl
  rw [funext unfolded, Law.bind_comm, law_bind]
  exact congrArg _ (funext fun _ => Law.bind_comm ..)

end Level

/-- Writing anything under a uniform mask into a layer leaves the slots uniform. -/
theorem setLayer_uniform (i : ℕ) (W : A.Gate → GarbledGate A.N) :
    ((unif A.Slots).bind fun e => law fun v => A.setLayer e i (W + v)) = unif A.Slots := by
  rw [← law_prod fun p : A.Slots × (A.Gate → GarbledGate A.N) => A.setLayer p.1 i (W + p.2)]
  refine law_fst_of_bijective (e := fun p : A.Slots × (A.Gate → GarbledGate A.N) =>
    (A.setLayer p.1 i (W + p.2), W + fun j => p.1 (Fin.append (bin _ i) j))) (Function.Involutive.bijective fun p => ?_)
  refine Prod.ext (funext fun g => ?_) (funext fun j => ?_)
  · by_cases h : left g = bin _ i
    · simp only [setLayer, ite_eq_left h, LinearBits.add_add_cancel_left]
      exact congrArg p.1 (h ▸ Fin.append_castAdd_natAdd)
    · simp only [setLayer, ite_eq_right h]
  · simp only [setLayer, Pi.add_apply, left_append, right_append, ite_true, LinearBits.add_add_cancel_left]

/-- The large garbling moves from the node's program into the slots. -/
theorem computing_alike_stored : ∃ k, ∀ (A : Setting) {i : ℕ} (inner : i < A.d) (child : A.Node) (key : Str A.N),
    A.computing inner child key ∼[A.budget, k] A.stored inner child.2.2.1 (A.largeGarbling child key) :=
  ⟨_, fun A i inner child key => .fix fun other =>
    let W := A.largeGarbling child key
    let X (e : A.Slots) : A.Surroundings := ⟨i, inner.le, other, child.2.2.1, e⟩
    have masks := prf_alike.choose_spec (w := A.gateBits) A.secureGenerator (GarbledGate A.N) (by small) (by small)
    .congr (left := congrArg (Law.bind · _) (A.setLayer_uniform i W).symm) (right := rfl) <| .fix (ρ := unif A.Slots) fun e =>
      calc ((unif _).bind fun v => (X (A.setLayer e i (W + v))).view (A.garbling child key))
        _ ∼[A.budget, _] (unif _).bind fun μ => (X (A.setLayer e i (W + A.mask μ))).view (A.garbling child key) :=
          masks.symm.bind (f := fun v => (X (A.setLayer e i (W + v))).view (A.garbling child key)) <| .fix fun q =>
            (feasible_view.choose_spec A i inner.le (fun q => A.pathMessages i other (A.labels child.2.2.1)
              (A.shares (A.garbling child key) q)) (by small) (by small)).comp
                (fun v => (q, A.setLayer e i (W + v))) (by small)
        _ ∼[A.budget, _] (unif _).bind fun μ => (X (A.setLayer e i (W + A.mask μ))).view fun j => A.decrypting (A.mask μ j) :=
          .fix fun μ => switch_all.choose_spec _ _ _ (by small) (by small) fun j =>
            (Encoder.follow_garbling child key _ _ j).trans <| by
              simp only [X, W, Plan.follow, Plan.decrypting, ite_eq_right (one_ne_zero' F2), Surroundings.slot,
                Surroundings.address, Encoder.slot, setLayer, left_append, right_append, ite_true, Pi.add_apply,
                LinearBits.add_add_cancel_right]⟩

/-- The large garbling shows no more than a fresh obfuscation of the child's program. -/
theorem largeGarbling_alike : ∃ k, ∀ (A : Setting) (child : A.Node), law (A.largeGarbling child) ∼[A.budget, k]
    (A.obfuscation (A.nodeProgram child)).bind fun Θ => law (simulate A.G A.nodeObfuscator Θ) :=
  ⟨_, fun A child => (garbledGate_alike.choose_spec A.secureGenerator A.room.fits (by small) (bits child)).trans <|
    ((A.obf_alike (A.room.run_description child)).congr (law_congr (Encoder.run_nodeObfuscator child)) rfl).bind
      (.of_small (unif (A.Gate → GateSecret A.N)) (F := simulate A.G A.nodeObfuscator) (by small))⟩

theorem feasible_stored : ∃ k, ∀ (A : Setting) {i : ℕ} (inner : i < A.d) (childLabels : Str A.N),
    Feasible A.budget k (A.stored inner childLabels) :=
  ⟨_, fun A i inner childLabels => .fix fun other => .fix fun e => .fix fun μ => .fix fun q =>
    (feasible_view.choose_spec A i inner.le (fun q => A.pathMessages i other (A.labels childLabels)
      (A.shares (fun j => A.decrypting (A.mask μ j)) q)) (by small) (by small)).comp
        (fun W => (q, A.setLayer e i (W + A.mask μ))) (by small)⟩

/-- **Lemma 11.9.** One more node of the path can be simulated. -/
theorem hybrid_alike_next : ∃ k, ∀ (A : Setting), ∀ i < A.d, ∀ a, A.P.program.next a (A.turn i + 1) = A.siblingState i →
    A.hybrid i a ∼[A.budget, k] A.hybrid (i + 1) (A.P.program.next a (A.turn i)) :=
  ⟨_, fun A i inner a sibling =>
    let child (keys : Str A.N × Str A.N) : A.Node := (bin _ (i + 1), A.P.program.next a (A.turn i), keys)
    let real (keys : F2 → A.ChildKeys) := (unif A.Slots).bind (A.view i (A.realMessages (bin _ i) a keys))
    calc A.hybrid i a
      _ = (law (expand A.G (F2 → A.ChildKeys))).bind real := A.hybrid_eq_real inner a
      -- The seed occurs nowhere else, so the children's keys look uniform.
      _ ∼[A.budget, _] (unif (F2 → A.ChildKeys)).bind real :=
        (expand_alike.choose_spec A.secureGenerator (F2 → A.ChildKeys) (by small)).bind <| .fix fun e =>
          (feasible_view.choose_spec A i inner.le (A.realMessages (bin _ i) a) (by small) (by small)).comp (·, e) (by small)
      _ = (unif _).bind fun keys => (unif (Str A.N)).bind (A.computing inner (child keys)) := A.real_eq_computing inner sibling
      _ ∼[A.budget, _] (unif _).bind fun keys => (law (A.largeGarbling (child keys))).bind (A.stored inner keys.1) :=
        .fix fun keys => .fix (ρ := unif (Str A.N)) (computing_alike_stored.choose_spec A inner (child keys))
      -- The key of the large garbling occurs nowhere else, so it can be simulated from a fresh obfuscation.
      _ ∼[A.budget, _] (unif _).bind fun keys => (A.obfuscation (A.nodeProgram (child keys))).bind fun Θ =>
          (law (simulate A.G A.nodeObfuscator Θ)).bind (A.stored inner keys.1) :=
        .fix fun keys => (largeGarbling_alike.choose_spec A (child keys)).bind (feasible_stored.choose_spec A inner keys.1)
      _ = A.hybrid (i + 1) (A.P.program.next a (A.turn i)) := by simp only [stored_simulation]; rfl⟩

theorem encode_alike_hybrid : ∃ k, ∀ (A : Setting) a, law (A.encode a) ∼[A.budget, k] A.hybrid 0 a :=
  ⟨_, fun A a =>
    calc law (A.encode a)
      _ = (unif (Str A.N × Str A.N)).bind fun keys => (law (A.O.obf (A.description (bin _ 0, a, keys)))).bind fun Θ =>
          (unif A.Slots).map fun e => A.publish (whole keys.1, Θ, e) := by
        simp only [publish, labelsOf_whole, law_bind]
        rw [← law_resize A.room.coins_le]
        exact (law_prod' _).trans (unif_pair_bind _)
      _ ∼[A.budget, _] A.hybrid 0 a :=
        .fix fun keys => (A.obf_alike (A.room.run_description _)).bind
          (.of_small (unif A.Slots) (F := fun Θ e => A.publish (whole keys.1, Θ, e)) (by small))⟩

/-- **The encoding can be simulated** from the sibling states and the output. Here `state` lists the states on the path. -/
theorem encode_alike_simulation : ∃ k, ∀ (A : Setting) (state : ℕ → Str A.P.stateLength),
    (∀ i < A.d, state (i + 1) = A.P.program.next (state i) (A.turn i) ∧
      A.P.program.next (state i) (A.turn i + 1) = A.siblingState i) →
    law (A.encode (state 0)) ∼[A.budget, k] A.simulation (A.P.program.out (state A.d)) :=
  ⟨_, fun A state path =>
    calc law (A.encode (state 0))
      _ ∼[A.budget, _] A.hybrid 0 (state 0) := encode_alike_hybrid.choose_spec A _
      _ ∼[A.budget, _] A.hybrid A.d (state A.d) := .hybrid (fun i => A.hybrid i (state i)) (by small) fun i inner =>
        (hybrid_alike_next.choose_spec A i inner (state i) (path i inner).2).congr rfl
          (congrArg (A.hybrid (i + 1)) (path i inner).1)
      _ = A.simulation (A.P.program.out (state A.d)) := A.hybrid_leaf (state A.d)⟩

end Setting
end PathHiding
