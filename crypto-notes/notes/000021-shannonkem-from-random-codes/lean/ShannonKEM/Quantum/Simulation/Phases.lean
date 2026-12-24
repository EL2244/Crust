import ShannonKEM.Quantum.Simulation.Hadamards
/-!
# From a circuit on basis states to instructions

Run the layers of the circuit, and then undo those that permute the basis states. What is left is the
sign (`Action.Costs.performable`).
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Shared.Quantum
variable {W W₀ Q Port J : Type} [Fintype Q] [DecidableEq Q] {g d r : ℝ}

/-- A layer of queries to the random function. -/
theorem performable_queries [Fintype J] (E : J × (Fin 1600 ⊕ Fin 1088) ↪ Q) :
    Performable (Fintype.card J * 150562) 194 0 fun R (_ : Bits W) => applyQueries R E := by
  let e := (Fintype.equivFin J).symm
  let registers := (e.toEmbedding.prodMap (Embedding.refl _)).trans E
  have n0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine ⟨[.queries (Fintype.card J) registers], by simp, ?_, ?_, ?_, fun R f rest s ψ =>
    congrArg (mean _ f rest s) (funext fun z => congrArg (fun y => ψ (z + y)) ?_)⟩
  · rw [List.map_singleton, List.sum_singleton, Instruction.gateCount,
      show solverQueries.cost solverQueries.hash = 150562 from rfl, Nat.cast_mul, Nat.cast_ofNat]
  · show ((194 : ℕ) : ℝ) ≤ _
    norm_num
  · show ((Fintype.card J + 0 : ℕ) : ℝ) ≤ _
    push_cast; linarith
  refine eq_extend E.injective (fun ⟨j, p⟩ => ?_) fun a ha =>
    extend_outside (v := registers) _ _ fun _ => ha _
  obtain ⟨i, rfl⟩ := e.surjective j
  exact registers.injective.extend_apply _ _ (i, p)

/-- A basic layer either only changes signs, or is a permutation that can be done and undone. -/
theorem Action.IsBasic.performable [Fintype J] {b : Action W₀ Port} (basic : b.IsBasic g d r)
    (E : J × Port ↪ Q) (w : J → W₀ → W) :
    (∀ R c z, b.act R c z = z) ∧
      Performable (Fintype.card J * g) d (Fintype.card J * r) (b.spread E w).apply ∨
    (∀ R c z, b.act R c (b.act R c z) = z ∧ b.phase R c z = 0) ∧
      Performable (Fintype.card J * g / 2) (d / 2) (Fintype.card J * r / 2) (b.spread E w).apply := by
  induction basic with
  | sign small φ =>
    exact .inl ⟨fun _ _ _ => rfl, (performable_monomials (W := W) small E (fun _ => none)
      (π := fun x => x) (fun _ => rfl) φ).congr (by simp) le_rfl fun _ _ _ => by
        simp [Action.apply_spread]⟩
  | gate small controls π undo =>
    refine .inr ⟨fun _ c z => ⟨by dsimp only; split_ifs <;> simp [undo], rfl⟩,
      (performable_monomials small E (fun j => controls.map (w j)) undo fun _ => 0).congr
        (by linarith) (by norm_num) fun _ c ψ => ?_⟩
    rw [Action.apply_spread]
    refine congrArg (List.foldl · ψ _) (funext fun ψ => funext fun j => ?_)
    cases controls with
    | none => simp
    | some v => by_cases lit : c (w j v) = 1 <;> simp [lit, monomial_id (injective_row E j)]
  | swap v =>
    refine .inr ⟨fun _ c z => ⟨funext fun p => by by_cases lit : c v = 1 <;> simp [lit], rfl⟩,
      (performable_swaps E (w · v) Finset.univ.toList).congr (by simp) (by simp)
        (fun _ _ _ => by rw [Action.apply_spread]; rfl) ?_⟩
    rw [Finset.length_toList, Finset.card_univ]
    linarith
  | query =>
    refine .inr ⟨fun R _ z => ⟨?_, rfl⟩, ?_⟩
    · have same : (z + ((0 : Bits (Fin 1600)) ⧺ R (z ∘ inl))) ∘ inl = z ∘ inl :=
        funext fun _ => add_zero _
      dsimp only
      rw [same]
      exact funext fun _ => (by decide : ∀ a b : Bit, a + b + b = a) _ _
    refine (performable_queries E).congr (by linarith) (by norm_num) (fun R c ψ => funext fun z => ?_)
    simp only [Action.apply, Action.spread_phase, Finset.sum_const_zero, sgn_zero, one_mul]
    refine congrArg ψ (Action.eq_spread _ E w R c (fun j p => ?_) fun a ha => ?_)
    · exact congrArg (z (E (j, p)) + ·) (E.injective.extend_apply _ _ (j, p))
    · exact (congrArg (z a + ·) (extend_outside (v := E) _ _ ha)).trans (add_zero _)
  | phaseQuery =>
    have distinct : Injective fun k : J × Fin 1088 => E (k.1, inr k.2) := by rintro ⟨_, _⟩ ⟨_, _⟩; simp
    have nodup := Finset.nodup_toList (Finset.univ : Finset (J × Fin 1088))
    refine .inl ⟨fun _ _ _ => rfl, (((performable_hadamards distinct (List.nodup_reverse.2 nodup)).andThen
      (performable_queries E)).andThen (performable_hadamards distinct nodup)).congr ?_ (by norm_num)
      fun R c ψ => ?_⟩
    · simp only [List.length_reverse, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      push_cast
      linarith
    · simp only [List.foldl_reverse, applyQueries_eq, hadamards_cancel]
      funext z
      simp only [Action.apply, Action.spread_phase, comp_def]
      exact congrArg (_ * ψ ·) (Action.eq_spread _ E w R c (fun _ _ => rfl) fun _ _ => rfl)

/-- The sign of a circuit can be applied at the circuit's cost, with everything else undone. -/
theorem Action.Costs.performable {a : Action W Q} (h : a.Costs g d r) :
    Performable g d r fun R c (ψ : Ket (Bits Q)) z => sgn (a.phase R c z) * ψ z := by
  induction h with
  | nil g0 d0 r0 => exact Performable.nothing.congr g0 d0 (by simp [Action.skip])
  | @cons W₀ Port J _ b rest _ _ _ _ _ _ _ _ _ basic E w _ gates depth names ih =>
    rcases basic.performable E w with ⟨still, layer⟩ | ⟨undo, layer⟩
    · have stays (R c z) : (b.spread E w).act R c z = z :=
        (b.eq_spread E w R c (fun _ _ => by rw [still]) fun _ _ => rfl).symm
      exact (ih.andThen layer).congr (by linarith) (by linarith) fun R c ψ => funext fun z => by
        simp only [Action.apply, Action.andThen, stays, sgn_add, mul_assoc]
    · have returns (R c z) : (b.spread E w).act R c ((b.spread E w).act R c z) = z :=
        (b.eq_spread E w R c (fun _ _ => by simp only [Action.spread_inside, (undo _ _ _).1])
          fun a ha => (b.spread_outside E w R c z fun ⟨p, hp⟩ => ha p hp).symm).symm
      have unsigned (R c z) : (b.spread E w).phase R c z = 0 :=
        Finset.sum_eq_zero fun _ _ => (undo ..).2
      exact ((layer.andThen ih).andThen layer).congr (by linarith) (by linarith)
        fun R c ψ => funext fun z => by
          simp only [Action.apply, Action.andThen, returns, unsigned, zero_add, sgn_zero, one_mul]

end ShannonKEM.KEM.Simulation
