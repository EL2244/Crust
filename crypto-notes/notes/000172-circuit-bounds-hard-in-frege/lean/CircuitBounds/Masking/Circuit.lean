import CircuitBounds.Masking.Indices
/-!
# Putting the masked circuit together

First come the generators. Then, for each gate of `U` in turn, two edges bring the arguments into line and the gate is
applied at every position. A last edge moves the output to the position 0.
-/
noncomputable section
namespace CircuitBounds.Masking.Layer
variable {n q m c : ℕ} {U : SeededCircuit n} {Key : Type} (L : Layer U q m Key)
  {S S' : Set (Wire (Situation U (Keys U q Key)) n)}

/-- The wires that come from one key: its string, and the share that is used on all inputs if the site is a seed bit. -/
def keyWires (l : Fin q) (g : Site U) : Set (Wire (Situation U (Keys U q Key)) n) :=
  (Set.range fun j x => L.generator j (x.key l g)) ∪
    Set.range fun (b : Fin m) x _ => L.generator (.inl b) (x.key l g) fun _ => false

/-- The constants, the input bits and the outputs of the generators are there. -/
structure HasSources (S : Set (Wire (Situation U (Keys U q Key)) n)) : Prop where
  const : ∀ b, (fun _ _ => b) ∈ S
  input : ∀ j, (fun _ α => α j) ∈ S
  key : ∀ l g, L.keyWires l g ⊆ S

variable {L}

theorem HasSources.mono (has : L.HasSources S) (more : S ⊆ S') : L.HasSources S' :=
  ⟨fun b => more (has.const b), fun j => more (has.input j), fun l g => (has.key l g).trans more⟩

theorem HasSources.edgeInputs (has : L.HasSources S) {g : Site U} {e : Fin 2} (real : carried U g e = source U g e)
    (earlier : ∀ a : Fin U.size, a.castSucc < g → Set.range (L.copy a) ⊆ S) :
    HasEdgeInputs S (L.edge g e) (trueValue g e) := by
  have bit (l g j) : (fun x => L.generator j (x.key l g)) ∈ S := has.key l g (.inl ⟨j, rfl⟩)
  refine ⟨?_, fun l b => ?_, fun l b => ?_, fun l lane σ => bit l g (.inr (e, some lane, σ))⟩
  · rintro ⟨_ | j, _ | _⟩ σ
    · change L.row g e .main 0 σ ∈ S
      rw [L.first_row_eq real]
      rcases h : source U g e with b | j | a
      exacts [has.const b, has.input j, earlier a (source_lt h) ⟨σ, rfl⟩]
    · exact has.const 0
    · exact has.const 0
    · by_cases zero : σ = 0 <;> simp only [Edge.start, hide, zero, ite_true, ite_false]
      exacts [has.const 0, bit j g (.inr (e, none, σ - 0))]
  · simp only [edge, Strings.edge]
    rcases source U g e with _ | _ | a
    · exact has.const 0
    · exact has.const 0
    · by_cases seed : U.IsSeed a <;> simp only [Strings.nodeShare, home, SeededCircuit.var, seed, ite_true, ite_false]
      exacts [has.key l a.castSucc (.inr ⟨b, rfl⟩), bit l a.castSucc (.inl b)]
  · by_cases last : g = sink U <;> simp only [edge, Strings.edge, last, ite_true, ite_false]
    exacts [has.const 0, bit l g (.inl b)]

/-- The copies of one node, from those of the earlier nodes. -/
theorem build_copies (few : q < 2 ^ m) (has : L.HasSources S) (a : Fin U.size)
    (earlier : ∀ b < a, Set.range (L.copy b) ⊆ S) :
    Builds L.design.Step S (355 * (2 ^ m) ^ 6) (Set.range (L.copy a)) := by
  have small : 2 ^ m ≤ (2 ^ m) ^ 6 := Nat.le_self_pow (by omega) _
  by_cases seed : U.IsSeed a
  · -- The copies of a seed bit are seed bits.
    refine (Builds.range fun σ => .seed (L.allows_copy a σ) fun x α β => ?_).le (by rw [card_pos]; omega)
    have same (α) : home U a α = fun _ => false := ite_eq_left seed
    simp only [copy, same, Situation.value, U.value_seed x.f seed x.y α β]
  have real (e) : carried U a.castSucc e = source U a.castSucc e := by simp [carried, source, seed]
  have edges (e) : Builds L.design.Step S _ (Set.range (L.result a.castSucc e)) :=
    build_edge few (has.edgeInputs (real e) earlier) (L.allows_edge (real e))
  refine ((Builds.iUnion edges).bind fun S' _ arrived => .range (a := 1) fun σ => ?_).le
    (by rw [card_pos, Fintype.card_fin]; omega)
  have entry (e) : L.result a.castSucc e σ ∈ S' := arrived (Set.mem_iUnion.2 ⟨e, σ, rfl⟩)
  refine .gateAssuming (U.circuit.type a) (entry 0) (entry 1) (L.allows_copy a σ) (.inr ⟨_, ⟨a, rfl⟩, fun x α holds => ?_⟩)
  have equation := L.copy_eq_combine a σ x α
  rw [show home U a α = α from ite_eq_right seed, combine, ite_eq_right seed] at equation
  exact equation fun _ => holds

/-- The output, once the generators are there. -/
theorem build_output (few : q < 2 ^ m) (has : L.HasSources S) :
    Builds L.design.Step S ((U.size + 1) * (355 * (2 ^ m) ^ 6)) {fun x α => x.f α} := by
  rw [Nat.succ_mul]
  refine (Builds.inOrder (fun a => Set.range (L.copy a)) fun a _ more => build_copies few (has.mono more) a).bind
    fun S' more copies => ?_
  have real : carried U (sink U) 0 = source U (sink U) 0 := by simp [carried, source]
  have inputs := (has.mono more).edgeInputs real fun a _ =>
    (Set.subset_iUnion (fun a => Set.range (L.copy a)) a).trans copies
  refine (build_edge few inputs (L.allows_edge real)).mono subset_rfl (by omega) (Set.singleton_subset_iff.2 ⟨0, ?_⟩)
  exact funext fun x => funext fun α => (L.result_sink 0 0 x α).trans (ite_eq_left rfl)

variable (L) in
/-- **The masked circuit.** If the generator has `c` nodes, each site costs `q` generators and a polynomial in `2 ^ m`. -/
theorem build_circuit (few : q < 2 ^ m) (generator : HasSeededCircuit (Set.range L.generator) c) :
    Builds L.design.Step ∅ (2 + n + (U.size + 1) * (q * (c + m) + 355 * (2 ^ m) ^ 6)) {fun x α => x.f α} := by
  have constants : Builds L.design.Step ∅ _ (Set.range fun (b : Bool) _ _ => b) :=
    .range fun b => .seed (L.allows_input fun _ => b) fun _ _ _ => rfl
  have inputs : Builds L.design.Step ∅ _ (Set.range fun (j : Fin n) _ α => α j) :=
    .range fun j => .input j (L.allows_input (· j))
  have keys (p : Fin q × Site U) : Builds L.design.Step ∅ (c + Fintype.card (Fin m) * 1) (L.keyWires p.1 p.2) :=
    .union (.subcircuit generator (fun x : Situation U (Keys U q Key) => x.key p.1 p.2) (L.allows_key p.1 p.2)) <|
      .range fun b => .seed (L.allows_key p.1 p.2 fun v => L.generator (.inl b) v.1 fun _ => false) fun _ _ _ => rfl
  refine (((constants.union inputs).union (.iUnion keys)).bind fun S _ has => build_output few ?_).le (le_of_eq ?_)
  · exact ⟨fun b => has (.inl (.inl ⟨b, rfl⟩)), fun j => has (.inl (.inr ⟨j, rfl⟩)),
      fun l g w hw => has (.inr (Set.mem_iUnion.2 ⟨(l, g), hw⟩))⟩
  · simp only [Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
    ring

end CircuitBounds.Masking.Layer
