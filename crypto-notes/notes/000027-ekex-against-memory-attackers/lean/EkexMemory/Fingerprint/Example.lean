import EkexMemory.Statements.Fingerprints
import EkexMemory.Fingerprint.Solver
import EKEX.Sessions.Existence

/-! # From a solver with fixed coordinates to one without

We read the given circuit as a program. Then a chain of two steps frees first 34 coordinates and then the other 187. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion EKEX Geometry
open Equiv (Perm)
set_option exponentiation.threshold 3000

theorem exists_program [Model] {α β K J : Type} [Register α] [Register β] [Register K] [Register J] {c : ℝ} {V : Oracle → Matrix K α ℂ}
    (runs : Runs c V) {e : K ≃ β × J} (wiring : IsWiring e) : ∃ run : Program α β, run.cost = c ∧
      ∀ H ψ (E : β → Prop), outcomeProb (run.op H *ᵥ ψ) (fun y => E y.1) = outcomeProb (V H *ᵥ ψ) fun z => E (e z).1 := by
  refine ⟨.withOutput runs _ wiring.symm, rfl, fun H ψ E => ?_⟩
  have := outcomeProb_comp_equiv (V H *ᵥ ψ) (fun z => E (e z).1) e.symm
  simp only [Function.comp_def, e.apply_symm_apply] at this
  exact this

/-- A circuit that is given gate by gate is a program. Its ancillas cost nothing. -/
theorem program_of_algorithm [Model] {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (A : OracleCircuitAlgorithm Model.gates Model.Query In Out) : ∃ run : Program (In → Bool) (Out → Bool), run.cost ≤ Model.cost A.circuit ∧
      ∀ (H : Oracle) x E, outcomeProb (run.op H *ᵥ ket x) (fun y => E y.1) = A.prob (fun _ => xorOracle H) x E := by
  have split : Function.Bijective (Sum.elim A.output (Subtype.val : {i // ∀ j, A.output j ≠ i} → _)) :=
    ⟨by rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) same
        exacts [congrArg _ (A.output.injective same), (hb a same).elim, (ha b same.symm).elim, congrArg _ (Subtype.ext same)],
      fun i => if h : ∃ j, A.output j = i then ⟨.inl h.choose, h.choose_spec⟩ else ⟨.inr ⟨i, not_exists.1 h⟩, rfl⟩⟩
  obtain ⟨e, wiring, first⟩ : ∃ e : (In ⊕ Fin A.ancillas → Bool) ≃ (Out → Bool) × ({i // ∀ j, A.output j ≠ i} → Bool),
      IsWiring e ∧ ∀ z, (e z).1 = z ∘ A.output := ⟨_, (IsWiring.renumber (.ofBijective _ split)).trans .cut, fun _ => rfl⟩
  have blank : Blank fun _ : Fin A.ancillas => false := fun _ => rfl
  obtain ⟨run, cost, law⟩ := exists_program (((blank.creates.append (In → Bool)).andThen
    (IsWiring.cut (ι := In) (κ := Fin A.ancillas) (α := Bool)).symm.runs).andThen (runs_circuit A.circuit)) wiring
  refine ⟨run, by simp [cost], fun H x E => (law H _ E).trans ?_⟩
  have start (U : Op (In ⊕ Fin A.ancillas → Bool)) :
      (U * (basisMap (Equiv.sumArrowEquivProdArrow In (Fin A.ancillas) Bool).symm * append (In → Bool) (ket fun _ : Fin A.ancillas => false))) *ᵥ ket x =
        U *ᵥ inputState x zeros := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, append_mulVec, basisMap_equiv_mulVec]
    exact congrArg _ (funext fun y => by simp [inputState, zeros, ket_apply, Function.comp_def, Equiv.sumArrowEquivProdArrow])
  exact congrArg₂ outcomeProb (start (A.circuit.op fun _ => xorOracle H)) (funext fun z => congrArg E (first z))

variable {G : GateSet} {p N k P rows c : ℕ} [Modulus p] {A : Solver G p N} {good : Code p (Fin N) → Prop}

theorem IsInverter.unfixed (inverts : IsInverter A k c good) (le : c ≤ N) {X : Code p (Fin N)} (hX : good X) (g : Perm (Fin c)) :
    good (X.restrict ⇑(widen le g)⁻¹) :=
  inverts.symmetric X _ hX fun i early => (congrArg Fin.val (widen_low le g⁻¹ ⟨i, early⟩)).trans_lt (g⁻¹ ⟨i, early⟩).2

/-- The given circuit is an inverter in the sense of Inverter.lean. -/
theorem IsInverter.hasInverter [Nonempty (Stored p N rows)] (inverts : IsInverter A k c good) (short : N ≤ 2 ^ 14) (le : c ≤ N) :
    letI := longModel G
    HasInverter (Stored.action.comp (widen le)) 0 (A.gates + 2 * largeCost) (errorOn (fun _ (Y : Stored p N rows) => good Y.code) (1 / 1448)) := by
  letI := longModel G
  obtain ⟨solve, cost, law⟩ := program_of_algorithm A
  obtain ⟨read, reader, reads⟩ := exists_reader (le.trans short)
  have load : Computes largeCost fun x : Stored p N rows × Stored p N rows => wiresOf (x.2.code, x.1.code) :=
    computes_of (isProj_wiresOf.comp_circ ((Stored.hasCirc_code.comp Circuit.snd).prodMk (Stored.hasCirc_code.comp Circuit.fst)))
      (by rw [Complexity.len_fun, card_idx, Complexity.len_bool, largeCost]; circuit)
  have entry (i j : Fin c) : HasCirc (fun out : Idx (Fin N → Fin N) → Bool => (fun b => out ⟨i.castLE le, b⟩) = wiresOf (j.castLE le)) (2 * 14) :=
    (Circuit.eq (β := Idx (Fin N) → Bool) (by rw [Complexity.len_fun, card_idx, Complexity.len_bool, mul_one]; exact len_point_le short)).comp_proj
      (f := fun out : Idx (Fin N → Fin N) → Bool => (fun b => out ⟨i.castLE le, b⟩, wiresOf (j.castLE le)))
      (.prodMk (.pi fun _ => .apply _) (.const _))
  have few := (Fintype.card_fin c).trans_le (le.trans short)
  have table : HasCirc (fun (out : Idx (Fin N → Fin N) → Bool) (i j : Fin c) => (fun b => out ⟨i.castLE le, b⟩) = wiresOf (j.castLE le)) (2 ^ 33) :=
    (HasCirc.pi_const fun i => .pi_const (entry i)).mono ((Nat.mul_le_mul few (Nat.mul_le_mul few le_rfl)).trans (by norm_num))
  have shorter := le.trans short
  have unload := computes_of (A := largeCost) (reader.comp table) (by rw [Complexity.len_fun, card_idx, Complexity.len_bool, largeCost]; circuit)
  obtain ⟨run, fits, sends⟩ : ∃ run : Program (Stored p N rows × Stored p N rows) (Perm (Fin c)), run.cost ≤ A.gates + 2 * largeCost ∧
      ∀ H Y g, good Y.code → run.Sends H (1 / 1448) (value Y ⊠ value (Stored.action (widen le g) Y)) (value g) := by
    apply Program.exists_of
    · intro H Y g hY
      have back : (Stored.action (widen le g) Y).code.restrict (widen le g) = Y.code :=
        congrArg Stored.code ((Stored.action (widen le g)).symm_apply_apply Y)
      have finds : solve.Sends H (1 / 1448) (value (wiresOf ((Stored.action (widen le g) Y).code, Y.code))) (value (wiresOf ⇑(widen le g))) := by
        rw [← state_ket (wiresOf (_, Y.code))]
        refine .of_state (by positivity) ?_
        rw [(isState_ket _).norm₂_eq, mul_one, norm₂_eq_sqrt, value, not_among, Program.normSq_part_among,
          ((solve.runs.isIsometry H).isState_mulVec (isState_ket _)).outcomeProb_not, law H _ (· = wiresOf ⇑(widen le g)), ← back]
        have wins := inverts.finds H (Stored.action (widen le g) Y).code (widen le g) (inverts.unfixed le hY g) fun i late =>
          widen_high le g (not_lt.2 late)
        refine Real.sqrt_le_iff.2 ⟨by positivity, sub_le_comm.1 (le_trans (by norm_num) (wins.trans ?_))⟩
        exact outcomeProb_mono _ fun _ ⟨π, writes, right⟩ => (Stored.action (widen le g) Y).typical.injective right ▸ writes
      have answer := unload.sends (H := H) (wiresOf ⇑(widen le g))
      have entries : (fun i j : Fin c => wiresOf (widen le g (i.castLE le)) = wiresOf (j.castLE le)) = graph g := by
        ext i j; rw [wiresOf_injective.eq_iff, widen_low, graph, Fin.ext_iff, Fin.ext_iff]; rfl
      have answer := answer.post (and_mono le_rfl (congrArg value ((congrArg read entries).trans (reads g))).le)
      steps [load.sends₂ (f := fun Y Z : Stored p N rows => wiresOf (Z.code, Y.code)) Y (Stored.action (widen le g) Y), finds, answer]
      simp
    · have same : Model.cost A.circuit = Solver.gates A := congrArg List.sum (List.map_congr_left fun step _ => by cases step <;> rfl)
      count_gates; linarith [cost.trans_eq (congrArg Nat.cast same)]
  refine ⟨_, _, .wire .refl, run, le_rfl, fits, fun H Y => ⟨ket Y, isState_ket Y, ?_, fun g => ?_⟩⟩ <;> rw [state_ket]
  · exact Program.sends_wire _ fun _ _ => rfl
  · unfold errorOn; split_ifs with hY; exacts [sends H Y g hY, run.sends_one]

/-- With a chain that stays within the budget, it refutes the assumption. -/
theorem IsInverter.refutes {R : ℕ} {chain : List Step} (inverts : IsInverter A k c good) (gates : A.gates ≤ R) (sizes : Storable p N k P rows c)
    (le : c ≤ N) (checked : climbs N rows ((2 ^ P : ℕ) - 2 * largeCost) chain c ⟨0, R + 2 * largeCost, 1 / 1448⟩ 0.01001) :
    ¬PCE G p N k P := by
  letI := longModel G
  have typical := sizes.typical le
  obtain ⟨⟨-, short, -, -, small, many, early, few⟩, -⟩ := sizes
  have : Nonempty (Stored p N rows) := let ⟨Y, _, h⟩ := Law.exists_not_of_pr_lt_one _ (typical.trans_lt (by norm_num)); ⟨Y, not_not.1 h⟩
  obtain ⟨before, after, error, fits, inverter, mean⟩ := climb (u := N - c) (usual := fun _ => True) (good := fun _ Y => good Y.code)
    (Stored.tower short (by omega) (by omega) many) (store_uniform (p := p) (k := k)) checked le (by omega)
    ⟨by push_cast; positivity, (inverts.hasInverter (rows := rows) short le).mono (by simp) (by simpa using gates) fun _ _ =>
      (min_le_left _ _).trans (by push_cast; rfl)⟩
    ⟨fun _ _ g h => inverts.unfixed le h g, fun _ _ π fixes h => inverts.symmetric _ π⁻¹ h fun i early =>
      (congrArg Fin.val (π.symm_apply_eq.2 (fixes i early).symm)).trans_lt early⟩
    fun _ _ => (pr_store_le _ good).trans ((add_le_add inverts.most typical).trans (by norm_num))
  exact not_PCE_of_inverter inverter (by push_cast at fits; linarith) short small typical
    ((Law.pr_eq_zero _ fun H => not_not.2 (mean H trivial)).trans_le (by positivity))

theorem fingerprintsWork : FingerprintsWork := fun _ _ _ inverts gates =>
  inverts.refutes (rows := 6122)
    (chain := [⟨.leaf 34 34 16, true, 1258 * 2 ^ 103, 30, 15, 8, 0.02517⟩,
      ⟨.node (.leaf 68 64 46) (.leaf 119 102 95) 54 12, false, 1480 * 2 ^ 426, 139, 8, 0, 0⟩])
    gates (by unfold Storable; decide +kernel) (by omega) (by decide +kernel)

end EkexMemory
