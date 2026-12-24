import RangeAvoidance.Oracles.Outputs
import RangeAvoidance.Smart.Reader
import RangeAvoidance.Sanity.Smart

/-!
# The paper's machines, relative to an oracle

Relative to `A`, the paper's machines ask about verifiers that are circuits with oracle gates (Definition 6.3(e)). This
problem is complete for `prMAWith A`. So the classes with loose access are the paper's, and by `mem_ESmart_of_reducesTo`
the oracle against smart access defeats the paper's machines.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- One oracle gate on the inputs computes `A`. -/
theorem run_oracleGate (A : Lang) {N : ℕ} (x : Str N) (k : Fin (N + 1)) :
    OracleInstance.run ⟨N, [.inr (List.range N)], fun _ => N⟩ A x k = 1 ↔ List.ofFn (fun i => decide (x i = 1)) ∈ A := by
  have asked : ((List.range N).map fun i => decide ((List.ofFn x).getD i 0 = 1)) = List.ofFn fun i => decide (x i = 1) :=
    List.ext_getElem (by simp) fun i lt _ => by simp [show i < N by simpa using lt]
  simp only [OracleInstance.run, List.foldl_cons, List.foldl_nil, OracleGate.value, asked]
  simp

/-- An ordinary instance is an instance relative to any oracle. -/
theorem exists_oracleInstance : ∃ C : ∀ G : Instance, List OracleGate × (Fin (G.1 + 1) → ℕ),
    (PolyTime fun G : Instance => enc (⟨G.1, C G⟩ : OracleInstance)) ∧ ∀ G A, OracleInstance.run ⟨G.1, C G⟩ A = G.2.run :=
  have circuit : Evaluates enc (fun (G : Instance) (_ : Lang) => G.2.run) (.oracle fun A => A.boolIndicator) :=
    ⟨by ptime, by ptime, .of_ptime (by ptime)⟩
  (circuit.exists_instance (A := id)).imp fun _ h => ⟨PTime.polyTime h.1, h.2⟩

/-- Every function is computed with some oracle, by a circuit that is written down in time polynomial in `N`. -/
theorem exists_oracle_for : ∃ C : ∀ N, List OracleGate × (Fin (N + 1) → ℕ),
    (PolyTime fun N => enc (⟨N, C N⟩ : OracleInstance)) ∧
      ∀ N (G : Str N → Str (N + 1)), ∃ A, OracleInstance.run ⟨N, C N⟩ A = G :=
  ⟨fun N => (Smart.reader N).2, PTime.polyTime Smart.ptree_reader, fun _ G => ⟨_, Smart.run_reader G⟩⟩

/-- A verifier without coins satisfies the promise, so a machine with an oracle for `NP ^ A` is smart. -/
theorem promise_of_no_coins (A : Lang) (n : ℕ) (C : List OracleGate × ℕ) :
    (n, 0, C) ∈ (oracleCircuitProblem A).yes ∪ (oracleCircuitProblem A).no := by
  by_cases h : ∃ τ r, OracleVerifier.Accepts A (n, 0, C) τ r
  · obtain ⟨τ, r, h⟩ := h
    exact .inl ⟨τ, by rw [Law.pr_eq_one _ fun r' => Subsingleton.elim r r' ▸ h]; norm_num⟩
  · exact .inr fun τ => by rw [Law.pr_eq_zero _ fun r accepts => h ⟨τ, r, accepts⟩]; norm_num

/-- Every problem of `prMA ^ A` reduces to the paper's. -/
theorem reducesTo_oracleCircuitProblem {A : Lang} {Q : Problem} (h : Q ∈ prMAWith A) : Q.ReducesTo (oracleCircuitProblem A) :=
  let ⟨V, hV, asks⟩ := exists_oracleVerifier (A := fun _ : Unit => A) (askable_of_mem h)
  reducesTo_of_rightAbout V hV.polyTime (asks ())

section
variable {A L : Lang} {X Y : Type} [Coded X] [Coded Y]

theorem loose_iff_oracleCircuits (Good : (X → Y) → Prop) :
    (∃ P ∈ prMAWith A, ∃ M : OracleAlgorithm X (List Bool) Bool Y, M.IsPolyTime ∧ ∀ O, P.SolvedBy O → Good (M.run O)) ↔
      ∃ M : OracleAlgorithm X OracleVerifier Bool Y, M.IsPolyTime ∧
        ∀ O, (oracleCircuitProblem A).SolvedBy O → Good (M.run O) :=
  ⟨fun ⟨_, hP, h⟩ => loose_of_reducesTo (reducesTo_oracleCircuitProblem hP) Good h,
    fun h => (oracleCircuitProblem_reduces A).imp fun _ ⟨hP, reduces⟩ => ⟨hP, loose_of_reducesTo reduces Good h⟩⟩

/-- Relative to `A`, `FP ^ prMA` is polynomial time with loose access to the problem about oracle circuits. -/
theorem inFP_iff_oracleCircuits {f : X → Y} : InFP (prMAWith A) f ↔ ∃ M : OracleAlgorithm X OracleVerifier Bool Y,
    M.IsPolyTime ∧ ∀ O, (oracleCircuitProblem A).SolvedBy O → M.run O = f :=
  loose_iff_oracleCircuits (· = f)

/-- The same for `E ^ prMA`. -/
theorem mem_ELoose_iff_oracleCircuits : L ∈ ELoose (prMAWith A) ↔
    ∃ M : OracleAlgorithm (List Bool × ℕ) OracleVerifier Bool Bool, M.IsPolyTime ∧
      ∀ O, (oracleCircuitProblem A).SolvedBy O → ∀ x, M.run O (x, 2 ^ x.length) = L.boolIndicator x :=
  loose_iff_oracleCircuits fun f : List Bool × ℕ → Bool => ∀ x, f (x, 2 ^ x.length) = L.boolIndicator x

end

/-- All that the paper's machines may ask: a string to look up in `A`, or a verifier. -/
def withLookup (A : Lang) : PromiseProblem (List Bool ⊕ OracleVerifier) where
  yes := {q | q.elim (· ∈ A) (· ∈ (oracleCircuitProblem A).yes)}
  no := {q | q.elim (· ∉ A) (· ∈ (oracleCircuitProblem A).no)}
  disjoint := by
    rintro (x | V) yes no
    exacts [no yes, (oracleCircuitProblem A).disjoint V yes no]

theorem withLookup_reduces (A : Lang) : ∃ Q ∈ prMAWith A, (withLookup A).ReducesTo Q := by
  obtain ⟨Q₂, h₂, g, hg, yes, no⟩ := oracleCircuitProblem_reduces A
  obtain ⟨Q, hQ, ⟨g₁, hg₁, yes₁, no₁⟩, g₂, hg₂, yes₂, no₂⟩ := prMAWith_directed (oracle_mem_prMAWith A) h₂
  refine ⟨Q, hQ, Sum.elim g₁ fun V => g₂ (g V),
    PTime.polyTime (PTime.self.sumElim (f := fun _ => g₁) (g := fun _ V => g₂ (g V)) (hg₁.call .var) (hg₂.call (hg.call .var))),
    ?_, ?_⟩
  · rintro (x | V) h
    exacts [yes₁ x h, yes₂ _ (yes V h)]
  · rintro (x | V) h
    exacts [no₁ x h, no₂ _ (no V h)]

end RangeAvoidance
