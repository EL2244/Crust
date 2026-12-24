import MinimumBisection.Background.Numbering
import MinimumBisection.Statements
import Shared.Complexity.Circuit.CookLevin

/-!
# From gaps to approximation algorithms

An algorithm whose factor is within the gap would decide whether the circuit is satisfiable, and then P = NP by the
Cook–Levin theorem. Conversely, if P = NP then an optimal cut can be found.
-/

noncomputable section

namespace MinimumBisection

open Complexity Finset

section Evaluation
variable {I : Type} {e : I → Tree} {G : I → Graph} {S : ∀ a, (G a).Cut}

@[ptime] theorem ptime_edges (hG : PTime e G) (hS : PTime e S) : PTime e fun a => (S a).edges := by
  classical
  simp only [Graph.Cut.edges, SimpleGraph.cutSize_eq_sum]
  ptime

@[ptime] theorem pdec_isCubic (hG : PTime e G) : PDec e fun a => (G a).IsCubic := by
  classical
  simp only [Graph.IsCubic, SimpleGraph.IsRegularOfDegree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  ptime

end Evaluation

/-- Run the approximation algorithm on the graph, and compare the cost of its cut with `ρ b`. -/
theorem CutProblem.ApproximableWithin.P_eq_NP {p : CutProblem} {ρ : ℚ} (approx : p.ApproximableWithin ρ) (nonneg : 0 ≤ ρ)
    {G : BooleanCircuit → Graph} {b : BooleanCircuit → ℚ} (hG : PolyTime G) (hb : BTime enc b)
    (cost : ∀ G : Graph, G.Cut → ℚ) (eq : ∀ G S, p.cost G S = cost G S)
    (hcost : ∀ S : ∀ C, (G C).Cut, PTime enc S → BTime enc fun C => cost (G C) (S C))
    (feasible : ∀ C, ∃ S, p.Feasible (G C) S)
    (complete : ∀ C ∈ CircuitSAT, ∃ S, p.Feasible (G C) S ∧ p.cost (G C) S ≤ b C)
    (sound : ∀ C ∉ CircuitSAT, ∀ S, p.Feasible (G C) S → ρ * b C < p.cost (G C) S) : P = NP := by
  obtain ⟨A, hA, good⟩ := approx
  have test : PDec enc fun C => cost (G C) (A (G C)) ≤ ρ * b C :=
    .leRat (hcost _ (hA.ptime.pull G hG.ptime)) (by polytime)
  refine hardFor_NP_circuitSAT.P_eq_NP (test.congr fun C => ?_).polyDecidable
  rw [← Rat.cast_le (K := ℝ), ← eq, Rat.cast_mul]
  constructor
  · intro sat
    obtain ⟨S, hS, cheap⟩ := complete C sat
    exact (good _ S hS).2.trans (mul_le_mul_of_nonneg_left cheap (mod_cast nonneg))
  · obtain ⟨S, hS⟩ := feasible C
    exact fun cheap => by_contra fun unsat => (sound C unsat _ (good _ S hS).1).not_ge cheap

/-- A gap on a family of graphs rules out approximation on that family. -/
theorem BisectionGap.P_eq_NP {family : Graph → Prop} {n : ℕ} (gap : BisectionGap family (1 / 2 ^ n))
    (approx : CutProblem.ApproximableWithin ⟨fun G S => family G ∧ S.IsBisection, fun _ S => S.edges⟩ (1 + 1 / 2 ^ n)) :
    P = NP := by
  obtain ⟨G, b, hG, hb, spec⟩ := gap
  choose member even complete sound using spec
  refine CutProblem.ApproximableWithin.P_eq_NP (p := ⟨fun G S => family G ∧ S.IsBisection, fun _ S => S.edges⟩)
    (ρ := 1 + 1 / 2 ^ n) (by simpa using approx) (by positivity) hG hb.ptime.btime.natCastRat (fun _ S => S.edges) (by simp)
    (fun _ hS => (ptime_edges hG.ptime hS).btime.natCastRat) (fun C => ?_)
    (fun C sat => by simpa [member C] using complete C sat) fun C unsat S hS => by simpa using sound C unsat S hS.2
  obtain ⟨half, eq⟩ := even C
  obtain ⟨S, -, size⟩ := exists_subset_card_eq (s := (univ : (G C).Cut)) (n := half) (by simp; omega)
  exact ⟨S, member C, isBisection_iff.2 (by omega)⟩

theorem SparsestCutIsHard.P_eq_NP (gap : SparsestCutIsHard) (approx : sparsestCut.ApproximableWithin (1 + 1 / 2 ^ 93)) :
    P = NP := by
  obtain ⟨G, b, hG, hb, spec⟩ := gap
  choose two _ complete sound using spec
  have factor : (1 + 1 / 2 ^ 93 : ℝ) = (1 + 1 / 2 ^ 93 : ℚ) := by norm_num
  rw [factor] at approx
  refine approx.P_eq_NP (b := b) (by positivity) hG hb.ptime (fun _ S => S.sparsity) (fun _ _ => rfl)
    (fun _ _ => by simp only [sparsity_eq]; polytime) (fun C => ?_) (by simpa [sparsestCut] using complete)
    fun C unsat S proper => (Rat.cast_mul ..).symm.trans_lt (Rat.cast_lt.2 (sound C unsat S proper))
  exact ⟨{⟨1, two C⟩}, singleton_nonempty _, ⟨0, Nat.zero_lt_of_lt (two C)⟩, by simp⟩

/-! ## The converse -/

/-- If P = NP, then one can decide whether some cut has a given decidable property. -/
theorem pdec_exists_cut (collapse : P = NP) {I : Type} {e : I → Tree} {n : I → ℕ} (hn : PTime e n)
    {q : ∀ a, Finset (Fin (n a)) → Prop} (h : PDec (ext e fun a => Finset (Fin (n a))) fun x => q x.1 x.2) :
    PDec e fun a => ∃ S, q a S :=
  pIn_P.1 (collapse ▸ (pIn_P.2 h).exists_bounded)

/-- If P = NP, then an optimal cut can be found: ask for each vertex whether it lies in the first optimal cut. -/
theorem CutProblem.hasScheme (p : CutProblem) (collapse : P = NP) (nonneg : ∀ G S, 0 ≤ p.cost G S)
    (feasible : PolyDecidable {x : Σ G : Graph, G.Cut | p.Feasible x.1 x.2})
    (compare : PolyDecidable {x : Σ G : Graph, G.Cut × G.Cut | p.cost x.1 x.2.1 < p.cost x.1 x.2.2}) : p.HasScheme := by
  classical
  let Optimal (G : Graph) (S : G.Cut) := p.Feasible G S ∧ ¬∃ T, p.Feasible G T ∧ p.cost G T < p.cost G S
  let First (G : Graph) (S : G.Cut) := Optimal G S ∧ ¬∃ T, Optimal G T ∧ ¬enc S ≤ enc T
  refine fun ε pos => ⟨fun G => univ.filter fun v => ∃ S, First G S ∧ v ∈ S, ?_, fun G T hT => ?_⟩
  · have optimal : PolyDecidable {x : Σ G : Graph, G.Cut | Optimal x.1 x.2} :=
      (feasible.pdec.and (pdec_exists_cut collapse (by ptime) (by polytime)).not).polyDecidable
    have first : PolyDecidable {x : Σ G : Graph, G.Cut | First x.1 x.2} :=
      (optimal.pdec.and (pdec_exists_cut collapse (by ptime) (by polytime [PDec.enc_le])).not).polyDecidable
    exact (PTime.finsetFilter (by ptime) (pdec_exists_cut collapse (by ptime) (by polytime))).polyTime
  obtain ⟨S, first⟩ : ∃ S, First G S := by
    obtain ⟨S₀, h₀, least⟩ := exists_min_image {S | p.Feasible G S} (p.cost G) ⟨T, by simpa⟩
    have optimal : Optimal G S₀ := ⟨by simpa using h₀, by simpa using least⟩
    obtain ⟨S, h, least⟩ := exists_min_image {S | Optimal G S} enc ⟨S₀, by simpa⟩
    exact ⟨S, by simpa using h, by simpa using least⟩
  have found : (univ.filter fun v => ∃ S, First G S ∧ v ∈ S) = S := by
    have unique {S' : G.Cut} (h : First G S') : S' = S := enc_injective <| le_antisymm
      (by_contra fun gt => h.2 ⟨S, first.1, gt⟩) (by_contra fun gt => first.2 ⟨S', h.1, gt⟩)
    ext v
    rw [mem_filter, and_iff_right (mem_univ v)]
    refine ⟨?_, fun mem => ⟨S, first, mem⟩⟩
    rintro ⟨S', h, mem⟩
    exact unique h ▸ mem
  beta_reduce
  rw [found]
  exact ⟨first.1.1, (not_lt.1 fun lt => first.1.2 ⟨T, hT, lt⟩).trans (le_mul_of_one_le_left (nonneg G T) (by linarith))⟩

theorem schemesIfPEqualsNP : SchemesIfPEqualsNP := fun collapse => by
  refine ⟨minimumBisection.hasScheme collapse (fun _ _ => Nat.cast_nonneg _) ?_ ?_,
    cubicBisection.hasScheme collapse (fun _ _ => Nat.cast_nonneg _) ?_ ?_,
    sparsestCut.hasScheme collapse (fun _ S => Rat.cast_nonneg.2 (by rw [sparsity_eq]; positivity)) ?_ ?_⟩
  all_goals
    simp only [minimumBisection, cubicBisection, sparsestCut, sparsity_eq, Nat.cast_lt, Rat.cast_lt]
    polytime

end MinimumBisection
