import BlackBoxHypothesis.Easy
import BlackBoxHypothesis.QueryAlgorithms

/-!
# Polynomially many queries are enough (Proposition 6.1)

Query `h̃` on a long enough test, and search for a small circuit that reproduces the answers. Two small circuits that agree on the test
agree nearly everywhere. So the algorithm of Lemma 5.3 can read this circuit for candidate keys, and check them against the oracle.
-/

noncomputable section

namespace BlackBoxHypothesis.ExtractableFamily

open Complexity Cryptography ApproximateObfuscation DiscrepancySets

variable (F : ExtractableFamily) (A : DiscrepancySets)

/-- The indicator of `g̃(x) ≠ h̃(x)`. -/
def differ (n : ℕ) (g h : BoolFun) : BoolFun := ⟨F.inputs n, fun x => if F.vector n g x = F.vector n h x then 0 else 1⟩

/-- The queries that reveal `h̃` on the test for size `t`, when `h` has `N` inputs. -/
def sample (N t : ℕ) : List (List F2) :=
  ((List.range (N + 1)).filter fun n => N = F.arity n).flatMap fun n =>
    (A.set (lastTest t)).flatMap fun x => (List.range (F.outputs n)).map fun i => F.address n (fun j => x.getD j 0) i

/-- Small circuits that agree on a long enough test agree nearly everywhere. -/
theorem exists_near_of_agree : ∃ t : ℕ → ℕ, PolyTime t ∧ ∀ (g h : BoolFun) (s : ℕ), g.HasSize s → h.HasSize s →
    (∀ x ∈ F.sample A h.inputs (t s), g.onString x = h.onString x) → F.Near g h := by
  obtain ⟨c, small⟩ := exists_size_bound ((SmallIf.le PTime.self.pbound).prod (smallIf_size_le.prod smallIf_size_le))
    (N := fun p => F.inputs p.1) (fun p => (F.differ p.1 p.2.1.fn p.2.2.fn).eval) (by ptime) (by dsimp only [differ]; ptime)
  refine ⟨fun s => poly c s + F.budget s, PTime.polyTime (by ptime), ?_⟩
  rintro _ _ s ⟨C, rfl, size⟩ ⟨C', rfl, size'⟩ agree n inputs
  have le : n ≤ C'.fn.inputs := inputs ▸ F.arity_strictMono.id_le n
  have lt : n < s := le.trans_lt (C'.hasSize.mono size').inputs_lt
  have long := le_two_pow_lastTest (poly c s + F.budget s)
  have accurate : (1 : ℝ) / 2 ^ lastTest (poly c s + F.budget s) ≤ 1 / (2 * F.q n : ℕ) := by
    have := (F.suffices_budget s).thresholds n lt
    have := F.q_pos n
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * F.q n ≤ 2 ^ lastTest (poly c s + F.budget s)))
  by_contra! far
  obtain ⟨x, mem, differs⟩ := A.exists_accepted (g := F.differ n C.fn C'.fn)
    ((small s (n, C, C') ⟨lt.le, size, size'⟩).mono (le_of_add_le_left long))
    (accurate.trans_lt (by simpa [BoolFun.acceptance, differ, distance] using far))
  have same : F.vector n C.fn (fun j => x.getD j 0) = F.vector n C'.fn fun j => x.getD j 0 := funext fun i => agree _ <|
    List.mem_flatMap.2 ⟨n, List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true inputs⟩,
      List.mem_flatMap.2 ⟨x, mem, List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩⟩⟩
  exact zero_ne_one ((ite_eq_left same).symm.trans differs)

/-- **Proposition 6.1.** The bound on the sensitivity follows by `DecidableInFewQueries.sensitivity_le`. -/
theorem decidableInFewQueries (explicit : A.IsExplicit) : DecidableInFewQueries (F.property A) := by
  obtain ⟨t, easy, near⟩ := F.exists_near_of_agree A
  have size : PTime enc fun p : ℕ × ℕ => t p.2 := easy.call PTime.self.snd
  have test := ptime_set_lastTest size (explicit.ptime_upTo size)
  refine decidableInFewQueries_of_lookalike (sample := fun p => F.sample A p.1 (t p.2)) (by unfold sample; efficient) ?_
  exact F.oTime_mem_property A (h := Lookalike.h) (C := Lookalike.C) (s := Lookalike.s) PTree.self.fst PTree.self.snd.snd
    PTree.self.snd.fst (explicit.ptime_upTo (F.ptime_budget PTree.self.snd.fst)) Lookalike.hasSize Lookalike.size_le
    fun a => near _ _ _ (a.C.hasSize.mono a.size_le) a.hasSize a.agree

end BlackBoxHypothesis.ExtractableFamily
