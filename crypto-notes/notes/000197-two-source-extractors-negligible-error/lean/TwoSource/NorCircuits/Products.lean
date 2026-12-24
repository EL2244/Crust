import TwoSource.NorCircuits.Means
import TwoSource.NorCircuits.InclusionExclusion

/-!
# Products of nodes, one layer at a time (Lemma 8.5)

A product of NOR gates is one NOR gate, over all their children. So we expand a product as a whole, and the degree
grows only by the factor `g` at each layer.
-/

noncomputable section

namespace TwoSource.NorCircuit

open Finset Classical

namespace Parameters

variable (P : Parameters) {i : ℕ}

/-- The number of literals in a term of the expansion of a product of height `i`. -/
def width : ℕ → ℕ
  | 0 => P.T 0
  | i + 1 => width i + P.T (i + 1) * P.W

/-- The logarithm to the base `W` of the number of terms in that expansion. -/
def logTerms : ℕ → ℕ
  | 0 => 0
  | i + 1 => P.T i + logTerms i

/-- Both are sums of a quickly decreasing sequence. -/
theorem width_logTerms_le (hi : i ≤ P.H) :
    2 * P.width i + P.T i * P.W ≤ 2 * (P.W * P.t) ∧ P.logTerms i + 2 * P.T i ≤ 2 * P.t := by
  induction i with
  | zero =>
    rw [width, logTerms]
    constructor <;> linarith [P.T_zero_le, Nat.mul_le_mul_right P.W P.T_zero_le,
      Nat.mul_le_mul_right P.t P.balanced.three_le]
  | succ i ih =>
    obtain ⟨hw, hl⟩ := ih (by omega)
    have falls := (Nat.mul_le_mul_right (P.T (i + 1)) P.le_g).trans (P.T_eq hi).ge
    rw [width, logTerms]
    exact ⟨by linarith [Nat.mul_le_mul_right P.W falls, Nat.zero_le (P.T (i + 1) * P.W)], by omega⟩

end Parameters

namespace Admissible

variable {V Ω : Type} {C : NorCircuit V Ω} {μ : Law Ω} {P : Parameters} {i : ℕ}

/-- Good nodes are rarely 1, so little is lost by stopping the expansion at degree `T i`. -/
theorem tail_le (h : C.Admissible μ P) (hi : i < P.H) {D : Finset V} (good : ∀ c ∈ D, c ∈ C.good i)
    (few : #D ≤ P.T (i + 1) * P.W) (χ : V → Bool) :
    esymm D (fun c => C.mean P.p i (χ c) c) (P.T i) ≤ 3⁻¹ ^ P.T i := by
  refine le_trans (esymm_mono (fun c hc => ⟨(C.mean_mem P ..).1, ?_⟩) _)
    ((esymm_const D (2 * P.p) _).trans_le (P.small_tail hi few))
  exact (h.mean_near hi (good c hc) _).1.trans
    (mul_le_mul_of_nonneg_right (by linarith [P.η_le_one hi.le]) P.balanced.p_pos.le)

theorem card_children_le (h : C.Admissible μ P) (hi : i < P.H) {U D : Finset V} (good : ∀ v ∈ U, v ∈ C.good (i + 1))
    (few : #U ≤ P.T (i + 1)) (sub : ∀ c ∈ D, ∃ v ∈ U, c ∈ C.children i v) : #D ≤ P.T (i + 1) * P.W := by
  refine (card_le_card fun c hc => mem_biUnion.2 (sub c hc)).trans
    ((card_biUnion_le_card_mul _ _ _ fun v hv => ?_).trans (Nat.mul_le_mul_right _ few))
  rcases Nat.lt_or_eq_of_le hi with lt | eq
  exacts [(h.card_gate i lt v (good v hv)).le, (h.card_output i eq v (good v hv)).trans_le P.balanced.fanIn_le]

/-- **Lemma 8.5(a).** At every height, the bounds `v⁺` or `v⁻` on the good nodes are almost independent, and have
almost the means that independent inputs would give them. -/
theorem bounds_almostIndependent (h : C.Admissible μ P) (hi : i ≤ P.H) (χ : V → Bool) :
    AlmostIndependent μ (C.good i) (fun v => C.bound i (χ v) v) (fun v => C.mean P.p i (χ v) v) (P.T i) (P.δ i) := by
  induction i generalizing χ with
  | zero =>
    intro U good few
    simp only [bound, mean, prod_const]
    exact (h.independent U good (few.trans P.T_zero_le)).trans (half_pow_le (Nat.mul_le_mul_left _ P.T_zero_le))
  | succ i ih =>
    intro U good few
    by_cases alive : ∀ v ∈ U, χ v ∨ C.Intact (i + 1) v
    swap
    · -- One of the bounds is 0.
      obtain ⟨v, hv, dead⟩ := not_forall₂.1 alive
      rw [μ.pr_eq_zero fun ω all => dead (all v hv).1, prod_eq_zero hv (by rw [mean, ite_eq_right dead]), sub_self, abs_zero]
      unfold Parameters.δ
      positivity
    -- The product is the NOR of all the regular children, each of which has the sign opposite to its only parent's.
    let D := U.biUnion (C.regular i)
    obtain ⟨χ', opposite⟩ : ∃ χ' : V → Bool, ∀ v ∈ U, ∀ c ∈ C.regular i v, χ' c = !χ v := by
      refine ⟨fun c => if h : ∃ v ∈ U, c ∈ C.regular i v then !χ h.choose else true, fun v hv c hc => ?_⟩
      have ex : ∃ v ∈ U, c ∈ C.regular i v := ⟨v, hv, hc⟩
      simp only [dite_eq_left ex, eq_of_mem_regular (good _ ex.choose_spec.1) (good v hv) ex.choose_spec.2 hc]
    have events : (μ.pr fun ω => ∀ v ∈ U, C.bound (i + 1) (χ v) v ω) =
        μ.pr fun ω => ∀ c ∈ D, ¬C.bound i (χ' c) c ω := by
      refine μ.pr_congr fun ω => ⟨fun all c hc => ?_, fun all v hv => ⟨alive v hv, fun c hc => ?_⟩⟩
      · obtain ⟨v, hv, hc⟩ := mem_biUnion.1 hc
        exact opposite v hv c hc ▸ (all v hv).2 c hc
      · exact opposite v hv c hc ▸ all c (mem_biUnion.2 ⟨v, hv, hc⟩)
    have means : ∏ v ∈ U, C.mean P.p (i + 1) (χ v) v = ∏ c ∈ D, (1 - C.mean P.p i (χ' c) c) := by
      rw [prod_biUnion fun v hv v' hv' ne => disjoint_left.2 fun c hc hc' =>
        ne (eq_of_mem_regular (good v hv) (good v' hv') hc hc')]
      refine prod_congr rfl fun v hv => ?_
      rw [mean, ite_eq_left (alive v hv)]
      exact prod_congr rfl fun c hc => by rw [opposite v hv c hc]
    have goodD (c : V) (hc : c ∈ D) : c ∈ C.good i :=
      let ⟨_, _, hc⟩ := mem_biUnion.1 hc
      good_of_not_exceptional (mem_regular.1 hc).2
    have fewD := h.card_children_le hi (D := D) good few fun c hc =>
      let ⟨v, hv, hc⟩ := mem_biUnion.1 hc
      ⟨v, hv, (mem_regular.1 hc).1⟩
    rw [events, means]
    refine ((ih (by omega) χ').nor (fun c => C.mean_mem P ..) goodD).trans ?_
    linarith [P.errors_add_up hi fewD, h.tail_le hi goodD fewD χ']

/-- The same tail bound for the true values of the nodes, since `c ≤ c⁺`. -/
theorem true_tail_le (h : C.Admissible μ P) (hi : i < P.H) {D : Finset V} (good : ∀ c ∈ D, c ∈ C.good i)
    (few : #D ≤ P.T (i + 1) * P.W) :
    (μ.ex fun ω => esymm D (fun c => indicator (C.value i c) ω) (P.T i)) ≤
      (#D).choose (P.T i) * P.δ i + 3⁻¹ ^ P.T i := by
  have near := (abs_le.1 ((h.bounds_almostIndependent hi.le fun _ => true).products good le_rfl)).2
  refine le_trans (μ.ex_mono fun ω => esymm_mono (m := fun c => indicator (C.bound i true c) ω)
    (fun c hc => ⟨(indicator_mem _ ω).1, ?_⟩) _) (by linarith [h.tail_le hi good few fun _ => true])
  exact Set.indicator_le_indicator_of_subset (fun ω => (sandwich (good c hc) ω).2) (fun _ => zero_le_one) ω

/-- **Lemma 8.5(b).** A product of good nodes is close to a signed sum of short products of literals. -/
theorem products_approximated (h : C.Admissible μ P) (hi : i ≤ P.H) (U : Finset V) (good : ∀ v ∈ U, v ∈ C.good i)
    (few : #U ≤ P.T i) :
    Approximated μ (conjunctions (C.literals P.H) (P.width i)) (indicator fun ω => ∀ v ∈ U, C.value i v ω)
      (P.W ^ P.logTerms i) (P.δ i) := by
  induction i generalizing U with
  | zero =>
    exact (Approximated.of_mem (forall_mem_conjunctions (𝓛 := C.literals P.H) few fun v hv =>
      .inl ⟨v, good v hv, rfl⟩)).mono subset_rfl (pow_zero _).ge (by unfold Parameters.δ; positivity)
  | succ i ih =>
    -- We expand the good children, and keep the bad ones as a factor of every term.
    let D := {c ∈ U.biUnion (C.children i) | c ∈ C.good i}
    let B := {c ∈ U.biUnion (C.children i) | c ∉ C.good i}
    have goodD (c : V) (hc : c ∈ D) : c ∈ C.good i := (mem_filter.1 hc).2
    have fewD := h.card_children_le hi (D := D) good few fun c hc => mem_biUnion.1 (mem_filter.1 hc).1
    have fewB := h.card_children_le hi (D := B) good few fun c hc => mem_biUnion.1 (mem_filter.1 hc).1
    have split : (fun ω => ∀ v ∈ U, C.value (i + 1) v ω) =
        fun ω => (∀ c ∈ D, ¬C.value i c ω) ∧ ∀ c ∈ B, ¬C.value i c ω := funext fun ω => propext <| by
      rw [forall₂_congr fun v hv => C.nor i v (good v hv) ω]
      simp only [D, B, mem_filter, mem_biUnion]
      exact ⟨fun all => ⟨fun c ⟨⟨v, hv, hc⟩, _⟩ => all v hv c hc, fun c ⟨⟨v, hv, hc⟩, _⟩ => all v hv c hc⟩,
        fun all v hv c hc => byCases (fun yes => all.1 c ⟨⟨v, hv, hc⟩, yes⟩) fun no => all.2 c ⟨⟨v, hv, hc⟩, no⟩⟩
    have expanded := approximated_nor (D := D) fun S sub => ih (by omega) S fun c hc => goodD c (sub hc)
    have kept : (fun ω => ∀ c ∈ B, ¬C.value i c ω) ∈ conjunctions (C.literals P.H) (P.T (i + 1) * P.W) :=
      forall_mem_conjunctions fewB fun c hc =>
        let ⟨v, hv, child⟩ := mem_biUnion.1 (mem_filter.1 hc).1
        .inr ⟨i, hi, v, good v hv, c, child, (mem_filter.1 hc).2, rfl⟩
    rw [split, indicator_and]
    refine (expanded.mul_indicator kept).mono subset_rfl ?_ ?_
    · have := P.few_terms hi fewD
      rw [sum_range_succ] at this
      rw [Parameters.logTerms, pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
    · have := P.errors_add_up hi fewD
      rw [sum_range_succ, Nat.cast_add] at this
      linarith [h.true_tail_le hi goodD fewD, show (0 : ℝ) ≤ 3⁻¹ ^ P.T i by positivity]

end Admissible

end TwoSource.NorCircuit
