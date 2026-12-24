import ConcreteGap.Extraction.Code.Exposure

/-!
# Checking a small code

The check finds by elimination that the leading terms are independent, apart from a few given *relations* among the wires
of the top degree. Each relation has a free wire of its own, so every change that escapes the top degree is a sum of
relations. For each such sum the check counts the bits that it exposes, and it adds up the resulting bounds.
-/

noncomputable section
namespace ConcreteGap.BaseCode
open Complexity Finset Code Sliced

/-- A relation is given by the index of its free wire and the indices of all its wires. -/
abbrev Relation : Type := ℕ × List ℕ

/-- The change that flips the wires of a relation. -/
def Relation.change (g : Relation) (i : ℕ) : F2 := if i ∈ g.2 then 1 else 0

variable (K : BaseCode) (D : ℕ)

/-- The check that the code is good, with the top degree `D` and the given relations. -/
def Passes (relations : List Relation) (Υ : ℚ) : Prop :=
  (∀ w ∈ K.wires, w.level ≤ D) ∧
  (∀ d ∈ List.range (D + 1),
    (K.levelBasis (relations.map Prod.fst) d).length = (K.fixedWires (relations.map Prod.fst) d).length) ∧
  (∀ g ∈ relations, g.1 ∈ (K.topWires D).map Wire.index ∧ relations.filter (g.1 ∈ ·.2) = [g] ∧
    (K.topWires D).foldr (fun w v => (if w.index ∈ g.2 then K.leadVector D w else 0) ^^^ v) 0 = 0) ∧
  0 ≤ Υ ∧ (total relations.length (K.weights D (relations.map Prod.fst) (relations.map Relation.change) (List.range D)) : ℚ) ≤
    2 ^ ((List.range D).map fun d => (K.probes D d).length).sum * (1 + 69 * Υ / 100)

instance (relations : List Relation) (Υ : ℚ) : Decidable (K.Passes D relations Υ) := by unfold Passes; infer_instance

theorem exists_subsetSum (c : Relation → F2) (l : List Relation) :
    ∃ u < 2 ^ l.length, ∀ i, (l.map fun g => c g * g.change i).sum = subsetSum (l.map Relation.change) u i := by
  induction l with
  | nil => exact ⟨0, Nat.one_pos, fun _ => rfl⟩
  | cons g l ih =>
    obtain ⟨u, lt, sum⟩ := ih
    rw [List.length_cons]
    rcases F2.eq_zero_or_one (c g) with h | h
    · exact ⟨u, by omega, fun i => by simp [Sliced.subsetSum, lt, h, sum]⟩
    · exact ⟨u + 2 ^ l.length, by omega, fun i => by simp [Sliced.subsetSum, h, sum, Nat.not_lt.2 (Nat.le_add_left _ u)]⟩

variable {K D} {relations : List Relation} {Υ : ℚ}

theorem Passes.independent (passes : K.Passes D relations Υ) (d : ℕ) : Independent (isLinear_leadingPart K.r d).kernel K.lead
    {w ∈ K.wires.toFinset | w.level = d ∧ w.index ∉ relations.map Prod.fst} := by
  rcases lt_or_ge D d with high | low
  · exact independent_iff.2 fun c _ w mem =>
      absurd (passes.1 w (List.mem_toFinset.1 (mem_filter.1 mem).1)) (by have := (mem_filter.1 mem).2.1; omega)
  obtain ⟨R, subset, size, independent⟩ :=
    (isLinear_leadingPart K.r d).exists_independent K.lead (K.fixedWires (relations.map Prod.fst) d)
  rw [← leadVector_eq, ← levelBasis, passes.2.1 d (List.mem_range.2 (by omega))] at size
  convert independent
  rw [eq_of_subset_of_card_le subset (size ▸ List.toFinset_card_le _)]
  ext w
  simp only [mem_filter, List.mem_toFinset, fixedWires, List.mem_filter, decide_eq_true_eq]

/-- In the top degree, a collision is the sum of the relations whose free wires it flips. -/
theorem Passes.sum_of_relations (passes : K.Passes D relations Υ) {x e : K.Block} (collides : K.word (x + e) = K.word x) :
    ∀ i ∈ (K.topWires D).map Wire.index, pad e i = (relations.map fun g => pad e g.1 * g.change i).sum := by
  have linear := isLinear_leadingPart K.r D
  have each (g) (mem : g ∈ relations) : ∑ w ∈ K.wires.toFinset with w.level = D, g.change w.index • K.lead w ∈ linear.kernel := by
    have nodup : (K.topWires D).Nodup := (List.Nodup.of_map _ (K.map_index_wires ▸ List.nodup_range)).filter _
    rw [show {w ∈ K.wires.toFinset | w.level = D} = (K.topWires D).toFinset by ext; simp [topWires], List.sum_toFinset _ nodup]
    refine Eq.trans ?_ (passes.2.2.1 g mem).2.2
    clear nodup
    induction K.topWires D with
    | nil => exact linear.zero
    | cons w l ih =>
      rw [List.foldr_cons, ← ih]
      refine (linear _ _).trans (congrArg (· ^^^ _) ?_)
      by_cases h : w.index ∈ g.2 <;> simp [Relation.change, h, leadVector_eq, linear.zero]
  have all (l : List Relation) (subset : ∀ g ∈ l, g ∈ relations) :
      ∑ w ∈ K.wires.toFinset with w.level = D, (l.map fun g => pad e g.1 * g.change w.index).sum • K.lead w ∈ linear.kernel := by
    induction l with
    | nil => simp
    | cons g l ih =>
      simp only [List.map_cons, List.sum_cons, add_smul, mul_smul, sum_add_distrib, ← smul_sum]
      exact add_mem (Submodule.smul_mem _ _ (each g (subset g List.mem_cons_self))) (ih fun g mem => subset g (.tail _ mem))
  have escapes : ∑ w ∈ K.wires.toFinset with w.level = D, pad e w.index • K.lead w ∈ linear.kernel := below_le_kernel _ _ <| by
    simpa only [collides, sub_self, zero_sub, neg_mem_iff] using
      first_difference (d := D) (δ := e) x fun w mem high => absurd (passes.1 w (List.mem_toFinset.1 mem)) (by omega)
  have onFree : ∀ i ∈ relations.map Prod.fst, pad e i - (relations.map fun g => pad e g.1 * g.change i).sum = 0 :=
    List.forall_mem_map.2 fun g mem => by
      have filtered (l : List Relation) :
          (l.map fun g' => pad e g'.1 * g'.change g.1).sum = ((l.filter (g.1 ∈ ·.2)).map (pad e ·.1)).sum := by
        induction l with
        | nil => rfl
        | cons g' l ih => rw [List.map_cons, List.sum_cons, ih]; by_cases h : g.1 ∈ g'.2 <;> simp [Relation.change, h]
      simp [filtered, (passes.2.2.1 g mem).2.1]
  have difference := sub_mem escapes (all relations fun _ => id)
  simp only [← sum_sub_distrib, ← sub_smul] at difference
  rw [sum_level_eq onFree] at difference
  refine List.forall_mem_map.2 fun w mem => sub_eq_zero.1 ?_
  by_cases h : w.index ∈ relations.map Prod.fst
  · exact onFree _ h
  · obtain ⟨mem, level⟩ := List.mem_filter.1 mem
    exact independent_iff.1 (passes.independent D) _ difference w
      (mem_filter.2 ⟨List.mem_toFinset.2 mem, of_decide_eq_true level, h⟩)

/-- **A code that passes the check is good.** -/
theorem isGood_of_passes {e : ℕ} (relations : List Relation) (h : e ≤ K.r ∧ K.Passes (K.r - e) relations Υ) : K.IsGood e Υ := by
  obtain ⟨le, passes⟩ := h
  refine ⟨word_sub_mem fun w mem => by have := passes.1 w mem; omega, ?_⟩
  generalize K.r - e = D at passes
  have graded : K.Graded (relations.map Prod.fst) := fun d =>
    independent_iff.2 fun c relation => independent_iff.1 (passes.independent d) c (below_le_kernel _ _ relation)
  choose laneOf lt sum using fun c : K.Block × K.Block => exists_subsetSum (pad c.2 ·.1) relations
  obtain ⟨nonneg, small⟩ := passes.2.2.2
  -- The collisions that belong to one lane are bounded by its weight.
  have count : #{c : K.Block × K.Block | K.word (c.1 + c.2) = K.word c.1} *
      2 ^ ((List.range D).map fun d => (K.probes D d).length).sum ≤
        total relations.length (K.weights D (relations.map Prod.fst) (relations.map Relation.change) (List.range D)) *
          2 ^ K.blockLength := by
    rw [card_eq_sum_card_fiberwise (f := laneOf) (t := range (2 ^ relations.length)) fun c _ => mem_range.2 (lt c), total_eq,
      sum_mul, sum_mul]
    refine sum_le_sum fun u mem => ?_
    obtain ⟨R, subset, size, exposes⟩ := K.exists_exposed D (relations.map Prod.fst) (relations.map Relation.change)
      (subsetSum (relations.map Relation.change) u)
    rw [← K.lane_weights D (relations.map Prod.fst) (relations.map Relation.change) (u := u) (by simpa using mem), ← size,
      mul_left_comm]
    have top {c} (hc : c ∈ {c ∈ ({c | K.word (c.1 + c.2) = K.word c.1} : Finset (K.Block × K.Block)) | laneOf c = u}) :
        ∀ i ∈ (K.topWires D).map Wire.index, pad c.2 i = subsetSum (relations.map Relation.change) u i := fun i hi => by
      rw [mem_filter, mem_filter] at hc
      rw [passes.sum_of_relations hc.1.2 i hi, sum, hc.2]
    refine Nat.mul_le_mul_left _ (graded.card_collisions_le subset
      (fun c hc => ⟨(mem_filter.1 (mem_filter.1 hc).1).2, exposes _ (top hc)⟩) fun c hc c' hc' => ?_)
    exact List.forall_mem_map.2 fun g hg => (top hc _ (passes.2.2.1 g hg).1).trans (top hc' _ (passes.2.2.1 g hg).1).symm
  rw [ex_multiplicity]
  generalize total _ _ = weight at count small
  generalize ((List.range D).map fun d => (K.probes D d).length).sum = probes at count small
  generalize #{c : K.Block × K.Block | K.word (c.1 + c.2) = K.word c.1} = pairs at count
  calc (pairs / 2 ^ K.blockLength : ℝ) ≤ weight / 2 ^ probes := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast count
    _ ≤ 1 + 69 * Υ / 100 := by
        rw [div_le_iff₀' (by positivity)]
        exact_mod_cast small
    _ ≤ 2 ^ (Υ : ℝ) := by
        have log : 69 / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [Real.rpow_def_of_pos two_pos]
        linarith [Real.add_one_le_exp (Real.log 2 * Υ),
          mul_le_mul_of_nonneg_right log (show (0 : ℝ) ≤ Υ by exact_mod_cast nonneg)]

end ConcreteGap.BaseCode
