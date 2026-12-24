import Nechiporuk.Basic.Walks
import Nechiporuk.Definitions.Method

/-!
# Networks and programs: values, sizes and blocks
-/

noncomputable section

namespace Nechiporuk

open Finset

variable {ι α K R : Type} [Field K] [CommSemiring R] {x : ι → Bool}

/-! ## Labels and blocks -/

@[simp] theorem consistent_none : Consistent x none := trivial

@[simp] theorem consistent_some {l : ι × Bool} : Consistent x (some l) ↔ x l.1 = l.2 := Iff.rfl

open Classical in
theorem combine_apply (Y : Set ι) (ρ y : ι → α) (i : ι) : combine Y ρ y i = if i ∈ Y then y i else ρ i := rfl

theorem combine_of_mem {Y : Set ι} {ρ y : ι → α} {i : ι} (h : i ∈ Y) : combine Y ρ y i = y i := ite_eq_left h

theorem combine_of_notMem {Y : Set ι} {ρ y : ι → α} {i : ι} (h : i ∉ Y) : combine Y ρ y i = ρ i := ite_eq_right h

/-- The label is a literal of a variable in the block. -/
def Reads (Y : Set ι) (l : Label ι) : Prop := ∃ i ∈ Y, ∃ b, l = some (i, b)

@[simp] theorem not_reads_none {Y : Set ι} : ¬ Reads Y none := by simp [Reads]

@[simp] theorem reads_some {Y : Set ι} {l : ι × Bool} : Reads Y (some l) ↔ l.1 ∈ Y :=
  ⟨by rintro ⟨i, hi, b, ⟨⟩⟩; exact hi, fun h => ⟨l.1, h, l.2, rfl⟩⟩

open Classical in
theorem consistent_combine (Y : Set ι) (ρ y : ι → Bool) (l : Label ι) :
    Consistent (combine Y ρ y) l ↔ if Reads Y l then Consistent y l else Consistent ρ l := by
  obtain _ | l := l
  · simp
  · by_cases h : l.1 ∈ Y <;> simp [combine_apply, h]

theorem ncard_setOf [Fintype α] (p : α → Prop) [DecidablePred p] : {a | p a}.ncard = #{a | p a} := by
  rw [← Set.ncard_coe_finset, coe_filter_univ]

/-- No label reads two disjoint blocks. -/
theorem sum_ncard_reads_le {E : Type} [Fintype E] [Fintype α] (label : E → Label ι) (Y : α → Set ι)
    (disjoint : ∀ a a', ∀ i ∈ Y a, i ∈ Y a' → a = a') :
    ∑ a, {e | Reads (Y a) (label e)}.ncard ≤ {e | label e ≠ none}.ncard := by
  classical
  simp only [ncard_setOf, card_filter]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  obtain _ | l := label e
  · simp
  · rw [← card_filter]
    exact card_le_one.2 fun a ha a' ha' => disjoint a a' l.1 (by simpa using ha) (by simpa using ha')

namespace Network

variable {G : Network ι}

/-! ## Size -/

theorem size_eq_sum (G : Network ι) : G.size = ∑ e, if (G.label e).isSome then 1 else 0 := by
  classical
  simp only [size, ncard_setOf, card_filter, Option.isSome_iff_ne_none]

open Classical in
theorem reads_eq_card (G : Network ι) (Y : Set ι) : G.reads Y = #{e | Reads Y (G.label e)} :=
  ncard_setOf fun e => Reads Y (G.label e)

theorem sum_reads_le (G : Network ι) [Fintype α] (Y : α → Set ι) (disjoint : ∀ a a', ∀ i ∈ Y a, i ∈ Y a' → a = a') :
    ∑ a, G.reads (Y a) ≤ G.size :=
  sum_ncard_reads_le G.label Y disjoint

/-- A bound that holds for each of several disjoint blocks can be multiplied by their number. -/
theorem card_mul_le_size (G : Network ι) [Fintype α] (Y : α → Set ι) (disjoint : ∀ a a', ∀ i ∈ Y a, i ∈ Y a' → a = a')
    {h : ℝ} (each : ∀ a, h ≤ G.reads (Y a)) : Fintype.card α * h ≤ G.size :=
  calc (Fintype.card α : ℝ) * h = ∑ _a : α, h := by simp
    _ ≤ ∑ a, (G.reads (Y a) : ℝ) := sum_le_sum fun a _ => each a
    _ ≤ G.size := by exact_mod_cast G.sum_reads_le Y disjoint

/-! ## Accepting paths -/

theorem acyclic_subgraph (hG : G.Acyclic) (x : ι → Bool) : (G.subgraph x).Acyclic :=
  have ⟨rank, h⟩ := hG.exists_rank
  Graph.acyclic_of_rank (G := G.subgraph x) rank fun e => h e.1

theorem accepts_iff_reachable : G.Accepts x ↔
    Relation.ReflTransGen (fun a b => ∃ e, Consistent x (G.label e) ∧ G.tail e = a ∧ G.head e = b) G.source G.sink := by
  refine Graph.nonempty_walk_iff.trans (iff_of_eq (congrArg (Relation.ReflTransGen · G.source G.sink) ?_))
  ext a b
  exact ⟨fun ⟨e, h⟩ => ⟨e.1, e.2, h⟩, fun ⟨e, consistent, h⟩ => ⟨⟨e, consistent⟩, h⟩⟩

theorem accepts_iff_pathCount_ne_zero (h : (G.subgraph x).Acyclic) : G.Accepts x ↔ G.pathCount x ≠ 0 :=
  (Nat.card_ne_zero.trans (and_iff_left (h.finite_walks _ _))).symm

theorem pathCount_eq_walkSum (h : (G.subgraph x).Acyclic) :
    (G.pathCount x : R) = (G.subgraph x).walkSum (fun _ => 1) G.source G.sink :=
  (h.walkSum_one _ _).symm

open Classical in
theorem sum_subgraph (F : G.Edge → R) :
    ∑ e : (G.subgraph x).Edge, F e.1 = ∑ e, if Consistent x (G.label e) then F e else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) F).symm

open Classical in
/-- To find the sums over the consistent walks, it is enough to solve the recurrence. -/
theorem walkSum_subgraph_unique [DecidableEq G.Node] (h : (G.subgraph x).Acyclic) (w : G.Edge → R) {t : G.Node}
    (F : G.Node → R)
    (hF : ∀ u, F u = (if u = t then 1 else 0) +
      ∑ e, if G.tail e = u then (if Consistent x (G.label e) then w e else 0) * F (G.head e) else 0) (u : G.Node) :
    (G.subgraph x).walkSum (fun e => w e) u t = F u := by
  refine h.walkSum_unique F (fun u => (hF u).trans (congrArg _ ?_)) u
  refine (sum_congr rfl fun e _ => ?_).trans (sum_subgraph fun e => if G.tail e = u then w e * F (G.head e) else 0).symm
  split_ifs <;> simp

open Classical in
/-- An edge that is not consistent may as well have weight zero. -/
theorem walkSum_subgraph (hG : G.Acyclic) (w : G.Edge → R) (u t : G.Node) :
    (G.subgraph x).walkSum (fun e => w e) u t = G.walkSum (fun e => if Consistent x (G.label e) then w e else 0) u t :=
  walkSum_subgraph_unique (acyclic_subgraph hG x) w (G.walkSum _ · t) (fun u => hG.walkSum_eq _ u t) u

/-- A branching program as an arithmetic program, with all weights equal to 1. -/
abbrev toArithmetic (G : Network ι) (hG : G.Acyclic) (K : Type) [Field K] : ArithmeticProgram K ι := ⟨G, hG, fun _ => 1⟩

theorem value_toArithmetic (hG : G.Acyclic) (x : ι → Bool) : (G.toArithmetic hG K).value x = G.pathCount x :=
  (pathCount_eq_walkSum (acyclic_subgraph hG x)).symm

/-- Over ℚ it is the nondeterministic program. -/
theorem value_rat_ne_zero (hG : G.Acyclic) (x : ι → Bool) : (G.toArithmetic hG ℚ).value x ≠ 0 ↔ G.Accepts x := by
  rw [value_toArithmetic, accepts_iff_pathCount_ne_zero (acyclic_subgraph hG x), Nat.cast_ne_zero]

/-- Over F₂ it is the parity program. -/
theorem value_two_ne_zero (hG : G.Acyclic) (x : ι → Bool) :
    (G.toArithmetic hG (ZMod 2)).value x ≠ 0 ↔ Odd (G.pathCount x) := by
  rw [value_toArithmetic, ZMod.natCast_ne_zero_iff_odd]

end Network

open Classical in
theorem ArithmeticProgram.value_eq_pathSum (P : ArithmeticProgram K ι) (x : ι → Bool) :
    P.value x = P.pathSum fun e => if Consistent x (P.label e) then P.weight e else 0 :=
  Network.walkSum_subgraph P.acyclic _ _ _

/-! ## Algebraic programs -/

namespace AlgebraicProgram

open MvPolynomial

variable (P : AlgebraicProgram K ι)

theorem aeval_polynomial {A : Type} [CommSemiring A] [Algebra K A] (z : ι → A) :
    aeval z P.polynomial = P.pathSum fun e =>
      algebraMap K A (P.constant e) + ∑ i ∈ (P.coefficient e).support, algebraMap K A (P.coefficient e i) * z i := by
  refine (P.acyclic.map_walkSum (aeval (R := K) z).toRingHom _ _ _).trans ?_
  simp [label, sumSMulX, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def, Graph.pathSum_eq_walkSum]

open Classical in
theorem occurrencesIn_eq (Y : Set ι) : P.occurrencesIn Y = ∑ e, #{i ∈ (P.coefficient e).support | i ∈ Y} := by
  refine sum_congr rfl fun e _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  simp [and_comm]

open Classical in
/-- If no variable lies in more than `c` blocks, then no occurrence is counted more than `c` times. -/
theorem sum_occurrencesIn_le [Fintype α] (Y : α → Set ι) {c : ℕ} (overlap : ∀ i, #{a | i ∈ Y a} ≤ c) :
    ∑ a, P.occurrencesIn (Y a) ≤ c * P.occurrences := by
  simp only [occurrencesIn_eq, occurrences, card_filter, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [sum_comm]
  exact (sum_le_sum fun i _ => (card_filter _ _).symm.trans_le (overlap i)).trans (by simp [mul_comm])

/-- A bound that holds for each of several disjoint blocks can be multiplied by their number. -/
theorem card_mul_le_occurrences [Fintype α] (Y : α → Set ι) (disjoint : ∀ a a', ∀ i ∈ Y a, i ∈ Y a' → a = a') {h : ℝ}
    (each : ∀ a, h ≤ P.occurrencesIn (Y a)) : Fintype.card α * h ≤ P.occurrences := by
  have total := P.sum_occurrencesIn_le Y (c := 1) fun i =>
    card_le_one.2 fun a ha a' ha' => disjoint a a' i (by simpa using ha) (by simpa using ha')
  rw [one_mul] at total
  calc (Fintype.card α : ℝ) * h = ∑ _a : α, h := by simp
    _ ≤ ∑ a, (P.occurrencesIn (Y a) : ℝ) := sum_le_sum fun a _ => each a
    _ ≤ P.occurrences := by exact_mod_cast total

end AlgebraicProgram

end Nechiporuk
