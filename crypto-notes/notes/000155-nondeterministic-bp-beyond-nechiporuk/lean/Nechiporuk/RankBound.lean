import Nechiporuk.Statements
import Nechiporuk.Basic.Networks
import Nechiporuk.RankBound.Steps
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Numerical

/-!
# The rank bound (Lemmas 5.4, 5.5 and 9.4)

If few edges read a block, then few monomials span all the products of `r` outputs (`Graph.Acyclic.few_monomials_span`). So
many independent products force many edges to read the block. Every lower bound of the paper is an application of this.

The factors of a product are indexed by a finite type `J`, and the products by a finite type `S`.
-/

noncomputable section

namespace Nechiporuk

open Finset Real Submodule

variable {ι K J S : Type} [Field K] [Fintype J] [Fintype S]

/-- The bound of Lemma 5.2 on the number of monomials, for `h` edges and `r` paths. -/
def monomialBound (h r : ℕ) : ℝ := exp (π * (h + 1) * √(2 * r / 3))

/-- The number of edges that must read a block, if `r` paths are to hold `β` bits. -/
def edgesNeeded (β r : ℝ) : ℝ := 0.27 * β / √r - 1

/-- **(5.3).** -/
theorem edgesNeeded_le {D : ℝ} {h r : ℕ} (D0 : 0 ≤ D) (hD : 1 ≤ r → D ≤ monomialBound h r) :
    edgesNeeded (logb 2 D) r ≤ h := by
  rw [edgesNeeded, sub_le_iff_le_add]
  obtain rfl | hr := r.eq_zero_or_pos
  · simp; positivity
  obtain rfl | D0 := D0.eq_or_lt
  · simp; positivity
  have root : 0 < √r := sqrt_pos.2 (by exact_mod_cast hr)
  have log2 : 0 < log 2 := log_pos one_lt_two
  have constant : 0.27 * (π * √(2 / 3)) ≤ log 2 := by numerical
  have logarithm := (log_le_iff_le_exp D0).2 (hD hr)
  rw [mul_div_right_comm, sqrt_mul (by norm_num)] at logarithm
  rw [div_le_iff₀ root, logb, ← mul_div_assoc, div_le_iff₀ log2]
  linarith [mul_le_mul_of_nonneg_left constant (by positivity : 0 ≤ (h + 1) * √r)]

theorem finrank_le_of_le_span {A : Type} [AddCommGroup A] [Module K A] {V : Submodule K A} {M : Finset A}
    (h : V ≤ span K M) : FiniteDimensional K V ∧ Module.finrank K V ≤ #M :=
  have := FiniteDimensional.span_of_finite K M.finite_toSet
  ⟨finiteDimensional_of_le h, (finrank_mono h).trans (finrank_span_finset_le_card M)⟩

theorem card_le_of_linearIndependent {A : Type} [AddCommGroup A] [Module K A] {v : S → A} {M : Finset A}
    (independent : LinearIndependent K v) (h : ∀ s, v s ∈ span K (M : Set A)) : Fintype.card S ≤ #M := by
  simpa using linearIndependent_le_span' v independent M (Set.range_subset_iff.2 h)

/-! ## Programs with Boolean inputs -/

/-- **(5.2).** As functions of ρ, the products P(ρ, y₁) ⋯ P(ρ, y_r) lie in the span of few monomials. -/
theorem Network.few_monomials_span {R : Type} [CommSemiring R] {G : Network ι} (hG : G.Acyclic) (weight : G.Edge → R)
    (Y : Set ι) (J : Type) [Fintype J] [Nonempty J] :
    ∃ monomials : Finset ((ι → Bool) → R), #monomials ≤ monomialBound (G.reads Y) (Fintype.card J) ∧
      ∀ y : J → ι → Bool, (fun ρ => ∏ j, (G.subgraph (combine Y ρ (y j))).pathSum fun e => weight e) ∈
        span R (monomials : Set ((ι → Bool) → R)) := by
  classical
  let passing (x : ι → Bool) (e : G.Edge) : R := if Consistent x (G.label e) then weight e else 0
  obtain ⟨monomials, few, spans⟩ := hG.few_monomials_span (K := R) {e | Reads Y (G.label e)}
    (fun e ρ => if Reads Y (G.label e) then 0 else passing ρ e) J
  refine ⟨monomials, by rwa [monomialBound, reads_eq_card], fun y => ?_⟩
  convert spans (fun j e => if Reads Y (G.label e) then passing (y j) e else 0) (by simp +contextual) using 1
  funext ρ
  have evaluate (w : G.Edge → (ι → Bool) → R) : G.pathSum w ρ = G.walkSum (w · ρ) G.source G.sink :=
    hG.map_walkSum (Pi.evalRingHom (fun _ => R) ρ) w _ _
  simp only [Finset.prod_apply, evaluate]
  refine prod_congr rfl fun j _ => (walkSum_subgraph hG _ _ _).trans (congrArg (G.walkSum · _ _) (funext fun e => ?_))
  by_cases h : Reads Y (G.label e) <;> simp [consistent_combine, h, passing]

/-- **Lemma 5.4(a).** -/
theorem rank_bound : RankBound := by
  intro K ι _ _ _ P Y r hr
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨monomials, few, spans⟩ := Network.few_monomials_span P.acyclic P.weight Y (Fin r)
  rw [Fintype.card_fin] at few
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Nat.cast_le.2 (finrank_le_of_le_span (span_le.2 (Set.range_subset_iff.2 spans))).2).trans few

/-- Sums of natural numbers do not cancel. So the support of a combination of some functions is the union of those of their
supports that lie within it. -/
theorem exists_support_subset {α : Type} {M : Set (α → ℕ)} {v : α → ℕ} (hv : v ∈ span ℕ M) {a : α} (ha : v a ≠ 0) :
    ∃ m ∈ M, m a ≠ 0 ∧ ∀ b, m b ≠ 0 → v b ≠ 0 := by
  induction hv using span_induction with
  | mem m hm => exact ⟨m, hm, ha, fun _ => id⟩
  | zero => exact (ha rfl).elim
  | add u v _ _ hu hv =>
    obtain h | h : u a ≠ 0 ∨ v a ≠ 0 := by rw [Pi.add_apply] at ha; omega
    · exact (hu h).imp fun m hm => ⟨hm.1, hm.2.1, fun b hb => by simp [hm.2.2 b hb]⟩
    · exact (hv h).imp fun m hm => ⟨hm.1, hm.2.1, fun b hb => by simp [hm.2.2 b hb]⟩
  | smul c v _ hv =>
    exact (hv (right_ne_zero_of_mul ha)).imp fun m hm =>
      ⟨hm.1, hm.2.1, fun b hb => mul_ne_zero (left_ne_zero_of_mul ha) (hm.2.2 b hb)⟩

/-- **Lemma 5.4(b).** Each monomial gives a rectangle. -/
theorem cover_bound : CoverBound := by
  intro ι G Y r hG hr
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨monomials, few, spans⟩ := G.few_monomials_span hG (fun _ => (1 : ℕ)) Y (Fin r)
  rw [Fintype.card_fin] at few
  have accepts (x) : G.Accepts x ↔ (G.subgraph x).pathSum (fun _ => 1) ≠ 0 := by
    rw [G.accepts_iff_pathCount_ne_zero (G.acyclic_subgraph hG x), Graph.pathSum_eq_walkSum,
      ← G.pathCount_eq_walkSum (G.acyclic_subgraph hG x), Nat.cast_id]
  let rows (i : Fin #monomials) := {ρ | (monomials.equivFin.symm i).1 ρ ≠ 0}
  refine ⟨_, few, rows, fun i => {y | ∀ ρ ∈ rows i, ∀ j, G.Accepts (combine Y ρ (y j))},
    fun ρ y => ⟨fun all => ?_, fun ⟨i, hρ, hy⟩ => hy ρ hρ⟩⟩
  obtain ⟨m, hm, here, within⟩ := exists_support_subset (spans y) (a := ρ)
    (prod_ne_zero_iff.2 fun j _ => (accepts _).1 (all j))
  exact ⟨monomials.equivFin ⟨m, hm⟩, by simpa [rows] using here, fun ρ' hρ' j =>
    (accepts _).2 (prod_ne_zero_iff.1 (within ρ' (by simpa [rows] using hρ')) j (mem_univ j))⟩

/-- **Many independent products force many edges to read the block.** -/
theorem ArithmeticProgram.le_reads (P : ArithmeticProgram K ι) (Y : Set ι) {v : S → (ι → Bool) → K}
    (products : ∀ s, v s ∈ span K (Set.range fun (y : J → ι → Bool) ρ => ∏ j, P.value (combine Y ρ (y j))))
    (independent : LinearIndependent K v) : edgesNeeded (logb 2 (Fintype.card S)) (Fintype.card J) ≤ P.reads Y := by
  refine edgesNeeded_le (Nat.cast_nonneg _) fun hr => ?_
  have := Fintype.card_pos_iff.1 hr
  obtain ⟨monomials, few, spans⟩ := Network.few_monomials_span P.acyclic P.weight Y J
  exact (Nat.cast_le.2 <| card_le_of_linearIndependent independent fun s =>
    span_le.2 (Set.range_subset_iff.2 spans) (products s)).trans few

/-- **Lemma 5.5, a criterion for Boolean functions.** Each `s` has a subfunction, given by `ρ s`, and a list of inputs `y s`
that it accepts. The acceptance of the whole list identifies the subfunction, at least up to the order on `S`. Then `card J`
paths hold `log (card S)` bits. -/
theorem ArithmeticProgram.le_reads_of_identifies [PartialOrder S] (P : ArithmeticProgram K ι) {f : BooleanFunction ι}
    (computes : ∀ x, P.value x ≠ 0 ↔ f x) (Y : Set ι) (ρ : S → ι → Bool) (y : S → J → ι → Bool)
    (accepts : ∀ s j, f (combine Y (ρ s) (y s j))) (identifies : ∀ s s', (∀ j, f (combine Y (ρ s) (y s' j))) → s ≤ s') :
    edgesNeeded (logb 2 (Fintype.card S)) (Fintype.card J) ≤ P.reads Y := by
  refine P.le_reads Y (fun s => subset_span ⟨y s, rfl⟩) (Fintype.linearIndependent_iff.2 fun c zero s => ?_)
  -- The matrix of the products is triangular, and has no zero on its diagonal.
  induction s using WellFoundedGT.induction with
  | _ s ih =>
    have row := congrFun zero (ρ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at row
    rw [Fintype.sum_eq_single s fun s' ne => ?_] at row
    · exact (mul_eq_zero.1 row).resolve_right (prod_ne_zero_iff.2 fun j _ => (computes _).2 (accepts s j))
    · refine mul_eq_zero.2 (or_iff_not_imp_right.2 fun h => ih s' (lt_of_le_of_ne ?_ ne.symm))
      exact identifies s s' fun j => (computes _).1 (prod_ne_zero_iff.1 h j (mem_univ j))

/-! ## Algebraic programs -/

namespace AlgebraicProgram

open MvPolynomial

variable (P : AlgebraicProgram K ι) (Y : Set ι) {A : Type} [CommRing A] [Algebra K A]

/-- The same monomials span the products when the variables outside the block take values `z` in any algebra. -/
theorem few_monomials_span (z : ι → A) (J : Type) [Fintype J] [Nonempty J] :
    ∃ monomials : Finset A, #monomials ≤ monomialBound (P.occurrencesIn Y) (Fintype.card J) ∧
      ∀ y : J → ι → K,
        ∏ j, aeval (combine Y z fun i => algebraMap K A (y j i)) P.polynomial ∈ span K (monomials : Set A) := by
  classical
  obtain ⟨monomials, few, spans⟩ := P.acyclic.few_monomials_span (K := K) {e | {i ∈ (P.coefficient e).support | i ∈ Y} ≠ ∅}
    (fun e => algebraMap K A (P.constant e) +
      ∑ i ∈ (P.coefficient e).support with i ∉ Y, algebraMap K A (P.coefficient e i) * z i) J
  refine ⟨monomials, few.trans ?_, fun y => ?_⟩
  · have edges : #{e | {i ∈ (P.coefficient e).support | i ∈ Y} ≠ ∅} ≤ P.occurrencesIn Y := by
      rw [occurrencesIn_eq, card_filter]
      refine sum_le_sum fun e _ => ?_
      split_ifs with h
      exacts [card_pos.2 (nonempty_iff_ne_empty.2 h), Nat.zero_le _]
    have := pi_pos
    unfold monomialBound
    gcongr
  · convert spans (fun j e => ∑ i ∈ (P.coefficient e).support with i ∈ Y, P.coefficient e i * y j i)
      (fun j e he => by rw [not_not.1 fun h => he (mem_filter.2 ⟨mem_univ e, h⟩), sum_empty]) using 1
    refine prod_congr rfl fun j _ => (P.aeval_polynomial _).trans (congrArg _ (funext fun e => ?_))
    simp only [combine_apply, mul_ite, sum_ite, map_sum, map_mul]
    ring

/-- **Many independent products force many occurrences of variables of the block.** -/
theorem le_occurrencesIn (z : ι → A) {v : S → A}
    (products : ∀ s, v s ∈ span K (Set.range fun y : J → ι → K =>
      ∏ j, aeval (combine Y z fun i => algebraMap K A (y j i)) P.polynomial))
    (independent : LinearIndependent K v) :
    edgesNeeded (logb 2 (Fintype.card S)) (Fintype.card J) ≤ P.occurrencesIn Y := by
  refine edgesNeeded_le (Nat.cast_nonneg _) fun hr => ?_
  have := Fintype.card_pos_iff.1 hr
  obtain ⟨monomials, few, spans⟩ := P.few_monomials_span Y z J
  exact (Nat.cast_le.2 <| card_le_of_linearIndependent independent fun s =>
    span_le.2 (Set.range_subset_iff.2 spans) (products s)).trans few

end AlgebraicProgram

/-- **Lemma 9.4.** -/
theorem dimension_bound : DimensionBound := by
  intro K ι _ P Y r hr
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨monomials, few, spans⟩ := P.few_monomials_span Y (MvPolynomial.X (R := K)) (Fin r)
  rw [Fintype.card_fin] at few
  obtain ⟨finite, dimension⟩ := finrank_le_of_le_span (V := productSpace P.polynomial Y r)
    (span_le.2 (Set.range_subset_iff.2 spans))
  exact ⟨finite, sub_le_iff_le_add.1 (edgesNeeded_le (Nat.cast_nonneg _) fun _ => (Nat.cast_le.2 dimension).trans few)⟩

end Nechiporuk
