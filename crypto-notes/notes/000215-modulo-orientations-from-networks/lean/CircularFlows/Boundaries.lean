import CircularFlows.Zonotopes
import CircularFlows.Trees.Incidence

/-! # Boundaries prescribed modulo 1 (Theorem 3.1)

If the lengths of the intervals satisfy the partition inequalities, then some random spanning tree uses each edge with a
probability that hardly exceeds its length, and the electrical argument applies. -/

namespace CircularFlows
open CircularFlows Finset

theorem modEq_one_iff {x y : ℝ} : x ≡ y [PMOD 1] ↔ ∃ z : ℤ, x = y + z := by
  rw [AddCommGroup.modEq_comm, AddCommGroup.modEq_iff_eq_add_zsmul]
  simp

theorem modEq_zero_iff {x : ℝ} : x ≡ 0 [PMOD 1] ↔ ∃ z : ℤ, x = z := by simp [modEq_one_iff]

/-- If two vectors with the same sum are congruent in all entries but one, they are congruent in that one too. -/
theorem modEq_of_sum_eq {V : Type} [Fintype V] {x y : V → ℝ} (sum : ∑ v, x v = ∑ v, y v) (v₀ : V)
    (h : ∀ v ≠ v₀, x v ≡ y v [PMOD 1]) (v : V) : x v ≡ y v [PMOD 1] := by
  classical
  obtain rfl | ne := eq_or_ne v v₀
  · have rest : ∑ u ∈ univ.erase v, x u ≡ ∑ u ∈ univ.erase v, y u [PMOD 1] := by
      simp only [AddCommGroup.modEq_iff_eq_mod_zmultiples, QuotientAddGroup.mk_sum] at h ⊢
      exact sum_congr rfl fun u hu => h u (ne_of_mem_erase hu)
    refine rest.add_right_cancel ?_
    simp only [add_sum_erase _ _ (mem_univ v), sum, AddCommGroup.modEq_refl]
  · exact h v ne

/-! ## The partition inequalities suffice -/

/-- Pack `j` bases that use each vector at most `⌈j * s i⌉` times, and apply the electrical argument to their average. -/
theorem RankInequalities.attainsAll {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : ι → κ → ℤ} {s : ι → ℝ} (h : RankInequalities b s) (nonneg : ∀ i, 0 ≤ s i) : AttainsAll b s := by
  refine .of_forall_add fun ε hε => ?_
  obtain ⟨j, large⟩ := exists_nat_gt (1 / ε)
  have pos : (0 : ℝ) < j := lt_trans (by positivity) large
  obtain ⟨T, basis, few⟩ := h.exists_bases j (fun i => ⌈j * s i⌉₊) fun i => Nat.le_ceil _
  refine (attainsAll_of_mem_basePolytope (average_mem_basePolytope (by exact_mod_cast pos) basis)).mono fun i => ?_
  have : (#{t | i ∈ T t} : ℝ) ≤ ⌈j * s i⌉₊ := by exact_mod_cast few i
  rw [div_le_iff₀ pos]
  linarith [Nat.ceil_lt_add_one (mul_nonneg pos.le (nonneg i)), (div_lt_iff₀ hε).1 large]

namespace Multigraph
variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {s : E → ℝ}

/-- **(a) implies (b).** -/
theorem PartitionInequalities.exists_boundary [Nonempty V] (h : G.PartitionInequalities s) (nonneg : ∀ e, 0 ≤ s e)
    (a : E → ℝ) (y : V → ℝ) (sum : ∑ v, y v = 0) :
    ∃ h : E → ℝ, (∀ e, a e ≤ h e ∧ h e ≤ a e + s e) ∧ ∀ v, G.boundary h v ≡ y v [PMOD 1] := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  -- Center the intervals at zero, and ground the vertex `v₀`.
  let middle (e : E) := a e + s e / 2
  obtain ⟨g, small, n, -, congruent⟩ := (h.rankInequalities v₀ nonneg).attainsAll nonneg fun u => y u - G.boundary middle u
  refine ⟨fun e => middle e + g e, fun e => ?_, modEq_of_sum_eq (by simp [sum]) v₀ fun u ne => modEq_one_iff.2 ⟨n ⟨u, ne⟩, ?_⟩⟩
  · obtain ⟨lower, upper⟩ := abs_le.1 (small e)
    simp only [middle]
    constructor <;> linarith
  · have : G.boundary g u = y u - G.boundary middle u + n ⟨u, ne⟩ :=
      (G.sum_smul_incidence v₀ g ⟨u, ne⟩).symm.trans (congrFun congruent ⟨u, ne⟩)
    simp only [boundary_add, this]
    ring

/-! ## They are necessary -/

/-- A vector of sum zero can have any totals on all parts but one. -/
private theorem exists_totals {k : ℕ} {P : V → Fin k} (onto : P.Surjective) (t : Fin k → ℝ) (last : Fin k) :
    ∃ y : V → ℝ, ∑ v, y v = 0 ∧ ∀ i ≠ last, ∑ v with P v = i, y v = t i := by
  classical
  choose rep hrep using onto
  refine ⟨fun v => ∑ i, if rep i = v then t i - if i = last then ∑ j, t j else 0 else 0, ?_, fun i ne => ?_⟩ <;>
    rw [sum_comm] <;> simp only [sum_ite_eq]
  · simp [sum_sub_distrib]
  · simp [hrep, ne]

/-- **(b) implies (a)**, for intervals centered at zero. Ask all parts but one to send out a little more than their cuts can
carry. Each of them must then fall short by a whole unit. -/
theorem partitionInequalities_of_attained (attained : ∀ y : V → ℝ, ∑ v, y v = 0 →
    ∃ g : E → ℝ, (∀ e, |g e| ≤ s e / 2) ∧ ∀ v, G.boundary g v ≡ y v [PMOD 1]) : G.PartitionInequalities s := by
  rw [partitionInequalities_iff]
  rintro (_ | k) P onto
  · have : IsEmpty E := ⟨fun e => (P (G.tail e)).elim0⟩
    simp [eq_empty_of_isEmpty (G.crossing P)]
  let σ (i : Fin (k + 1)) := ∑ e ∈ G.cut {v | P v = i}, s e / 2
  have total : ∑ i, σ i = ∑ e ∈ G.crossing P, s e := by rw [G.sum_cut_parts, ← sum_div]; ring
  have bound (ε : ℝ) (pos : 0 < ε) : k * (1 - ε) ≤ ∑ i, σ i := by
    obtain ⟨y, sum, totals⟩ := exists_totals onto (fun i => σ i + ε) 0
    obtain ⟨g, small, congruent⟩ := attained y sum
    choose z hz using fun v => modEq_one_iff.1 (congruent v)
    have carried (i) : ∑ v with P v = i, G.boundary g v ≤ σ i := G.sum_boundary_le small _
    have short (i) (ne : i ≠ 0) : ∑ v with P v = i, G.boundary g v + (1 - ε) ≤ σ i := by
      have carried := carried i
      simp only [hz, sum_add_distrib, totals i ne, ← Int.cast_sum] at carried ⊢
      generalize ∑ v with P v = i, z v = n at carried ⊢
      have : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
      have : (n + 1 : ℝ) ≤ 0 := by exact_mod_cast this
      linarith
    have balance : ∑ i, ∑ v with P v = i, G.boundary g v = 0 := by rw [sum_fiberwise, sum_boundary_univ]
    have others := sum_le_sum (s := univ) fun (i : Fin k) _ => short i.succ i.succ_ne_zero
    rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul] at others
    rw [Fin.sum_univ_succ] at balance ⊢
    linarith [carried 0]
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have small : k * (ε / (k + 1)) ≤ ε := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  push_cast
  linarith [bound (ε / (k + 1)) (by positivity)]

end Multigraph

/-- **Theorem 3.1.** -/
theorem boundaries_modulo_one : BoundariesModuloOne := by
  intro V E _ _ _ G a s nonneg
  refine ⟨fun h => h.exists_boundary nonneg a, fun attained => Multigraph.partitionInequalities_of_attained fun y sum => ?_⟩
  obtain ⟨h, within, congruent⟩ :=
    attained (fun v => y v + G.boundary (fun e => a e + s e / 2) v) (by simp [sum_add_distrib, sum])
  refine ⟨fun e => h e - (a e + s e / 2), fun e => ?_, fun v => ?_⟩
  · exact abs_le.2 ⟨by linarith [(within e).1], by linarith [(within e).2]⟩
  · rw [G.boundary_sub]
    exact AddCommGroup.sub_modEq_iff_modEq_add.2 (congruent v)

end CircularFlows
