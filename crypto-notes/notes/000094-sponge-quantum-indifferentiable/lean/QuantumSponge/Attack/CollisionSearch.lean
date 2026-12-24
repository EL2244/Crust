import Shared.Quantum.Algorithms.Grover
import Shared.Quantum.Algorithms.Classical
import Shared.Cryptography.Ideal.Simulation

/-! # The collision search of Brassard, Høyer and Tapp

It finds a collision in any function from 4m³ points to m³ values, with O(m) evaluations. Arrange the points in rows of length
2m, evaluate a random row, and let Grover's algorithm search for another point with one of these values. Nothing is assumed
about the function: at most m³ points collide with no other, so half of the rows have m partners to be found. -/

noncomputable section
namespace QuantumSponge.Attack
open Finset Shared.Quantum Cryptography Classical
variable {K U Y ι Row : Type}

/-- No other point has the value of `u`. -/
def Lonely (h : U → Y) (u : U) : Prop := ∀ x, h u = h x → u = x

/-- `x` collides with a point of the row. -/
def Partner (h : U → Y) (row : ι → U) (x : U) : Prop := ∃ i, row i ≠ x ∧ h (row i) = h x

/-- A row has at least as many partners as it has points that are not lonely. -/
theorem card_le_lonely_add_partners [Fintype ι] [Fintype U] (h : U → Y) {row : ι → U} (inj : row.Injective) :
    Fintype.card ι ≤ #{i | Lonely h (row i)} + #{x | Partner h row x} := by
  have choice (i : ι) : ∃ x, h (row i) = h x ∧ (¬Lonely h (row i) → Partner h row x) ∧ (Partner h row (row i) → x = row i) := by
    by_cases own : Partner h row (row i) ∨ Lonely h (row i)
    · exact ⟨row i, rfl, own.resolve_right, fun _ => rfl⟩
    · obtain ⟨x, same, ne⟩ : ∃ x, h (row i) = h x ∧ row i ≠ x := by simpa [Lonely] using (not_or.1 own).2
      exact ⟨x, same, fun _ => ⟨i, ne, same⟩, fun p => (own (.inl p)).elim⟩
  choose f same partner own using choice
  rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) fun i => Lonely h (row i)]
  refine Nat.add_le_add_left (card_le_card_of_injOn f (fun i hi => ?_) fun i _ j _ e => ?_) _
  · simpa using partner i (by simpa using hi)
  · by_contra ne
    have both : h (row i) = h (row j) := by rw [same i, e, same j]
    exact ne (inj (by rw [← own i ⟨j, inj.ne (Ne.symm ne), both.symm⟩, e, own j ⟨i, inj.ne ne, both⟩]))

theorem many_rows_have_partners [Fintype Row] [Fintype ι] [Fintype Y] {m : ℕ} (hm : 0 < m) (h : Row × ι → Y)
    (rows : Fintype.card Row = 2 * m ^ 2) (length : Fintype.card ι = 2 * m) (few : Fintype.card Y ≤ m ^ 3) :
    m ^ 2 ≤ #{a | m ≤ #{x | Partner h (Prod.mk a) x}} := by
  have lonely : ∑ a, #{i | Lonely h (a, i)} ≤ m ^ 3 := calc
    _ = #{u | Lonely h u} := by simp only [card_filter, Fintype.sum_prod_type]
    _ ≤ #(univ : Finset Y) := card_le_card_of_injOn h (fun _ _ => by simp) fun u hu x _ => (mem_filter.1 hu).2 x
    _ ≤ _ := few
  have each (a : Row) : m ≤ #{i | Lonely h (a, i)} + m * if m ≤ #{x | Partner h (Prod.mk a) x} then 1 else 0 := by
    have := card_le_lonely_add_partners h (Prod.mk_right_injective a)
    split_ifs <;> omega
  have total := sum_le_sum fun a (_ : a ∈ univ) => each a
  rw [sum_const, card_univ, rows, sum_add_distrib, ← mul_sum, ← card_filter, smul_eq_mul] at total
  exact Nat.le_of_mul_le_mul_left (by linarith) hm

variable {X A α β : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A] [AddCommGroup A]

/-- A quantum algorithm can go on classically from its output. -/
theorem then_classically {P : K → X → A} {p : K → Law α} {q n : ℕ} (h : HasQueryAlgorithm (fun k => standardOracle (P k)) p q)
    {f : α → (X → A) → β} (hf : ∀ a, HasQueries (f a) n) :
    HasQueryAlgorithm (fun k => standardOracle (P k)) (fun k => (p k).map (f · (P k))) (q + n) := by
  choose T short computes using hf
  refine (h.bind (fun _ => isUnitary_standardOracle _) fun a => .of_queryAlg P (short a)).congr fun k => ?_
  simp only [computes, Law.bind_pure_comp]

/-- The search, for a function `h` that takes `ℓ` queries to an oracle. -/
theorem exists_collision_search [Fintype U] [Fintype Y] (P : K → X → A) {h : (X → A) → U → Y} {ℓ m : ℕ} (hm : 0 < m)
    (cheap : ∀ u, HasQueries (h · u) ℓ) (few : Fintype.card Y ≤ m ^ 3) (many : 4 * m ^ 3 ≤ Fintype.card U) :
    ∃ p : K → Law (U × U), HasQueryAlgorithm (fun k => standardOracle (P k)) p (7 * m * ℓ) ∧
      ∀ k, 1 / 8 ≤ (p k).pr fun o => o.1 ≠ o.2 ∧ h (P k) o.1 = h (P k) o.2 := by
  have : Nonempty (Fin (2 * m ^ 2)) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by positivity⟩⟩
  have size : Fintype.card (Fin (2 * m ^ 2) × Fin (2 * m)) = 4 * m ^ 3 := by simp only [Fintype.card_prod, Fintype.card_fin]; ring
  obtain ⟨point⟩ := Function.Embedding.nonempty_of_card_le (size.trans_le many)
  obtain ⟨grover, steps, finds⟩ := grover_search_unknown (Fin (2 * m ^ 2) × Fin (2 * m)) (m := 2 * m) (by positivity)
  have unitary (k) := isUnitary_standardOracle (P k)
  -- Given the values of row `a`, search for a partner `x`, and then look up the point with which it collides.
  let marked (a : Fin (2 * m ^ 2)) (values : Fin (2 * m) → Y) (O : X → A) (x) : Bool := ∃ i, (a, i) ≠ x ∧ values i = h O (point x)
  have check (a values) : QueryImplements (fun k => standardOracle (P k)) (fun k => phaseOracle (marked a values (P k))) (2 * ℓ) := by
    have classical (x) : HasQueries (marked a values · x) ℓ := (cheap (point x)).map fun y => decide (∃ i, (a, i) ≠ x ∧ values i = y)
    choose T short computes using classical
    simpa only [computes] using QueryImplements.phaseOracle_run P short
  have search (a values) := then_classically
    (((grover.hasQueryAlgorithm fun k => isUnitary_phaseOracle (marked a values (P k))).mono steps).substitute (check a values))
    fun x => (cheap (point x)).map fun y => (point (a, epsilon fun i => (a, i) ≠ x ∧ values i = y), point x)
  have row := then_classically (HasQueryAlgorithm.const (O := fun k => standardOracle (P k)) (q := 0) (unif (Fin (2 * m ^ 2))))
    fun a => (HasQueries.pi fun i => cheap (point (a, i))).map (Prod.mk a)
  refine ⟨_, (row.bind unitary fun r => search r.1 r.2).mono ?_, fun k => ?_⟩
  · rw [Fintype.card_fin]; linarith [Nat.le_mul_of_pos_left ℓ hm]
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have half : (m : ℝ) ^ 2 ≤ #{a | m ≤ #{x | Partner (fun x => h (P k) (point x)) (Prod.mk a) x}} := by
    exact_mod_cast many_rows_have_partners hm (fun x => h (P k) (point x)) (Fintype.card_fin _) (Fintype.card_fin _) few
  calc (1 / 8 : ℝ)
    _ ≤ 1 / 4 * (unif (Fin (2 * m ^ 2))).pr fun a => m ≤ #{x | Partner (fun x => h (P k) (point x)) (Prod.mk a) x} := by
      rw [pr_unif, Fintype.card_fin, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      push_cast; linarith
    _ ≤ _ := ?_
  rw [Law.pr_eq, ← Law.ex_const_mul, Law.pr_bind, Law.ex_map]
  refine Law.ex_mono _ fun a => ?_
  split_ifs with rich
  · rw [mul_one]
    refine (finds (marked a (fun i => h (P k) (point (a, i))) (P k)) ?_).trans ?_
    · have same (x) : marked a (fun i => h (P k) (point (a, i))) (P k) x = true ↔ Partner (fun x => h (P k) (point x)) (Prod.mk a) x := by
        simp only [marked, Partner, decide_eq_true_eq]
      rw [Law.pr_congr _ same, pr_unif, size, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      push_cast
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.2 rich) (sq_nonneg (m : ℝ))]
    · rw [← grover.pr_law (isUnitary_phaseOracle _), Law.pr_map]
      exact Law.pr_mono _ fun x hx => (epsilon_spec (of_decide_eq_true hx)).imp_left point.injective.ne
  · rw [mul_zero]; exact Law.pr_nonneg _ _

end QuantumSponge.Attack
