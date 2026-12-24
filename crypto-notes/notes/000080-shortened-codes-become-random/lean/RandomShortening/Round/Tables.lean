import Shared.Probability.Concentration.Hoeffding
import RandomShortening.Runs
import RandomShortening.Round.Few

/-!
# What short lists make cheap

A row on the list costs only `D` bits, whatever the dimension. So there are few maps between two lists, and the observer
can afford a table of rows that is long enough to estimate, all at once, the means of very many tests.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {p : Params F} {K ω : ℕ} {ν : Law (Fin K → F)}
variable {Ω : Finset (Fin K → F)} {Ω' : Finset (Fin ω → F)}

theorem HasList.misses_le (h : HasList p ν Ω) (c : ℕ) (large : p.D ^ (c + 1) ≤ K) : ν.pr (· ∉ Ω) ≤ (p.D : ℝ)⁻¹ ^ c := by
  have pos := p.D_pos_real
  calc ν.pr (· ∉ Ω) ≤ p.D / K := h.misses
    _ ≤ p.D / (p.D : ℝ) ^ (c + 1) := div_le_div_of_nonneg_left pos.le (pow_pos pos _) (by exact_mod_cast large)
    _ = _ := by rw [inv_pow, pow_succ]; field_simp

/-! ## Maps between lists -/

/-- The map sends a spanning part of one list into the other. -/
def Joins (Ω : Finset (Fin K → F)) (Ω' : Finset (Fin ω → F)) (ψ : Map F K ω) : Prop :=
  span F {x | x ∈ Ω ∧ ψ x ∈ Ω'} = ⊤

/-- The map of a run joins the lists before and after it, since no proper subspace holds most of the rows. -/
theorem HasList.joins [Finite F] {ψ : Map F K ω} (h : HasList p ν Ω) (h' : HasList p (ν.map ψ) Ω') (flat : Flat F p.β ν)
    (large : p.D ^ 2 ≤ ω) (le : ω ≤ K) : Joins Ω Ω' ψ := by
  by_contra proper
  have few : ν.pr (fun x => x ∈ Ω ∧ ψ x ∈ Ω') ≤ 11 / 20 :=
    (flat.pr_le_of_ne_top proper).trans' (ν.pr_mono fun x hx => subset_span hx)
  have both := ν.le_pr_and (· ∈ Ω) (ψ · ∈ Ω')
  have before := h.misses_le 1 (large.trans le)
  have after := h'.misses_le 1 large
  rw [Law.pr_not, pow_one] at before after
  rw [Law.pr_map] at after
  have := inv_anti₀ (by norm_num) p.D_large_real
  linarith

/-- Such a map is determined by `K` pairs of entries. -/
theorem few_joins {D : ℕ} (short : #Ω ≤ 2 ^ D) (short' : #Ω' ≤ 2 ^ D) : Few ((D + D) * K) {ψ | Joins Ω Ω' ψ} := by
  have pairs : Few (D + D) (↑(Ω ×ˢ Ω') : Set ((Fin K → F) × (Fin ω → F))) := by
    exact_mod_cast Few.of_card_nat (n := D + D) (by rw [card_product, pow_add]; exact Nat.mul_le_mul short short')
  refine .of_unique (R := fun (ψ : Map F K ω) (u : Fin K → (Fin K → F) × (Fin ω → F)) =>
    rowSpan F (fun i => (u i).1) = ⊤ ∧ ∀ i, ψ (u i).1 = (u i).2) ((pairs.tuples K).canName fun ψ hψ => ?_) ?_
  · have basis := exists_fun_fin_finrank_span_eq F {x | x ∈ Ω ∧ ψ x ∈ Ω'}
    rw [show span F _ = ⊤ from hψ, finrank_top, finrank_fin_fun] at basis
    obtain ⟨b, listed, spans, -⟩ := basis
    exact ⟨fun i => (b i, ψ (b i)), fun i => mem_product.2 (listed i), spans, fun _ => rfl⟩
  · exact fun ψ ψ' u h h' => LinearMap.ext_on_range h.1 fun i => (h.2 i).trans (h'.2 i).symm

/-! ## Tables -/

/-- The two distributions give every test in `T` the same mean, to within `δ`. -/
def Alike {V : Type} (T : Set (V → ℝ)) (δ : ℝ) (ν ν' : Law V) : Prop := ∀ t ∈ T, |ν.ex t - ν'.ex t| ≤ δ

open Classical in
/-- The test whose mean is the fraction of rows that a list misses. -/
def missTest {V : Type} (Ω : Finset V) (x : V) : ℝ := if x ∉ Ω then 1 else 0

theorem ex_missTest {V : Type} (ν : Law V) (Ω : Finset V) : ν.ex (missTest Ω) = ν.pr (· ∉ Ω) := by
  classical
  exact (ν.pr_eq _).symm

omit [Field F] in
theorem missTest_mem (p : Params F) {V : Type} (Ω : Finset V) (x : V) : 0 ≤ missTest Ω x ∧ missTest Ω x ≤ p.D := by
  have := p.D_large_real
  unfold missTest
  constructor <;> split_ifs <;> linarith

variable {T : Set ((Fin K → F) → ℝ)} {τ : ℕ}

/-- Some table estimates all the tests. Its rows are on the list, or else are replaced by zero. -/
theorem HasList.exists_table (h : HasList p ν Ω) (few : Few τ T) (hτ : 1 ≤ τ) (bounded : ∀ t ∈ T, ∀ x, 0 ≤ t x ∧ t x ≤ p.D)
    {c n : ℕ} (large : p.D ^ (c + 3) ≤ K) (hn : n = 16 * p.D ^ (2 * c + 2) * τ) :
    ∃ table : Fin n → Fin K → F, (∀ i, table i ∈ (Ω : Set _) ∪ {0}) ∧
      ∀ t ∈ T, |(∑ i, t (table i)) / n - ν.ex t| ≤ (p.D : ℝ)⁻¹ ^ c / 2 := by
  classical
  obtain ⟨T, rfl, card⟩ := few.exists_finset
  have pos := p.D_pos_real
  let keep (x : Fin K → F) := if x ∈ Ω then x else 0
  obtain ⟨table, listed, close⟩ := Law.exists_sample_forall_abs_lt (μ := ν.map keep) (ι := Fin n)
      (ε := (p.D : ℝ)⁻¹ ^ c / 4) T (fun t => t) bounded (by positivity) <| by
    have exponent : 2 * (Fintype.card (Fin n) : ℝ) * ((p.D : ℝ)⁻¹ ^ c / 4) ^ 2 / (p.D - 0) ^ 2 = (2 * τ : ℕ) := by
      rw [Fintype.card_fin, hn, inv_pow, sub_zero]
      push_cast
      field_simp
      ring
    rw [exponent, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _), ← Real.exp_one_pow]
    rw [Real.rpow_natCast] at card
    calc (#T : ℝ) * 2 ≤ 2 ^ (τ + 1) := by rw [pow_succ]; linarith
      _ ≤ 2 ^ (2 * τ) := pow_le_pow_right₀ one_le_two (by omega)
      _ < _ := pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by omega)
  refine ⟨table, fun i => ?_, fun t ht => ?_⟩
  · obtain ⟨x, -, hx⟩ := Law.mem_support_map.1 (listed i)
    by_cases on : x ∈ Ω <;> simp [← hx, keep, on]
  · have blanks : |(ν.map keep).ex t - ν.ex t| ≤ (p.D : ℝ)⁻¹ ^ c / 4 :=
      calc _ ≤ ν.ex fun x => p.D * missTest Ω x := ν.abs_ex_sub_le fun x => by
            have := bounded t ht x
            have := bounded t ht 0
            by_cases hx : x ∈ Ω
            · simp [keep, missTest, hx]
            · simpa [keep, missTest, hx] using abs_le.2 ⟨by linarith, by linarith⟩
        _ ≤ p.D * (p.D : ℝ)⁻¹ ^ (c + 2) := by
            rw [Law.ex_const_mul, ex_missTest]
            exact mul_le_mul_of_nonneg_left (h.misses_le _ large) pos.le
        _ = (p.D : ℝ)⁻¹ ^ c / p.D := by rw [pow_add]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [p.D_large_real])
    have := close t ht
    rw [Fintype.card_fin] at this
    linarith [abs_sub_le ((∑ i, t (table i)) / n) ((ν.map keep).ex t) (ν.ex t)]

/-- **Codes with a common list fall into few types.** Codes with the same table are alike on all the tests, so a
representative of each type can be named at the cost of a table. -/
theorem canName_alike {S : Set (Law (Fin K → F))} (list : ∀ ν ∈ S, HasList p ν Ω) (few : Few τ T) (hτ : 1 ≤ τ)
    (bounded : ∀ t ∈ T, ∀ x, 0 ≤ t x ∧ t x ≤ p.D) (c : ℕ) (large : p.D ^ (c + 3) ≤ K) :
    CanName (p.D ^ (2 * c + 4) * τ) S fun ν ν₀ => ν₀ ∈ S ∧ Alike T ((p.D : ℝ)⁻¹ ^ c) ν ν₀ := by
  refine .of_nonempty fun ν hν => ?_
  have rows := (Few.of_card_nat (list ν hν).short).union ((Few.singleton 0).mono p.D.cast_nonneg)
  have tables := (rows.tuples _).canName (S := S) fun ν hν => (list ν hν).exists_table few hτ bounded large rfl
  refine (tables.bind (σ' := 0) fun table => ?_).mono ?_
  · refine .of_nonempty fun ν₀ h₀ => .const ν₀ fun ν h => ⟨h₀.1, fun t ht => ?_⟩
    have := abs_le.1 (h.2 t ht)
    have := abs_le.1 (h₀.2 t ht)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h₁ := p.absorb (2 * c + 2) (2 * c + 4) τ (by omega)
    have h₂ := p.absorb (2 * c + 2 + 1) (2 * c + 4) τ (by omega)
    have : 0 ≤ (p.D : ℝ) ^ (2 * c + 4) * τ := by positivity
    rw [pow_succ] at h₂
    push_cast
    linarith

end RandomShortening
