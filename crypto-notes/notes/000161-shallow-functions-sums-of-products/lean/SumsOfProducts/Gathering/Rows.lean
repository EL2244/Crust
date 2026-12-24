import SumsOfProducts.Circuits

/-!
# Gathering from one intermediary (Steps 3 to 5 of Lemma 10.3)

An intermediary has a bit `σ τ` for each row `τ`. For each place in the tuple of labels, the bit has been split into one
piece for each point of a field. A collector knows another row's piece at the point `q` if their labels are different
polynomials with the same value at `q`.

Add up the pieces of a row `τ'` at the points where its labels agree with those of `τ`. By Lemma 10.1, a fixed
polynomial in these sums equals a bit that the collector of `τ` knows, plus `σ τ` if `τ' = τ`. When that polynomial is
multiplied out and summed over `τ'`, the row `τ` enters only through its answers to a few short questions. So a table of
the sums for all questions and answers serves all the rows.
-/

noncomputable section

namespace SumsOfProducts.Gathering

open Finset Classical

/-- The bits that say in which places two tuples of labels are the same. -/
def sameLabel {S : Type} {n : ℕ} (s s' : Fin n → S) (p : Fin n) : 𝔽₂ := if s p = s' p then 1 else 0

/-- The function `G` of Lemma 10.1, given its coefficients `G J` and the values `e J` of the short products. -/
def combine {n : ℕ} (G : Fin n → BoolFun (Fin n)) (e z : Fin n → 𝔽₂) : 𝔽₂ := ∑ J, G J z * e J

/-- What Lemma 10.1 says for two rows: it takes us from equality of their labels to equality of the rows. -/
def DetectsRows {R S : Type} {n : ℕ} (G : Fin n → BoolFun (Fin n)) (labels : R → Fin n → S) : Prop :=
  ∀ (τ τ' : R) (σ : 𝔽₂) (z : Fin n → 𝔽₂),
    let e := sameLabel (labels τ) (labels τ')
    combine G e (fun p => z p + σ * e p) = (if τ = τ' then σ else 0) + combine G e z

/-- The objects of Step 1. Each row has `n` labels, and two labels have the same value at no more than `ν` points. -/
structure Labelling (R : Type) (n ν : ℕ) : Type 1 where
  Point : Type
  Label : Type
  [finitePoints : Fintype Point]
  [finiteLabels : Fintype Label]
  value : Label → Point → Point
  few_agreements : ∀ s s', s ≠ s' → {q | value s q = value s' q}.ncard ≤ ν
  labels : R → Fin n → Label
  G : Fin n → BoolFun (Fin n)
  detects : DetectsRows G labels

attribute [instance] Labelling.finitePoints Labelling.finiteLabels

/-- A product with at most one factor `x p q` for each place `p`. -/
def monomial {K : Type} {n : ℕ} (pick : Fin n → Option K) (x : Fin n → K → 𝔽₂) : 𝔽₂ := ∏ p, (pick p).elim 1 (x p)

/-- A function of `n` sums can be multiplied out. -/
theorem exists_coefficients (K : Type) [Fintype K] {n : ℕ} (φ : BoolFun (Fin n)) :
    ∃ γ : (Fin n → Option K) → 𝔽₂, ∀ x, φ (fun p => ∑ q, x p q) = ∑ pick, γ pick * monomial pick x := by
  refine ⟨fun pick => ∑ b, φ b * ∏ p, (pick p).elim (b p + 1) fun _ => 1, fun x => ?_⟩
  have test (b : Fin n → 𝔽₂) (p) :
      ∑ o : Option K, (o.elim (b p + 1) fun _ => 1) * o.elim 1 (x p) = if b p = ∑ q, x p q then 1 else 0 := by
    simp only [Fintype.sum_option, Option.elim, mul_one, one_mul]
    exact (by decide : ∀ a b : 𝔽₂, a + 1 + b = if a = b then 1 else 0) _ _
  symm
  calc _ = ∑ b, φ b * ∏ p, ∑ o : Option K, (o.elim (b p + 1) fun _ => 1) * o.elim 1 (x p) := by
        simp only [Fintype.prod_sum, prod_mul_distrib, monomial, sum_mul, mul_sum, mul_assoc]
        exact sum_comm
    _ = _ := by simp only [test, Fintype.prod_boole, ← funext_iff, mul_boole, Fintype.sum_ite_eq']

namespace Labelling

variable {R : Type} {n ν : ℕ} (L : Labelling R n ν)

/-- A question to a row asks for one whole label, and for the value of each label at no more than one point. A question
with its answer is the paper's tuple `η`. -/
abbrev Question := Fin n × (Fin n → Option L.Point)

abbrev Answer := L.Label × (Fin n → Option L.Point)

def answer (τ : R) (k : L.Question) : L.Answer := (L.labels τ k.1, fun p => (k.2 p).map (L.value (L.labels τ p)))

/-- The bit that says whether the row `τ` gives this answer to this question. -/
def gives (τ : R) (y : L.Question × L.Answer) : 𝔽₂ := if L.answer τ y.1 = y.2 then 1 else 0

/-- The pieces `x` of the row `τ'` at the points where its labels agree with those of `τ`. -/
def agreeing (τ τ' : R) (x : Fin n → L.Point → 𝔽₂) (p : Fin n) (q : L.Point) : 𝔽₂ :=
  if L.value (L.labels τ p) q = L.value (L.labels τ' p) q then x p q else 0

theorem monomial_agreeing (τ τ' : R) (x : Fin n → L.Point → 𝔽₂) (J : Fin n) (pick : Fin n → Option L.Point) :
    monomial pick (L.agreeing τ τ' x) * sameLabel (L.labels τ) (L.labels τ') J =
      L.gives τ' ((J, pick), L.answer τ (J, pick)) * monomial pick x := by
  by_cases same : L.labels τ J = L.labels τ' J
  swap
  · rw [sameLabel, gives, ite_eq_right same, ite_eq_right fun h => same (congrArg Prod.fst h).symm, mul_zero, zero_mul]
  by_cases values : ∀ p, (pick p).map (L.value (L.labels τ p)) = (pick p).map (L.value (L.labels τ' p))
  · rw [sameLabel, gives, ite_eq_left same, ite_eq_left (Prod.ext same.symm (funext values).symm), mul_one, one_mul]
    refine prod_congr rfl fun p _ => ?_
    have agree := values p
    cases e : pick p with
    | none => rfl
    | some q => rw [e] at agree; exact ite_eq_left (Option.some.inj agree)
  · rw [gives, ite_eq_right fun h => values (congrFun (congrArg Prod.snd h).symm), zero_mul]
    obtain ⟨p, differ⟩ := not_forall.1 values
    refine mul_eq_zero_of_left (prod_eq_zero (mem_univ p) ?_) _
    cases e : pick p with
    | none => simp [e] at differ
    | some q => rw [e] at differ; exact ite_eq_right fun h => differ (congrArg some h)

/-- Step 5, for one row `τ'`. Its contribution depends on `τ` only through the answers of `τ`. -/
theorem exists_expansion : ∃ γ : L.Question → 𝔽₂, ∀ τ τ' x,
    combine L.G (sameLabel (L.labels τ) (L.labels τ')) (fun p => ∑ q, L.agreeing τ τ' x p q) =
      ∑ y, L.gives τ y * (γ y.1 * (L.gives τ' y * monomial y.1.2 x)) := by
  choose γ expand using fun J => exists_coefficients L.Point (L.G J)
  refine ⟨fun k => γ k.1 k.2, fun τ τ' x => ?_⟩
  have own_answer (f : L.Question × L.Answer → 𝔽₂) : ∑ y, L.gives τ y * f y = ∑ k, f (k, L.answer τ k) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => by simp [gives]
  rw [own_answer, Fintype.sum_prod_type]
  simp only [combine, expand, sum_mul, mul_assoc, monomial_agreeing]

variable {Ω : Type} {c u m ρ : ℕ} {𝒦 : Set (Ω → 𝔽₂)}

/-- The collector of `τ` can compute the pieces of the other labels at the points where they agree with its own. -/
def KnowsPieces (τ : R) (known : Set (Ω → 𝔽₂)) (piece : R → Fin n → L.Point → Ω → 𝔽₂) : Prop :=
  ∀ τ' p q, L.labels τ p ≠ L.labels τ' p → L.value (L.labels τ p) q = L.value (L.labels τ' p) q → piece τ' p q ∈ known

/-- Step 4. In a place with equal labels all the pieces agree, and they cancel the bit. In any other place the collector
knows the pieces that agree. -/
theorem KnowsPieces.shifted_mem {τ : R} {U : Space Ω} {piece : R → Fin n → L.Point → Ω → 𝔽₂}
    (knows : L.KnowsPieces τ (computed c u m 𝒦 U) piece) (u_pos : 0 < u) (m_pos : 0 < m)
    (points : Fintype.card L.Point ≤ u) (τ' : R) (p : Fin n) :
    (fun ω => ∑ q, L.agreeing τ τ' (piece τ' · · ω) p q +
      (∑ q, piece τ' p q ω) * sameLabel (L.labels τ) (L.labels τ') p) ∈ computed (1 + c) u m 𝒦 U := by
  by_cases same : L.labels τ p = L.labels τ' p
  · simp only [agreeing, sameLabel, same, ite_true, mul_one, CharTwo.add_self_eq_zero]
    exact zero_mem_computed
  have known (q) : (fun ω => L.agreeing τ τ' (piece τ' · · ω) p q) ∈ computed c u m 𝒦 U := by
    by_cases agree : L.value (L.labels τ p) q = L.value (L.labels τ' p) q
    · simp only [agreeing, ite_eq_left agree]; exact knows τ' p q same agree
    · simp only [agreeing, ite_eq_right agree]; exact zero_mem_computed
  have := sum_mem_computed (a := 1) (T := univ) (by simpa using points) (fun q _ => known q) u_pos m_pos
  simpa only [sameLabel, ite_eq_right same, mul_zero, add_zero, Finset.sum_fn] using this

/-- Steps 3 to 5. The intermediary, who has the view `F`, makes a table `π` with one bit for each question and answer.
The bit of a row differs from the sum of that row's entries by something that its collector knows. -/
theorem exists_table [Fintype R] {F : Space Ω} {σ : R → Ω → 𝔽₂} {piece : R → Fin n → L.Point → Ω → 𝔽₂}
    (u_pos : 0 < u) (m_pos : 0 < m) (places : n ≤ m) (points : Fintype.card L.Point ≤ u) (rows : Fintype.card R ≤ u ^ ρ)
    (sum_piece : ∀ τ p, ∑ q, piece τ p q = σ τ) (piece_mem : ∀ τ p q, piece τ p q ∈ computed c u m 𝒦 F) :
    ∃ π : L.Question × L.Answer → Ω → 𝔽₂, (∀ y, π y ∈ computed (ρ + (c + 1)) u m 𝒦 F) ∧
      ∀ τ U, L.KnowsPieces τ (computed c u m 𝒦 U) piece →
        σ τ + ∑ y, L.gives τ y • π y ∈ computed (ρ + (1 + c + 1)) u m 𝒦 U := by
  obtain ⟨γ, expand⟩ := L.exists_expansion
  have places : Fintype.card (Fin n) ≤ m := by simpa using places
  refine ⟨fun y => ∑ τ', fun ω => γ y.1 * (L.gives τ' y * monomial y.1.2 (piece τ' · · ω)), fun y => ?_,
    fun τ U knows => ?_⟩
  · refine sum_mem_computed rows (fun τ' _ => ?_) u_pos m_pos
    -- A place without a point contributes the factor 1, whatever argument stands there.
    have factors (p) : (y.1.2 p).elim 0 (piece τ' p) ∈ computed c u m 𝒦 F := by
      cases y.1.2 p
      exacts [zero_mem_computed, piece_mem _ _ _]
    have same (ω p) :
        (y.1.2 p).elim 1 (fun _ => (y.1.2 p).elim 0 (piece τ' p) ω) = (y.1.2 p).elim 1 (piece τ' p · ω) := by
      cases y.1.2 p <;> rfl
    simpa only [same, monomial] using comp_mem_computed
      (fun b => γ y.1 * (L.gives τ' y * ∏ p, (y.1.2 p).elim 1 fun _ => b p)) places factors u_pos m_pos
  have right_side := sum_mem_computed (T := univ) rows (fun τ' _ =>
    comp_mem_computed (combine L.G (sameLabel (L.labels τ) (L.labels τ'))) places
      (knows.shifted_mem L u_pos m_pos points τ') u_pos m_pos) u_pos m_pos
  -- Equation (10.1).
  refine Set.mem_of_eq_of_mem (funext fun ω => ?_) right_side
  have bit (τ' p) : ∑ q, piece τ' p q ω = σ τ' ω := by rw [← sum_piece τ' p, Finset.sum_apply]
  have detects := L.detects τ
  dsimp only at detects
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bit, detects, expand, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true, mul_sum]
  rw [sum_comm]

end Labelling

end SumsOfProducts.Gathering
