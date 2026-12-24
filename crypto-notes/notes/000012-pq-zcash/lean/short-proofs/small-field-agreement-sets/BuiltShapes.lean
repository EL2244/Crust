import CompiledKnowledge
import PolyMultipliers.MainStatementBridges
/-! End to end: power seeds, sumcheck folds, stratified points, the two shapes. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B F St O₁ O₂ : Type} [Field B] [Field F] [Algebra B F] [Fintype B] {Dom : Finset B}

/-- eq(θ; b) -/
noncomputable def eqP (F : Type) [Field F] {n : ℕ} (b : Fin n → Bool) : MvPolynomial (Fin n) F :=
  ∏ i, if b i then .X i else 1 - .X i

lemma eqP_eval {n : ℕ} (b c : Fin n → Bool) :
    MvPolynomial.eval (fun i => if c i then (1 : F) else 0) (eqP F b) = if b = c then 1 else 0 := by
  rw [eqP, map_prod]
  split_ifs with h
  · exact prod_eq_one fun i _ => by cases e : c i <;> simp [h, e]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (by cases e : c i <;> cases e' : b i <;> simp_all)

lemma eqP_indep {R J : Type} [Field R] [Algebra R F] [Fintype J] {n : ℕ} {u : J → F}
    (hu : LinearIndependent R u) : LinearIndependent R fun i : (Fin n → Bool) × J =>
      MvPolynomial.C (u i.2) * eqP F i.1 := Fintype.linearIndependent_iff.2 fun c e ⟨b, j⟩ => by
  refine Fintype.linearIndependent_iff.1 hu (fun j => c (b, j)) ?_ j
  have := congrArg (MvPolynomial.eval fun i => if b i then (1 : F) else 0) e
  simpa [Fintype.sum_prod_type_right, Algebra.smul_def, eqP_eval] using this

lemma eqP_indep' {n : ℕ} : LinearIndependent F (eqP F (n := n)) := by
  simpa [Function.comp_def] using (eqP_indep (n := n) (R := F) (u := fun _ : Unit => (1 : F))
    (by simp)).comp (fun b => (b, ())) fun _ _ h => congrArg Prod.fst h

/-- n rounds of message and challenge that fold by eq; the output is the weights -/
noncomputable def sc [Fintype F] {R : Type} (Msg : Type) (ε : ℝ≥0) :
    (n : ℕ) → (R → F) → (R → Fin n → Bool) → Proto (R → F)
  | 0, c, _ => .done c
  | n + 1, c, b => .send Msg fun _ => .coin ε (univ : Finset F) fun ξ =>
    sc Msg ε n (fun i => c i * if b i 0 then ξ.1 else 1 - ξ.1) fun i => Fin.tail (b i)

/-- such rounds meet the hypothesis on folds, with degree 1 -/
theorem folds_eq [Fintype F] {R : Type} [Fintype R] (Msg : Type) (ε : ℝ≥0) (a n : ℕ) (c : R → F)
    (b : R → Fin n → Bool) : Folds a id (sc Msg ε n c b)
      (sc Msg (ε + a * (1 : ℕ) / #(univ : Finset F)) n c b) n fun i => .C (c i) * eqP F (b i) := by
  induction n generalizing c with
  | zero => simpa [eqP, sc] using Folds.done (a := a) (y := id) c
  | succ n ih =>
    refine .send fun _ => .fold 1 (fun i => (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      ((MvPolynomial.degreeOf_prod_le _ _ _).trans ((sum_le_sum (g := fun j => if 0 = j then 1 else 0)
        fun j _ => ?_).trans (by simp)))) fun ξ => ?_
    · rw [← MvPolynomial.degreeOf_X (R := F)]
      split_ifs
      · rfl
      · exact (MvPolynomial.degreeOf_sub_le _ _ _).trans (by simp)
    · convert ih _ _ using 2 with i
      cases e : b i 0 <;> simp [eqP, Fin.prod_univ_succ, e, Fin.tail, apply_ite, mul_assoc] <;>
        exact Or.inl (Or.inl rfl)

lemma first_powers {k r w As b : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) {Xb : Fin (r + 1) → B[X]} (hX : IsBasis Xb)
    (hA : k + 2 * r + 1 ≤ As) (hA' : k + 3 * r ≤ As) (h : w ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) *
      2 ^ b ≤ Fintype.card B ^ (r + 1) * (As - (r + 1)).choose (k + r)) :
    FirstRound (Dom := Dom) (M := Unit) Set.univ (fun (χ : Fin (r + 1) → B × B) (_ : Fin 1) (i : Fin w) =>
      ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) (k + r) As (CommonDenom k r) (1 / 2 ^ b : ℝ≥0) :=
  fun U₀ _ U => by
    refine (Pr_mono fun χ => mt fun hb g hg S hS hc => ?_).trans ((basic_powers (AlgebraicClosure B) hk hw
      hX hA (U₀ 0 ()) fun i => U i ()).trans ?_)
    · obtain ⟨D, P, f, -⟩ := (hb _ (hg 0 ()) S hc fun x hx => by
        simpa [agree, Unique.forall_iff] using hS hx).2 (Or.inr hA')
      exact ⟨D, fun i => ⟨fun _ => P i, f.ne, f.degD, fun _ => f.degP i, fun _ => f.eq i⟩⟩
    · have := Nat.choose_pos (show k + r ≤ As - (r + 1) by omega)
      have := Fintype.card_pos (α := B)
      push_cast
      rw [div_pow, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast h

/-- The last level, with labels 2^-b₁ (seed), (A-1)/|F| and a/|F| more a degree (rows, columns),
Lζ/|Z| (ζ) and 2^-b (points, before grinding), is round-by-round knowledge sound. -/
def Built (B F : Type) [Field B] [Field F] [Algebra B F] [Fintype B]
    (n t c μ H w n₁ n₂ r As b₁ a Lζ b : ℕ) : Prop :=
  ∀ (St O₁ O₂ : Type) (Dom : Finset B), #Dom = n → ∀ (str : Fin t → Finset Dom),
  (Pairwise fun q q' => Disjoint (str q) (str q')) → (∀ q, #(str q) = c) →
  ∀ (σ : Split B B (Fin n₂ → Bool) μ) τ bs, σ.IsDual τ bs → ∀ Xb : Fin (r + 1) → B[X], IsBasis Xb →
  ∀ (e : Fin w × Unit ≃ (Fin n₁ → Bool) × Fin 3) (v : Module.Basis (Fin 3) B F) (Z : Finset F),
  (∀ ζ ∈ Z, IsGenerator B ζ) → ∀ (π₁ π₁' : St → Proto O₁) (π₂ π₂' : St → O₁ → Proto O₂) y₁ y₂ Adm
    (Rel : St → Table B ((Fin w × Unit) × (Fin n₂ → Bool)) H → Prop) (γ : O₂ → F), (∀ o, γ o ≠ 0) →
  (∀ st, S1 (Rel st) (seq (π₁ st) (π₂ st)) (fun o j => y₁ o.1 j.1 * y₂ o.2 j.2) Adm) →
  (∀ st, Folds (As - 1) y₁ (π₁ st) (π₁' st) n₁ fun i => .C (v (e i).2) * eqP F (e i).1) →
  (∀ st o, Folds a y₂ (π₂ st o) (π₂' st o) n₂ (eqP F)) → ∀ (A : Solver (μ * H) r Dom _ _) pr,
  (compile Set.univ (1 / 2 ^ b₁) (fun (χ : Fin (r + 1) → B × B) (_ : Fin 1) (i : Fin w) =>
      ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) (μ * H + r)
    (fun _ st => second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + 3 * μ - 1)
      (fun o ζ p => γ o.2 * aeval ζ (σ.lam τ p))
      fun o => σ.multiplier bs fun j => (γ o.2)⁻¹ * (y₁ o.1 j.1 * y₂ o.2 j.2))
    (1 / 2 ^ b) (stratified str) (extract σ A pr As)).Knowledge Rel

theorem built {n t c μ H w n₁ n₂ r As b₁ a Lζ b : ℕ} (Θ r' j Q : ℕ) (hQ : Fintype.card B = Q)
    (h : 0 < H ∧ 0 < w ∧ 0 < t ∧ 0 < c ∧ 1 ≤ r ∧ μ * H + 3 * r ≤ As ∧ H + r ≤ Lζ ∧ As = Θ + 2 + r' ∧
      μ * H + 4 * μ + r' ≤ Θ + 1 ∧ j ≤ r' ∧ As - 1 ≤ a ∧ μ * H + 3 * μ - 1 + r ≤ Θ + 1 ∧
      μ * H + 3 * μ - 1 + 5 * μ - 1 ≤ Θ + 1 ∧ μ * H + 3 * μ - 1 + 2 * μ + r' ≤ Θ + 1 + j ∧
      ((Θ + 1) * r' * 3 + (H + 27) + 3).choose 3 ≤ Lζ ∧ ((Θ + 1) * (r' - j) + 4) *
        ((Θ + 1) * (r' - j) + 2).choose 2 * (As - 1).choose j ≤ (a - (As - 1)) * r'.choose j ∧
      w ^ (r + 1) * n.choose (μ * H + 2 * r + 1) * 2 ^ b₁ ≤ Q ^ (r + 1) * (As - (r + 1)).choose (μ * H + r) ∧
      Θ ^ t * 2 ^ b ≤ t ^ t * c ^ t) : Built B F n t c μ H w n₁ n₂ r As b₁ a Lζ b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  rintro St O₁ O₂ Dom rfl str hd hc σ τ bs hb Xb hX e v Z hZ π₁ π₁' π₂ π₂' y₁ y₂ Adm Rel γ hγ s1 rows cols A pr
  refine compiled_knowledge_sound_dual σ A pr a1 (first_powers (Nat.mul_pos σ.pos a1) a2 hX (by omega) a6 (hQ ▸ b8)) s1
    (fun st => .start ((eqP_indep v.linearIndependent).comp e e.injective) (rows st))
    (fun st o => .start eqP_indep' (cols st o))
    (fun T hT => (lastRound_strata' hd Θ T hT).trans ?_) a7 a8 a9
    (by simpa using Module.finrank_eq_card_basis v) hZ b6 hb (by omega) b1 b7 b3 b4 b5 γ hγ
  · simp only [hc, prod_const, card_univ, Fintype.card_fin]
    push_cast
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast b9

/-- the shape with 34816 points: seed 137 bits, columns 140, ζ 148, points 118 + 18 -/
theorem builtSmall (h : Fintype.card B = 2 ^ 64) :
    Built B F 34816 17 2048 8 25 24 3 3 37 326 137 (2 ^ 52) (2 ^ 44 - 1) 118 :=
  built 279 45 4 _ h (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
/-- the shape with 131072 points: seed 137 bits, columns 141, ζ 141, points 122 + 14 -/
theorem builtLarge (h : Fintype.card B = 2 ^ 64) :
    Built B F 131072 16 8192 16 28 48 4 4 92 767 137 (2 ^ 51) (2 ^ 51 - 1) 122 :=
  built 645 120 1 _ h (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
#print axioms folds_eq
#print axioms builtSmall
#print axioms builtLarge
end ShortAgreementSets
