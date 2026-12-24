import PolyMultipliers.MainStatementBridges
import PolyMultipliers.PolynomialCommitment
import PolyMultipliers.IntegerCertificates
import PolyMultipliers.CompilerFacts
import PolyMultipliers.MergedCheckDefinitions
/-! Closed instances: the implemented form, a worked example with its numbers, and the basis
of the last level of a folding scheme. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
section
variable {B₀ B K F I M O St : Type} [Field B₀] [Field B] [Field K] [Field F] [Algebra B K] [Fintype K]
  [Fintype I] [Fintype M] {Dom : Finset B} {s t μ k r As H w : ℕ} {Xb : Fin (r + 1) → K[X]}

lemma first_powers (hk : 1 ≤ k) (hw : 1 ≤ w) (hX : IsBasis Xb) (hA : max (k + 3 * r) (k + 1) ≤ As)
    (Off : Set (Fin s → M → Dom → K)) :
    FirstRound Off (fun (χ : Fin s × Fin (r + 1) → K × K) a (i : Fin w) =>
      ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j) (k + r) As (CommonDenom k r)
      ((w / Fintype.card K) ^ (s * (r + 1)) * bin #Dom As (k + r) (r + 1)) := fun U₀ _ U => by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have := main_case (U₀ := U₀) (U := U) (As := As) hk hX
    (bound_powers (B := B) (ι := fun x : K => x) (fun _ _ => id) hw) (by omega) (.inr (by omega))
  refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) this
  exact (q g hg S hS hA).1

theorem implemented [Algebra B₀ B] [Algebra B₀ F] [FiniteDimensional B₀ B] [FiniteDimensional B₀ F]
    (σ : Split B₀ B I μ) (hH : 0 < H) (hw : 1 ≤ w) (hX : IsBasis Xb)
    (hA : max (μ * H + 3 * r) (μ * H + 1) ≤ As) {τ : B →ₗ[B₀] B₀} {bs : I → B[X]}
    (hb : σ.IsDual τ bs) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B₀ ζ) {str : Fin t → Finset Dom}
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (A : Solver (μ * H) r Dom (Fin w) M)
    (pr : Projection B₀ H) {π : St → Proto O} {y : O → (Fin w × M) × I → F} {Adm : O → Set F[X]}
    {Rel : St → Table B₀ ((Fin w × M) × I) H → Prop} (s1 : ∀ st, S1 (Rel st) (π st) y Adm) :
    (compile Set.univ ((w / Fintype.card K) ^ (s * (r + 1)) * (#Dom).choose (μ * H + 2 * r + 1) /
        (As - (r + 1)).choose (μ * H + r))
      (fun (χ : Fin s × Fin (r + 1) → K × K) a (i : Fin w) =>
        ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j) (μ * H + r)
      (fun _ st => second (π st) Adm H ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z
        (μ * H + finrank B₀ F * μ - 1) (fun _ ζ p => aeval ζ (σ.lam τ p)) fun o => σ.multiplier bs (y o))
      (((max As (μ * H + finrank B₀ F * μ - 1 + r) - 1 : ℕ) / t) ^ t / ∏ q, (#(str q) : ℝ≥0))
      (stratified str) fun U S => some fun j : (Fin w × M) × I =>
        pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge Rel := by
  rw [padded_degree_eq σ]
  refine compile_knowledge (As := As) (ω := fun φ => some fun j : (Fin w × M) × I =>
    pr.pr (σ.cmpRat (φ j.1) j.2)) A ((first_powers (Nat.mul_pos σ.pos hH) hw hX hA _).imp
      (fun _ _ _ => id) (le_of_eq ?_)) (fun _ st => second_projected σ hH
      (fun o ζ h => realises_dual σ (hZ ζ h) hb (y o)) (by omega) pr (s1 st)) (by omega)
    (lastRound_strata' hd _)
  rw [bin, show μ * H + r + (r + 1) = μ * H + 2 * r + 1 by omega, ← mul_div_assoc]
  push_cast
  rfl

theorem example_closed [Algebra B F] (hK : Fintype.card K = 2 ^ 64) (hF : finrank B F = 4)
    (hn : #Dom = 230685) (σ : Split B B I 18) {Xb : Fin 106 → K[X]} (hX : IsBasis Xb) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23) :
    (compile Set.univ (1 / 2 ^ 141) (fun (χ : Fin 1 × Fin 106 → K × K) a (i : Fin 211) =>
        ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j) 519
      (fun _ (st : F × F) => second (.done st) (fun st => {h | h.eval (aeval st.1 σ.sg) = st.2}) 23
        (127 / #Z) Z 468 (fun st ζ p => ∑ u, aeval st.1 (σ.b u : B[X]) * aeval ζ (σ.cmp p u))
        fun st ζ i => aeval σ.sg (rep B ζ (st.1 ^ (414 * i.1 : ℕ))))
      (1 / 2 ^ 108) (fun x : Fin 13 → Dom => Set.range x) fun U S => some fun j : (Fin 211 × Unit) × I =>
        pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge
      fun st f => ∑ i, st.1 ^ (414 * i.1 : ℕ) * aeval st.1 (σ.asm fun u => f (i, u)) = st.2 := by
  have := Module.finite_of_finrank_pos (hF ▸ four_pos : 0 < finrank B F)
  have := commitment_knowledge (H := 23) (r := 105) (As := 729) (ε₁ := 1 / 2 ^ 141) (εq := 1 / 2 ^ 108)
    (pts := fun x : Fin 13 → Dom => Set.range x) σ hZ A pr (by norm_num)
    ((first_powers (s := 1) (r := 105) (w := 211) (by norm_num) (by norm_num) hX (by norm_num)
      Set.univ).imp (fun _ _ _ => id) (by
        have := running.1
        rw [epsLong, sum_range_zero, add_zero, mul_comm] at this
        rw [hK, hn]
        simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_one,
          NNReal.coe_pow, NNReal.coe_ofNat] using this)) fun T hT => (lastRound_independent 13 _ T hT).trans (by
      rw [hF, hn]; norm_num)
  rw [hF] at this
  exact this

lemma generator_of_prime [Algebra B F] (hp : (finrank B F).Prime) {ζ : F}
    (h : ζ ∉ Set.range (algebraMap B F)) : IsGenerator B ζ :=
  have := IntermediateField.isSimpleOrder_of_finrank_prime B F hp
  (eq_bot_or_eq_top _).resolve_left fun e =>
    h (IntermediateField.mem_bot.1 (e ▸ IntermediateField.mem_adjoin_simple_self B ζ))
end

variable {B : Type} [Field B]
lemma tower_deg (j : ℕ) : (tower B j).IsMonicOfDegree (2 ^ j) := by
  induction j with
  | zero => exact isMonicOfDegree_X B
  | succ j ih =>
    exact (ih.pow 2).add_right (by rw [ih.natDegree_eq]; have := Nat.two_pow_pos j; omega)

lemma tower_comp (j : ℕ) : tower B (j + 1) = (tower B j).comp (tower B 1) := by
  induction j with
  | zero => simp [tower]
  | succ j ih =>
    show tower B (j + 1) ^ 2 + tower B (j + 1) = (tower B j ^ 2 + tower B j).comp _
    rw [add_comp, pow_comp, ← ih]

/-- the top coefficient modulo `σ_(l+1)` of `a(σ_1) + X b(σ_1)` is that of `b` modulo `σ_l` -/
lemma top_step (l : ℕ) (a b : B[X]) : ((a.comp (tower B 1) + X * b.comp (tower B 1)) %ₘ
    tower B (l + 1)).coeff (2 ^ (l + 1) - 1) = (b %ₘ tower B l).coeff (2 ^ l - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l = n + 1 := ⟨2 ^ l - 1, by have := Nat.two_pow_pos l; omega⟩
  have h1 : ∀ c : B[X], (c %ₘ tower B l).natDegree ≤ n := fun c => natDegree_le_pred (n := n + 1) (by
    rw [← hn, ← (tower_deg (B := B) l).natDegree_eq, ← degree_eq_natDegree (tower_deg l).monic.ne_zero]
    exact degree_modByMonic_lt _ (tower_deg l).monic)
  have h2 : ∀ c : B[X], ((c %ₘ tower B l).comp (tower B 1)).natDegree ≤ n * 2 := fun c =>
    natDegree_comp_le.trans (Nat.mul_le_mul (h1 c) (tower_deg 1).natDegree_eq.le)
  rw [(div_modByMonic_unique ((a /ₘ tower B l).comp (tower B 1) + X * (b /ₘ tower B l).comp (tower B 1))
    ((a %ₘ tower B l).comp (tower B 1) + X * (b %ₘ tower B l).comp (tower B 1)) (tower_deg _).monic
    ⟨?_, degree_lt_degree ?_⟩).2, pow_succ, hn, show (n + 1) * 2 - 1 = n * 2 + 1 by omega, coeff_add,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (h2 a)), zero_add, coeff_X_mul,
    Nat.add_sub_cancel]
  · rcases (h1 b).eq_or_lt with h | h
    · have := coeff_comp_degree_mul_degree (p := b %ₘ tower B l) (q := tower B 1)
        (by rw [(tower_deg 1).natDegree_eq]; norm_num)
      rwa [(tower_deg 1).monic, one_pow, mul_one, leadingCoeff, (tower_deg 1).natDegree_eq, h] at this
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (natDegree_comp_le.trans_lt ?_)]
      rw [(tower_deg 1).natDegree_eq]; omega
  · conv_rhs => rw [← modByMonic_add_div a (tower B l), ← modByMonic_add_div b (tower B l)]
    simp only [tower_comp l, add_comp, mul_comp]
    ring
  · rw [(tower_deg _).natDegree_eq, pow_succ, hn]
    exact (natDegree_add_le_of_degree_le ((h2 a).trans (Nat.le_add_left _ 1)) (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_X_le (h2 b)))).trans_lt (by omega)

lemma top_dual (l : ℕ) : ∀ u v : Fin l → Bool, (((∏ j, bif v j then 1 else 1 + tower B j) *
    ∏ j, bif u j then tower B j else 1) %ₘ tower B l).coeff (2 ^ l - 1) = if v = u then 1 else 0 := by
  induction l with
  | zero => intro u v; simp [tower, modByMonic_X, Subsingleton.elim u v]
  | succ l ih =>
    intro u v
    have := ih (Fin.tail u) (Fin.tail v)
    obtain ⟨g, hg⟩ : ∃ g, g = (∏ j, bif Fin.tail v j then 1 else 1 + tower B j) *
      ∏ j, bif Fin.tail u j then tower B j else 1 := ⟨_, rfl⟩
    have e : g.comp (tower B 1) = (∏ j : Fin l, bif v j.succ then 1 else 1 + tower B j.succ) *
        ∏ j : Fin l, bif u j.succ then tower B j.succ else 1 := by
      rw [hg, mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
      congr 1 <;> refine prod_congr rfl fun j _ => ?_
      · rw [Fin.tail]; cases v j.succ <;> simp [tower_comp j]
      · rw [Fin.tail]; cases u j.succ <;> simp [tower_comp j]
    have h : v = u ↔ v 0 = u 0 ∧ Fin.tail v = Fin.tail u := by
      simp only [funext_iff, Fin.forall_fin_succ, Fin.tail]
    rw [← hg] at this
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_mul_mul_comm, ← e, if_congr h rfl rfl]
    cases u 0 <;> cases v 0
    · simpa [this, tower, add_mul] using top_step l g g
    · simpa using top_step l g 0
    · have := top_step l (X * g) 0
      rw [Polynomial.mul_comp, X_comp] at this
      simpa [tower, show (1 + X) * X = (X ^ 2 + X : B[X]) by ring] using this
    · simpa [this, tower] using top_step l 0 g

lemma tower_prod {l : ℕ} {p : Fin l → B[X]} (h : ∀ j, (p j).natDegree ≤ 2 ^ (j : ℕ)) :
    (∏ j, p j).degree < (2 ^ l : ℕ) := (deg_lt_iff _ _).2 (Or.inr ((natDegree_prod_le _ _).trans_lt
  ((sum_le_sum fun j _ => h j).trans_lt (by
    rw [Fin.sum_univ_eq_sum_range fun j => 2 ^ j]
    exact Nat.geomSum_lt le_rfl fun _ => mem_range.1))))

theorem tower_split (l : ℕ) : ∃ σ : Split B B (Fin l → Bool) (2 ^ l), σ.sg = tower B l ∧
    ∀ u, (σ.b u : B[X]) = ∏ j, bif u j then tower B j else 1 := by
  let b : (Fin l → Bool) → degreeLT B (2 ^ l) := fun u => ⟨∏ j, bif u j then tower B j else 1,
    mem_degreeLT.2 (tower_prod fun j => by cases u j <;> simp [(tower_deg _).natDegree_eq])⟩
  have li : LinearIndependent B b := Fintype.linearIndependent_iff.2 fun c hc v => by
    have := congrArg (lcoeff B (2 ^ l - 1) ∘ₗ modByMonicHom (tower B l) ∘ₗ LinearMap.mulLeft B
      (∏ j, bif v j then 1 else 1 + tower B j) ∘ₗ (degreeLT B (2 ^ l)).subtype) hc
    rw [map_sum] at this
    simp only [map_smul, b, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply,
      modByMonicHom_apply, lcoeff_apply, top_dual] at this
    simpa using this
  exact ⟨⟨tower B l, (tower_deg l).monic, (tower_deg l).natDegree_eq, Nat.two_pow_pos l,
    basisOfLinearIndependentOfCardEqFinrank li (by
      simp [finrank_eq_card_basis (degreeLT.basis B _)])⟩, rfl, fun u => by simp [b]⟩

theorem tower_dual {l : ℕ} {σ : Split B B (Fin l → Bool) (2 ^ l)} (hσ : σ.sg = tower B l)
    (hb : ∀ u, (σ.b u : B[X]) = ∏ j, bif u j then tower B j else 1) :
    σ.IsDual LinearMap.id fun v => ∏ j, bif v j then 1 else 1 + tower B j := by
  have hd : ∀ v : Fin l → Bool, (∏ j, bif v j then 1 else 1 + tower B j).degree < (2 ^ l : ℕ) :=
    fun v => tower_prod fun j => by cases v j <;> simp [(tower_deg _).natDegree_eq]
  refine ⟨hd, fun v u => ?_⟩
  have h1 := σ.div_deg (deg_mul_lt (natDegree_le_pred (hd v)) (σ.b_deg u) le_rfl)
  rw [← modByMonic_add_div (_ * σ.b u : B[X]) σ.sg, σ.lam_eq, σ.lamOf_add, σ.lamOf_sg,
    σ.lamOf_low _ (σ.mod_deg _), σ.lamOf_low _ (deg_lt_mono h1 (Nat.sub_le _ _))]
  have := top_dual (B := B) l u v
  rw [← hb, ← hσ] at this
  simp only [LinearMap.id_comp, LinearMap.restrictScalars_self, lcoeff_apply,
    coeff_eq_zero_of_degree_lt h1, map_zero, mul_zero, add_zero, this]
  split_ifs <;> simp

lemma cantor_deg (n : ℕ) : (cantor B n).degree = n := by
  rw [cantor, degree_eq_natDegree (monic_prod_of_monic _ _ fun j _ => (tower_deg j).monic).ne_zero,
    natDegree_prod_of_monic _ _ fun j _ => (tower_deg j).monic,
    sum_congr rfl fun j _ => (tower_deg j).natDegree_eq, Finset.sum_toFinset_bitIndices_two_pow]

theorem tower_weights {R : Type} [CommRing R] [CharP R 2] {l : ℕ} (θ a : Fin l → R) :
    ∑ v : Fin l → Bool, (∏ j, bif v j then θ j else 1 + θ j) * ∏ j, (bif v j then 1 else 1 + a j) =
      ∏ j, (1 + (1 + θ j) * a j) := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun j b =>
    (bif b then θ j else 1 + θ j) * bif b then 1 else 1 + a j]
  refine prod_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  linear_combination θ j * CharTwo.two_eq_zero (R := R)
end PolyMultLevels
