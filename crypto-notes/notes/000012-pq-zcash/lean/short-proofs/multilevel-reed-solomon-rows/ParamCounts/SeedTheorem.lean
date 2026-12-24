import ParamCounts.FamilyLemma
import ParamCounts.SeedDefinitions
import PolyMultipliers.PackedRows
import PolyMultipliers.GeneratorDeltas
/-! The seed theorem from the family lemma. -/
open Finset Polynomial PolyMultLevels
open scoped Classical
namespace SeedParamCount
variable {B W τ Ch : Type} [Field B] [Fintype B] [Fintype W] [Fintype τ] [Fintype Ch] {Dom : Finset B}
  {ρ w k r As ω d₁ d₂ d₃ : ℕ}

lemma gam_one {n N A : ℕ} (h : N ≤ A) : 2 * N * d₂ * n ≤ gam n N A d₃ d₂ * (A - N + 1) := by
  have : (N : ℝ) ≤ A := by exact_mod_cast h
  rw [← div_le_iff₀ (by linarith)]
  exact le_max_left _ _

lemma gam_nonneg (n N A : ℕ) : 0 ≤ gam n N A d₃ d₂ := le_max_of_le_right (by positivity)

/-- Multipliers whose coefficients are polynomials `cf j i` in the coins. -/
lemma generic {κ' ρ' : ℕ} {Xb : Fin ρ → B[X]} (hX : LinearIndependent B Xb)
    (hd : ∀ j, (Xb j).natDegree ≤ r) {a : Ch → τ → B} (ha : Function.Injective a)
    (cf : Fin ρ → W → MvPolynomial τ B) (h3 : 1 ≤ d₃) (hcf : ∀ j i, (cf j i).totalDegree ≤ d₃)
    (hκ : Fintype.card τ = κ' + (ρ' + 1)) {p : ℝ}
    (hp : ∀ (N : Submodule B (Unit → Dom → B)) (b : Unit → Dom → B) (v : Fin ρ → W → Unit → Dom → B)
      (i : Fin ρ → W), (∀ c : Fin ρ → B, ∑ j, c j • v j (i j) ∈ N → c = 0) →
      Pr (fun χ => b + ∑ j, ∑ i, MvPolynomial.eval (a χ) (cf j i) • v j i ∈ N) ≤ p)
    (hk : 1 ≤ k) (hA : k + 3 * r ≤ As) (hs : Star #Dom (k + r) As (Fintype.card τ) d₃ ω d₁ d₂)
    (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B) :
    Pr (fun χ => ¬ ForAllResponses (k + r) As U₀ U
      (fun _ i => ∑ j, C (MvPolynomial.eval (a χ) (cf j i)) * Xb j) (CommonDenom k r U)) ≤
      (d₂ + 1) * d₁ * d₂ * (gam #Dom (k + r) As d₃ d₂ ^ ρ' * max
        (gam #Dom (k + r) As d₃ d₂ * Fintype.card B ^ κ') (p * Fintype.card Ch)) / Fintype.card Ch := by
  let z : Ch → Fin 1 → W → B[X] := fun χ _ i => ∑ j, C (MvPolynomial.eval (a χ) (cf j i)) * Xb j
  let Ps : Finset Ch := {χ | ¬ ForAllResponses (k + r) As U₀ U (z χ) (CommonDenom k r U)}
  have hb : ∀ χ ∈ Ps, ∃ g : Fin 1 → Unit → B[X], (∀ a c, (g a c).degree < (k + r : ℕ)) ∧
      ∃ S ⊆ agree U₀ U (z χ) g, As ≤ #S ∧ ¬ CommonDenom k r U S := fun χ h => by
    have := (mem_filter.1 h).2
    unfold ForAllResponses at this
    push Not at this
    exact this
  choose! g g1 S S1 S2 S3 using hb
  let v : Fin ρ → W → Unit → Dom → B := fun j i c x => ev (Xb j) x * U i c x
  let Wd : Dom → MvPolynomial τ B := fun x =>
    MvPolynomial.C (U₀ 0 () x) + ∑ j, ∑ i, cf j i * MvPolynomial.C (v j i () x)
  have ev_W : ∀ χ x, MvPolynomial.eval (a χ) (Wd x) =
      U₀ 0 () x + ∑ j, ∑ i, MvPolynomial.eval (a χ) (cf j i) * v j i () x := fun χ x => by
    simp [Wd]
  have ag : ∀ χ, agr (fun x : Dom => (x : B)) Wd (a χ) (g χ 0 ()) = agree U₀ U (z χ) (g χ) := fun χ => by
    ext x
    simp only [agr, agree, mem_filter, mem_univ, true_and, ev_W, Unique.forall_iff,
      z, v, ev_sum, ev_mul, ev_C, sum_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc]
    rw [sum_comm]
    rfl
  have hW : ∀ x, (Wd x).totalDegree ≤ d₃ := fun x =>
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun j _ => MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hcf j i)))
  have key := family (x := fun x : Dom => (x : B)) Subtype.val_injective h3 hW (N := k + r) (A := As)
    (by omega) (by omega) hκ (ω := ω) (d₁ := d₁) (d₂ := d₂) (by simpa using hs) univ Ps (a := a)
    (g := fun χ => g χ 0 ())
    ha.injOn (fun _ _ _ => mem_univ _) (fun χ h => g1 χ h 0 ())
    (fun χ h => by rw [ag]; exact (S2 χ h).trans (card_le_card (S1 χ h)))
    (M := p * Fintype.card Ch) (Γ := gam #Dom (k + r) As d₃ d₂) (fun χ h => ?_)
    (by rw [Fintype.card_coe]; exact gam_one (by omega))
    (by rw [Fintype.card_coe]; exact le_max_right _ _)
  · rw [card_univ] at key
    rw [Pr_def]
    exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)
  · have c0 : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos_iff.2 ⟨χ⟩
    have hn := mt (seeds_denominator (K := B) (AlgebraicClosure B) hX hd (hA.trans (S2 χ h))) (S3 χ h)
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have := hp (RS (k + r) (S χ)) (U₀ 0) v i fun c hc => by
      by_contra c0
      refine hi (fun j => algebraMap B _ (c j)) (fun e => c0 (funext fun j =>
        (algebraMap B (AlgebraicClosure B)).injective (by simpa using congrFun e j))) ?_
      have := RS_map (Algebra.linearMap B (AlgebraicClosure B)) hc
      convert (show Fits _ _ _ from this) using 3 with m x
      simp [v]
    rw [← div_le_iff₀ c0]
    refine le_trans ?_ this
    unfold Pr
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun χ' h' => ?_)) c0.le
    simp only [mem_filter] at h'
    obtain ⟨h1, h2⟩ : χ' ∈ Ps ∧ _ := by simpa only [mem_filter] using h'
    refine mem_filter.2 ⟨mem_univ _, fun _ => g χ' 0 (), fun c => ⟨g1 χ' h1 0 (), fun x hx => ?_⟩⟩
    have := (mem_filter.1 (h2 (ag χ ▸ S1 χ h hx))).2
    rw [ev_W] at this
    simpa [ev] using this.symm

lemma Pr_of_equiv {α β : Type} {i : Fintype α} {j : Fintype β} (e : α ≃ β) {E : β → Prop} {E' : α → Prop}
    (h : ∀ a, E (e a) ↔ E' a) : Pr E = Pr E' := (Pr_equiv e E).symm.trans (Pr_congr h)

lemma seeds_count {V : Type} [AddCommGroup V] [Module B V] (hw : 1 ≤ w) {e : W → Fin w}
    (he : Function.Injective e) (N : Submodule B V) (b : V) (v : Fin ρ → W → V) (i : Fin ρ → W)
    (h : ∀ c : Fin ρ → B, ∑ j, c j • v j (i j) ∈ N → c = 0) :
    Pr (fun χ : Fin ρ → B × B => b + ∑ j, ∑ i, ((χ j).1 * (χ j).2 ^ (e i : ℕ)) • v j i ∈ N) ≤
      (w / Fintype.card B) ^ ρ := by
  have : Nonempty (univ : Finset B) := ⟨⟨0, mem_univ _⟩⟩
  have Q0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have key := seed' (Y := (univ : Finset B)) univ_nonempty (fun _ : Fin ρ => Gen.powers w (univ : Finset B))
    id (fun _ => w / Fintype.card B) (fun _ => by positivity) (fun β => by
      rw [show Nat.card {q // id q = β} = 1 by simp]
      refine fun π hπ => (eta_one univ_nonempty (delta_powers w) π hπ).trans ?_
      rw [card_univ, ← add_div, Nat.cast_pred hw]
      refine div_le_div_of_nonneg_right ?_ Q0.le
      have : (1 : ℝ) ≤ w := by exact_mod_cast hw
      have : (0 : ℝ) ≤ (w - 1) / Fintype.card B := div_nonneg (by linarith) Q0.le
      linarith)
    (fun β i' => ∑ i with e i = i', v β i) (fun q => v q (i q))
    (fun q => Submodule.subset_span ⟨e (i q), sum_eq_single_of_mem (i q) (mem_filter.2 ⟨mem_univ _, rfl⟩)
      fun j hj hn => (hn (he (mem_filter.1 hj).2)).elim⟩) N b h
  let φ : (Gen.powers w (univ : Finset B)).Coins univ ≃ B × B :=
    ⟨fun c => ((c.2 ()).1, c.1.1), fun c => (⟨c.2, mem_univ _⟩, fun _ => ⟨c.1, mem_univ _⟩),
      fun _ => rfl, fun _ => rfl⟩
  rw [prod_const, card_univ, Fintype.card_fin] at key
  refine le_trans (le_of_eq (Pr_of_equiv (Equiv.piCongrRight fun _ : Fin ρ => φ) fun χ => ?_)) key
  refine iff_of_eq (congrArg (fun t => b + t ∈ N) (sum_congr rfl fun j _ => ?_))
  rw [← sum_fiberwise univ e]
  refine sum_congr rfl fun i' _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp [φ, Gen.vec, Matrix.mulVec, dotProduct, (mem_filter.1 hi).2, mul_comm]

theorem seeds {Xb : Fin ρ → B[X]} (hX : LinearIndependent B Xb) (hd : ∀ j, (Xb j).natDegree ≤ r)
    (hρ : 1 ≤ ρ) (hw : 1 ≤ w) {e : W → Fin w} (he : Function.Injective e) (hk : 1 ≤ k)
    (hA : k + 3 * r ≤ As) (hs : Star #Dom (k + r) As (2 * ρ) w ω d₁ d₂)
    (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B) :
    Pr (fun χ : Fin ρ → B × B => ¬ ForAllResponses (k + r) As U₀ U
      (fun _ => seedMult Xb e χ) (CommonDenom k r U)) ≤
      epsSeeds (Fintype.card B) #Dom (k + r) As w ρ d₁ d₂ := by
  have Q0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have key := generic (τ := Fin ρ ⊕ Fin ρ) (κ' := ρ) (ρ' := ρ - 1) (Dom := Dom) hX hd
    (a := fun (χ : Fin ρ → B × B) => Sum.elim (fun j => (χ j).1) fun j => (χ j).2)
    (fun χ χ' h => funext fun j => Prod.ext (congrFun h (.inl j)) (congrFun h (.inr j)))
    (fun j i => MvPolynomial.X (.inl j) * MvPolynomial.X (.inr j) ^ (e i : ℕ)) hw
    (fun j i => (MvPolynomial.totalDegree_mul _ _).trans (by
      have := (e i).2
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]; omega))
    (by simp; omega) (p := (w / Fintype.card B) ^ ρ)
    (fun N b v i h => by simpa using seeds_count hw he N b v i h) hk hA
    (ω := ω) (d₁ := d₁) (d₂ := d₂) (by simpa [two_mul] using hs) U₀ U
  refine le_trans (le_of_eq (Pr_congr fun χ => iff_of_eq ?_)) (key.trans_eq ?_)
  · congr 2
    funext _ i
    simp [seedMult]
  · have e1 : (Fintype.card (Fin ρ → B × B) : ℝ) = Fintype.card B ^ ρ * Fintype.card B ^ ρ := by
      simp [mul_pow]
    have e2 : ((w : ℝ) / Fintype.card B) ^ ρ * (Fintype.card B ^ ρ * Fintype.card B ^ ρ) =
        w ^ ρ * Fintype.card B ^ ρ := by rw [div_pow]; field_simp
    rw [e1, e2, ← max_mul_of_nonneg _ _ (by positivity), epsSeeds]
    field_simp

lemma seedMult_deg {Xb : Fin ρ → B[X]} (hd : ∀ j, (Xb j).natDegree ≤ r) (e : W → Fin w)
    (χ : Fin ρ → B × B) (i : W) : (seedMult Xb e χ i).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hd j)

end SeedParamCount
