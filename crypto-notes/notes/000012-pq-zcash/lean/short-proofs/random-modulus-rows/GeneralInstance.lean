import GeneralStatements
import Statements
/-! compiled_knowledge at a certified row: the hypotheses hold together, and the errors are those of the row. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace RandModGeneral
open ClaimLayer ClaimLayer.LayerProofs
open PolyMultLevels (Split Table Realises S1 Proto)

/-- The error of Theorem 2 at (ζ, π), even for a pair of claims, is at most the ε_6 that rows_hold checks. -/
theorem late_error_le (r : Row) (h : r.Holds) {nθ : ℝ} (hθ : 2 ^ 128 - 2 ^ 64 ≤ nθ) (hθ' : nθ ≤ 2 ^ 128) :
    eps2 (2 ^ 16) r.ℓ (r.μ * r.k₀ + 16 * 8 * r.μ) r.As (r.ρ - 1) (r.ep / 2 ^ 140) +
      max (epsP (2 ^ 128) (r.μ * r.k₀ + 16 * 8 * r.μ) (16 * 8 * r.μ) r.As (r.ρ - 1) 8 ((16 * 8 : ℕ) / nθ))
        (epsM (2 ^ 16) r.ℓ 34 + (r.k₀ + 16 * (2 * 8 - 1) : ℕ) / nθ + 1 / (2 ^ 128 : ℕ)) ≤ bits r.b6 := by
  refine le_trans ?_ h.e6
  have p : (0 : ℝ) < 2 ^ 128 - 2 ^ 64 := by norm_num
  have he : epsM (2 ^ 16) r.ℓ 34 ≤ 2 / (2 ^ 128 - 2 ^ 64) := by
    have : ((r.ℓ.choose 34 * 2 ^ 128 : ℕ) : ℝ) ≤ (2 * (2 ^ 16) ^ 34 : ℕ) := by exact_mod_cast h.sizes.he
    push_cast at this
    rw [epsM, div_le_div_iff₀ (by positivity) p]
    push_cast
    have : (0 : ℝ) ≤ r.ℓ.choose 34 := by positivity
    nlinarith
  unfold eps2 eps6 epsP
  rw [add_assoc _ (1 / _)]
  refine add_le_add le_rfl (max_le (add_le_add le_rfl ?_) ?_)
  · rw [div_mul_eq_mul_div, ← Nat.cast_mul]
    exact div_le_div₀ (by positivity) (by exact_mod_cast le_max_right _ _) p hθ
  · rw [add_comm]
    refine add_le_add le_rfl ?_
    have h1 : ((r.k₀ + 16 * (2 * 8 - 1) : ℕ) / nθ : ℝ) ≤ (r.k₀ + 16 * (2 * 8 - 1) : ℕ) / (2 ^ 128 - 2 ^ 64) := by
      gcongr
    refine (add_le_add he h1).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ p.le
    have : ((r.k₀ + 16 * (2 * 8 - 1) + 2 : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (le_max_left _
      (16 * 8 * badCls (r.μ * r.k₀ + 16 * 8 * r.μ) (16 * 8 * r.μ) r.As (r.ρ - 1) 8))
    refine le_trans (le_of_eq ?_) this
    push_cast; ring

/-- the weight that reads component j₀ -/
noncomputable def unit (K : Type) [Field K] {J : Type} (j₀ j : J) : K := if j = j₀ then 1 else 0

/-- One component of one row is zero: an inner protocol with no rounds that is sound for arrays. -/
theorem toy_S1 {B₀ K J : Type} [Field B₀] [Field K] [Algebra B₀ K] [Fintype J] {H : ℕ} (j₀ : J) :
    S1 (F := K) (fun f : Table B₀ J H => f j₀ = 0) (.done ()) (fun _ => unit K j₀) fun _ => {0} :=
  fun f hf e => hf (by
    have : (f j₀ : B₀[X]).map (algebraMap B₀ K) = 0 := by
      simpa [PolyMultLevels.fold, unit, apply_ite C] using e
    exact Subtype.ext ((Polynomial.map_eq_zero _).1 this))

/-- All hypotheses of compiled_knowledge at once, at every certified row and any strata of its size, with the
errors of the row. -/
theorem compiled_at_row (r : Row) (h : r.Holds) {F B K : Type} [Field F] [Field B] [Field K] [Algebra F B]
    [Algebra F K] [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K]
    (cF : Fintype.card F = 2) (cB : Fintype.card B = 2 ^ 16) (cK : Fintype.card K = 2 ^ 128)
    {St Pt : Type} [Fintype St] [Fintype Pt]
    (pt : St × Pt ↪ B) (cP : Fintype.card (St × Pt) = r.ℓ) :
    ∃ (I : Type) (_ : Fintype I) (σ : Split F B I r.μ)
      (x : First B K (Option (Fin r.dd) × Fin 8) (Fin 8) (Fin r.dd) Unit r.s r.dd),
      ∀ j₀ : (Option (Fin r.dd) × Fin 8) × I,
      ∃ (Φ : _ → B[X] → K) (a : _ → _ → B[X]),
      (∀ ζ : Theta F K, Realises σ ζ.1 (unit _ j₀) (16 * 8 * r.μ) (Φ ζ) (a ζ)) ∧
      ∀ U, Off (bits r.b1) fun o : Coin1 K Unit r.s => ∀ y : Rg o.1, ∃ w, ∀ h : degreeLT K r.k₀,
        Off (bits r.b6) fun t : Unit × Theta F K × (Rg o.1 →ₗ[B] B) => ∀ z : B[X],
          Ends (univ.map pt) (fun c : Coin7 St Pt r.t => c.1.1.image fun a => pt (a, c.2 a)) U
            (r.μ * r.k₀) (2 * 8 - 1) 34 r.As (bits r.b7)
            (h.1 ∈ ({0} : Set _) ∧ z.degree < (r.μ * r.k₀ + 16 * 8 * r.μ : ℕ) ∧ Φ t.2.1 z = h.1.eval t.2.1.1)
            (Agrees (AdjoinRoot.root _) (x.ψ o) y (aeval σ.sg (minpoly F t.2.1.1)) (a t.2.1) t.2.2 z)
            w (arr σ r.k₀ w j₀ = 0) := by
  have r1 : finrank F B = 16 := rank_of_card (by rw [cF, cB])
  have r2 : finrank B K = 8 := rank_of_card (by rw [cK, cB, ← pow_mul])
  have r3 : finrank F K = 2 ^ (6 + 1) := rank_of_card (by rw [cF, cK]; norm_num)
  obtain ⟨σ, -⟩ := split_exists (B₀ := F) (μ := r.μ) (X ^ r.μ : B[X]) (monic_X_pow _) (natDegree_X_pow _)
    h.sizes.hμ
  let x : First B K (Option (Fin r.dd) × Fin 8) (Fin 8) (Fin r.dd) Unit r.s r.dd :=
    ⟨Function.Embedding.refl _, finBasisOfFinrankEq _ _ r2, fun a => Finsupp.single () (a + 1),
      ⟨fun a a' e => Fin.ext (by simpa using Finsupp.single_injective () e), by simp,
        fun a => by rw [Finsupp.sum_single_index rfl]; exact a.2⟩, fun j => X ^ (j : ℕ), fun j => degree_X_pow _⟩
  refine ⟨_, inferInstance, σ, x, fun j₀ => ?_⟩
  choose Φ a hR using fun ζ : Theta F K => realise_exists σ ζ (unit _ j₀)
  have hR' : ∀ ζ, Realises σ ζ.1 (unit _ j₀) (16 * 8 * r.μ) (Φ ζ) (a ζ) := fun ζ => by
    simpa [r1, r2] using hR ζ 0
  refine ⟨Φ, a, hR', fun U => ?_⟩
  have cD : #(univ.map pt) = r.ℓ := by rw [card_map, card_univ, cP]
  have c7 : eps7 r.ℓ r.As r.t ≤ bits r.b7 := le_trans (le_mul_of_one_le_left (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    (le_add_of_nonneg_right (by positivity))) h.e7
  have cov := cov_strata (As := r.As) (t := r.t) pt
  rw [cP] at cov
  have cov' : Cov (univ.map pt) (fun c : Coin7 St Pt r.t => c.1.1.image fun a => pt (a, c.2 a)) r.As
      (bits r.b7) := ⟨cov.1, fun S hS => (cov.2 S hS).trans c7⟩
  have hp : (0 : ℝ) < r.ep / 2 ^ 140 := div_pos (Nat.cast_pos.2 h.pos.2.1) (by norm_num)
  have T := compiled_knowledge (Ξ := Unit) (r := r.ρ - 1) (j₀ := 34) (k := r.μ * r.k₀) (δ := 16 * 8 * r.μ)
    (H := r.k₀) (As := r.As) x σ r1 r2 (by norm_num) (Eq.refl _) (Eq.refl _) h.sizes.i0 h.sizes.hΔ hp cov' (toy_S1 j₀)
    (Φ := fun _ _ => Φ) (a := fun _ _ => a) (fun _ _ => hR') U
  rw [cB, cK, cD, show r.μ * r.k₀ + 16 * 8 * r.μ + 16 * 8 * r.μ + 2 * (r.ρ - 1) =
    r.μ * r.k₀ + 2 * (16 * 8 * r.μ) + 2 * (r.ρ - 1) by omega] at T
  have t1 := ClaimLayer.theta_card r3
  rw [cF, cK] at t1
  have t2 : Fintype.card (Theta F K) ≤ 2 ^ 128 := (Fintype.card_subtype_le _).trans cK.le
  have t3 := late_error_le r h (nθ := Fintype.card (Theta F K))
    (by rw [sub_le_iff_le_add]; exact_mod_cast t1) (by exact_mod_cast t2)
  obtain ⟨Bad, hb, hg⟩ := T
  have e1 := hb.trans h.e1
  refine ⟨Bad, by convert e1 using 2, fun o ho y => ?_⟩
  obtain ⟨w, hw⟩ := hg o ho y
  refine ⟨w, fun g => ?_⟩
  obtain ⟨Bad', hb', hg'⟩ := hw g
  refine ⟨Bad', hb'.trans (le_trans ?_ t3), hg'⟩
  exact add_le_add le_rfl (max_le_max le_rfl (le_add_of_nonneg_right (by norm_num)))

/-- Ends pins the last round: with no witness, the points are accepted with chance at most cov. -/
theorem Ends.sound {B W Ω : Type} [Field B] [Fintype Ω] {Dom : Finset B} {pos : Ω → Finset B} {U : B → W → B}
    {k p j₀ As : ℕ} {cov : ℝ} {ok wit : Prop} {agr w} (h : Ends Dom pos U k p j₀ As cov ok agr w wit) (hw : ¬ wit) :
    Pr (fun ω => ok ∧ ∀ a ∈ pos ω, a ∈ Dom ∧ agr a (U a)) ≤ cov := not_lt.1 fun hc =>
  let ⟨h1, h2⟩ := h.1 Dom hc
  hw (h.2 h1 (h2.trans (card_le_card fun _ ha =>
    mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.2⟩))).1
end RandModGeneral
#print axioms RandModGeneral.compiled_at_row
#print axioms RandModGeneral.Ends.sound
