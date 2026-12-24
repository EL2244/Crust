import ColumnStepInvariants
/-! Column rounds in the product form, and a lemma for the round of zeta; the dual form is in DualColumnRounds. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B F I O : Type} [Field B] [Field F] [Algebra B F] [Finite B] [Fintype I] [Nonempty I]
  {μ H : ℕ} (σ : Split B B I μ) {Dom : Finset B} (S : Finset Dom) (V : Dom → F) (Z : Finset F)
local notation "ι" => algebraMap B F

/-- after the column rounds: off Lζ values ζ, a g₂ that meets the check and passes Θ + 1 points
shows a polynomial G that fits V on them off two fibres of σ, with h = ∑ κ_u G_u -/
def Zeta (H k₂ Θ Lζ : ℕ) (κ : I → F) (W : Dom → F) (Φ : F → B[X] → F) : Prop :=
  ∀ h : F[X], h.degree < H → ∃ bad : Finset Z, #bad ≤ Lζ ∧ ∀ ζ ∉ bad, ∀ g : B[X], g.degree < k₂ →
    Φ ζ g = h.eval ζ.1 → Θ < #(pass3 σ S W ζ g) → ∃ Δ G : F[X], Δ ≠ 0 ∧ Δ.natDegree ≤ 2 ∧
      G.degree < (μ * H : ℕ) ∧ (∀ x ∈ pass3 σ S W ζ g, ev (aeval (σ.sg.map ι) Δ) x ≠ 0 → ev G x = V x) ∧
      h = ∑ u, κ u • cF σ u G

lemma off_card {Δ : F[X]} (h0 : Δ ≠ 0) (h2 : Δ.natDegree ≤ 2) :
    #S ≤ #{x ∈ S | ¬ ev (aeval (σ.sg.map ι) Δ) x = 0} + 2 * μ := by
  have := card_filter_add_card_filter_not (s := S) fun x => ev (aeval (σ.sg.map ι) Δ) x = 0
  have := (zeros_le (D := aeval (σ.sg.map ι) Δ) ((ext σ F).aeval_ne h0) S).trans
    ((natDegree_aeval _ _).trans_le (Nat.mul_le_mul h2 (ext σ F).deg.le))
  omega

variable {S V Z} {k₂ Θ Lζ r a n : ℕ} (h3 : Module.finrank B F = 3) (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
  (hr : #S = Θ + 1 + r) (hL : ((Θ + 1) * r * 3 + (H + 27) + 3).choose 3 ≤ Lζ)
include h3 hZ hr hL

lemma zeta_of (W : Dom → F) (hk : 1 ≤ k₂) (hS : k₂ + r ≤ Θ + 1) (hT : k₂ + 4 * μ ≤ Θ + 1)
    (hd : k₂ ≤ μ * H + 3 * μ) : ∃ L : Finset (Finset Dom × F[X] × F[X]),
    #L ≤ ((Θ + 1) * r * 3 + 3).choose 3 ∧ ∀ (κ : I → F) (y : F[X]) (Ψ : F[X] →ₗ[F] F[X]),
      (∀ x ∈ S, ev y x ≠ 0 ∧ W x = ev y x * V x) → (∀ p, Ψ (σ.sg.map ι * p) = X * Ψ p) →
      (∀ p : F[X], p.degree < (μ * (H + 5) : ℕ) → (Ψ p).degree < (H + 5 : ℕ)) →
      (∀ t ∈ L, t.1 ⊆ S → Θ + 1 ≤ #t.1 → t.2.1 ≠ 0 → t.2.1.natDegree ≤ 2 → t.2.2.degree < (k₂ + 2 * μ : ℕ) →
        (∀ x ∈ t.1, ev (aeval (σ.sg.map ι) t.2.1) x * W x = ev t.2.2 x) → ∀ h : F[X], h.degree < H →
        t.2.1 * h = Ψ t.2.2 → ∃ G : F[X], G.degree < (μ * H : ℕ) ∧
          t.2.2 = aeval (σ.sg.map ι) t.2.1 * y * G ∧ h = ∑ u, κ u • cF σ u G) →
      Zeta σ S V Z H k₂ Θ Lζ κ W fun ζ g => (Ψ (g.map ι)).eval ζ := by
  obtain ⟨φ, hφ⟩ := exists_three h3 (AlgebraicClosure F)
  obtain ⟨L, l1, l2, l3⟩ := zeta3 (k := k₂) (r := r) σ S W h3 hZ hφ hk (by omega) (by omega)
  rw [show #S - r = Θ + 1 by omega] at l1 l3
  refine ⟨L, l1, fun κ y Ψ hy s1 s2 hG h hh => ?_⟩
  obtain ⟨bad, b1, b2⟩ := l3 Ψ h (H + 27 + 1) s1 (by omega) fun t ht =>
    (natDegree_le_pred (n := H + 5) (deg_sub_lt (deg_mul_lt (l2 t ht).2.2.2.1 hh (by omega))
      (s2 _ (deg_lt_mono (l2 t ht).2.2.2.2.1 (by rw [mul_add]; omega))))).trans (by omega)
  refine ⟨bad, b1.trans hL, fun ζ hζ g hg e hc => ?_⟩
  obtain ⟨t, ht, e0, e'⟩ := b2 ζ hζ g (by have := natDegree_le_pred hg; omega) (by omega) e
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := l2 t ht
  obtain ⟨G, g1, g2, g3⟩ := hG t ht a1 (by omega) a3.ne_zero a4 a5 a6 h hh e'
  refine ⟨_, G, a3.ne_zero, a4, g1, fun x h1 h2 => ?_, g3⟩
  rw [← e0] at h1
  have := a6 x h1
  rw [g2, (hy x (a1 h1)).2, ev_mul, ev_mul, ← mul_assoc] at this
  exact (mul_left_cancel₀ (mul_ne_zero h2 (hy x (a1 h1)).1) this).symm

variable {y : O → I → F} {π π' : Proto O} {κ : I → MvPolynomial (Fin n) F} {good : O → Prop}
  (hκ : LinearIndependent F κ) (hg : π.RBR good) (hH : 0 < H)
include hκ hg hH

omit h3 hZ hr hL hκ hg hH in
lemma sumC {l c : I → F} (h : ∑ i, l i • (MvPolynomial.C (c i) : MvPolynomial (Fin 0) F) ≠ 0) :
    ∑ i, c i * l i ≠ 0 := fun e => h (by
  simp only [MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sum, mul_comm (l _), e, map_zero])

/-- **Product form.** -/
theorem col_product (h : Folds a y π π' n κ) (ha : ((Θ + 1) * r * 3 + 3).choose 3 ≤ a)
    (hS : μ * H + 2 * μ + r ≤ Θ + 1) (hT : μ * H + 6 * μ ≤ Θ + 1) : π'.RBR fun o => good o ∧
    Zeta σ S V Z H (μ * H + 2 * μ) Θ Lζ (y o) V fun ζ p => ∑ u, y o u * aeval ζ (σ.cmp p u) := by
  obtain ⟨L, l1, l2⟩ := zeta_of (V := V) σ h3 hZ hr hL V (by have := σ.pos; omega) hS (by omega) (by omega)
  choose vec v0 v1 using colvec (F := F) σ H
  refine (Folds.inv (fun n v => ∀ l ∈ L.image fun t => vec t.2.1 t.2.2, ∑ i, l i • v i ≠ 0)
    (fun n v δ hδ hi => (keep _ hδ hi).imp fun bad b => ⟨b.1.trans (Nat.mul_le_mul_right _
      (card_image_le.trans (l1.trans ha))), b.2⟩) h hg fun l hl e => ?_).mono fun o ho => ⟨ho.1, ?_⟩
  swap
  · convert l2 (y o) 1 (∑ u, y o u • cF σ u) (by simp) (fun p => by simp [cF, lF_sg, mul_sum])
      (fun p hp => ?_) fun t ht _ _ a _ _ _ h hh e => ?_ using 3
    · simp [cF_map, eval_finsetSum, eval_map_algebraMap]
    · rw [LinearMap.sum_apply]
      exact deg_sum_lt _ fun u _ => (degree_smul_le _ _).trans_lt (lF_deg σ _ hp)
    · simpa using v1 _ _ (y o) h a hh (by simpa using e) (sumC (ho.2 _ (mem_image_of_mem _ ht)))
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hl
    exact v0 _ _ (funext (Fintype.linearIndependent_iff.1 hκ _ e))
end ShortAgreementSets
