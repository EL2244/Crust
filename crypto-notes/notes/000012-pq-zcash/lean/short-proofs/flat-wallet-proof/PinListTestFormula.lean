import Support.SeededPinTheorem
import Support.UnequalClassBounds

/-! The main bound `base_bound_gen`, with its formula.  q = |F|, G = F^η, κ = d. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono)

/-- ee ≥ exp(x), stated on partial sums -/
def ExpB (x ee : ℚ) : Prop := ∀ N, ∑ i ∈ range N, x ^ i / i.factorial ≤ ee

lemma expB_quad {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ExpB x (1 + x + x ^ 2) := fun N => by
  have a : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have b : (x : ℝ) ≤ 1 := by exact_mod_cast h1
  have c := (Real.sum_le_exp_of_nonneg a N).trans (Real.exp_bound' a b (n := 2) (by norm_num))
  have : ((∑ i ∈ range N, x ^ i / i.factorial : ℚ) : ℝ) ≤ ((1 + x + x ^ 2 : ℚ) : ℝ) := by
    push_cast
    refine c.trans ?_
    simp [sum_range_succ, Nat.factorial]
    nlinarith [sq_nonneg (x : ℝ)]
  exact_mod_cast this

def wt0 (n : ℕ) (Q ee : ℚ) (σ u : ℕ) : ℚ := ee * (n ^ u / u.factorial) / Q ^ (σ + u)

lemma wt_wt0 {n : ℕ} {Q ee : ℚ} (hQ : 0 < Q) (h : ExpB (n / Q) ee) (t0 σ u : ℕ) :
    wt n Q t0 σ u ≤ wt0 n Q ee σ u := by
  unfold wt wt0
  rw [sum_Ico_eq_sum_range, mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h (t0 - σ - u)) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have a : (n.choose (u + i) : ℚ) ≤ n ^ (u + i) / (u.factorial * i.factorial) :=
    (Nat.choose_le_pow_div _ _).trans (by
      push_cast
      gcongr
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add u i))
  refine (div_le_div_of_nonneg_right a (by positivity)).trans (le_of_eq ?_)
  rw [div_pow]
  field_simp
  ring

lemma wt_ee {n : ℕ} {Q ee : ℚ} (hQ : 1 ≤ Q) (h : ExpB (n / Q) ee) (t0 σ u : ℕ) : wt n Q t0 σ u ≤ ee :=
  (wt_le n hQ t0 σ u).trans (by simpa [wt0] using wt_wt0 (by positivity) h t0 0 0)

lemma wts_cap {n : ℕ} {Q ee mu τ : ℚ} (hQ : 1 ≤ Q) (h : ExpB (n / Q) ee) (t0 D : ℕ) (h0 : 0 < mu)
    (h1 : mu ≤ τ) (h2 : τ ≤ ee) (h3 : ee / τ / Q ^ D ≤ 1) :
    Wts n t0 D Q mu (fun σ u => min τ (wt0 n Q ee σ u)) (ee / τ / Q ^ D) := by
  have t : 0 < τ := h0.trans_le h1
  have e : 0 < ee := t.trans_le h2
  have r : 1 ≤ ee / τ := (one_le_div t).2 h2
  have w0 : ∀ σ u, 0 ≤ wt0 n Q ee σ u := fun _ _ => by unfold wt0; positivity
  refine ⟨fun σ u => le_min t.le (w0 _ _), by gcongr, h3, fun σ u => ?_, fun σ u => ?_⟩
  · rw [mul_one_div, ← mul_div_assoc]
    gcongr
    rcases min_choice τ (wt0 n Q ee σ u) with c | c <;> rw [c]
    · rw [mul_div_cancel₀ _ t.ne']; exact wt_ee hQ h _ _ _
    · exact (wt_wt0 (by positivity) h _ _ _).trans (le_mul_of_one_le_right (w0 _ _) r)
  · rcases min_choice τ (wt0 n Q ee σ u) with c | c <;> rw [c]
    exacts [.inr h1, .inl (wt_wt0 (by positivity) h _ _ _)]

/-- the pin error eps_pin; mm σ u is the m' used in Λ, Em δ ω the seed bound -/
def pinP (q η n κ a t0 D : ℕ) (mm : ℕ → ℕ → ℕ) (ee τ mu al e0 : ℚ) (Em : ℕ → ℚ → ℚ) : ℚ :=
  epsPin q n κ a t0 (q ^ η) (fun σ u => LaFitted q n κ a σ u (mm σ u))
    (fun σ u => min τ (wt0 n (q ^ η) ee σ u)) (ee / τ / (q ^ η) ^ D) e0 Em mu al
/-- the projection error eps_proj -/
def projP (q η n κ a t0 D' s0 : ℕ) (ee mu al : ℚ) : ℚ :=
  (n.choose (κ + t0) : ℚ) / (q ^ η) ^ t0 / (a - t0).choose κ +
    (al + (mu + ee / (q ^ η) ^ min (s0 + 1) D'))

/-- the side conditions on the parameters -/
structure Par (q η n κ a t0 D D' s0 : ℕ) (mm : ℕ → ℕ → ℕ) (ee τ mu al : ℚ) : Prop where
  hD : 2 ≤ D
  hD' : 2 ≤ D'
  ha : κ + t0 ≤ a
  hm : ∀ σ u, σ + u < t0 → σ < mm σ u ∧ mm σ u ≤ 2 * σ + 1 ∧ κ + mm σ u + u ≤ a
  he : ExpB (n / q ^ η) ee
  hal : 0 < al
  hmu : 0 < mu
  h1 : mu ≤ τ
  h2 : τ ≤ ee
  h3 : ee / τ / (q ^ η) ^ D ≤ 1

variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K]

theorem PinOKu.mono {u0 : ℕ} {G : Type} [AddCommGroup G] [Module F G] [Finite G] {Ω : Type} [Fintype Ω]
    {ξ : Ω → J → K} {φ : Ω → J → R → K} {x : ι → F} {v : ι → R → F} {κ a D' σ0 : ℕ} {e g e' g' : ℚ}
    (h : PinOKu u0 G ξ φ x v κ a D' σ0 e g) (h1 : e ≤ e') (h2 : g ≤ g') :
    PinOKu u0 G ξ φ x v κ a D' σ0 e' g' := by
  obtain ⟨bad, a1, a2⟩ := h
  refine ⟨bad, a1.trans h1, fun ω hω y0 => ?_⟩
  obtain ⟨π, b1, b2, b3⟩ := a2 ω hω y0
  exact ⟨π, b1, b2, fun B M _ _ _ _ _ _ θ ψ y mk hθ => (b3 B M θ ψ y mk hθ).trans h2⟩

theorem PinOK.mono {G : Type} [AddCommGroup G] [Module F G] [Finite G] {Ω : Type} [Fintype Ω]
    {ξ : Ω → J → K} {φ : Ω → J → R → K} {x : ι → F} {v : ι → R → F} {κ a D' σ0 : ℕ} {e g e' g' : ℚ}
    (h : PinOK G ξ φ x v κ a D' σ0 e g) (h1 : e ≤ e') (h2 : g ≤ g') :
    PinOK G ξ φ x v κ a D' σ0 e' g' := by
  obtain ⟨bad, a1, a2⟩ := h
  refine ⟨bad, a1.trans h1, fun ω hω y0 => ?_⟩
  obtain ⟨π, b1, b2, b3⟩ := a2 ω hω y0
  exact ⟨π, b1, b2, fun B M _ _ _ _ _ _ θ ψ y mk hθ => (b3 B M θ ψ y mk hθ).trans h2⟩

variable {η κ a t0 D D' s0 : ℕ} {mm : ℕ → ℕ → ℕ} {ee τ mu al : ℚ}

/-- **main bound**, any seed generator -/
theorem base_bound_gen (P : Par (Fintype.card F) η (Fintype.card ι) κ a t0 D D' s0 mm ee τ mu al)
    {Ω : Type} [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K} {δm e0 Em}
    (H : SGen F ξ φ D δm e0 Em) (hδ : κ + 2 * t0 ≤ δm + 2) (x : ι → F) (v : ι → R → F) :
    PinOK (Fin η → F) ξ φ x v κ a D' s0
      (pinP (Fintype.card F) η (Fintype.card ι) κ a t0 D mm ee τ mu al e0 Em)
      (projP (Fintype.card F) η (Fintype.card ι) κ a t0 D' s0 ee mu al) := by
  have c : (Fintype.card (Fin η → F) : ℚ) = Fintype.card F ^ η := by simp
  have hQ : (1 : ℚ) ≤ Fintype.card F ^ η := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have := seeded_deep_pin x v κ a t0 ξ φ (Fin η → F) s0 H hδ P.hD P.hD' P.ha (classBound_mm x v mm P.hm) P.hmu
    P.hal (by rw [c]; exact wts_cap hQ P.he t0 D P.hmu P.h1 P.h2 P.h3)
  rw [c] at this
  refine this.mono le_rfl ?_
  unfold epsProj projP
  gcongr
  exact wt_ee hQ P.he _ _ _

end SampledLists
#print axioms SampledLists.base_bound_gen
#print axioms SampledLists.expB_quad
