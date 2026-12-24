import LayoutProtocol.LayoutKnowledge
/-! Column knowledge at certified rows. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

lemma knows_mono {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {n : Inner F K W J I V' dl}
    {τ : K →ₗ[B] B} {𝓘 : Finset W} {iM : W} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt t} {As p e : ℕ}
    {ε ε' : ℕ → ℝ} (h : Knows x y n τ 𝓘 iM pt draw As p e ε) (h1 : ε 1 ≤ ε' 1) (h2 : ε 2 ≤ ε' 2)
    (h3 : ε 3 ≤ ε' 3) (h4 : ε 4 ≤ ε' 4) (h5 : ε 5 ≤ ε' 5) (h6 : ε 6 ≤ ε' 6) (h7 : ε 7 ≤ ε' 7) :
    Knows x y n τ 𝓘 iM pt draw As p e ε' := fun U => (h U).mono h1 fun _ h η =>
  let ⟨w, h⟩ := h η
  ⟨w, h.mono h2 fun _ h P => (h P).mono h3 fun _ h P => (h P).mono h4 fun _ h P => (h P).mono h5
    fun _ h v v₀ => let ⟨Y, h⟩ := h v v₀; ⟨Y, h.mono h6 fun _ h z A H => h z A (h7.trans_lt H)⟩⟩

lemma rank_of_card {E E' : Type} [Field E] [Field E'] [Algebra E E'] [Fintype E] [Fintype E'] {a : ℕ}
    (h : Fintype.card E' = Fintype.card E ^ a) : finrank E E' = a :=
  Nat.pow_right_injective Fintype.one_lt_card ((Module.card_eq_pow_finrank (K := E) (V := E')).symm.trans h)

theorem modulus_row_knowledge_b16 (r : Row) (hr : r.Holds) (hF : Fintype.card F = 2) (hB : Fintype.card B = 2 ^ 16)
    (hK : Fintype.card K = 2 ^ 128) (x : First B K W L G V r.s r.dd) (y : Layout F B J r.μ r.k₀)
    (n : Inner F K W J I V' 8) {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B)
    (hℓ : Fintype.card (St × Pt) = r.ℓ) (draw : Ω → Coin7 St Pt r.t) (hd : Near draw (1 + 1 / 2 ^ r.fb)) :
    Knows x y n τ 𝓘 iM pt draw r.As 15 34 (r.errs n.dg fun i => #(n.D i)) := by
  have r1 : finrank F B = 16 := rank_of_card (by rw [hF, hB])
  have r2 : finrank B K = 8 := rank_of_card (by rw [hK, hB, ← pow_mul])
  have r3 : finrank F K = 2 ^ (6 + 1) := rank_of_card (by rw [hF, hK]; norm_num)
  have hθ : (2 ^ 128 - 2 ^ 64 : ℝ) ≤ Fintype.card (Theta F K) := by
    have := theta_card r3
    rw [hF, hK] at this
    rw [sub_le_iff_le_add]
    exact_mod_cast this
  have hp : (0 : ℝ) < r.ep := by exact_mod_cast hr.pos.2.1
  have := modulus_row_knowledge x y n hτ 𝓘 iM pt draw (As := r.As) (mm := r.ρ - 1) (e := 34) (ε' := r.ep / 2 ^ 140)
    (by positivity) (by norm_num) hθ (by positivity) hd (by rw [r1, r2, hB, hK, hℓ]; exact hr.sizes)
  rw [r1, r2, hB, hK, hℓ] at this
  refine knows_mono this hr.e1 ?_ ?_ ?_ ?_ hr.e6 hr.e7 <;> simp only [errs, Row.errs] <;> norm_num
end ClaimLayer.LayerProofs
