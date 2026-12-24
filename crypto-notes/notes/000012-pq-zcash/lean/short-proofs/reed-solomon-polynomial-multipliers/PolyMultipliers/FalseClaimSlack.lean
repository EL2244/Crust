import PolyMultipliers.PointBound
/-! How many points a false claim can pass. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B₀ B F I R : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ F] [Fintype I] [Fintype R] {μ : ℕ} {σ : Split B₀ B I μ} {Dom : Finset B}
  {ζ : F} {y : R × I → F} {d : ℕ} {Φ : B[X] → F} {Mu : R → B[X]}

theorem slack (hR : Realises σ ζ y d Φ Mu) {T : Finset Dom}
    (onto : ∀ v, ∃ p : B[X], p.degree < #T ∧ Φ p = v) (U : R → Dom → B) (v : F) :
    ∃ g₂ : B[X], g₂.degree < #T ∧ Φ g₂ = v ∧ #T - finrank B₀ F ≤ #(passing T U Mu g₂) := by
  have inj : Set.InjOn (Subtype.val : Dom → B) T := Subtype.val_injective.injOn
  let g₀ := Lagrange.interpolate T Subtype.val fun x => ∑ i, ev (Mu i) x * U i x
  let A : Set F := {e | ∃ a, ∃ x ∈ T, e = Φ (C a * Lagrange.basis T Subtype.val x)}
  obtain ⟨f, hf, hsp, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq B₀ A
  choose a x hx he using hf
  obtain ⟨p, hp, hv⟩ := onto (v - Φ g₀)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B₀).1
    (show v - Φ g₀ ∈ Submodule.span B₀ (Set.range f) by
      rw [hsp, ← hv, Lagrange.eq_interpolate inj hp, Lagrange.interpolate_apply, hR.sum]
      exact Submodule.sum_mem _ fun x hx => Submodule.subset_span ⟨_, x, hx, rfl⟩)
  refine ⟨g₀ + ∑ t, aeval σ.sg (C (c t)) * (C (a t) * Lagrange.basis T Subtype.val (x t)),
    deg_add_lt (Lagrange.degree_interpolate_lt _ inj) (deg_sum_lt _ fun t _ => ?_), ?_, ?_⟩
  · refine deg_mul_lt (d := 0) (by rw [natDegree_aeval]; simp)
      (deg_mul_lt (d := 0) (n := #T) (by simp) ?_ le_rfl) le_rfl
    rw [Lagrange.degree_basis inj (hx t)]
    have := card_pos.2 ⟨_, hx t⟩
    exact_mod_cast Nat.sub_lt this one_pos
  · rw [hR.add, hR.sum, ← eq_sub_iff_add_eq', ← hc]
    exact sum_congr rfl fun t _ => by rw [hR.semi, aeval_C, he, Algebra.smul_def]
  · have h1 : #(univ.image x) ≤ finrank B₀ F :=
      card_image_le.trans (by simpa using Submodule.finrank_le _)
    refine le_trans (Nat.sub_le_sub_left h1 _) ((le_card_sdiff _ _).trans (card_le_card ?_))
    intro u hu
    obtain ⟨h2, h3⟩ := mem_sdiff.1 hu
    refine mem_filter.2 ⟨h2, ?_⟩
    rw [ev_add, ev_sum, sum_eq_zero, add_zero]
    · exact Lagrange.eval_interpolate_at_node _ inj h2
    · intro t _
      have : ev (Lagrange.basis T Subtype.val (x t)) u = 0 :=
        Lagrange.eval_basis_of_ne (v := Subtype.val) (fun e => h3 (mem_image.2 ⟨t, mem_univ _, e⟩)) h2
      simp [this]

theorem slack_dual (σ : Split B₀ B I μ) {τ : B →ₗ[B₀] B₀} {bs : I → B[X]} (hb : σ.IsDual τ bs)
    (hζ : IsGenerator B₀ ζ) (y : R × I → F) {H : ℕ} (hH : 0 < H) {T : Finset Dom}
    (hT : #T = μ * H + finrank B₀ F * μ - 1) (U : R → Dom → B) (v : F) :
    ∃ g₂ : B[X], g₂.degree < (μ * H + finrank B₀ F * μ - 1 : ℕ) ∧ aeval ζ (σ.lam τ g₂) = v ∧
      μ * H + finrank B₀ F * μ - 1 - finrank B₀ F ≤ #(passing T U (σ.multiplier bs y ζ) g₂) := by
  rw [← hT]
  refine slack (realises_dual σ hζ hb y) (fun e => ?_) U v
  have : Nontrivial (degreeLT B μ) := ⟨⟨⟨1, mem_degreeLT.2 (by simpa using σ.pos)⟩, 0,
    fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  obtain ⟨u⟩ := σ.b.index_nonempty
  have h := realises_dual σ hζ hb (fun _ : Unit × I => e)
  refine ⟨_, deg_mul_lt (h.deg ()) (σ.b_deg u) ?_, h.weight () u⟩
  rw [hT, padded_degree_eq σ]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hH) _
end PolyMultLevels
