import MaskedHiding.TopMultilinear
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]
variable (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)
variable [Finite E] [Finite K] [Finite T] (u : In)

theorem one_add_ne {z : K} (h : z ≠ 1) : 1 + z ≠ 0 := fun e =>
  h (by linear_combination e - two0 (K := K))

theorem u12 (hR : P.Rd) (h1 : T1a P c) :
    (unif (Mask s E K)).map (fun x => (w1 P c u x, ab P c u x)) = unif _ :=
  (given_of_shift _ _ (mv2 P c u hR h1)).unif (unif_of_shift _ (mv1 P c u))

theorem blocks_unif (hR : P.Rd) (h : Pass P c ev) :
    (unif (Mask s E K)).map (blocks P c ev u) = unif _ := by
  obtain ⟨h1, hz, h2, h3, h4⟩ := h
  refine UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif (given_of_shift _ _ fun τ => ?_)
    (UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif (given_of_shift _ _ fun τ => ?_)
    (UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (u12 P c u hR h1)))))
  · refine ⟨sh 0 0 0 (Sum.elim (fun p => τ (.inl p) / c.z) (Sum.elim 0 fun p => τ (.inr p) / c.z)),
      fun x => ⟨?_, ?_⟩⟩
    · simp [w1_sh, ab_sh, c0_sh, w2_sh, D2_sh, tab_sh, t0_zero, D1]; rfl
    · funext p
      rcases p with p | p <;> simp [D2_sh, t0_zero, D1, mul_div_cancel₀ _ hz.1]
  · obtain ⟨lo, a, b⟩ := mv6 c ev h4 τ
    refine ⟨sh lo 0 0 0, fun x => ⟨?_, ?_⟩⟩
    · simp [w1_sh, ab_sh, c0_sh, w2_sh, D2_sh, Sv_sh, D1, t0]; rfl
    · simp only [tab_sh, opn_add, Rj_add, a, b]; rfl
  · obtain ⟨pa, a⟩ := mv5 c h3 fun p => τ p / (1 + c.z)
    refine ⟨sh 0 pa 0 0, fun x => ⟨?_, ?_⟩⟩
    · simp [w1_sh, ab_sh, c0_sh, w2_sh, Sv_sh]; rfl
    · funext p; simp [D2_sh, a, mul_div_cancel₀ _ (one_add_ne hz.2)]
  · obtain ⟨π, a⟩ := mv4 P c u τ
    exact ⟨sh 0 0 0 π, fun x => ⟨by simp [w1_sh, ab_sh, c0_sh, Sv_sh], a x⟩⟩
  · obtain ⟨ri, a, b⟩ := mv3 P c h2 τ
    refine ⟨sh 0 0 ri 0, fun x => ⟨by simp [w1_sh, ab_sh], ?_⟩⟩
    simp only [c0, tab_sh, Sv_add, D1_add, dot_add, a, b]; rfl

theorem unif_equiv {Ω A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {μ : Law Ω}
    {φ : Ω → A} (e : A ≃ B) (h : μ.map φ = unif A) : μ.map (fun x => e (φ x)) = unif B :=
  ext_E fun f => by rw [← E_unif_equiv e, ← h]; simp

def reb : ((((((s.I1 → K) × K × K) × (Fin s.w → K) × K) × (s.I2 → K)) × (s.Pa → K)) ×
    (Ro s → T → E) × (Ro s → s.Jn → K)) × (s.Lo ⊕ s.Ri ⊕ s.Cl → K) ≃ Head s E K T × (Pl s → K) where
  toFun b := (((b.1.1.1.1.1.1, b.1.1.1.1.1.2, b.1.1.1.1.2.1, b.1.1.1.2), b.1.1.1.1.2.2, b.1.2),
    Sum.elim (fun p => b.2 (.inl p)) (Sum.elim b.1.1.2 fun p => b.2 (.inr p)))
  invFun a := ((((((a.1.1.1, a.1.1.2.1), a.1.1.2.2.1, a.1.2.1), a.1.1.2.2.2),
    fun p => a.2 (.inr (.inl p))), a.1.2.2), fun p => a.2 (p.map id .inr))
  left_inv b := Prod.ext rfl (funext fun p => by rcases p with p | p <;> rfl)
  right_inv a := Prod.ext rfl (funext fun p => by rcases p with p | p | p <;> rfl)

theorem reb_blocks (x) : reb (blocks P c ev u x) = (head P c ev u x, D2 P c u x c.z) :=
  Prod.ext rfl (funext fun p => by rcases p with p | p | p <;> rfl)

theorem headD_unif (hR : P.Rd) (h : Pass P c ev) :
    (unif (Mask s E K)).map (fun x => (head P c ev u x, D2 P c u x c.z)) = unif _ := by
  have : Nonempty K := ⟨0⟩
  have : Nonempty E := ⟨0⟩
  simpa only [reb_blocks] using unif_equiv reb (blocks_unif P c ev u hR h)

theorem top_complete_identity (h : Complete P c u) (x) (z : K) : (z + z ^ 2) * c2 P c u x
    = dot (A2 c z (pub P c u x)) (D2 P c u x z) + c0 P c u x + z * c.v (pub P c u x) := by
  rw [h x]
  simp only [c2, c0, dot, A2, D2, Pi.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  linear_combination (-(1 + z) * A1 c p * D1 c (tab P u x) p) * two0 (K := K)

theorem zz_ne {z : K} (h0 : z ≠ 0) (h1 : z ≠ 1) : z + z ^ 2 ≠ 0 := by
  rw [show z + z ^ 2 = z * (1 + z) by ring]; exact mul_ne_zero h0 (one_add_ne h1)

theorem c2_eq (h : Complete P c u) {z : K} (h0 : z ≠ 0) (h1 : z ≠ 1) (x) :
    c2 P c u x = c2star P c u x z := by
  rw [c2star, ← top_complete_identity P c u h, mul_div_cancel_left₀ _ (zz_ne h0 h1)]

theorem atPin_D1 (f : Ro s → Pl s → E) (j) : atPin c (D1 c f) j = ∑ ρ, eqw c.zr ρ * Rj c f ρ j := by
  simp only [atPin, D1, Rj, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun ρ _ => sum_congr rfl fun p _ => by simp only [Algebra.smul_def]; ring
theorem opnK_D1 (f : Ro s → Pl s → E) (t) : opnK ev (D1 c f) t = ∑ ρ, opn ev f ρ t • eqw c.zr ρ := by
  simp only [opnK, D1, opn, smul_sum, sum_smul, smul_smul]
  rw [sum_comm]

def recon (a : Head s E K T × (Pl s → K)) : Vw s E K T := (a.1, eqs c a.1 a.2, a.2, opnPi c ev a.1 a.2)

theorem view_recon (hz : T1z c) (x) : view P c ev u x (c2star P c u x c.z)
    = recon c ev (head P c ev u x, D2 P c u x c.z) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun j => ?_) rfl) (Prod.ext rfl (funext fun t => ?_)))
  · show atPin c (piR x) j = (atPin c (D2 P c u x c.z) j
      + (1 + c.z) * ∑ ρ, eqw c.zr ρ * Rj c (tab P u x) ρ j) / c.z
    rw [← atPin_D1, eq_div_iff hz.1]
    simp only [atPin, D2, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    linear_combination (-(1 + c.z) * c.pw j p * D1 c (tab P u x) p) * two0 (K := K)
  · show opnK ev (piR x) t = (opnK ev (D2 P c u x c.z) t
      + (1 + c.z) * ∑ ρ, opn ev (tab P u x) ρ t • eqw c.zr ρ) / c.z
    rw [← opnK_D1, eq_div_iff hz.1]
    simp only [opnK, D2, mul_sum, sum_mul, ← sum_add_distrib, Algebra.smul_def]
    refine sum_congr rfl fun p _ => ?_
    linear_combination (-(1 + c.z) * algebraMap E K (ev t p) * D1 c (tab P u x) p) * two0 (K := K)

theorem ring_ne (h2 : T2 c) : ∃ p, A1 c (.inr (.inr (.inl p))) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
    (show ((0, 1) : K × K) ∈ _ by rw [h2]; trivial)
  have := congrArg Prod.snd hb
  simp [Prod.snd_sum, h] at this

theorem eqs_unif (h : Pass P c ev) (a : Head s E K T) : (unif (Pl s → K)).map (eqs c a) = unif _ := by
  obtain ⟨-, hz, h2, -, h4⟩ := h
  obtain ⟨p, hp⟩ := ring_ne c h2
  refine unif_of_shift _ fun τ => ?_
  set σ1 : Pl s → K := Pi.single (.inr (.inr (.inl p))) (τ.2 * c.z / A1 c (.inr (.inr (.inl p)))) with e1
  obtain ⟨lo, hl⟩ := mvP c ev h4 (fun j => c.z * τ.1 j - atPin c σ1 j)
  refine ⟨σ1 + Sum.elim lo 0, fun D => Prod.ext (funext fun j => ?_) ?_⟩
  · simp only [eqs, atPin_add, hl, Pi.add_apply, Prod.fst_add]
    have := hz.1
    field_simp; ring
  · have a1 : dot (A2 c c.z a.1) σ1 = τ.2 * (c.z + c.z ^ 2) := by
      simp only [dot, e1, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, A2, lamf,
        Sum.elim_inr, Pi.zero_apply]
      field_simp; ring
    have a2 : dot (A2 c c.z a.1) (Sum.elim lo 0) = 0 := by
      simp [dot, Fintype.sum_sum_type, A2, A1_lo, lamf]
    simp only [eqs, dot_add, a1, a2, Prod.snd_add]
    have := zz_ne hz.1 hz.2
    rw [div_add' _ _ _ this]; congr 1; ring

theorem star_sim (hR : P.Rd) (h : Pass P c ev) :
    (unif (Mask s E K)).map (fun x => view P c ev u x (c2star P c u x c.z)) = sim c ev := by
  refine ext_E fun f => ?_
  have := congrArg (fun l => Law.E l fun a => f (recon c ev a)) (headD_unif P c ev u hR h)
  simp only [E_map] at this
  simp only [E_map, view_recon P c ev u h.2.1, this, sim, E_bind]
  rw [E_unif_prod, E_unif_prod (α := Head s E K T)]
  refine E_congr _ fun a => ?_
  have := congrArg (fun l => Law.E l fun b => f (a, b.1, b.2, opnPi c ev a b.2))
    (disint (unif (Pl s → K)) (eqs c a))
  simpa only [E_map, E_bind, eqs_unif P c ev h a, recon] using this

theorem real_sim (hR : P.Rd) (h : Pass P c ev) (hv : Complete P c u) :
    (unif (Mask s E K)).map (fun x => view P c ev u x (c2 P c u x)) = sim c ev := by
  simp only [c2_eq P c u hv h.2.1.1 h.2.1.2, star_sim P c ev u hR h]
end Top
end MaskedHiding
