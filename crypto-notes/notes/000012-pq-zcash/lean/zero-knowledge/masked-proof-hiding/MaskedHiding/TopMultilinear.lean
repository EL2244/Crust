import MaskedHiding.BlockProofDefs
import MaskedHiding.Sweep
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]
variable (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)

theorem two0 : (2 : K) = 0 := by
  have : (algebraMap (ZMod 2) K) 2 = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rwa [map_ofNat] at this

theorem eqw_sum {m : ℕ} (r : Fin m → K) : ∑ i, eqw r i = 1 := by
  unfold eqw
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun j (b : Bool) => 1 + r j + if b then 1 else 0]
  refine prod_eq_one fun j _ => ?_
  simp only [Fintype.sum_bool]; simp; linear_combination (1 + r j) * two0 (K := K)

def sh (lo : Ro s → s.Lo → E) (pa : Ro s → s.Pa → E) (ri : Ro s → s.Ri → E) (π : Pl s → K) :
    Mask s E K := (0, 0, lo, pa, ri, π)
def t0 (lo : Ro s → s.Lo → E) (pa : Ro s → s.Pa → E) (ri : Ro s → s.Ri → E) (ρ : Ro s) : Pl s → E :=
  Sum.elim (lo ρ) (Sum.elim (pa ρ) (Sum.elim (ri ρ) 0))

variable (u : In) (x : Mask s E K) (lo : Ro s → s.Lo → E) (pa : Ro s → s.Pa → E)
  (ri : Ro s → s.Ri → E) (π : Pl s → K)

theorem tab_sh : tab P u (x + sh lo pa ri π) = tab P u x + t0 lo pa ri := by
  funext ρ p; rcases p with p | p | p | p <;> simp [tab, sh, t0]
theorem t0_zero : t0 (s := s) (E := E) 0 0 0 = 0 := by
  funext ρ p; rcases p with p | p | p | p <;> simp [t0]
theorem piR_sh : piR (x + sh lo pa ri π) = piR x + π := rfl
theorem w1_sh : w1 P c u (x + sh lo pa ri π) = w1 P c u x := by funext i; simp [w1, sh]
theorem ab_sh : ab P c u (x + sh lo pa ri π) = ab P c u x := by simp [ab, sh]
theorem w2_sh : w2 P c u (x + sh lo pa 0 π) = w2 P c u x + fun i => π (.inr (.inl (P.pad2 i))) := by
  funext i; simp [w2, sh, piR, add_assoc]

variable (f g : Ro s → Pl s → E)
theorem Sv_add : Sv P c (f + g) = Sv P c f + Sv P c g := by
  funext l; simp [Sv, add_smul, sum_add_distrib]
theorem D1_add : D1 c (f + g) = D1 c f + D1 c g := by
  funext l; simp [D1, add_smul, sum_add_distrib]
theorem opn_add : opn ev (f + g) = opn ev f + opn ev g := by
  funext l t; simp [opn, mul_add, sum_add_distrib]
theorem Rj_add : Rj c (f + g) = Rj c f + Rj c g := by
  funext l t; simp [Rj, add_smul, sum_add_distrib]
theorem dot_add (a b d : Pl s → K) : dot a (b + d) = dot a b + dot a d := by
  simp [dot, mul_add, sum_add_distrib]
theorem add_dot (a b d : Pl s → K) : dot (a + b) d = dot a d + dot b d := by
  simp [dot, add_mul, sum_add_distrib]
theorem atPin_add (a b : Pl s → K) : atPin c (a + b) = atPin c a + atPin c b := by
  funext j; simp [atPin, mul_add, sum_add_distrib]
theorem A1_lo (p) : A1 c (.inl p) = 0 := by simp [A1, Xf]
theorem A1_pa (p) : A1 c (.inr (.inl p)) = 0 := by simp [A1, Xf]
theorem Sv_t0 : Sv P c (t0 lo pa 0) = 0 := by
  funext l; simp [Sv, Fintype.sum_sum_type, Xf, t0]
theorem c0_t0 : dot (A1 c) (D1 c (t0 lo pa 0)) = 0 := by
  simp [dot, Fintype.sum_sum_type, A1_lo, A1_pa, D1, t0]
theorem Sv_sh : Sv P c (tab P u (x + sh lo pa 0 π)) = Sv P c (tab P u x) := by
  rw [tab_sh, Sv_add, Sv_t0, add_zero]
theorem c0_sh : c0 P c u (x + sh lo pa 0 π) = c0 P c u x := by
  rw [c0, tab_sh, D1_add, dot_add, c0_t0, add_zero, c0]
theorem D2_sh (z) : D2 P c u (x + sh lo pa ri π) z
    = D2 P c u x z + fun p => (1 + z) * D1 c (t0 lo pa ri) p + z * π p := by
  funext p; simp only [D2, tab_sh, D1_add, piR_sh, Pi.add_apply]; ring
theorem pub_sh (h : ∀ p, π (.inr (.inl p)) = 0) : pub P c u (x + sh lo pa 0 π) = pub P c u x := by
  simp only [pub, w1_sh, ab_sh, Sv_sh, w2_sh, h]; congr 3; funext i; simp

theorem mv1 (τ : s.I1 → K) : ∃ σ, ∀ x, w1 P c u (x + σ) = w1 P c u x + τ :=
  ⟨(Function.extend P.padRun τ 0, 0), fun x => by
    funext i; simp [w1, P.padRun.injective.extend_apply, add_assoc]⟩

theorem mv2 (hR : P.Rd) (h1 : T1a P c) (τ : K × K) :
    ∃ σ, ∀ x, w1 P c u (x + σ) = w1 P c u x ∧ ab P c u (x + σ) = ab P c u x + τ := by
  refine ⟨(0, (c.ws P.i0)⁻¹ • τ, 0), fun x => ⟨by funext i; simp [w1], ?_⟩⟩
  have e : ∀ n i, P.ab u x.1 (x.2.1 + (c.ws P.i0)⁻¹ • τ) n i
      = P.ab u x.1 x.2.1 n i + if i = P.i0 then (c.ws P.i0)⁻¹ • τ else 0 := by
    intro n i
    split_ifs with h
    · rw [h, (hR _ _ _ _).1, (hR _ _ _ _).1]
    · rw [add_zero]; exact (hR _ _ _ _).2 _ _ h
  simp only [ab, Prod.fst_add, Prod.snd_add, add_zero, e, smul_add, sum_add_distrib, smul_ite,
    smul_zero, sum_ite_eq', mem_univ, if_true, smul_smul, mul_assoc, mul_inv_cancel₀ h1, mul_one,
    ← sum_smul, c.wc1, one_smul]

theorem ring_mv (b : Fin s.w → Ro s × s.Ri → ZMod 2) :
    let ri : Ro s → s.Ri → E := fun ρ p => ∑ l, b l (ρ, p) • P.θ l
    (∀ l, Sv P c (t0 0 0 ri) l = ∑ q, b l q • c.X q.1 (.inl q.2)) ∧
    dot (A1 c) (D1 c (t0 0 0 ri))
      = ∑ l, P.θ l • ∑ q, b l q • (A1 c (.inr (.inr (.inl q.2))) * eqw c.zr q.1) := by
  intro ri
  constructor
  · intro l
    have : ∀ ρ p, P.θ.repr (ri ρ p) l = b l (ρ, p) := fun ρ p => by
      simp [ri, Finsupp.single_apply]
    simp [Sv, Fintype.sum_sum_type, Xf, t0, this, Fintype.sum_prod_type]
  · simp only [dot, Fintype.sum_sum_type, A1_lo, A1_pa, D1, t0, Sum.elim_inl, Sum.elim_inr, zero_mul,
      sum_const_zero, zero_add, Pi.zero_apply, zero_smul, mul_zero, add_zero, ri, sum_smul, mul_sum,
      smul_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun p _ => ?_
    rw [smul_assoc, mul_smul_comm, mul_smul_comm, smul_comm]

theorem mv3 (h2 : T2 c) (τ : (Fin s.w → K) × K) : ∃ ri : Ro s → s.Ri → E,
    Sv P c (t0 0 0 ri) = τ.1 ∧ dot (A1 c) (D1 c (t0 0 0 ri)) = τ.2 := by
  have : ∀ l, ∃ b : Ro s × s.Ri → ZMod 2, ∑ q, b q • (c.X q.1 (.inl q.2),
      A1 c (.inr (.inr (.inl q.2))) * eqw c.zr q.1) = (τ.1 l, if l = P.l0 then τ.2 else 0) :=
    fun l => (Submodule.mem_span_range_iff_exists_fun _).mp (by rw [h2]; trivial)
  choose b hb using this
  obtain ⟨h, h'⟩ := ring_mv P c b
  refine ⟨fun ρ p => ∑ l, b l (ρ, p) • P.θ l, funext fun l => ?_, ?_⟩
  · rw [h]; simpa [Prod.fst_sum] using congrArg Prod.fst (hb l)
  · rw [h']
    have : ∀ l, ∑ q, b l q • (A1 c (.inr (.inr (.inl q.2))) * eqw c.zr q.1)
      = if l = P.l0 then τ.2 else 0 := fun l => by
        simpa only [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd (hb l)
    simp [this, P.θ0]

theorem mv3' (h2 : TX c) (τ : Fin s.w → K) : ∃ ri : Ro s → s.Ri → E, Sv P c (t0 0 0 ri) = τ := by
  have : ∀ l, ∃ b : Ro s × s.Ri → ZMod 2, ∑ q, b q • c.X q.1 (.inl q.2) = τ l :=
    fun l => (Submodule.mem_span_range_iff_exists_fun _).mp (by rw [h2]; trivial)
  choose b hb using this
  exact ⟨_, funext fun l => ((ring_mv P c b).1 l).trans (hb l)⟩

theorem mv4 (τ : s.I2 → K) : ∃ π, ∀ x, w2 P c u (x + sh 0 0 0 π) = w2 P c u x + τ :=
  ⟨Sum.elim 0 (Sum.elim (Function.extend P.pad2 τ 0) 0), fun x => by
    rw [w2_sh]; simp [P.pad2.injective.extend_apply]⟩

theorem mv5 (h3 : T3 c) (τ : s.Pa → K) : ∃ pa : Ro s → s.Pa → E,
    ∀ p, D1 c (t0 0 pa 0) (.inr (.inl p)) = τ p := by
  have : ∀ p, ∃ b : Ro s → E, ∑ ρ, b ρ • eqw c.zr ρ = τ p :=
    fun l => (Submodule.mem_span_range_iff_exists_fun _).mp (by rw [h3]; trivial)
  choose b hb using this
  exact ⟨fun ρ p => b p ρ, fun p => by simp [D1, t0, hb]⟩

theorem mv6 (h4 : T4 c ev) (τ : (Ro s → T → E) × (Ro s → s.Jn → K)) : ∃ lo : Ro s → s.Lo → E,
    opn ev (t0 lo 0 0) = τ.1 ∧ Rj c (t0 lo 0 0) = τ.2 := by
  choose lo h using fun ρ => h4.1 (τ.1 ρ, τ.2 ρ)
  refine ⟨lo, funext fun ρ => funext fun t => ?_, funext fun ρ => funext fun t => ?_⟩
  · simpa [opn, t0, Fintype.sum_sum_type] using congrFun (congrArg Prod.fst (h ρ)) t
  · simpa [Rj, t0, Fintype.sum_sum_type] using congrFun (congrArg Prod.snd (h ρ)) t

theorem mvP (h4 : T4 c ev) (τ : s.Jn → K) : ∃ h : s.Lo → K, atPin c (Sum.elim h 0) = τ := by
  obtain ⟨h, hh⟩ := h4.1 (0, τ)
  refine ⟨fun p => algebraMap E K (h p), funext fun j => ?_⟩
  have := congrFun (congrArg Prod.snd hh) j
  simpa [atPin, Fintype.sum_sum_type, Algebra.smul_def, mul_comm] using this
end Top
end MaskedHiding
