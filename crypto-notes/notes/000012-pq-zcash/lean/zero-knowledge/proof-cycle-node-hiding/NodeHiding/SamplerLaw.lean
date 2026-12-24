import NodeHiding.SamplerStrategy
import MaskedHiding.TopStatements
/-! The law of sampler_law is that of the sampler; tests of the two span conditions. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] (S : Setup K F)
  {P : Circ F} {x : Fin 8 → K} {W : ℕ → ℕ → K} {c : ℕ → Coin F} {a b b' : K}
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc

/-- simP has no table among its arguments and is defined for all x -/
theorem sampler_law_table_free (hZ : P.Z) (h : Sat S P x W) {R : Type} (ν : Law R) (Γ : R → List (Vw K F) → Coin F) :
    (ν.bind fun r => (unif (Mask K F)).map fun μ => (r, trace (InCut S) (prover S P W μ) (Γ r) 43))
      = ν.bind fun r => (unif (Core K F × F)).map fun q => (r, trace (InCut S) (simP S P x q) (Γ r) 43) :=
  MaskedHiding.HidingStatements.equal_traces _ _ _ _ _ _ (fun cs g _ => sim_pre S hZ h cs g) ν Γ

omit [Finite K] [Finite F] in
/-- if the values 𝗆 do not span, s'_i misses a value -/
theorem needs_span (h1 : lam1 c * lam2 c ≠ 0) (h : ¬ SpanTest c) (i : Fin 64) : ∃ v, ∀ μ, (view S P W c μ).s i ≠ v := by
  obtain ⟨w, hw⟩ := not_forall.mp fun a => h ⟨h1, (AddSubgroup.eq_top_iff' _).mpr a⟩
  refine ⟨(view S P W c 0).s i + lam2 c * w, fun μ e => hw ?_⟩
  rw [← zero_add μ, add_s] at e
  exact mul_left_cancel₀ (right_ne_zero_of_mul h1) (add_left_cancel e) ▸ oo_mem S μ.1 i

/-- ϑ in K (a bad ϑ): a'₁ and f₁ together show whether a word is zero -/
theorem leak_theta (h : ∀ e, ϑ c e ∈ (algebraMap K F).fieldRange) (h1 : lam1 c ≠ 0)
    (h3 : lam3 c / lam1 c ∉ (algebraMap K F).fieldRange) (n : a ≠ 0) :
    (unif (Mask K F)).map (view S toy (tb x 0 b) c) ≠ (unif (Mask K F)).map (view S toy (tb x a b') c) := by
  have e : ∀ a b μ, let v := view S toy (tb x a b) c μ
      lam3 c / lam1 c * v.m (n4 1 false) - v.f1 ⟨204, by norm_num [k0]⟩
        = lam3 c / lam1 c * algebraMap K F a - ff (put μ.1 (tb x a b)) c 204 := fun a b μ => by
    simp only [view, sent, tv, scl, show pos (n4 1 false) = 204 from rfl, Bool.toNat_false, Fin.val_one, va_tb]
    field_simp; ring
  refine law_ne (fun v => lam3 c / lam1 c * v.m (n4 1 false) - v.f1 ⟨204, by norm_num [k0]⟩
    ∈ (algebraMap K F).fieldRange) (fun μ => eq_true ?_) (fun μ => eq_false fun q => h3 ?_) (by simp)
  · rw [e, map_zero, mul_zero]; exact sub_mem (zero_mem _) (ff_mem h _)
  · rw [e] at q
    have := div_mem (add_mem q (ff_mem (W := put μ.1 (tb x a b')) h 204)) (RingHom.mem_fieldRange_self _ a)
    rwa [sub_add_cancel, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr n)] at this

omit [Finite K] [Finite F] in
/-- eq(ϑ, 42) = 0 and ς = ς' = 0: the view shows ⟨𝖶', f⟩ of the table, free of the masks -/
theorem leak_row42 (hZ : P.Z) (h : Sat S P x W) (h0 : eqn 6 (ϑ c) 42 = 0) (h1 : ∀ n, ς c n = 0) (μ : Mask K F) :
    let v := view S P W c μ
    v.E0 - dot (GG S c) (nat v.f1) + lam3 c * runc S P x c v.m (nat v.s) = lam3 c * dot (W' S P c) (ff W c) := by
  have e : II S (P := P) W c μ = dot (W' S P c) (ff W c) := by
    simp only [II, dot]
    refine sum_congr rfl fun p _ => ?_
    by_cases a : p < 256
    · have : W' S P c p = 0 := by
        by_cases b : p = 96
        · rw [b, W'_96 S c hZ, h0, mul_zero]
        · have : ∀ ν, row (WW S P c) ν p = 0 := fun ν => by
            simp only [row, WW, h1, Γ_zone S c hZ (show p / 4 < 64 by omega), zero_mul, add_zero,
              zero_pow (pow_pos two_pos _).ne', sum_const_zero, zero_add]
            exact if_neg (by omega)
          simp only [W', this, ext_nil]
      rw [this, zero_mul, zero_mul]
    · simp only [ff, row_put, if_neg a]
  intro v
  rw [runc_view S c μ (sat_put S hZ h _), nat_f1 S c μ (sat_put S hZ h _), dot_lin, e]
  simp only [v, view]
  ring

/-- words of the wire (root 4, paths of 13 digests, tail 3,737), of a pool object, of the uniform part -/
theorem wire_count : (4 + (55 + 8 - 1)) + 3 * Fintype.card Pad + 3 * 64 + 3 * 2 + 48 * (8 + 55) + 48 * (13 * 4)
    + 3737 + 2 = 9943 ∧ 8 * (9943 + 3 * (54 + 1)) = 80864 ∧ 3 * (k0 + 64 + 140 + 1) + 52 * 48 = 50727 ∧
    n0 = 48 * 2 ^ 13 := by rw [pad_card]; norm_num

end NodeHiding.HidingResults
