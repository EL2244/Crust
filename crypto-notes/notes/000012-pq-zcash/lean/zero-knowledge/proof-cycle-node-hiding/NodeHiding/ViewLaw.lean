import NodeHiding.MaskRankFacts
import NodeHiding.ViewDefinitions
/-! view_uniform. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc
variable {P} (W : ℕ → ℕ → K) (c : ℕ → Coin F)

theorem dot_add (a b d : ℕ → F) : dot a (fun p => b p + d p) = dot a b + dot a d := by
  simp only [dot, mul_add, sum_add_distrib]
theorem dot_lin (a b d : ℕ → F) (l : F) : dot a (fun p => b p + l * d p) = dot a b + l * dot a d := by
  simp only [dot, mul_add, sum_add_distrib, mul_sum, mul_left_comm l]
theorem dot_comm (a b : ℕ → F) : dot a b = dot b a := by simp only [dot, mul_comm]

/-- shift the zone by σ and G so that f₁ stays -/
def shf (σ : Fin 52 → Fin 256 → K) : Mask K F := (σ, fun p => - (ff (put σ 0) c p / lam3 c))
def II (μ : Mask K F) : F := dot (W' S P c) (ff (put μ.1 W) c)

variable (μ : Mask K F) (σ : Fin 52 → Fin 256 → K)
theorem shf_f1 (h : lam3 c ≠ 0) : (view S P W c (μ + shf c σ)).f1 = (view S P W c μ).f1 := by
  funext p
  simp only [view, shf, Prod.fst_add, Prod.snd_add, put_add, ff_add, nat_fin, Pi.add_apply]
  field_simp; ring
theorem shf_G {p : ℕ} (h : p < k0) : nat (μ + shf c σ).2 p = nat μ.2 p - ff (put σ 0) c p / lam3 c := by
  simp only [shf, Prod.snd_add, nat_add]
  rw [nat_fun (fun p => - (ff (put σ 0) c p / lam3 c)), if_pos h, sub_eq_add_neg]
theorem add_s [CharP F 2] (τ : Mask K F) (i : Fin 64) :
    (view S P W c (μ + τ)).s i = (view S P W c μ).s i + lam2 c * oo S (put τ.1 0) c i := by
  simp only [view, Prod.fst_add, put_add, ss_add S c _ _ (put_off τ.1)]
theorem fix_s [CharP F 2] (h : ∀ ν p, 64 ≤ p → p < 96 → nat (nat σ ν) p = 0) :
    (view S P W c (μ + shf c σ)).s = (view S P W c μ).s := by
  funext i
  rw [add_s, oo_nil S c, mul_zero, add_zero]
  intro u j a b
  exact (if_pos (by omega)).trans (h _ _ (by omega) (by omega))
theorem shf_II : II S (P := P) W c (μ + shf c σ) = II S (P := P) W c μ + dot (W' S P c) (ff (put σ 0) c) := by
  simp only [II, shf, Prod.fst_add, put_add, ← dot_add, ← ff_add]
theorem fix_II (hZ : P.Z) (h : ∀ ν p, 64 ≤ p → p ≤ 96 → nat (nat σ ν) p = 0) :
    II S (P := P) W c (μ + shf c σ) = II S (P := P) W c μ := by
  rw [shf_II, dot, sum_eq_zero, add_zero]
  intro p _
  by_cases a : p < 256 ∧ (p < 64 ∨ 96 < p)
  · rw [W'_zone S c hZ a.1 a.2, zero_mul]
  · rw [ff_nil c fun ν => ?_, mul_zero]
    rw [row_put0]
    by_cases b : p < 256
    · exact h _ _ (by omega) (by omega)
    · exact nat_ge _ (by omega)
theorem shf_m (hZ : P.Z) (h : ∀ ν p, 64 ≤ p → p ≤ 96 → nat (nat σ ν) p = 0) :
    (view S P W c (μ + shf c σ)).m = sent S P (put μ.1 W) (nat (μ + shf c σ).2) c := by
  have : Agr (put (μ + shf c σ).1 W) (put μ.1 W) := fun u j a => by
    rw [Prod.fst_add, put_add, Pi.add_apply, Pi.add_apply, add_eq_left]
    by_cases b : u < 64
    · exact (if_pos b).trans (h _ _ (by omega) (by omega))
    · exact if_neg b
  funext k
  simp only [view, sent, tv_congr S c hZ this]

variable [Finite K] [Finite F] [CharP F 2]
theorem sweep_mask_view (hZ : P.Z) (h3 : SpanTest c) (h4 : FoldTest K c) {t} (ht : (c 41).t = some t) :
    (unif (Mask K F)).map (fun μ => (((((view S P W c μ).f1, (view S P W c μ).s), II S (P := P) W c μ),
      (view S P W c μ).m), fun j => ((view S P W c μ).U j).1)) = unif _ := by
  have l1 := left_ne_zero_of_mul h3.1
  have l2 := right_ne_zero_of_mul h3.1
  have l3 := h4.1
  obtain ⟨e42, sp⟩ := not_or.mp h4.2
  rw [ne_eq, not_not] at sp
  refine UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif ?_ (UnifGiven.unif
    (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (unif_of_shift _ fun τ => ?_))))
  · obtain ⟨σ, a, b⟩ := exists_cols S t τ
    refine ⟨shf c σ, fun μ => ⟨?_, funext fun j => funext fun ν => ?_⟩⟩
    · have g : ∀ k, nat (μ + shf c σ).2 (pos k) = nat μ.2 (pos k) := fun k => by
        have := pos_rng k
        rw [shf_G c μ σ (by unfold k0; omega), ff_nil c fun ν => (row_put0 ..).trans (a _ _ (by omega)),
          zero_div, sub_zero]
      rw [shf_f1 S W c μ σ l3, fix_s S W c μ σ fun ν p _ _ => a _ _ (by omega),
        fix_II S W c μ σ hZ fun ν p _ _ => a _ _ (by omega), shf_m S W c μ σ hZ fun ν p _ _ => a _ _ (by omega)]
      refine congrArg _ (funext fun k => ?_)
      simp only [view, sent, g]
      rw [tv_G S c _ (nat μ.2) k fun _ _ _ => g _]
    · simp only [view, ht, Option.elim_some, colU, Pi.add_apply, shf, Prod.fst_add, put_add, ← b]
      simp only [hatK, row, Pi.add_apply, add_mul, sum_add_distrib]
  · choose σ a b using fun τ : Pad → F => exists_rows c sp (atPos fun k => - (lam3 c * (τ k / scl c k)))
    have a' : ∀ τ ν p, 64 ≤ p → p ≤ 96 → nat (nat (σ τ) ν) p = 0 := fun τ ν p _ _ =>
      a τ ν p (atPos_off _ (by omega))
    refine given_of_law (unif _) (fun τ => shf c (σ τ)) _ _ (fun μ τ => ?_) fun μ => ?_
    · rw [shf_f1 S W c μ _ l3, fix_s S W c μ _ fun ν p h h' => a' τ _ _ h h'.le, fix_II S W c μ _ hZ (a' τ)]
    · simp only [shf_m S W c μ _ hZ (a' _)]
      refine unif_inj (pads_inj S P c l1 _ (nat μ.2) _ fun τ k => ?_)
      have := pos_rng k
      rw [shf_G c μ _ (by unfold k0; omega), b, if_pos (by omega), atPos_pos]
      field_simp; ring
  · obtain ⟨σ, a, b⟩ := exists_rows c sp fun p => if p = 96 then τ / W' S P c 96 else 0
    refine ⟨shf c σ, fun μ => ⟨?_, ?_⟩⟩
    · rw [shf_f1 S W c μ σ l3, fix_s S W c μ σ fun ν p _ _ => a _ _ (if_neg (by omega))]
    · have : W' S P c 96 ≠ 0 := by rw [W'_96 S c hZ]; exact mul_ne_zero l2 e42
      rw [shf_II, dot, sum_eq_single_of_mem 96 (mem_range.mpr (by norm_num)), b, if_pos (by norm_num), if_pos rfl,
        mul_div_cancel₀ _ this]
      intro p _ e
      rw [b, if_neg e, ite_self, mul_zero]
  · obtain ⟨σ, a⟩ := exists_s S c h3.2 fun i => τ i / lam2 c
    refine ⟨shf c σ, fun μ => ⟨shf_f1 S W c μ σ l3, funext fun i => ?_⟩⟩
    rw [add_s, show (shf c σ).1 = σ from rfl, a, mul_div_cancel₀ _ l2, Pi.add_apply]
  · refine ⟨(0, fun p => τ p / lam3 c), fun μ => funext fun p => ?_⟩
    simp only [view, Prod.fst_add, Prod.snd_add, add_zero, nat_fin, Pi.add_apply]
    field_simp; ring

omit [Finite K] [Finite F]
variable {W} {x : Fin 8 → K}
omit [CharP F 2] in
theorem nat_f1 (h : Sat S P x (put μ.1 W)) :
    nat (view S P W c μ).f1 = fun p => ff (put μ.1 W) c p + lam3 c * nat μ.2 p := by
  funext p
  simp only [view]
  rw [nat_fun fun p => ff (put μ.1 W) c p + lam3 c * nat μ.2 p]
  split_ifs with l
  · rfl
  · rw [nat_ge _ (not_lt.mp l), ff_nil c (D := put μ.1 W) (p := p) fun ν => h.shape (p / 4) _ (.inr (by unfold k0 at l; omega)),
      mul_zero, add_zero]

theorem runc_view (h : Sat S P x (put μ.1 W)) : runc S P x c (view S P W c μ).m (nat (view S P W c μ).s)
    = II S (P := P) W c μ + dot (GG S c) (nat μ.2) := by
  rw [II, ← ident S P h]
  have e : ∀ i ∈ range 64, nat (view S P W c μ).s i = ss S (put μ.1 W) c i := fun i hi => by
    simp only [view]; rw [nat_fun (ss S (put μ.1 W) c), if_pos (mem_range.mp hi)]
  have a : ∑ i ∈ range 64, nn S P c i * nat (view S P W c μ).s i
      = ∑ i ∈ range 64, nn S P c i * ss S (put μ.1 W) c i := sum_congr rfl fun i hi => by rw [e i hi]
  have b : ∀ n, ∑ i ∈ range 64, ι S.x ^ i * nat (view S P W c μ).s i ^ 2 ^ n
      = ∑ i ∈ range 64, ι S.x ^ i * ss S (put μ.1 W) c i ^ 2 ^ n := fun n => sum_congr rfl fun i hi => by rw [e i hi]
  simp only [runc, a, b]
  simp only [view]

theorem eq1_view (h : Sat S P x (put μ.1 W)) : Eq1 S P x c (view S P W c μ) := by
  have : W1 S P c = fun p => GG S c p + lam3 c * W' S P c p := funext fun p => add_comm _ _
  rw [Eq1, runc_view S c μ h, nat_f1 S c μ h, dot_lin, this, dot_comm, dot_lin, dot_comm _ (nat μ.2), dot_lin,
    II, dot_comm _ (GG S c), dot_comm _ (GG S c), dot_comm _ (W' S P c), dot_comm _ (W' S P c)]
  simp only [view]
  ring

omit [CharP F 2] in
theorem eq2_view (h : Sat S P x (put μ.1 W)) {t} (ht : (c 41).t = some t) : Eq2 S c t (view S P W c μ) := by
  intro j
  rw [nat_f1 S c μ h]
  simp only [view, ht, Option.elim_some, colU]
  rw [← sum_range fun ν => eqn 6 (ϑ c) ν * ι (hatK S (row (put μ.1 W) ν) (t j)),
    sum_subset (range_mono (show 52 ≤ 2 ^ 6 by norm_num)) fun ν _ l => ?_]
  · simp only [hatF, hatK, ff, ext_top, add_mul, sum_add_distrib, mul_sum, sum_mul, map_sum, map_mul, mul_assoc]
    rw [add_comm, sum_comm]
  · have : ∀ p, row (put μ.1 W) ν p = 0 := fun p => h.shape _ _ (.inl (by have := mt mem_range.mpr l; omega))
    simp only [hatK, this, zero_mul, sum_const_zero, map_zero, mul_zero]

omit [CharP F 2] in
theorem fill_core {t} {v : Vw K F} (l : lam3 c ≠ 0) (a : Eq1 S P x c v) (b : Eq2 S c t v) :
    fill S P x c t (core v) = v := by
  refine Vw.ext rfl rfl rfl ?_ rfl (funext fun j => Prod.ext rfl ?_) <;> simp only [fill, core]
  · rw [a]; field_simp; ring
  · rw [b j]; field_simp; ring

theorem core_unif [Finite K] [Finite F] (hZ : P.Z) (h : Sat S P x W) (h3 : SpanTest c) (h4 : FoldTest K c) {t}
    (ht : (c 41).t = some t) : (unif (Mask K F)).map (fun μ => core (view S P W c μ)) = unif _ := by
  let g : ((((Fin k0 → F) × (Fin 64 → F)) × F) × (Pad → F)) × (Fin 48 → Fin 52 → K) → Core K F := fun q =>
    (q.1.1.1.1, q.1.1.1.2, q.1.2,
      dot (GG S c) (nat q.1.1.1.1) - lam3 c * (runc S P x c q.1.2 (nat q.1.1.1.2) - q.1.1.2), q.2)
  have l := h4.1
  have bj : Function.Bijective g := by
    constructor
    · rintro ⟨⟨⟨⟨f, s⟩, I⟩, m⟩, U⟩ ⟨⟨⟨⟨f', s'⟩, I'⟩, m'⟩, U'⟩ e
      simp only [g, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, e, rfl⟩ := e
      rw [sub_right_injective (mul_left_cancel₀ l (sub_right_injective e))]
    · rintro ⟨f, s, m, E, U⟩
      refine ⟨⟨⟨⟨⟨f, s⟩, runc S P x c m (nat s) - (dot (GG S c) (nat f) - E) / lam3 c⟩, m⟩, U⟩, ?_⟩
      simp only [g, sub_sub_cancel, mul_div_cancel₀ _ l]
  rw [← unif_bij bj, ← sweep_mask_view S W c hZ h3 h4 ht]
  refine ext_E fun f => ?_
  simp only [E_map]
  refine E_congr _ fun μ => congrArg f ?_
  simp only [g, core, runc_view S c μ (sat_put S hZ h _), nat_f1 S c μ (sat_put S hZ h _), dot_lin,
    add_sub_cancel_left, add_sub_cancel_right]
  simp only [view]

theorem view_law [Finite K] [Finite F] (hZ : P.Z) (h : Sat S P x W) (h3 : SpanTest c) (h4 : FoldTest K c) {t}
    (ht : (c 41).t = some t) : (unif (Mask K F)).map (view S P W c) = sampler S P x c t := by
  rw [sampler, ← core_unif S c hZ h h3 h4 ht]
  refine ext_E fun f => ?_
  simp only [E_map, fill_core S c h4.1 (eq1_view S c _ (sat_put S hZ h _)) (eq2_view S c _ (sat_put S hZ h _) ht)]
end NodeHiding
