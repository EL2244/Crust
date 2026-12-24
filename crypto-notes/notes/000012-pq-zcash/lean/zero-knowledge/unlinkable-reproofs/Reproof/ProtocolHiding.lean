import Reproof.ProtocolMasks
import Reproof.ProtocolCausality
/-! The checks of step 10 hold, and on good challenges the view is a function of a uniform tuple. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Protocol.Setup
open Law Pad
variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F J) (P : Constraints F)
local notation "ι" => algebraMap K F
attribute [local irreducible] tot dotp encK ext bsum ς' fW Ω Ω' Ξ θ sent
variable (W : ℕ → ℕ → K) (c : ℕ → S.Ch) (μ : S.Mask) (Y : Fin S.nr → Fin 256 → K)

/-- shift the zone by Y, and G so that f₁ stays -/
def shf : S.Mask := (Y, fun p => - (S.fW (S.put Y 0) c p / S.lam₃ c))
/-- φ = ⟨f_W, Ω'⟩ -/
def φ : F := S.dotp (S.fW (S.put μ.1 W) c) (S.Ω' P c)

theorem shf_f₁ (h : S.lam₃ c ≠ 0) : (S.all P W c (μ + S.shf c Y)).f₁ = (S.all P W c μ).f₁ := by
  funext p
  simp only [all, shf, Prod.fst_add, Prod.snd_add, put_add, fW_add, nat_fin, Pi.add_apply]
  field_simp; ring
omit [CharP F 2] in
theorem shf_G {p : ℕ} (h : p < 256) :
    nat (μ + S.shf c Y).2 p = nat μ.2 p - S.fW (S.put Y 0) c p / S.lam₃ c := by
  simp only [shf, Prod.snd_add, nat_add]
  rw [nat_fun (fun p => - (S.fW (S.put Y 0) c p / S.lam₃ c)), if_pos (h.trans_le S.cube.1), sub_eq_add_neg]
theorem shf_s (i : Fin 64) : (S.all P W c (μ + S.shf c Y)).s i
    = (S.all P W c μ).s i + S.lam₂ c * S.bsum (S.put Y 0) (S.ϖ c) i := by
  simp only [all, shf, Prod.fst_add, put_add, ς'_add]
theorem fix_s (h : ∀ q p, 64 ≤ p → p < 96 → S.put Y 0 q p = 0) :
    (S.all P W c (μ + S.shf c Y)).s = (S.all P W c μ).s := by
  funext i
  rw [shf_s, S.bsum_nil fun q p n => h q p (S.ϖ_rng c n).1 (S.ϖ_rng c n).2, mul_zero, add_zero]
theorem shf_φ : S.φ P W c (μ + S.shf c Y) = S.φ P W c μ + S.dotp (S.fW (S.put Y 0) c) (S.Ω' P c) := by
  simp only [φ, shf, Prod.fst_add, put_add, ← dotp_add, ← fW_add]
theorem fix_φ (h : ∀ q p, 64 ≤ p → p ≤ 96 → S.put Y 0 q p = 0) :
    S.φ P W c (μ + S.shf c Y) = S.φ P W c μ := by
  rw [shf_φ, dotp, sum_eq_zero, add_zero]
  intro p _
  by_cases a : p < 256 ∧ (p < 64 ∨ 96 < p)
  · rw [S.Ω'_nil P c a.1 a.2, mul_zero]
  · rw [S.fW_nil c fun q => ?_, zero_mul]
    by_cases b : p < 256
    · exact h _ _ (by omega) (by omega)
    · exact if_neg b
theorem shf_m (h : ∀ q p, 64 ≤ p → p ≤ 96 → S.put Y 0 q p = 0) :
    (S.all P W c (μ + S.shf c Y)).m = S.sent P (S.put μ.1 W) (nat (μ + S.shf c Y).2) c := by
  have : ∀ q p, 256 ≤ p ∨ (64 ≤ p ∧ p ≤ 96) → S.put (μ + S.shf c Y).1 W q p = S.put μ.1 W q p := fun q p a => by
    rw [Prod.fst_add, put_add, Pi.add_apply, Pi.add_apply, add_eq_left]
    rcases a with a | a
    · exact if_neg (by omega)
    · exact h _ _ a.1 a.2
  funext κ
  simp only [all, sent, S.plain_congr P c this]

/-- f₁, ς', φ, the padded values, and the first n_r entries of the opened leaves -/
abbrev Core := ((((Fin S.pmax → F) × (Fin 64 → F)) × F) × (S.Pd → F)) × (Fin S.t → Fin S.nr → K)
def core : S.Core :=
  let v := S.all P W c μ
  ((((v.f₁, v.s), S.φ P W c μ), v.m), fun i => (v.U i).1)

theorem core_unif [Finite K] [Finite F] (g : S.GoodC P c) : (unif S.Mask).map (S.core P W c) = unif _ := by
  have l3 := g.lam₃
  choose Yp a b using fun τ : S.Pd → F =>
    S.exists_rows c g.rows (S.atPos fun κ => - (S.lam₃ c * (τ κ / S.scl c κ)))
  have a' : ∀ τ q p, p ≤ 96 → S.put (Yp τ) 0 q p = 0 := fun τ q p _ => a τ q p (S.atPos_off _ (by omega))
  refine pair_shift (fun τ => ?_) (pair_unif (unif _) (fun τ => S.shf c (Yp τ)) (fun μ τ => ?a) (fun μ => ?b)
    (pair_shift (fun τ => ?_) (pair_shift (fun τ => ?_) (unif_shift _ fun τ => ?_))))
  case a =>
    rw [S.shf_f₁ P W c μ _ l3, S.fix_s P W c μ _ fun q p _ h => a' τ q p h.le,
      S.fix_φ P W c μ _ fun q p _ => a' τ q p]
  case b =>
    simp only [fun τ => S.shf_m P W c μ _ fun q p _ => a' τ q p]
    refine unif_bij (Finite.injective_iff_bijective.mp (S.pads_inj P c g.lam₁ _ (nat μ.2) _ fun τ κ => ?_))
    have := S.pos_rng κ
    rw [S.shf_G c μ _ this.2, b, if_pos this.2, atPos_pos]
    field_simp; ring
  all_goals clear a a' b
  · obtain ⟨Y, a, b⟩ := S.exists_cols c τ
    refine ⟨S.shf c Y, fun μ => ⟨?_, funext fun j => funext fun q => ?_⟩⟩
    · have e : ∀ κ, nat (μ + S.shf c Y).2 (S.pos κ) = nat μ.2 (S.pos κ) := fun κ => by
        have := S.pos_rng κ
        rw [S.shf_G c μ Y this.2, S.fW_nil c fun q => a _ _ (by omega), zero_div, sub_zero]
      rw [S.shf_f₁ P W c μ Y l3, S.fix_s P W c μ Y fun q p h _ => a _ _ h,
        S.fix_φ P W c μ Y fun q p h _ => a _ _ h, S.shf_m P W c μ Y fun q p h _ => a _ _ h]
      refine congrArg _ (funext fun κ => ?_)
      simp only [all, sent, e]
      rw [S.plain_G P c _ (nat μ.2) κ fun _ _ _ => e _]
    · simp only [all, col, Pi.add_apply, shf, Prod.fst_add, put_add, ← b]
      simp only [encK, Pi.add_apply, add_mul, sum_add_distrib]
  · obtain ⟨Y, a, b⟩ := S.exists_rows c g.rows fun p => if p = 96 then τ / S.Ω' P c 96 else 0
    refine ⟨S.shf c Y, fun μ => ⟨?_, ?_⟩⟩
    · rw [S.shf_f₁ P W c μ Y l3, S.fix_s P W c μ Y fun q p _ _ => a _ _ (if_neg (by omega))]
    · have : S.Ω' P c 96 ≠ 0 := by rw [Ω'_star]; exact mul_ne_zero (mul_ne_zero g.v₁ g.lam₂) g.qs
      rw [shf_φ, S.dotp_single _ _ (p := 96) (by have := S.cube.1; omega), b, if_pos (by norm_num), if_pos rfl,
        div_mul_cancel₀ _ this]
      intro p e
      rw [b, if_neg e, ite_self, zero_mul]
  · obtain ⟨Y, a⟩ := S.exists_bits c g.bits fun i => τ i / S.lam₂ c
    refine ⟨S.shf c Y, fun μ => ⟨S.shf_f₁ P W c μ Y l3, funext fun i => ?_⟩⟩
    rw [shf_s, a, mul_div_cancel₀ _ g.lam₂, Pi.add_apply]
  · refine ⟨(0, fun p => τ p / S.lam₃ c), fun μ => funext fun p => ?_⟩
    simp only [all, Prod.fst_add, Prod.snd_add, add_zero, nat_fin, Pi.add_apply]
    field_simp; ring

variable {S P W} {x : Fin 8 → K}
theorem nat_f₁ (h : S.Valid P x W) :
    nat (S.all P W c μ).f₁ = fun p => S.fW (S.put μ.1 W) c p + S.lam₃ c * nat μ.2 p := by
  funext p
  simp only [all]
  rw [nat_fun fun p => S.fW (S.put μ.1 W) c p + S.lam₃ c * nat μ.2 p]
  split_ifs with l
  · rfl
  · rw [nat_ge _ (not_lt.mp l), S.fW_nil c fun q => (S.valid_put P h μ.1).zero _ _ (.inr (not_lt.mp l)),
      mul_zero, add_zero]

theorem checks (h : S.Valid P x W) : S.Checks P x c (S.all P W c μ) := by
  have v := S.valid_put P h μ.1
  rw [Checks, nat_f₁ c μ h]
  refine ⟨?_, fun i => ?_⟩
  · have e : S.Ω₁ P c = fun p => S.Ξ P c p + S.lam₃ c * S.Ω' P c p := funext fun p => add_comm _ _
    have a := claim8 (nat μ.2) c v
    rw [dotp_lin, e, dotp_comm, dotp_lin, S.dotp_comm (nat μ.2), dotp_lin, S.dotp_comm (S.Ξ P c),
      S.dotp_comm (S.Ξ P c), S.dotp_comm (S.Ω' P c), S.dotp_comm (S.Ω' P c), a]
    simp only [all]
    linear_combination (S.lam₃ c * S.dotp (nat μ.2) (S.Ξ P c)) * two0 (F := F)
  · simp only [all, col, encF, dotp_lin]
    refine congrArg (· + _) ?_
    rw [← sum_range fun q => eqn S.k (S.r'' c) q * ι (S.encK (S.put μ.1 W q) (S.opn c i)),
      sum_subset (range_mono S.rows.2) fun q _ l => ?_]
    · simp only [dotp, encK, fW, ext_top, mul_sum, sum_mul, map_sum, map_mul, mul_assoc]
      rw [sum_comm]
    · simp only [encK, v.zero q _ (.inl (by simpa using l)), zero_mul, sum_const_zero, map_zero, mul_zero]

variable (S P x) in
/-- the rest of the view, from the tuple, x and the challenges -/
def fill (u : S.Core) : S.Sent :=
  let e₂ := (S.dotp (nat u.1.1.1.1) (S.Ω' P c) - u.1.1.2) / S.lam₃ c
  ⟨u.1.2, u.1.1.1.2,
    S.dotp (nat u.1.1.1.1) (S.Ω₁ P c) - S.lam₃ c * S.θ P x c u.1.2 u.1.1.1.2 - S.lam₃ c ^ 2 * e₂, e₂, u.1.1.1.1,
    fun i => (u.2 i, (S.encF (nat u.1.1.1.1) (S.opn c i)
      - ∑ q : Fin S.nr, eqn S.k (S.r'' c) q * ι (u.2 i q)) / S.lam₃ c)⟩

theorem fill_core (h : S.Valid P x W) (l : S.lam₃ c ≠ 0) : S.fill P c x (S.core P W c μ) = S.all P W c μ := by
  obtain ⟨a, b⟩ := checks c μ h
  have e : (S.dotp (nat (S.all P W c μ).f₁) (S.Ω' P c) - S.φ P W c μ) / S.lam₃ c = (S.all P W c μ).e₂ := by
    rw [nat_f₁ c μ h, dotp_lin, φ, add_sub_cancel_left, mul_div_cancel_left₀ _ l]; rfl
  refine Sent.ext rfl rfl ?_ e rfl (funext fun j => Prod.ext rfl ?_) <;> simp only [fill, core]
  · rw [a, e]; ring
  · rw [← b j]; field_simp; ring

variable [Finite K] [Finite F]
theorem all_law (h : S.Valid P x W) (g : S.GoodC P c) :
    (unif S.Mask).map (S.all P W c) = (unif S.Core).map (S.fill P c x) := by
  rw [← S.core_unif P W c g, map_map]
  simp only [fill_core c _ h g.lam₃]

variable (S P)
theorem pwi : (S.iop P).PWI (S.Good P) := fun x W W' v h h' _ g => by
  have e : ∀ W, S.Valid P x W → (S.iop P).p x W v = ((unif S.Core).map (S.fill P (S.feed v.2) x)).Pr fun u =>
      ((List.range v.2.length).map (S.part u)).reverse = v.1 := fun W h => by
    rw [← all_law _ h g, ← w_map, map_map, w_map]
    simp only [← fed_parts P W x _ v.2 fun _ _ => rfl]
    rfl
  rw [e W h, e W' h']

theorem complete (h : S.Valid P x W) (cs : List S.Ch) (l : cs.length = (S.iop P).n) :
    S.Accept P x (fed ((S.iop P).msg x W μ) cs, cs) := by
  rw [Accept, fed_parts P W x μ cs fun _ _ => rfl, l]
  exact (gather_parts (S := S) _).symm ▸ checks _ μ h

omit [CharP F 2] in
theorem col_unif (W : ℕ → ℕ → K) (j : J) :
    (unif S.Mask).map (fun μ => S.col (S.put μ.1 W) (nat μ.2) j) = unif _ := by
  refine unif_shift _ fun ⟨a, b⟩ => ?_
  refine ⟨(S.zn fun q p => if p = 0 then nat a q else 0, fun p => if (p : ℕ) = 0 then b else 0), fun μ => ?_⟩
  have k : 0 ∈ range (2 ^ (8 - S.k + S.ν)) := mem_range.mpr (by positivity)
  refine Prod.ext (funext fun q => ?_) ?_
  · have : ∀ p, S.put (μ.1 + S.zn fun q p => if p = 0 then nat a q else 0) W q p
        = S.put μ.1 W q p + if p = 0 then a q else 0 := fun p => by
      rw [put_add, Pi.add_apply, Pi.add_apply, put0, nat_zn, nat_fin]
      by_cases t : p = 0 <;> simp [t]
    simp only [col, Prod.fst_add, Pi.add_apply, encK, this, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', if_pos k, χ_zero, eval_one, mul_one]
  · have : ∀ p, nat (fun p : Fin S.pmax => if (p : ℕ) = 0 then b else 0) p = if p = 0 then b else 0 := fun p => by
      rw [nat_fun fun p => if p = 0 then b else 0]
      have := S.cube.1
      by_cases t : p = 0 <;> simp [t]; omega
    simp only [col, Prod.snd_add, nat_add, encF, dotp, this, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', if_pos k, χ_zero, eval_one, map_one, mul_one]

theorem leaf_unif (x W j) :
    ((S.iop P).coins x W).map (fun μ => (S.iop P).leaf x W μ [] j) = unif (Fin (S.nr + 3) → K) := by
  have b : Function.Bijective S.words :=
    ((Equiv.prodCongr (Equiv.refl _) S.tri.toEquiv).trans (Fin.appendEquiv _ _)).bijective
  rw [← unif_bij b, ← S.col_unif W j, map_map]
  rfl

theorem few (x m cs) [Fintype J] : (univ.filter ((S.iop P).opened x m cs)).card ≤ S.t :=
  (card_le_card (t := univ.image (S.opn (S.feed cs))) fun j h => by
    obtain ⟨-, i, e⟩ := (mem_filter.mp h).2
    exact mem_image.mpr ⟨i, mem_univ _, e⟩).trans (card_image_le.trans (by simp))
end Reproofs.Protocol.Setup
