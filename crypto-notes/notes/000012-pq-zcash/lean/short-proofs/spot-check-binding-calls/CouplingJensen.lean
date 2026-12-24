import Mathlib
import ViewTiltCounting
/-! Coupling, Jensen and the ψ bound for the acceptance bound, with the supporting lemmas.
Natural logs. -/
open Finset Classical Real SpotCheckBinding.KeepingAttackCore
namespace SpotCheckBinding.PosteriorCoupling

/-- maximal coupling with the uniform law, as a Markov kernel g ↦ y. -/
theorem coupling {Y : Type} [Fintype Y] [Nonempty Y] (ν : Y → ℝ) :
    ∃ κ : Y → Y → ℝ, (∀ g y, 0 ≤ κ g y) ∧ (∀ g, ∑ y, κ g y = 1) ∧
      ((∀ y, 0 ≤ ν y) → ∑ y, ν y = 1 → ∀ y, ∑ g, (Fintype.card Y : ℝ)⁻¹ * κ g y = ν y ∧
        (Fintype.card Y : ℝ)⁻¹ * κ y y = min (ν y) (Fintype.card Y : ℝ)⁻¹) := by
  have hn : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  by_cases h : (∀ y, 0 ≤ ν y) ∧ ∑ y, ν y = 1
  swap
  · exact ⟨fun _ _ => (Fintype.card Y : ℝ)⁻¹, fun _ _ => by positivity, fun _ => by simp [hn.ne'],
      fun a b => absurd ⟨a, b⟩ h⟩
  obtain ⟨h0, h1⟩ := h
  set u : ℝ := (Fintype.card Y : ℝ)⁻¹ with hu
  have u0 : 0 < u := by positivity
  set m : Y → ℝ := fun y => min (ν y) u with hm
  set δ : ℝ := 1 - ∑ y, m y
  have a0 : ∀ y, 0 ≤ ν y - m y := fun y => sub_nonneg.2 (min_le_left _ _)
  have b0 : ∀ y, 0 ≤ u - m y := fun y => sub_nonneg.2 (min_le_right _ _)
  have m0 : ∀ y, 0 ≤ m y := fun y => le_min (h0 y) u0.le
  have sa : ∑ y, (ν y - m y) = δ := by rw [sum_sub_distrib, h1]
  have sb : ∑ y, (u - m y) = δ := by rw [sum_sub_distrib]; simp [hu, hn.ne', δ]
  have δ0 : 0 ≤ δ := sa ▸ sum_nonneg fun y _ => a0 y
  have ca : ∀ y, δ * (ν y - m y) / δ = ν y - m y := by
    intro y
    by_cases h : δ = 0
    · rw [(sum_eq_zero_iff_of_nonneg fun y _ => a0 y).1 (sa.trans h) y (mem_univ _)]; simp
    · field_simp
  have cb : ∀ y, (u - m y) * δ / δ = u - m y := by
    intro y
    by_cases h : δ = 0
    · rw [(sum_eq_zero_iff_of_nonneg fun y _ => b0 y).1 (sb.trans h) y (mem_univ _)]; simp
    · field_simp
  refine ⟨fun g y => u⁻¹ * ((if g = y then m y else 0) + (u - m g) * (ν y - m y) / δ), ?_, ?_, ?_⟩
  · intro g y
    have : 0 ≤ (if g = y then m y else 0) := by split_ifs; exacts [m0 y, le_rfl]
    have := a0 y; have := b0 g
    positivity
  · intro g
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, sa, cb]
    simp [u0.ne']
  · intro _ _ y
    simp only [mul_inv_cancel_left₀ u0.ne']
    constructor
    · rw [sum_add_distrib, ← sum_div, ← sum_mul, sb, ca]; simp
    · rcases le_total (ν y) u with h | h <;> simp [hm, h]

/-- resampling from the posterior preserves the joint law. -/
lemma resample {Ω C Y : Type} [Fintype Ω] [Fintype Y] (c : Ω → C) (y : Ω → Y) (φ : C → Y → ℝ) :
    ∑ ω, ∑ b, (#{ω' | c ω' = c ω ∧ y ω' = b} : ℝ) / #{ω' | c ω' = c ω} * φ (c ω) b
      = ∑ ω, φ (c ω) (y ω) := by
  have : ∀ ω, ∑ b, (#{ω' | c ω' = c ω ∧ y ω' = b} : ℝ) / #{ω' | c ω' = c ω} * φ (c ω) b
      = ∑ ω', if c ω = c ω' then φ (c ω') (y ω') / #{ω'' | c ω'' = c ω'} else 0 := by
    intro ω
    simp only [← sum_boole (fun ω' => c ω' = c ω ∧ y ω' = _), sum_div, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ω' _ => ?_
    by_cases h : c ω = c ω'
    · rw [sum_eq_single (y ω')]
      · simp [h, div_eq_inv_mul]
      · intro b _ hb; simp [hb.symm]
      · simp
    · simp [h, Ne.symm h]
  rw [sum_congr rfl fun ω _ => this ω, sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (0:ℝ) < #{ω'' | c ω'' = c ω'} := by exact_mod_cast card_pos.2 ⟨ω', by simp⟩
  field_simp

/-- ψ majorises E_ν (log ν/U)^+ as a function of KL(ν‖U), on the alphabet Y. -/
def Maj (Y : Type) [Fintype Y] (ψ : ℝ → ℝ) : Prop :=
  ∀ ν : Y → ℝ, (∀ y, 0 ≤ ν y) → ∑ y, ν y = 1 →
    ∑ y, ν y * max (log (Fintype.card Y * ν y)) 0 ≤ ψ (∑ y, ν y * log (Fintype.card Y * ν y))

/-- ψ(d) = d + 1/e nats (d + 0.531 bits) is admissible on every alphabet. -/
theorem maj_add (Y : Type) [Fintype Y] [Nonempty Y] : Maj Y (fun d => d + exp (-1)) := by
  intro ν h0 _
  have hn : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have : ∀ y, ν y * max (log (Fintype.card Y * ν y)) 0
      ≤ ν y * log (Fintype.card Y * ν y) + exp (-1) / Fintype.card Y := by
    intro y
    have p : 0 ≤ exp (-1) / Fintype.card Y := by positivity
    rcases (h0 y).eq_or_lt with h | h
    · rw [← h]; simpa using p
    rcases le_total (log (Fintype.card Y * ν y)) 0 with h2 | h2
    · rw [max_eq_right h2, mul_zero]
      have a := log_le_sub_one_of_pos (x := exp (-1) / (Fintype.card Y * ν y)) (by positivity)
      rw [log_div (by positivity) (by positivity), log_exp] at a
      have e : exp (-1) / Fintype.card Y = ν y * (exp (-1) / (Fintype.card Y * ν y)) := by field_simp
      rw [e]; nlinarith
    · rw [max_eq_left h2]; linarith
  refine (sum_le_sum fun y _ => this y).trans (le_of_eq ?_)
  rw [sum_add_distrib]; simp; field_simp

lemma kl_nonneg {Y : Type} [Fintype Y] [Nonempty Y] (ν : Y → ℝ) (h0 : ∀ y, 0 ≤ ν y)
    (h1 : ∑ y, ν y = 1) : 0 ≤ ∑ y, ν y * log (Fintype.card Y * ν y) := by
  have hn : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have : ∀ y, ν y - (Fintype.card Y : ℝ)⁻¹ ≤ ν y * log (Fintype.card Y * ν y) := by
    intro y
    rcases (h0 y).eq_or_lt with h | h
    · rw [← h]; simp
    have a := one_sub_inv_le_log_of_pos (mul_pos hn h)
    have e : ν y - (Fintype.card Y : ℝ)⁻¹ = ν y * (1 - (Fintype.card Y * ν y)⁻¹) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left a h.le
  refine le_trans (le_of_eq ?_) (sum_le_sum fun y _ => this y)
  rw [sum_sub_distrib, h1]; simp [hn.ne']

/-- posterior of y given the class. -/
noncomputable def pst {Ω C Y : Type} [Fintype Ω] (c : Ω → C) (y : Ω → Y) (a : C) (b : Y) : ℝ :=
  (#{ω' | c ω' = a ∧ y ω' = b} : ℝ) / #{ω' | c ω' = a}

lemma pst_sum {Ω C Y : Type} [Fintype Ω] [Fintype Y] (c : Ω → C) (y : Ω → Y) (ω : Ω) :
    ∑ b, pst c y (c ω) b = 1 := by
  have : (0:ℝ) < #{ω'' | c ω'' = c ω} := by exact_mod_cast card_pos.2 ⟨ω, by simp⟩
  unfold pst
  rw [← sum_div, div_eq_one_iff_eq this.ne', ← Nat.cast_sum,
    card_eq_sum_card_fiberwise (f := y) (t := univ) (fun _ _ => mem_univ _)]
  simp [filter_filter]

/-- E a ≤ ψ(E d), where a = (log(|Y| pst))^+ and d = log(|Y| pst), for (ω) uniform. -/
theorem mean_a {Ω C Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y] (c : Ω → C)
    (y : Ω → Y) (ψ : ℝ → ℝ) (hψ : ConcaveOn ℝ (Set.Ici 0) ψ) (hM : Maj Y ψ) :
    (∑ ω, max (log (Fintype.card Y * pst c y (c ω) (y ω))) 0) / Fintype.card Ω
      ≤ ψ ((∑ ω, log (Fintype.card Y * pst c y (c ω) (y ω))) / Fintype.card Ω) := by
  have hn : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have p0 : ∀ a b, 0 ≤ pst c y a b := fun a b => by unfold pst; positivity
  rw [← resample c y (fun a b => max (log (Fintype.card Y * pst c y a b)) 0),
    ← resample c y (fun a b => log (Fintype.card Y * pst c y a b))]
  have j := hψ.le_map_sum (t := univ) (w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹)
    (p := fun ω => ∑ b, pst c y (c ω) b * log (Fintype.card Y * pst c y (c ω) b))
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun ω _ => kl_nonneg _ (p0 _) (pst_sum c y ω))
  simp only [smul_eq_mul, ← mul_sum] at j
  rw [div_eq_inv_mul, div_eq_inv_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => ?_) (by positivity)) j
  exact hM _ (p0 _) (pst_sum c y ω)

variable {Tb I W : Type} [Fintype Tb] [Fintype W] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)]

/-- the past before call k: (w, y_{<k}). -/
def past (k : Fin N) (z : W × (∀ i, Y i)) : W × (∀ j : {j : Fin N // j.1 < k.1}, Y j) :=
  (z.1, fun j => z.2 j)
def cls (V : Tb → W × (∀ i, Y i) → I) (k : Fin N) (ω : Tb × (W × (∀ i, Y i))) :=
  (V ω.1 ω.2, past k ω.2)

lemma pst_eq (V : Tb → W × (∀ i, Y i) → I) (i : I) (z : W × (∀ i, Y i)) (k : Fin N) :
    pst (cls V k) (fun ω => ω.2.2 k) (i, past k z) (z.2 k) = cnt V i z (k+1) / cnt V i z k := by
  unfold pst cnt
  congr 3
  · ext ω
    simp only [mem_filter, mem_univ, true_and, cls, past, Prod.mk.injEq, funext_iff, Subtype.forall,
      and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h j hj => ?_, fun h =>
      ⟨fun j hj => h j (by omega), h k (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
    · exact h.1 j h1
    · obtain rfl : j = k := Fin.ext h1
      exact h.2
  · ext ω
    simp [cls, past, funext_iff]

/-- **Acceptance bound.** There is a resampler (Markov kernels κ_k that see only the
view, the resampled past and the fresh uniform oracle answer g_k) such that, with (t,z) uniform,
w' drawn from its posterior given the view, then y'_k ~ κ_k(view, past', g_k, ·):
(view,z') has the law of (view,z), and for EVERY J, Pr[(view,z') is consistent and y'_k = g_k for all k ∈ J] ≥ Π_{k∈J} e^(-ψ(d_k)). -/
theorem accept_bound [Nonempty Tb] [Nonempty W] [∀ i, Nonempty (Y i)]
    (V : Tb → W × (∀ i, Y i) → I) (ψ : ℝ → ℝ) (hψ : ConcaveOn ℝ (Set.Ici 0) ψ)
    (hM : ∀ k, Maj (Y k) ψ) :
    ∃ κ : ∀ k : Fin N, I × (W × (∀ j : {j : Fin N // j.1 < k.1}, Y j)) → Y k → Y k → ℝ,
      (∀ k a g y, 0 ≤ κ k a g y) ∧ (∀ k a g, ∑ y, κ k a g y = 1) ∧
      (∀ φ : I → W × (∀ i, Y i) → ℝ,
        ∑ ω : Tb × (W × (∀ i, Y i)), ∑ z' : W × (∀ i, Y i), (∑ g : (∀ i, Y i),
          if ∃ t, V t z' = V ω.1 ω.2 then
            cnt V (V ω.1 ω.2) z' 0 / #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} *
              ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (V ω.1 ω.2, past k z') (g k) (z'.2 k))
          else 0) * φ (V ω.1 ω.2) z' = ∑ ω : Tb × (W × (∀ i, Y i)), φ (V ω.1 ω.2) ω.2) ∧
      ∀ J : Finset (Fin N),
      ∏ k ∈ J, exp (-ψ (defic V k)) ≤
        (∑ ω : Tb × (W × (∀ i, Y i)), ∑ z' : W × (∀ i, Y i), ∑ g : (∀ i, Y i),
          if (∃ t, V t z' = V ω.1 ω.2) ∧ ∀ k ∈ J, g k = z'.2 k then
            cnt V (V ω.1 ω.2) z' 0 / #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} *
              ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (V ω.1 ω.2, past k z') (g k) (z'.2 k))
          else 0) / Fintype.card (Tb × (W × (∀ i, Y i))) := by
  choose κ k0 k1 k2 using fun (k : Fin N) a => coupling (pst (cls V k) (fun ω => ω.2.2 k) a)
  have hn : (0:ℝ) < Fintype.card (Tb × (W × (∀ i, Y i))) := by exact_mod_cast Fintype.card_pos
  have hY : ∀ k, (0:ℝ) < Fintype.card (Y k) := fun k => by exact_mod_cast Fintype.card_pos
  have hpos : ∀ t z k, 0 < cnt V (V t z) z k := fun t z k => by
    unfold cnt; exact_mod_cast card_pos.mpr ⟨(t, z), by simp⟩
  let a : Fin N → I → W × (∀ i, Y i) → ℝ := fun k i z =>
    max (log (Fintype.card (Y k) * (cnt V i z (k+1) / cnt V i z k))) 0
  have inner : ∀ (J : Finset (Fin N)) (i : I) (D : ℝ) (z' : W × (∀ i, Y i)), (∑ g : (∀ i, Y i),
      if (∃ t, V t z' = i) ∧ ∀ k ∈ J, g k = z'.2 k then cnt V i z' 0 / D *
        ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (i, past k z') (g k) (z'.2 k)) else 0)
      = (#{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = i ∧ ω'.2 = z'} : ℝ) / D
        * exp (-∑ k ∈ J, a k i z') := by
    intro J i D z'
    by_cases h : ∃ t, V t z' = i
    swap
    · rw [filter_eq_empty_iff.2 (fun ω _ hh => h ⟨ω.1, hh.2 ▸ hh.1⟩)]; simp [h]
    obtain ⟨t, rfl⟩ := h
    have e1 : ∀ g : (∀ i, Y i), (if (∃ t', V t' z' = V t z') ∧ ∀ k ∈ J, g k = z'.2 k then
        cnt V (V t z') z' 0 / D *
          ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (V t z', past k z') (g k) (z'.2 k)) else 0)
        = cnt V (V t z') z' 0 / D * ∏ k, (if k ∈ J → g k = z'.2 k then
          (Fintype.card (Y k) : ℝ)⁻¹ * κ k (V t z', past k z') (g k) (z'.2 k) else 0) := by
      intro g
      rw [prod_ite_zero]
      have : ∃ t', V t' z' = V t z' := ⟨t, rfl⟩
      simp [this]
    rw [sum_congr rfl fun g _ => e1 g, ← mul_sum, ← Fintype.prod_sum (fun k g =>
      if k ∈ J → g = z'.2 k then
        (Fintype.card (Y k) : ℝ)⁻¹ * κ k (V t z', past k z') g (z'.2 k) else 0)]
    have e2 : ∀ k : Fin N, (∑ g, if k ∈ J → g = z'.2 k then
        (Fintype.card (Y k) : ℝ)⁻¹ * κ k (V t z', past k z') g (z'.2 k) else 0)
        = cnt V (V t z') z' (k+1) / cnt V (V t z') z' k
          * (if k ∈ J then exp (-a k (V t z') z') else 1) := by
      intro k
      obtain ⟨h1, h2⟩ := k2 k (V t z', past k z') (fun b => by unfold pst; positivity)
        (pst_sum (cls V k) _ (t, z')) (z'.2 k)
      rw [pst_eq] at h1 h2
      by_cases hk : k ∈ J
      · simp only [hk, true_imp_iff, sum_ite_eq', mem_univ, ite_true, h2, a]
        have hp := div_pos (hpos t z' (k+1)) (hpos t z' k)
        generalize cnt V (V t z') z' (k+1) / cnt V (V t z') z' k = r at *
        have := hY k
        rcases le_total (Fintype.card (Y k) * r) 1 with h | h
        · rw [max_eq_right (log_nonpos (by positivity) h), min_eq_left]; · simp
          rwa [← mul_one (_⁻¹), le_inv_mul_iff₀ this]
        · rw [max_eq_left (log_nonneg h), exp_neg, exp_log (by positivity), min_eq_right]
          · field_simp
          · rwa [← mul_one (_⁻¹), inv_mul_le_iff₀ this]
      · simp only [hk, false_imp_iff, ite_true, ite_false, h1, mul_one]
    have tel : ∀ n, ∏ k ∈ range n, cnt V (V t z') z' (k+1) / cnt V (V t z') z' k
        = cnt V (V t z') z' n / cnt V (V t z') z' 0 := by
      intro n
      induction n with
      | zero => simp [(hpos t z' 0).ne']
      | succ n ih => rw [prod_range_succ, ih]; have := hpos t z' n; field_simp
    rw [prod_congr rfl fun k _ => e2 k, prod_mul_distrib, Fin.prod_univ_eq_prod_range
      (fun k => cnt V (V t z') z' (k+1) / cnt V (V t z') z' k), tel, prod_ite_mem, univ_inter,
      ← exp_sum, sum_neg_distrib]
    have e3 : cnt V (V t z') z' N
        = #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V t z' ∧ ω'.2 = z'} := by
      unfold cnt; congr 2; ext ω; simp [Prod.ext_iff, funext_iff]
    rw [e3]; have := hpos t z' 0
    rw [← mul_assoc, div_mul_div_comm, mul_comm D, mul_div_mul_left _ _ this.ne']
  refine ⟨κ, k0, k1, fun φ => ?_, fun J => ?_⟩
  · have i0 := inner ∅
    simp only [notMem_empty, false_imp_iff, implies_true, and_true, sum_empty, neg_zero, exp_zero,
      mul_one] at i0
    simp only [i0]
    refine Eq.trans (by congr!)
      (resample (fun ω : Tb × (W × (∀ i, Y i)) => V ω.1 ω.2) (fun ω => ω.2) φ)
  simp only [inner]
  have rs := resample (fun ω : Tb × (W × (∀ i, Y i)) => V ω.1 ω.2) (fun ω => ω.2)
    (fun i z => exp (-∑ k ∈ J, a k i z))
  have j := convexOn_exp.map_sum_le (t := univ)
    (w := fun _ : Tb × (W × (∀ i, Y i)) => (Fintype.card (Tb × (W × (∀ i, Y i))) : ℝ)⁻¹)
    (p := fun ω => -∑ k ∈ J, a k (V ω.1 ω.2) ω.2) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) (fun _ _ => trivial)
  simp only [smul_eq_mul, ← mul_sum] at j
  rw [← rs] at j
  rw [div_eq_inv_mul]
  refine le_trans ?_ (j.trans (le_of_eq (by congr!)))
  rw [← exp_sum, exp_le_exp, sum_neg_distrib, sum_neg_distrib, mul_neg, neg_le_neg_iff, sum_comm,
    mul_sum]
  refine sum_le_sum fun k _ => ?_
  have m := mean_a (cls V k) (fun ω => ω.2.2 k) ψ hψ (hM k)
  have pe : ∀ ω : Tb × (W × (∀ i, Y i)), pst (cls V k) (fun ω => ω.2.2 k) (cls V k ω) (ω.2.2 k)
      = cnt V (V ω.1 ω.2) ω.2 (k+1) / cnt V (V ω.1 ω.2) ω.2 k := fun ω => pst_eq V _ ω.2 k
  simp only [pe] at m
  rw [← div_eq_inv_mul]
  refine m.trans (le_of_eq ?_)
  congr 1
  unfold defic
  rw [← Fintype.sum_prod_type', ← Nat.cast_mul, ← Fintype.card_prod]
  simp only [log_mul (hY k).ne' (div_pos (hpos _ _ _) (hpos _ _ _)).ne', sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, sum_neg_distrib]
  field_simp; ring

/-- non-vacuity: ψ = d + 1/e, two one-bit answers, view = XOR. -/
example := accept_bound (Tb := Unit) (W := Unit) (N := 2) (Y := fun _ => Bool) (I := Bool)
  (fun _ z => xor (z.2 0) (z.2 1)) (fun d => d + exp (-1))
  ((concaveOn_id (convex_Ici 0)).add_const _) (fun _ => maj_add _)

#print axioms accept_bound
#print axioms coupling
#print axioms maj_add
end SpotCheckBinding.PosteriorCoupling
