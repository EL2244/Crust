import EKEX.Geometry.TwoVectors

/-! # A function of a plane knows little about any one of its lines

A plane has about `p` lines. They play the same part, and their images are nearly independent in pairs. So by Bessel's
inequality each of them accounts for only about `1 / p` of the variance. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode Classical
variable {p : ℕ} [Modulus p] {I Ω α : Type} [Fintype I] {μ : Law Ω}

/-- Bessel's inequality, for functions `u a` that are only nearly orthogonal. -/
theorem bessel {T : Finset α} {F : Ω → ℝ} {u : α → Ω → ℝ} {V c : ℝ} (ne : T.Nonempty)
    (along : ∀ a ∈ T, (μ.ex fun ω => F ω * u a ω) = V) (apart : ∀ a ∈ T, ∑ b ∈ T, (μ.ex fun ω => u a ω * u b ω) ≤ c) :
    #T * V ^ 2 ≤ c * μ.ex fun ω => F ω ^ 2 := by
  have k : (0 : ℝ) < #T := by exact_mod_cast ne.card_pos
  have cs := μ.ex_mul_sq_le F fun ω => ∑ a ∈ T, u a ω
  have b : (μ.ex fun ω => (∑ a ∈ T, u a ω) ^ 2) ≤ #T * c := by
    simp only [sq, sum_mul_sum, Law.ex_sum]
    exact (sum_le_sum apart).trans_eq (by rw [sum_const, nsmul_eq_mul])
  simp only [mul_sum, Law.ex_sum] at cs
  rw [sum_congr rfl along, sum_const, nsmul_eq_mul] at cs
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left b (μ.ex_nonneg _ fun ω => sq_nonneg (F ω))]) k

/-- `v` is orthogonal to `W` and outside it. -/
structure Extends (W : Code p I) (v : I → ZMod p) : Prop where
  orth : v ∈ W.dual
  outside : v ∉ W

variable {W : Code p I} {v w : I → ZMod p} {f : Ω → ℝ} {e k : ℕ} {T : Finset α}

theorem Extends.dot (b : Extends (W ⊔ line v) w) : v ⬝ᵥ w = 0 := (mem_dual_sup_line.1 b.orth).2

theorem Extends.swap (a : Extends W v) (b : Extends (W ⊔ line v) w) : Extends W w ∧ Extends (W ⊔ line w) v :=
  ⟨⟨(mem_dual_sup_line.1 b.orth).1, mt Submodule.mem_sup_left b.outside⟩,
    mem_dual_sup_line.2 ⟨a.orth, dot_flip b.dot⟩, fun m => b.outside (parallel_symm m a.outside)⟩

theorem Extends.exists_add (a : Extends W v) (b : Extends (W ⊔ line v) w) (ww : w ⬝ᵥ w = 0) (t : ZMod p) :
    ∃ s : Isom p I, Fixes W s ∧ s • w = w ∧ s • v = v + t • w := by
  obtain ⟨c, d⟩ := a.swap b
  obtain ⟨s, k, e⟩ := witt_vector (W := W ⊔ line w) (x := v) (y := v + t • w)
    (by rw [sub_add_cancel_left]; exact neg_mem (Submodule.smul_mem _ t (mem_dual_sup_line.2 ⟨c.orth, ww⟩)))
    (by simp [ww, b.dot, d.dot]) d.outside
    (mt (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ t (self_mem_sup_line W w))).1 d.outside)
  exact ⟨s, k.mono le_sup_left, k w (self_mem_sup_line W w), e⟩

variable [MulAction (Isom p I) Ω]

/-- If symmetries of `f` move `v` to many different lines, then `v` accounts for little of its variance. -/
theorem Stable.spread (stable : Stable W μ) (large : 6 + e ≤ room W) (ext : Extends W v) (ne : T.Nonempty) {s : α → Isom p I}
    (fix : ∀ a ∈ T, Fixes W (s a)) (symm : ∀ a ∈ T, ∀ ω, f (s a • ω) = f ω)
    (few : ∀ a ∈ T, #{b ∈ T | s b • v ∈ W ⊔ line (s a • v)} ≤ k) :
    #T * (μ.variance (average (W ⊔ line v) f) - μ.variance (average W f)) ≤
      (k + #T * (1.03 / (p * 6 ^ e))) * (μ.variance f - μ.variance (average W f)) := by
  rw [← stable.ex_average_sub_sq le_sup_left, ← stable.ex_sub_average_sq]
  obtain ⟨h, eq⟩ : ∃ h : Ω → ℝ, h = average (W ⊔ line v) fun ω => f ω - average W f ω := ⟨_, rfl⟩
  have inv : Invariant (W ⊔ line v) h := eq ▸ invariant_average _ _
  have value (ω) : average (W ⊔ line v) f ω - average W f ω = h ω := by
    rw [eq, average_sub, ((invariant_average W f).mono le_sup_left).average_eq]
  have mean (ω) : average W h ω = 0 := by
    rw [eq, average_average le_sup_left, average_sub, average_average le_rfl, sub_self]
  simp only [value]
  have V0 := μ.ex_nonneg _ fun ω => sq_nonneg (h ω)
  have F0 := μ.ex_nonneg _ fun ω => sq_nonneg (f ω - average W f ω)
  have ϑ0 : (0 : ℝ) ≤ 1.03 / (p * 6 ^ e) := by positivity
  rcases V0.eq_or_lt with zero | pos
  · rw [← zero, mul_zero]; positivity
  refine le_of_mul_le_mul_right (le_of_eq_of_le (by ring) ((bessel (μ := μ) (F := fun ω => f ω - average W f ω)
    (u := fun a ω => h ((s a)⁻¹ • ω)) (V := μ.ex fun ω => h ω ^ 2)
    (c := (k + #T * (1.03 / (p * 6 ^ e))) * μ.ex fun ω => h ω ^ 2) ne (fun a m => ?_) fun a m => ?_).trans_eq (by ring))) pos
  · rw [← stable _ (fix a m)]
    simp only [inv_smul_smul, symm a m, invariant_average W f _ (fix a m), mul_comm _ (h _)]
    rw [← (stable.mono le_sup_left).ex_mul_average inv, ← eq]; simp only [sq]
  refine (sum_le_sum (g := fun b => ((if s b • v ∈ W ⊔ line (s a • v) then 1 else 0) + 1.03 / (p * 6 ^ e)) *
    μ.ex fun ω => h ω ^ 2) fun b l => ?_).trans ?_
  · have r := (fix a m).inv.mul (fix b l)
    rw [← stable _ (fix a m), μ.ex_congr (ψ := fun ω => h ω * h (((s a)⁻¹ * s b)⁻¹ • ω)) fun ω => by simp [mul_smul]]
    split
    · have := μ.ex_mono fun ω => two_mul_le_add_sq (h ω) (h (((s a)⁻¹ * s b)⁻¹ • ω))
      simp only [mul_assoc] at this
      rw [Law.ex_add, Law.ex_const_mul, stable _ r.inv fun ω => h ω ^ 2] at this
      linarith [mul_nonneg ϑ0 V0]
    · next n =>
      rw [zero_add]
      refine stable.near_orthogonal large ext.orth ext.outside inv mean r (mt (fun t => ?_) n)
      rwa [mul_smul, ← mem_smul, smul_sup, smul_line, (fix a m).smul_of_le le_rfl] at t
  · rw [← sum_mul, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.2 (few a m)) le_rfl) V0

/-- `v` and `w` span a plane beyond `W`, and `f` does not depend on the choice of its basis. -/
structure OfPlane (W : Code p I) (v w : I → ZMod p) (f : Ω → ℝ) : Prop where
  first : Extends W v
  second : Extends (W ⊔ line v) w
  symm : ∀ s, Fixes W s → s • v ∈ line v ⊔ line w → s • w ∈ line v ⊔ line w → ∀ ω, f (s • ω) = f ω

omit [Fintype I] in
theorem mem_plane (c d : ZMod p) : c • v + d • w ∈ line v ⊔ line w :=
  Submodule.add_mem_sup (mem_line.2 ⟨c, rfl⟩) (mem_line.2 ⟨d, rfl⟩)

namespace OfPlane
variable (P : OfPlane W v w f) (stable : Stable W μ)
include P stable

theorem spread (large : 6 + e ≤ room W) (ne : T.Nonempty) (c d : α → ZMod p)
    (reach : ∀ a ∈ T, ∃ s : Isom p I, Fixes W s ∧ s • w ∈ line v ⊔ line w ∧ s • v = c a • v + d a • w)
    (few : ∀ a ∈ T, ∃ S : Finset α, #S ≤ k ∧ ∀ b ∈ T, c a * d b = c b * d a → b ∈ S) :
    #T * (μ.variance (average (W ⊔ line v) f) - μ.variance (average W f)) ≤
      (k + #T * (1.03 / (p * 6 ^ e))) * (μ.variance f - μ.variance (average W f)) := by
  choose! s fix sw sv using reach
  refine stable.spread large P.first ne fix (fun a m => P.symm _ (fix a m) (sv a m ▸ mem_plane _ _) (sw a m)) fun a m => ?_
  obtain ⟨S, le, all⟩ := few a m
  refine (card_le_card fun b l => ?_).trans le
  obtain ⟨l, t⟩ := mem_filter.1 l
  obtain ⟨r, t⟩ := mem_sup_line.1 t
  rw [sv a m, sv b l, show c b • v + d b • w - r • (c a • v + d a • w) = (c b - r * c a) • v + (d b - r * d a) • w by module] at t
  have y : d b - r * d a = 0 := not_not.1 fun n => P.second.outside ((Submodule.smul_mem_iff _ n).1
    ((Submodule.add_mem_iff_right _ (Submodule.smul_mem _ _ (self_mem_sup_line W v))).1 (Submodule.mem_sup_left t)))
  rw [y, zero_smul, add_zero] at t
  have x : c b - r * c a = 0 := not_not.1 fun n => P.first.outside ((W.smul_mem_iff n).1 t)
  exact all b l (by linear_combination c a * y - d a * x)

/-- In an isotropic plane all `p + 1` lines are alike. -/
theorem isotropic (large : 6 + e ≤ room W) (vv : v ⬝ᵥ v = 0) (ww : w ⬝ᵥ w = 0) :
    p * (μ.variance (average (W ⊔ line v) f) - μ.variance (average W f)) ≤
      (1 + 1.12 / 6 ^ e) * (μ.variance f - μ.variance (average (W ⊔ line v) f)) := by
  have b := P.spread (T := (univ : Finset (Option (ZMod p)))) (k := 1) stable large univ_nonempty
    (fun a => a.elim 0 fun _ => 1) (fun a => a.getD 1) (fun a _ => by
      obtain ⟨s, fix, sw, sv⟩ := P.first.exists_add P.second ww (a.getD 1)
      cases a
      case some t => exact ⟨s, fix, sw.symm ▸ self_mem_sup_line _ w, by simpa using sv⟩
      obtain ⟨r, fix', rv, rw'⟩ := (P.first.swap P.second).1.exists_add (P.first.swap P.second).2 vv (-1)
      refine ⟨r * s, fix'.mul fix, ?_, by simp [mul_smul, sv, rv, rw']⟩
      rw [mul_smul, sw, rw', add_comm]; simpa using mem_plane (v := v) (w := w) (-1) 1)
    fun a _ => ⟨{a}, le_rfl, fun b _ => by cases a <;> cases b <;> simp⟩
  have q := p_large (p := p)
  have lo := sub_nonneg.2 (stable.variance_average_mono (W' := W ⊔ line v) le_sup_left f)
  have hi := sub_nonneg.2 ((stable.mono (W' := W ⊔ line v) le_sup_left).variance_average_le f)
  rw [card_univ, Fintype.card_option, ZMod.card, ← sub_add_sub_cancel (μ.variance f) (μ.variance (average (W ⊔ line v) f))] at b
  generalize μ.variance (average (W ⊔ line v) f) - μ.variance (average W f) = δ at *
  generalize μ.variance f - μ.variance (average (W ⊔ line v) f) = δ' at *
  have y0 : (0 : ℝ) ≤ 1 / 6 ^ e := by positivity
  have y1 : (1 : ℝ) / 6 ^ e ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have ϑ : ((p : ℝ) + 1) * (1.03 / (p * 6 ^ e)) ≤ 1.058 * (1 / 6 ^ e) := by
    rw [show ((p : ℝ) + 1) * (1.03 / (p * 6 ^ e)) = (p + 1) * 1.03 / p * (1 / 6 ^ e) by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ p_pos).2 (by linarith)) y0
  push_cast at b
  replace b := b.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ϑ) (add_nonneg hi lo))
  rw [div_eq_mul_one_div]
  generalize (1 : ℝ) / 6 ^ e = y at *
  have c : (1 - 0.0286 * y) * (p * δ) ≤ (1 + 1.058 * y) * δ' := by
    linarith [mul_le_mul_of_nonneg_right q (mul_nonneg y0 lo), mul_nonneg y0 lo]
  refine le_of_mul_le_mul_left (c.trans ?_) (by linarith)
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith only [y0, y1]) hi

/-- If `w` is isotropic, then all lines but its own are alike. -/
theorem degenerate (large : 10 ≤ room W) (ww : w ⬝ᵥ w = 0) :
    p * (μ.variance (average (W ⊔ line v) f) - μ.variance (average W f)) ≤
      1.029 * (μ.variance f - μ.variance (average (W ⊔ line v) f)) := by
  have b := P.spread (T := (univ : Finset (ZMod p))) (k := 1) (e := 4) stable large univ_nonempty (fun _ => 1) (fun t => t)
    (fun t _ => let ⟨s, fix, sw, sv⟩ := P.first.exists_add P.second ww t
      ⟨s, fix, sw.symm ▸ self_mem_sup_line _ w, by simpa using sv⟩) fun a _ => ⟨{a}, le_rfl, by simp⟩
  have q := p_large (p := p)
  have lo := sub_nonneg.2 (stable.variance_average_mono (W' := W ⊔ line v) le_sup_left f)
  have hi := (stable.mono (W' := W ⊔ line v) le_sup_left).variance_average_le f
  rw [card_univ, ZMod.card, ← mul_div_assoc, mul_div_mul_left _ _ (p_pos (p := p)).ne', Nat.cast_one] at b
  linarith [mul_le_mul_of_nonneg_right q lo]

/-- If neither vector is isotropic, reflections take `v` to about half of the lines. -/
theorem regular (large : 8 ≤ room W) (vv : v ⬝ᵥ v ≠ 0) (ww : w ⬝ᵥ w ≠ 0) :
    μ.variance (average (W ⊔ line v) f) - μ.variance (average W f) ≤
      0.0616 * (μ.variance f - μ.variance (average (W ⊔ line v) f)) := by
  have vw := P.second.dot
  generalize hα : v ⬝ᵥ v = α at vv; generalize hβ : w ⬝ᵥ w = β at ww
  obtain ⟨T, hT⟩ : ∃ T : Finset (ZMod p), ∀ t, t ∈ T ↔ α + t ^ 2 * β ≠ 0 := ⟨univ.filter fun t => α + t ^ 2 * β ≠ 0, by simp⟩
  have size : 35 ≤ #T := by
    have : #Tᶜ ≤ 2 := by
      rcases Tᶜ.eq_empty_or_nonempty with e | ⟨t, m⟩
      · simp [e]
      refine (card_le_card (t := {t, -t}) fun r k => ?_).trans card_le_two
      rw [mem_compl, hT, not_not] at m k
      simpa using sq_eq_sq_iff_eq_or_eq_neg.1 (mul_right_cancel₀ ww (by linear_combination k - m) : r ^ 2 = t ^ 2)
    have := Modulus.large (p := p)
    rw [card_compl, ZMod.card] at *; omega
  have b := P.spread (T := T) (k := 2) (e := 2) stable large (card_pos.1 (by omega))
    (fun t => 1 - 2 / (α + t ^ 2 * β) * α) (fun t => -(2 / (α + t ^ 2 * β) * α * t)) (fun t _ => by
      refine ⟨.reflection (v + t • w), fixes_reflection (add_mem P.first.orth (Submodule.smul_mem _ t
        (P.first.swap P.second).1.orth)), sub_mem (self_mem_sup_line _ w) (Submodule.smul_mem _ _ (by
          simpa using mem_plane (v := v) (w := w) 1 t)), ?_⟩
      rw [Isom.reflection_smul, show (v + t • w) ⬝ᵥ (v + t • w) = α + t ^ 2 * β by simp [vw, dot_flip vw, hα, hβ]; ring,
        show v ⬝ᵥ (v + t • w) = α by simp [vw, hα]]
      module)
    fun a m => ⟨{a, -α / (a * β)}, card_le_two, fun b l e => by
      rw [hT] at m l
      have x := div_mul_cancel₀ 2 m; have y := div_mul_cancel₀ 2 l
      have x0 := div_ne_zero two_ne_zero m; have y0 := div_ne_zero two_ne_zero l
      generalize 2 / (α + a ^ 2 * β) = A at x x0 e; generalize 2 / (α + b ^ 2 * β) = B at y y0 e
      have : A * B * α * ((b - a) * (b * (a * β) + α)) = 0 := by
        linear_combination 2 * e - B * α * b * x + A * α * a * y
      rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero x0 y0) vv)) with z | z
      · exact mem_insert.2 (.inl (sub_eq_zero.1 z))
      · exact mem_insert_of_mem (mem_singleton.2 ((eq_div_iff fun k => vv (by simpa [k] using z)).2
          (by linear_combination z)))⟩
  have lo := stable.variance_average_mono (W' := W ⊔ line v) le_sup_left f
  have hi := (stable.mono (W' := W ⊔ line v) le_sup_left).variance_average_le f
  have n : (35 : ℝ) ≤ #T := by exact_mod_cast size
  have ϑ : (1.03 : ℝ) / (p * 6 ^ 2) ≤ 0.0008 := by
    have := p_large (p := p); rw [div_le_iff₀ (by positivity)]; linarith
  have c : (((2 : ℕ) : ℝ) + #T * (1.03 / (p * 6 ^ 2))) ≤ #T * 0.058 := by
    push_cast; linarith [mul_le_mul_of_nonneg_left ϑ (Nat.cast_nonneg #T)]
  have := le_of_mul_le_mul_left ((b.trans (mul_le_mul_of_nonneg_right c (by linarith))).trans_eq (mul_assoc ..)) (by linarith)
  linarith

end OfPlane

end EKEX.Geometry
