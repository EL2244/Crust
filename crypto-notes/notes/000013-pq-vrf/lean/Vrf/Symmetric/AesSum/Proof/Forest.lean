import Vrf.Symmetric.AesSum.Proof.ForestBase
import Vrf.Symmetric.AesSum.Proof.ForestPlace
/-! # Sums over a forest under a uniform permutation -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Finset
open scoped ENNReal Nat
variable {X : Type} [Fintype X]

theorem pairs_le {L : List (X × X)} {t : ℕ} (hF : Forest L) (h : ∀ u, size L u ≤ 2 * t) : pairs L ≤ t * L.length := by
  have : ∑ u, ((size L u : ℝ) - 1) ≤ ∑ u, 2 * t * (1 - (size L u : ℝ)⁻¹) := by
    refine sum_le_sum fun u _ => ?_
    have h1 : (1 : ℝ) ≤ size L u := by exact_mod_cast size_pos L u
    have h2 : (size L u : ℝ) ≤ 2 * t := by exact_mod_cast h u
    calc (size L u : ℝ) - 1 = size L u * (1 - (size L u : ℝ)⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (inv_le_one_of_one_le₀ h1))
  rw [← mul_sum, sum_size hF, sum_inv_size hF] at this
  have : (pairs L : ℝ) ≤ t * L.length := by linarith
  exact_mod_cast this
variable [AddCommGroup X]
omit [Fintype X] in
theorem not_clash_nil : ¬ Clash ([] : List ((X × X) × X)) := fun ⟨_, _, h, h'⟩ => h (h' id fun _ h => nomatch h)
/-- A new edge between two components clashes at no more values than there are pairs across it. -/
theorem clash_few (xor : ∀ x : X, x + x = 0) {L : List ((X × X) × X)} {e : X × X} (hF : Forest (e :: L.map (·.1)))
    (h : ¬ Clash L) : (Finset.univ.filter fun v => Clash ((e, v) :: L)).card ≤ size (L.map (·.1)) e.1 * size (L.map (·.1)) e.2 := by
  obtain ⟨f, hf⟩ := exists_solves xor hF.2
  rw [← card_comp, ← card_comp, ← card_product]
  refine (card_le_card fun v hv => ?_).trans (card_image_le (f := fun z => f z.2 - f z.1 + f e.1 + f e.2))
  have hv' := hf.cons xor hF.1 v
  obtain ⟨u, w, hne, hj, huw⟩ := (mem_filter.1 hv).2.joined xor hv'
  have key : ∀ u w, Joined (L.map (·.1)) e.1 u → Joined (L.map (·.1)) e.2 w →
      (f u + if Joined (L.map (·.1)) e.1 u then v - f e.1 - f e.2 else 0) =
      (f w + if Joined (L.map (·.1)) e.1 w then v - f e.1 - f e.2 else 0) →
      v ∈ (comp (L.map (·.1)) e.1 ×ˢ comp (L.map (·.1)) e.2).image fun z => f z.2 - f z.1 + f e.1 + f e.2 := by
    intro u w h1 h2 h3
    rw [if_pos h1, if_neg fun h4 => hF.1 (h4.trans h2.symm), add_zero] at h3
    exact mem_image.2 ⟨(u, w), mk_mem_product (mem_comp.2 h1) (mem_comp.2 h2), by rw [← h3]; abel⟩
  rcases joined_cons.1 hj with hj | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd ((hf.shift xor e.1 _).inj xor h hj huw) hne
  · exact key u w h1 h2 huw
  · exact key w u h2 h1 huw.symm

/-- The permutations that move each component within S as one piece. -/
def rigid (L : List (X × X)) (f : X → X) (S : Finset X) : Finset (Equiv.Perm X) :=
  univ.filter fun p => ∀ u ∈ S, ∀ w, Joined L u w → p u - f u = p w - f w

theorem card_rigid {L : List (X × X)} {f : X → X} {T v : ℝ} (hf : ∀ u w, Joined L u w → f u = f w → u = w)
    (hs : ∀ u, size L u ≤ T) (hTv : T * v < 1) (S : Finset X) :
    (∀ u ∈ S, ∀ w, Joined L u w → w ∈ S) → S.card / (Fintype.card X : ℝ) ≤ v →
    ∃ k : ℕ, (k : ℝ) = ∑ u ∈ S, (1 - (size L u : ℝ)⁻¹) ∧
      (Fintype.card X)! * (1 - (∑ u ∈ S, ((size L u : ℝ) - 1)) / 2 * (v ^ 2 / (1 - T * v))) ≤
        (rigid L f S).card * (Fintype.card X : ℝ) ^ k := by
  induction S using Finset.strongInduction with | H S ih => ?_
  intro hc hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp, by simp [rigid, Fintype.card_perm]⟩
  have hA : comp L a ⊆ S := fun w hw => hc a ha w (mem_comp.1 hw)
  have hne : (comp L a).Nonempty := ⟨a, mem_comp.2 (.refl _ _)⟩
  have hss := sdiff_ssubset hA hne
  have hc' : ∀ u ∈ S \ comp L a, ∀ w, Joined L u w → w ∈ S \ comp L a := fun u hu w h =>
    mem_sdiff.2 ⟨hc u (mem_sdiff.1 hu).1 w h, fun h' => (mem_sdiff.1 hu).2 (mem_comp.2 ((mem_comp.1 h').trans h.symm))⟩
  have hS' : ((S \ comp L a).card : ℝ) / Fintype.card X ≤ v :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (by positivity)) hS
  obtain ⟨k, hk, hb⟩ := ih _ hss hc' hS'
  have h1 := card_step (f := f) (G := rigid L f (S \ comp L a)) (G' := rigid L f S) sdiff_disjoint hne
    (fun u hu w hw => hf u w ((mem_comp.1 hu).symm.trans (mem_comp.1 hw))) (by
      rintro p hp q hq ⟨d, hd⟩
      refine mem_filter.2 ⟨mem_univ _, fun u hu w h => ?_⟩
      by_cases h' : u ∈ comp L a
      · rw [hd u h', hd w (mem_comp.2 ((mem_comp.1 h').trans h)), add_sub_cancel_left, add_sub_cancel_left]
      · have := mem_sdiff.2 ⟨hu, h'⟩
        rw [hq u this, hq w (hc' u this w h)]
        exact (mem_filter.1 hp).2 u this w h)
  rw [card_comp] at h1
  have h2 := step_real h1 (size_pos L a) ((card_lt_card hss).trans_le (card_le_univ S)) hS' (hs a) hTv
  have hx : (1 : ℝ) ≤ size L a := by exact_mod_cast size_pos L a
  have hsum : ∀ F : ℕ → ℝ, ∑ u ∈ S, F (size L u) = ∑ u ∈ S \ comp L a, F (size L u) + size L a * F (size L a) := by
    intro F
    rw [← sum_sdiff hA, sum_congr (s₁ := comp L a) rfl fun u hu => by rw [← (mem_comp.1 hu).size_eq], sum_const, nsmul_eq_mul, card_comp]
  refine ⟨k + (size L a - 1), ?_, ?_⟩
  · rw [hsum fun n => 1 - (n : ℝ)⁻¹, ← hk, Nat.cast_add, Nat.cast_sub (size_pos L a)]
    field_simp; simp
  · rw [hsum fun n => (n : ℝ) - 1, pow_add, mul_comm (_ ^ k), ← mul_assoc]
    have hE : 0 ≤ ∑ u ∈ S \ comp L a, ((size L u : ℝ) - 1) :=
      sum_nonneg fun u _ => sub_nonneg.2 (by exact_mod_cast size_pos L u)
    have hκ : 0 ≤ v ^ 2 / (1 - T * v) := div_nonneg (by positivity) (by linarith)
    have hC : 0 ≤ (size L a : ℝ) * (size L a - 1) := mul_nonneg (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (Fintype.card X : ℝ) ^ k by positivity)
    refine le_trans ?_ (max_le (a := (0 : ℝ)) (by positivity) h3)
    have hN : (0 : ℝ) ≤ (Fintype.card X)! := by positivity
    have hG : (0 : ℝ) ≤ (rigid L f (S \ comp L a)).card * (Fintype.card X : ℝ) ^ k := by positivity
    rw [mul_right_comm]
    generalize (rigid L f (S \ comp L a)).card * (Fintype.card X : ℝ) ^ k = G at *
    generalize v ^ 2 / (1 - T * v) = κ at *
    generalize (size L a : ℝ) * (size L a - 1) = C at *
    generalize ∑ u ∈ S \ comp L a, ((size L u : ℝ) - 1) = E at *
    have h4 : 0 ≤ (E / 2 * κ) * (C / 2 * κ) := by positivity
    have h5 : 0 ≤ E / 2 * κ := by positivity
    have h6 : 0 ≤ C / 2 * κ := by positivity
    rcases le_total (1 - C / 2 * κ) 0 with h | h
    · exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hN (by linarith))
    · refine le_max_of_le_right (le_trans ?_ (mul_le_mul_of_nonneg_right hb h))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hN

theorem card_solves (xor : ∀ x : X, x + x = 0) {L : List ((X × X) × X)} {t m : ℕ} (hF : Forest (L.map (·.1)))
    (hs : ∀ u, size (L.map (·.1)) u ≤ 2 * t) (h : ¬ Clash L) (hm : L.length ≤ m) (hN : 2 * t * (2 * m) < Fintype.card X) :
    (Fintype.card X)! * (1 - t * m * (2 * m / (Fintype.card X : ℝ)) ^ 2 / (1 - 2 * t * (2 * m) / (Fintype.card X : ℝ))) ≤
      (univ.filter fun p : Equiv.Perm X => Solves L p).card * (Fintype.card X : ℝ) ^ L.length := by
  obtain ⟨f, hf⟩ := exists_solves xor hF
  have hN0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hm' : (L.length : ℝ) ≤ m := by exact_mod_cast hm
  have hTv : (2 * t : ℝ) * (2 * m / Fintype.card X) < 1 := by
    rw [← mul_div_assoc, div_lt_one hN0]; exact_mod_cast hN
  set S := univ.filter fun u => size (L.map (·.1)) u ≠ 1 with hS
  have hsum : ∀ F : ℕ → ℝ, F 1 = 0 → ∑ u ∈ S, F (size (L.map (·.1)) u) = ∑ u, F (size (L.map (·.1)) u) :=
    fun F h0 => sum_filter_of_ne fun u _ hu h1 => hu (h1 ▸ h0)
  have h1 := (hsum (fun n => 1 - (n : ℝ)⁻¹) (by simp)).trans (sum_inv_size hF)
  have h2 := (hsum (fun n => (n : ℝ) - 1) (by simp)).trans (sum_size hF)
  rw [List.length_map] at h1
  have hcard : (S.card : ℝ) ≤ 2 * m := by
    have := card_nsmul_le_sum S (fun u => 1 - (size (L.map (·.1)) u : ℝ)⁻¹) 2⁻¹ fun u hu => by
      have h3 : 2 ≤ size (L.map (·.1)) u := by
        have := size_pos (L.map (·.1)) u; have := (mem_filter.1 hu).2; omega
      have : (size (L.map (·.1)) u : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast h3)
      linarith
    rw [h1, nsmul_eq_mul] at this; linarith
  obtain ⟨k, hk, hb⟩ := card_rigid (T := 2 * t) (v := 2 * m / Fintype.card X) (fun u w => hf.inj xor h)
    (fun u => by exact_mod_cast hs u) hTv S
    (fun u hu w hw => mem_filter.2 ⟨mem_univ _, hw.size_eq ▸ (mem_filter.1 hu).2⟩)
    (div_le_div_of_nonneg_right hcard hN0.le)
  obtain rfl : k = L.length := by exact_mod_cast hk.trans h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hb.trans ?_)
  · rw [h2, mul_div_cancel_left₀ _ two_ne_zero, mul_div_assoc (_ * _ : ℝ), mul_div_assoc (2 * t : ℝ)]
    have hp : (pairs (L.map (·.1)) : ℝ) ≤ t * L.length := by simpa using (Nat.cast_le (α := ℝ)).2 (pairs_le hF hs)
    refine sub_le_sub_left (mul_le_mul_of_nonneg_right (hp.trans ?_) (div_nonneg (by positivity) (by linarith))) _
    exact mul_le_mul_of_nonneg_left hm' (by positivity)
  · refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, fun r hr => ?_⟩))
      (by positivity)
    have hj := Joined.edge (List.mem_map_of_mem (f := (·.1)) hr)
    have : p r.1.1 - f r.1.1 = p r.1.2 - f r.1.2 := by
      by_cases hu : r.1.1 ∈ S
      · exact (mem_filter.1 hp).2 _ hu _ hj
      · have h3 : (comp (L.map (·.1)) r.1.1).card ≤ 1 := by
          rw [card_comp]; simp only [hS, mem_filter, mem_univ, true_and, not_not] at hu; exact hu.le
        rw [card_le_one.1 h3 _ (mem_comp.2 (.refl _ _)) _ (mem_comp.2 hj)]
    rw [← hf r hr, ← sub_eq_zero, add_sub_add_comm, this, xor]

/-- One image costs exactly 1/N, since adding a constant permutes the solutions. -/
theorem mean_solves_image (xor : ∀ x : X, x + x = 0) (L : List ((X × X) × X)) (c y : X) :
    (Fintype.card X : ℝ≥0∞) * mean (unif (Equiv.Perm X)) (fun p => ind (Solves L p ∧ p c = y)) =
      mean (unif (Equiv.Perm X)) fun p => ind (Solves L p) := by
  have h1 : ∀ d : X, mean (unif (Equiv.Perm X)) (fun p => ind (Solves L p ∧ p c + d = y)) =
      mean (unif (Equiv.Perm X)) (fun p => ind (Solves L p ∧ p c = y)) := by
    intro d
    rw [← mean_unif_equiv (Equiv.mulLeft (Equiv.addRight d)) fun p => ind (Solves L p ∧ p c = y)]
    refine congrArg _ (funext fun p => ind_congr (and_congr_left' (forall₂_congr fun r _ => ?_)))
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Equiv.coe_addRight]
    rw [add_add_add_comm, xor, add_zero]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_congr rfl fun d _ => h1 d, ← mean_sum]
  refine congrArg _ (funext fun p => ?_)
  rw [sum_eq_single (y - p c) (fun d _ hd => ind_neg fun h => hd (eq_sub_of_add_eq' h.2)) (by simp)]
  simp

/-- Sums that do not clash are nearly as likely under a permutation as when uniform, also given one image. -/
theorem forest_likely (xor : ∀ x : X, x + x = 0) {L : List ((X × X) × X)} {t m : ℕ} (hF : Forest (L.map (·.1)))
    (hs : ∀ u, size (L.map (·.1)) u ≤ 2 * t) (h : ¬ Clash L) (hm : L.length ≤ m) (hN : 2 * t * (2 * m) < Fintype.card X)
    (c y : X) :
    ENNReal.ofReal (1 - t * m * (2 * m / (Fintype.card X : ℝ)) ^ 2 / (1 - 2 * t * (2 * m) / (Fintype.card X : ℝ))) *
      (Fintype.card X : ℝ≥0∞)⁻¹ ^ (L.length + 1) ≤ mean (unif (Equiv.Perm X)) fun π => ind (Solves L π ∧ π c = y) := by
  have hN0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hne : (Fintype.card X : ℝ≥0∞) ≠ 0 := by simp
  have hnt : (Fintype.card X : ℝ≥0∞) ≠ ⊤ := by simp
  rw [← ENNReal.mul_le_mul_iff_right hne hnt, mean_solves_image xor, pow_succ' _ L.length, mul_left_comm, ← mul_assoc _ _⁻¹,
    ENNReal.mul_inv_cancel hne hnt, one_mul, mean_unif, Fintype.card_perm]
  simp only [ind, sum_boole]
  rw [← ENNReal.ofReal_natCast (Fintype.card X), ← ENNReal.ofReal_inv_of_pos hN0, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_natCast (card _), ← ENNReal.ofReal_natCast (_ !),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
  exact card_solves xor hF hs h hm hN
end Vrf.Symmetric.AesSum
