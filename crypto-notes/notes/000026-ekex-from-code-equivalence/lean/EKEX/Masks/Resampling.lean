import EKEX.Masks.Refutation
import EKEX.Masks.Preparations
import EKEX.Geometry.Resampling

/-! # One instance gives many

A distinguisher may be useless on the one code that we were given. So we run it on minors of a slightly longer code: we turn
the marked coordinates by a random isometry and delete `D` pairs of them. Each deleted pair divides the variance of the average
by `p`, and that makes the gap steady unless it comes from very few codes. -/

noncomputable section
namespace EKEX.Masks
open Geometry
variable {p : ℕ} [Modulus p] {I J : Type} [Coordinates I] [Coordinates J] {O : Observers} {T T' : ℝ} {A A' : Finset I}
  {f : Pointed p I → Pointed p I → ℝ} {o o' : I}

theorem _root_.EKEX.Observers.Distinguisher.mono (d : O.Distinguisher T A f) (le : T ≤ T') (sub : A ⊆ A') :
    O.Distinguisher T' A' f where
  bias := O.mono d.bias le
  left π x y fix out := d.left π x y (fun i hi => fix i (sub hi)) fun m => out (sub m)
  right π x y fix out := d.right π x y (fun i hi => fix i (sub hi)) fun m => out (sub m)

/-- The gap does not depend on the order of the other unmarked coordinates. -/
theorem _root_.EKEX.Observers.Distinguisher.gap_restrict (d : O.Distinguisher T A f) {π : Equiv.Perm I}
    (fix : ∀ i ∈ A, π i = i) (ho : o ∉ A) (ho' : o' ∉ A) (U : Code p I) :
    gap f o o' (U.restrict π) = gap f (π o) (π o') U := by
  have both {a b : I} (ha : a ∉ A) (hb : b ∉ A) : f ⟨U.restrict π, a⟩ ⟨U.restrict π, b⟩ = f ⟨U, π a⟩ ⟨U, π b⟩ := by
    rw [← d.left π ⟨U, π a⟩ _ fix (apply_notMem fix ha), ← d.right π _ ⟨U, π b⟩ fix (apply_notMem fix hb)]
    simp [Pointed.permute]
  rw [gap, gap, both ho ho, both ho ho']

/-- More coordinates can always be declared marked. -/
theorem exists_marked {j : ℕ} (few : A.card ≤ j) (room : j + 2 ≤ Fintype.card I) (ho : o ∉ A) (ho' : o' ∉ A) :
    ∃ A' : Finset I, A ⊆ A' ∧ A'.card = j ∧ o ∉ A' ∧ o' ∉ A' := by
  have two : ({o, o'} : Finset I).card ≤ 2 := Finset.card_le_two
  obtain ⟨A', sub, out, card⟩ := Finset.exists_subsuperset_card_eq (s := A) (t := {o, o'}ᶜ) (n := j)
    (fun i hi => by simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction)
    few (by rw [Finset.card_compl]; omega)
  exact ⟨A', sub, card, fun m => by simpa using out m, fun m => by simpa using out m⟩

/-- The distinguisher on longer codes that runs `f` on their minors. -/
def lift (L : Code p J) (o : I) (f : Pointed p I → Pointed p I → ℝ) (x y : Pointed p (J ⊕ I)) : ℝ :=
  f (lower L o x) (lower L o y)

theorem gap_lift (L : Code p J) (o₀ : I) (Y : Code p (J ⊕ I)) :
    gap (lift L o₀ f) (.inr o) (.inr o') Y = gap f o o' (minor L Y) := rfl

/-- A permutation that fixes the new coordinates is a permutation of the old ones. -/
theorem exists_sumCongr {π : Equiv.Perm (J ⊕ I)} (fix : ∀ i ∈ (Finset.univ : Finset J).disjSum A, π i = i) :
    ∃ σ : Equiv.Perm I, (∀ i ∈ A, σ i = i) ∧ π = Equiv.sumCongr (.refl J) σ := by
  have left (a : J) : π (.inl a) = .inl a := fix _ (by simp)
  obtain ⟨⟨τ, σ⟩, rfl⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := π) fun _ ⟨a, e⟩ => ⟨a, e ▸ (left a).symm⟩
  obtain rfl : τ = .refl J := Equiv.ext fun a => Sum.inl_injective (left a)
  exact ⟨σ, fun i hi => Sum.inr_injective (fix (.inr i) (by simpa)), rfl⟩

theorem _root_.EKEX.Observers.Distinguisher.lift (d : O.Distinguisher T A f) (short : Fintype.card I ≤ 2 ^ 14)
    (short' : Fintype.card J ≤ 2 ^ 14) (L : Code p J) (o : I) :
    O.Distinguisher (T + overhead) (Finset.univ.disjSum A) (lift L o f) := by
  have commutes {π : Equiv.Perm (J ⊕ I)} (fix : ∀ i ∈ (Finset.univ : Finset J).disjSum A, π i = i) {x : Pointed p (J ⊕ I)}
      (out : x.point ∉ (Finset.univ : Finset J).disjSum A) :
      ∃ σ : Equiv.Perm I, (∀ i ∈ A, σ i = i) ∧ (lower L o x).point ∉ A ∧ lower L o (x.permute π) = (lower L o x).permute σ := by
    obtain ⟨σ, hσ, rfl⟩ := exists_sumCongr fix
    obtain ⟨Y, a | i⟩ := x
    · simp at out
    · exact ⟨σ, hσ, by simpa [lower] using out, Pointed.ext (minor_restrict σ L Y) rfl⟩
  refine ⟨bias_after d.bias (cheap_lowering short short' L o), fun π x y fix out => ?_, fun π x y fix out => ?_⟩ <;>
    obtain ⟨σ, hσ, unmarked, e⟩ := commutes fix out <;> simp only [Masks.lift, e]
  exacts [d.left σ _ _ hσ unmarked, d.right σ _ _ hσ unmarked]

/-- Isometries of the marked coordinates commute with permutations of the others. -/
theorem averageOn_restrict {π : Equiv.Perm I} (fix : ∀ i ∈ A, π i = i) (φ : Code p I → ℝ) (Y : Code p I) :
    averageOn A φ (Y.restrict π) = averageOn A (fun Y => φ (Y.restrict π)) Y := by
  have fixes : Fixes (space p A) (Isom.ofPerm π) := fixes_ofPerm fix
  have := average_conj (Isom.ofPerm π) (space p A).dual φ Y
  rwa [smul_dual, fixes.smul_of_le le_rfl] at this

theorem negligible_small : negligible ≤ 1 / 2 ^ 200 := by norm_num [negligible]

theorem tiny_small : tiny ≤ 1 / 2 ^ 200 := by norm_num [tiny, negligible]

/-- The arithmetic of Chebyshev's inequality, for a function with values in [0, 1] and the mean `e`. -/
theorem chebyshev_numbers {e q θ β f : ℝ} (hθ : θ < 1) (common : 1 / 2 ^ 44 ≤ q * (1 - θ)) (hβ : 1 / 2 ^ 100 ≤ β) (mean : q ≤ e)
    (enough : f ≤ 0.99 * β * q * (1 - θ) ^ 2) :
    1 / 2 ^ 45 ≤ 0.999 * (e * (1 - θ)) ∧ θ * e ≤ e - tiny - 0.999 * (e * (1 - θ)) ∧
      f * e + negligible ≤ β * (0.999 * (e * (1 - θ))) ^ 2 := by
  have large : 1 / 2 ^ 44 ≤ e * (1 - θ) := common.trans (by gcongr)
  have β0 : 0 ≤ β := le_trans (by positivity) hβ
  have e0 : 0 ≤ e := by by_contra neg; nlinarith
  have small := tiny_small
  have smaller := negligible_small
  have floor : 1 / 2 ^ 100 * (1 / 2 ^ 44) ^ 2 ≤ β * (e * (1 - θ)) ^ 2 := by gcongr
  have main : f * e ≤ 0.99 * β * e * (1 - θ) ^ 2 * e := mul_le_mul_of_nonneg_right (enough.trans (by gcongr)) e0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Resampling.** An inverter on codes with `D` more pairs and `s` more single coordinates shows that every gap is small or rare. -/
theorem weak_of_refutes {N h j D s : ℕ} {β y q θ y' : ℝ}
    (inverter : O.Refutes p (T + overhead) (2 * D + s + N) (h + D + s) (2 * D + s + j) β y)
    (sizes : 2 ≤ j + s ∧ j + 2 ≤ N ∧ j + D + 65 ≤ h ∧ 2 * h + s ≤ N ∧ 2 * D + s + N ≤ 2 ^ 14)
    (θ0 : 0 < θ) (θ1 : θ < 1) (common : 1 / 2 ^ 44 ≤ q * (1 - θ)) (hβ : 1 / 2 ^ 100 ≤ β)
    (enough : forgetting p (j + s) D ≤ 0.99 * β * q * (1 - θ) ^ 2) (loss : y ^ 2 ≤ θ * y' ^ 2) :
    O.Weak p T N h j q y' := by
  rintro I _ A₀ f o o' rfl few d₀ ho₀ ho₀' ne X X0 frequent
  obtain ⟨A, sub, card, ho, ho'⟩ := exists_marked few sizes.2.1 ho₀ ho₀'
  have d := d₀.mono le_rfl sub
  rcases (show 0 ≤ X from X0).eq_or_lt with rfl | pos
  · simpa using sq_nonneg y'
  refine not_lt.1 fun large => ?_
  obtain ⟨L, hL⟩ := (randomCode p (Fin (2 * D + s)) D).support_nonempty
  rw [mem_support_randomCode (by simp)] at hL
  -- the squared gap, cut off at X and scaled to [0, 1]
  set φ : Code p I → ℝ := fun U => min |gap f o o' U| X ^ 2 / X ^ 2 with hφ
  have bounded (U) : 0 ≤ φ U ∧ φ U ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (pow_le_pow_left₀ (le_min (abs_nonneg _) X0) (min_le_right _ _) 2)⟩
  have scaled : X ^ 2 * (randomCode p I h).ex φ = (randomCode p I h).ex fun U => min |gap f o o' U| X ^ 2 := by
    rw [hφ, Law.ex_div_const]; field_simp
  have mean : q ≤ (randomCode p I h).ex φ := by rwa [hφ, Law.ex_div_const, le_div_iff₀ (by positivity)]
  obtain ⟨deviation, lower, upper⟩ := chebyshev_numbers θ1 common hβ mean enough
  refine inverter (Fin (2 * D + s) ⊕ I) (Finset.univ.disjSum A) (lift L o f) (.inr o) (.inr o') (by simp) (by simp [card])
    (d.lift (by omega) (by simp; omega) L o) (by simpa) (by simpa) (by simpa)
    (averageOn (Finset.univ.disjSum A) fun Y => φ (minor L Y)) (X ^ 2) _
    ⟨average_mem fun _ => bounded _, invariant_average _ _, ?_, by positivity, fun Y => ?_, deviation, ?_, ?_⟩
  · intro π fix fo fo' Y
    rw [averageOn_restrict fix]
    refine congrFun (congrArg _ (funext fun Y => ?_)) Y
    simp only [hφ, ← gap_lift L o]
    rw [(d.lift (by omega) (by simp; omega) L o).gap_restrict fix (by simpa) (by simpa), fo, fo']
  · rw [averageOn, average, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun γ => ?_
    simp only [gap_lift, hφ]
    rw [mul_div_cancel₀ _ (by positivity), ← sq_abs (gap _ _ _ _)]
    exact pow_le_pow_left₀ (le_min (abs_nonneg _) X0) (min_le_left _ _) 2
  · have near := (close_minor (I := I) (H := h + D + s) (h := h) hL (by simp; omega) (by simp; omega) (by omega)).abs_ex_sub_le
      (fun U => (bounded U).1) fun U => (bounded U).2
    rw [Law.ex_map] at near
    rw [(stable_randomCode _ _).ex_average]
    calc y ^ 2 ≤ θ * (X ^ 2 * (randomCode p I h).ex φ) := loss.trans (by rw [scaled]; gcongr)
      _ = X ^ 2 * (θ * (randomCode p I h).ex φ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 near).1]) (by positivity)
  · refine (variance_resample_le (j := j + s) (h := h) hL (by simp) sizes.1 (by simp [card]; omega) (by simp; omega)
      (by simp [card]; omega) (by simp; omega) bounded).trans (le_trans ?_ upper)
    linarith [mul_le_mul_of_nonneg_left ((randomCode p I h).variance_le_ex φ bounded) (forgetting_pos (p := p) (j + s) D).le]

end EKEX.Masks
