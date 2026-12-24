import Vrf.Math.Negacyclic.Statement
import Common.Channels.Proof.PadsLaw
/-! # Laws of picked coefficients, and the counts for floors -/
noncomputable section
namespace Vrf.Math.Negacyclic
open Common Common.Subgaussian Digest Digest.Poly Vrf.Math.Ring Finset Classical
open scoped ENNReal

/-- Events on independent coordinates multiply. -/
theorem chance_pi {κ : Type} [Fintype κ] {B : κ → Type} (P : ∀ k, PMF (B k)) (T : ∀ k, Set (B k)) :
    (pi P).toOuterMeasure {y | ∀ k, y k ∈ T k} = ∏ k, (P k).toOuterMeasure (T k) := by
  simp only [PMF.toOuterMeasure_apply]
  rw [← tsum_pi]
  refine tsum_congr fun y => ?_
  by_cases h : ∀ k, y k ∈ T k
  · rw [Set.indicator_of_mem (by exact h), pi_apply]; exact prod_congr rfl fun k _ => (Set.indicator_of_mem (h k) _).symm
  · rw [Set.indicator_of_notMem (by exact h)]
    obtain ⟨k, hk⟩ := not_forall.1 h
    exact (prod_eq_zero (mem_univ k) (Set.indicator_of_notMem hk _)).symm
theorem unif_fun (τ S : Type) [Fintype τ] [DecidableEq τ] [Fintype S] [Nonempty S] : unif (τ → S) = Subgaussian.pi fun _ => unif S := by
  ext y; simp [pi_apply, ENNReal.inv_pow]
theorem chance_finset {S : Type} [Fintype S] [Nonempty S] (T : Finset S) :
    (unif S).toOuterMeasure (T : Set S) = (#T : ℝ≥0∞) / Fintype.card S := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]; simp

section
variable {d : ℕ} [NeZero d] {S ι ρ τ : Type} [CommRing S] [Fintype ι]
/-- The picked coefficients, as an additive map of the matrix. -/
def pickHom (x : ι → Poly d S) (pl : τ → ρ × Fin d) : (ρ → ι → Poly d S) →+ (τ → S) :=
  .mk' (fun A t => (∑ l, A (pl t).1 l * x l) (pl t).2) fun A B => funext fun t => by simp [add_mul, sum_add_distrib]
theorem pickHom_onto {w : ℕ} {x : ι → Poly d S} {pl : τ → ρ × Fin d} (hx : Onto w x) (hp : Window w pl) :
    Function.Surjective (pickHom x pl) := fun y => by
  choose s hs using hp.2
  choose a ha using fun r => hx (s r) (of fun j => Function.extend pl y 0 (r, j))
  exact ⟨a, funext fun t => (ha _ _ (hs _ t rfl)).trans (hp.1.extend_apply y 0 t)⟩
variable [Fintype S] [Fintype ρ] [Fintype τ] [DecidableEq ι] [DecidableEq ρ]
theorem pick_law [DecidableEq τ] {w : ℕ} {x : ι → Poly d S} {pl : τ → ρ × Fin d} (hx : Onto w x) (hp : Window w pl) (off : τ → S) :
    (unif (ρ → ι → Poly d S)).map (pick x pl off) = unif (τ → S) := ext_mean fun g => by
  rw [mean_map, ← mean_unif_equiv (Equiv.addRight off) g, ← Channels.Pads.mean_unif_onto _ (pickHom_onto hx hp)]; rfl
theorem pick_chance {w : ℕ} {x : ι → Poly d S} {pl : τ → ρ × Fin d} (hx : Onto w x) (hp : Window w pl) (off : τ → S)
    (T : τ → Set S) : (unif (ρ → ι → Poly d S)).toOuterMeasure {A | ∀ t, pick x pl off A t ∈ T t} =
      ∏ t, (unif S).toOuterMeasure (T t) := by
  rw [← chance_pi, ← unif_fun, ← pick_law hx hp off, PMF.toOuterMeasure_map_apply]; rfl
end
theorem uniform : Uniform := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ off hx hp =>
  ⟨pick_law hx hp off, fun T => (pick_chance hx hp off fun t => T t).trans (prod_congr rfl fun _ _ => chance_finset _)⟩

/-! ## Floors -/
theorem chance_le {q : ℕ} [NeZero q] {T : Set (ZMod q)} {α : Type} (F : Finset α) (f : α → ZMod q) (h : ∀ y ∈ T, ∃ a ∈ F, f a = y) :
    (unif (ZMod q)).toOuterMeasure T ≤ (#F : ℝ≥0∞) / q := by
  refine ((unif _).toOuterMeasure.mono (s₂ := (F.image f : Finset _)) fun y hy => by simpa using h y hy).trans ?_
  refine (chance_finset _).trans_le ?_
  rw [ZMod.card]; gcongr; exact card_image_le
theorem sameFloor_le (q Δ : ℕ) [NeZero q] (h : 0 < Δ) : (unif (ZMod q)).toOuterMeasure (sameFloor q Δ) ≤ (2 * Δ - 1 : ℕ) / q := by
  refine (chance_le (Ioo (-Δ : ℤ) Δ) Int.cast ?_).trans_eq (by congr; simp; omega)
  rintro _ ⟨φ, φ', e, rfl⟩
  refine ⟨(φ.val : ℤ) - φ'.val, ?_, by simp⟩
  have h1 := Nat.div_add_mod φ.val Δ; have h2 := Nat.div_add_mod φ'.val Δ
  have h3 := Nat.mod_lt φ.val h; have h4 := Nat.mod_lt φ'.val h
  rw [e] at h1; rw [mem_Ioo]; omega
theorem share_le (q Δ : ℕ) : ((2 * Δ - 1 : ℕ) / q : ℝ≥0∞) ≤ 2 / ((q - 1) / Δ : ℕ) := by
  rcases Nat.eq_zero_or_pos ((q - 1) / Δ) with h | h
  · simp [h, ENNReal.div_zero]
  have h1 := Nat.div_mul_le_self (q - 1) Δ
  have hq : 0 < q := by rcases q with _ | q <;> simp_all
  rw [ENNReal.div_le_iff (by exact_mod_cast hq.ne') (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast h.ne')) (.inl (by simp))]
  have : (2 * Δ - 1) * ((q - 1) / Δ) ≤ 2 * q := by
    calc _ ≤ 2 * Δ * ((q - 1) / Δ) := by gcongr; omega
      _ ≤ 2 * q := by rw [mul_assoc, mul_comm Δ]; omega
  exact_mod_cast this
theorem sameFloor4_le (q Δ : ℕ) [NeZero q] (h : 0 < Δ) (hq : q ≡ 1 [MOD 4 * Δ]) :
    (unif (ZMod q)).toOuterMeasure (sameFloor4 q Δ) ≤ (q + 1) / (2 * q) := by
  have q0 := NeZero.ne q
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' (by omega)).1 hq.symm
  have hq' : (q : ℤ) = 4 * Δ * n + 1 := by have : q = 4 * Δ * n + 1 := by omega
                                           exact_mod_cast this
  have qz : ((4 * Δ * n + 1 : ℤ) : ZMod q) = 0 := by rw [← hq']; simp
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · obtain rfl : q = 1 := by omega
    exact ((mean_ind _ _).ge.trans (mean_ind_le_one _ (· ∈ sameFloor4 1 Δ))).trans (by norm_num [ENNReal.div_self])
  -- such a difference is 4Δ·a + r with 0 ≤ a < n and -Δ < r ≤ Δ, or it is -Δ
  refine (chance_le (insertNone (Ico (0 : ℤ) n ×ˢ Ioc (-Δ : ℤ) Δ)) (fun o => o.elim ((-Δ : ℤ) : ZMod q) fun p => ((4 * Δ * p.1 + p.2 : ℤ) : ZMod q)) ?_).trans ?_
  · rintro _ ⟨φ, φ', e, rfl⟩
    have b (ψ : ZMod q) : ψ.val / Δ ≤ 4 * n := Nat.div_le_of_le_mul (by
      have := ψ.val_lt; rw [show Δ * (4 * n) = 4 * Δ * n by ring]; omega)
    have h3 := Nat.mod_lt φ.val h; have h4 := Nat.mod_lt φ'.val h
    have b1 := b φ; have b2 := b φ'
    have h1 : (Δ : ℤ) * (φ.val / Δ : ℕ) + (φ.val % Δ : ℕ) = φ.val := by exact_mod_cast Nat.div_add_mod φ.val Δ
    have h2 : (Δ : ℤ) * (φ'.val / Δ : ℕ) + (φ'.val % Δ : ℕ) = φ'.val := by exact_mod_cast Nat.div_add_mod φ'.val Δ
    generalize φ.val / Δ = a, φ'.val / Δ = a', φ.val % Δ = r, φ'.val % Δ = r' at *
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (a : ℤ) - a' = 4 * t := ⟨(a - a') / 4, by omega⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = r - r' := ⟨_, rfl⟩
    have D : φ - φ' = ((4 * Δ * t + δ : ℤ) : ZMod q) := by
      rw [show 4 * Δ * t + δ = (φ.val : ℤ) - φ'.val by linear_combination h1 - h2 - Δ * ht + hδ]; simp
    rw [D]
    by_cases t0 : t < 0
    · refine ⟨some (t + n, δ + 1), by simp only [some_mem_insertNone, mem_product, mem_Ico, mem_Ioc]; omega, ?_⟩
      rw [← add_zero ((4 * Δ * t + δ : ℤ) : ZMod q), ← qz, ← Int.cast_add]; exact congrArg Int.cast (by ring)
    by_cases tn : t < n
    · exact ⟨some (t, δ), by simp only [some_mem_insertNone, mem_product, mem_Ico, mem_Ioc]; omega, rfl⟩
    have top : ((4 * Δ * t + δ : ℤ) : ZMod q) = ((δ - 1 : ℤ) : ZMod q) := by
      rw [← add_zero ((δ - 1 : ℤ) : ZMod q), ← qz, ← Int.cast_add, show t = n by omega]; exact congrArg _ (by ring)
    rw [top]
    by_cases hΔ : δ - 1 = -Δ
    · exact ⟨none, none_mem_insertNone, by rw [hΔ]; rfl⟩
    · exact ⟨some (0, δ - 1), by simp only [some_mem_insertNone, mem_product, mem_Ico, mem_Ioc]; omega, congrArg Int.cast (by ring)⟩
  · have c : 2 * #(insertNone (Ico (0 : ℤ) n ×ˢ Ioc (-Δ : ℤ) Δ)) = q + 1 := by
      rw [card_insertNone, card_product, Int.card_Ico, Int.card_Ioc, show ((Δ : ℤ) - -Δ).toNat = 2 * Δ by omega,
        show ((n : ℤ) - 0).toNat = n by omega, show q = 4 * Δ * n + 1 by omega]; ring
    rw [← ENNReal.mul_div_mul_left _ _ (c := 2) (by simp) (by simp)]
    exact le_of_eq (by congr 1; exact_mod_cast c)
theorem half_lt {q : ℕ} (h : 50 < q) : ((q + 1) / (2 * q) : ℝ≥0∞) < 51 / 100 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h' : (50 : ℝ) < q := by exact_mod_cast h
  have hq : (2 * q : ℝ≥0∞) ≠ 0 := by simp; omega
  rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by simp) hq) (ENNReal.div_ne_top (by simp) (by simp))]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
theorem floors : Floors := fun q Δ _ h => ⟨sameFloor_le q Δ h, share_le q Δ, fun hq => ⟨sameFloor4_le q Δ h hq, half_lt⟩⟩

theorem agree : Agree := fun d _ q Δ _ ι ρ τ _ _ _ _ _ w x pl off φ φ' h hx hp e => by
  have key (T : Set (ZMod q)) (E : ZMod q → ZMod q → Prop) (c : ℝ≥0∞) (hE : ∀ a b, E a b → a - b ∈ T)
      (hc : (unif (ZMod q)).toOuterMeasure T ≤ c) :
      (unif _).toOuterMeasure {A | ∀ t, E (φ A t) (φ' A t)} ≤ c ^ Fintype.card τ := by
    refine ((unif _).toOuterMeasure.mono (s₂ := {A | ∀ t, pick x pl off A t ∈ T}) fun A hA t => ?_).trans ?_
    · rw [← e]; exact hE _ _ (hA t)
    · refine (pick_chance hx hp off fun _ => T).trans_le ?_
      rw [prod_const, card_univ]; gcongr
  exact ⟨key (sameFloor q Δ) (fun a b => a.val / Δ = b.val / Δ) _ (fun a b h => ⟨a, b, h, rfl⟩) ((sameFloor_le q Δ h).trans (share_le q Δ)),
    fun hq h50 => key (sameFloor4 q Δ) (fun a b => a.val / Δ % 4 = b.val / Δ % 4) _ (fun a b h => ⟨a, b, h, rfl⟩)
      ((sameFloor4_le q Δ h hq).trans (half_lt h50).le)⟩

/-- A power of a share against a power of two, from a comparison of integers. -/
theorem div_pow_lt {a b n N : ℕ} (h : a ^ n * 2 ^ N < b ^ n) (hb : b ≠ 0) : ((a : ℝ≥0∞) / b) ^ n < 2⁻¹ ^ N := by
  have : (0 : ℝ) < b := by positivity
  rw [← ENNReal.toReal_lt_toReal (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simpa))) (ENNReal.pow_ne_top (by simp))]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  rw [div_pow, inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-! ## One coefficient modulo a power of two -/
theorem oneScalar : OneScalar := fun d _ e i ι _ _ x c off t hx => by
  have reach : ∃ a : ι → Poly d (ZMod (2 ^ e)), (∑ l, a l * red (2 ^ e) x l) c = 2 ^ i * t := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    obtain ⟨j, hj⟩ := not_forall.1 (mt cast_zmod_eq_zero.2 hl)
    have x0 : x l j ≠ 0 := fun h => hj (h ▸ dvd_zero _)
    obtain ⟨n, u, hu, hn⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 x0)
    have ni : n ≤ i := by
      by_contra hlt
      exact hj (Int.natCast_dvd.2 (hn ▸ (pow_dvd_pow 2 (by omega)).mul_right u))
    have unit : IsUnit (u : ZMod (2 ^ e)) := (ZMod.isUnit_iff_coprime _ _).2 ((Nat.coprime_two_right.2 hu).pow_right e)
    have dv : ((x l j : ℤ) : ZMod (2 ^ e)) ∣ 2 ^ i * t := by
      refine (map_dvd (Int.castRingHom _) (Int.dvd_natAbs.2 dvd_rfl)).trans ?_
      rw [hn, eq_intCast]; push_cast
      exact unit.mul_right_dvd.2 ((pow_dvd_pow 2 ni).mul_right t)
    obtain ⟨v, hv⟩ := dv
    refine ⟨Pi.single l (of (Pi.single (c - j) (sign c j * v))), ?_⟩
    rw [Fintype.sum_eq_single l fun l' h' => by simp [h'], Pi.single_eq_same, mul_apply,
      Fintype.sum_eq_single j fun j' h' => by simp [h'], hv]
    have : (sign c j : ZMod (2 ^ e)) * sign c j = 1 := by unfold sign; split_ifs <;> simp
    simp only [of_apply, Pi.single_eq_same, cast_apply]
    linear_combination (v * x l j) * this
  refine ⟨reach, ?_⟩
  obtain ⟨a₀, h₀⟩ := reach
  intro law
  refine ext_mean fun g => ?_
  simp only [law, mean_map]
  rw [← mean_unif_equiv (Equiv.addRight a₀) fun a => g ((∑ l, a l * red (2 ^ e) x l) c + off)]
  refine mean_congr _ fun a _ => ?_
  refine congrArg g ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← h₀]; exact add_right_comm _ _ _
end Vrf.Math.Negacyclic
