import ThreeXors.ThreeObjects.MatrixAndFunction.LocalityGivesMatrix

/-! # The weak pseudorandom function has the width 2^(3z)

Theorem 17.2 with the width of its part (b). The main theorem needs only a larger width, for which the branching program
comes from the depth. Here the program is built directly: the table of Φ, applied to programs for the inner products. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.LookupMatrices
open Finset Notions Pke.Keys Pke.Split Pke.LocalGenerators Pke.WeakPrfs.Lin

theorem hasProg_lookupPrf {K La b ν κ π : ℕ} (Φ : V La → V K → F2) (e₁ : Fin ν × V b ≃ Fin κ)
    (e₂ : Fin ν × (Fin K × V b ⊕ Fin La) ≃ Fin π) :
    HasProg (fun p : V κ × V π => lookupPrf Φ e₁ e₂ p.1 p.2)
      (ν * (2 ^ (La + K + 1) * ((La + K) * (2 ^ b * 2 + 1) + 1)) + 1) := by
  have index (i : Fin ν) : HasProgs (fun (p : V κ × V π) l => p.2 (e₂ (i, .inr l))) (2 ^ b * 2 + 1) :=
    (IsAffine.hasProgs (by fun_prop)).mono (by omega)
  have lookups (i : Fin ν) :
      HasProgs (fun (p : V κ × V π) a => ∑ c, p.2 (e₂ (i, .inl (a, c))) * p.1 (e₁ (i, c))) (2 ^ b * 2 + 1) :=
    fun j => (HasProg.sum_const (f := fun c (p : V κ × V π) => p.2 (e₂ (i, .inl (j.1, c))) * p.1 (e₁ (i, c))) univ
      fun c _ => (IsAffine.hasProg (by fun_prop)).mul (IsAffine.hasProg (by fun_prop))).mono (by simp)
  exact (HasProg.sum_const univ fun i _ => (HasProg.table_two_pow fun y : V La × V K => Φ y.1 y.2).subst
    ((index i).prodMk (lookups i))).mono (by simp)

/-- **Theorem 17.2(b),** from a composed generator with few lookups and a short function index. -/
theorem narrow_weak_prf_of_composed {K La D s z n p S c L : ℕ}
    (composed : HasComposedGenerator K La D (2 ^ s) z (4 * n + 3) p (2 ^ S) (2 ^ (c * n)) (1 / 4))
    (short : 2 * (La + K) + 3 ≤ z) (hs : s ≤ z) (hz : z ≤ n)
    (hν : L + 6 * n + 6 ≤ 2 ^ z) (hS : 7 * L + c * n + 100 * n ≤ S) : HasWeakPrf n (3 * z) (D + 3) L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨ptr, lab, Φ, depth, hH, secure⟩ := composed
  let G : ComposedMap _ _ _ _ _ := ⟨ptr, lab, Φ⟩
  obtain ⟨ν, copies⟩ : ∃ ν, ν = L + 4 * n + 6 := ⟨_, rfl⟩
  have few : ν ≤ 2 ^ z := by omega
  have copies_le : ν ≤ 2 ^ (4 * n + 3) := few.trans (pow (by omega))
  obtain ⟨e₁⟩ : Nonempty (Fin ν × V z ≃ Fin (ν * 2 ^ z)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨e₂⟩ : Nonempty (Fin ν × (Fin K × V z ⊕ Fin La) ≃ Fin (ν * (K * 2 ^ z + La))) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have sum := sum_of_composed_pseudorandom (G := G) (E := L) (S' := L + c * n + (4 * n + 3) + 1) secure copies_le
    (by omega) (by omega)
  have prf := lookupPrf_secure (G := G) (s' := 2 ^ L) hH sum
    (add_le_pow_succ le_rfl (pow (by omega)) (mul_le_pow_add copies_le le_rfl) (by omega)) e₁ e₂
  -- Each of the at most 2^z copies has a size below 2^(2z).
  have sizes {t : ℕ} (h : t < 2 ^ z * 2 ^ z) : ν * t + 1 ≤ 2 ^ (3 * z) := calc
    _ ≤ 2 ^ z * (t + 1) := by grw [few]; linarith [Nat.two_pow_pos z]
    _ ≤ 2 ^ z * (2 ^ z * 2 ^ z) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
  have inputs : La + K + 1 ≤ 2 ^ (La + K) := Nat.lt_two_pow_self
  have wide : 8 * (2 ^ (La + K) * 2 ^ (La + K)) ≤ 2 ^ z := le_of_eq_of_le (by ring) (pow short)
  have program : 2 ^ (La + K + 1) * ((La + K) * (2 ^ z * 2 + 1) + 1) < 2 ^ z * 2 ^ z := calc
    _ ≤ 2 * 2 ^ (La + K) * (2 ^ (La + K) * (3 * 2 ^ z)) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (le_trans (by nlinarith [Nat.two_pow_pos z]) (Nat.mul_le_mul_right _ inputs))
    _ < 8 * (2 ^ (La + K) * 2 ^ (La + K)) * 2 ^ z := by
      nlinarith [Nat.mul_pos (Nat.mul_pos (La + K).two_pow_pos (La + K).two_pow_pos) z.two_pow_pos]
    _ ≤ _ := Nat.mul_le_mul_right _ wide
  have width : (La + K) * (2 * 2 ^ z + 1) + 2 ^ z < 2 ^ z * 2 ^ z := calc
    _ < 8 * (La + K + 1) * 2 ^ z := by nlinarith [Nat.two_pow_pos z]
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by nlinarith) wide)
  exact ⟨_, _, lookupPrf Φ e₁ e₂, (Nat.le_succ _).trans (sizes (by omega)),
    (Nat.le_succ _).trans (sizes (by nlinarith [Nat.zero_le (La * 2 ^ z), Nat.zero_le (K * 2 ^ z)])),
    (hasTower_lookupPrf (depth.mono le_rfl (pow hs)) e₁ e₂).mono le_rfl (sizes width),
    (hasProg_lookupPrf Φ e₁ e₂).mono (sizes program), prf.mono le_rfl (by simp [lv])⟩

/-- **Theorem 17.2.** The numbers are chosen as in `locality_gives_matrix`. -/
theorem locality_gives_narrow_function : ∀ k d, 0 < d → ∃ x, 3 ≤ x ∧ ∀ e c, ∃ F z₀, ∀ z ≥ z₀, ∀ n L,
    z ≤ n → 4 * n + 3 ≤ 2 ^ e * z → 16 * (L + F * n) ≤ 2 ^ z →
    (∀ u, z ≤ u → u ≤ 4 * n + 3 →
      ∃ p, HasLocalGenerator k u (u + u / d) p (2 ^ (F * (L + n))) (2 ^ (c * u)) (1 / (x * (e + 1) : ℕ))) →
    (∃ K ≤ 2 ^ (x * e), HasLookupMatrix n K z z z L) ∧ ∃ D ≤ x * (e + 1), HasWeakPrf n (3 * z) D L := by
  intro k d hd
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- One step adds D₀ + 1 to the depth, and multiplies the number of lookups by at most 2^β.
  obtain ⟨D₀, S₀, node⟩ := hasTower_eval_truth_table k
  obtain ⟨β, hβ⟩ : ∃ β, 2 ^ k + k + S₀ + 2 ≤ 2 ^ β := ⟨_, Nat.lt_two_pow_self.le⟩
  obtain ⟨x, hx⟩ : ∃ x, x = β * (2 * d) + 9 * (2 * d * (D₀ + 1)) + 4 * (2 * d) + 31 := ⟨_, rfl⟩
  refine ⟨x, by omega, fun e c => ?_⟩
  -- There are r steps, and x pays for their lookups, their depth and their advantages.
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * d * e := ⟨_, rfl⟩
  have budget : x * e = β * r + 9 * (r * (D₀ + 1)) + 4 * r + 31 * e := by rw [hr, hx]; ring
  have one_more : x * (e + 1) = x * e + x := by ring
  refine ⟨7 * c + 26 + 101, 4 * 2 ^ (β * r) + β * r + (2 * (β * r) + 4) * (r * (D₀ + 1)) + r + 2 * β + 2 * d + 4,
    fun z hz n L hzn cover room generators => ?_⟩
  have lookups_pos := Nat.two_pow_pos (β * r)
  have start : z ≤ 4 * n + 3 := by omega
  have steps_le : r ≤ 2 ^ n := le_trans (by omega) Nat.lt_two_pow_self.le
  -- The composition reaches the full length, and has advantage 1/4 against size 2^S.
  obtain ⟨S, hS⟩ : ∃ S, S = 7 * L + (7 * c + 26) * n + 100 * n := ⟨_, rfl⟩
  have full : lenAt d (4 * n + 3) z r = 4 * n + 3 :=
    le_antisymm (lenAt_le start _) (hr ▸ (le_min cover le_rfl).trans (lenAt_double hd start (by omega) e))
  have advantage : r * (1 / (x * (e + 1) : ℕ) : ℝ) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
    exact_mod_cast (by omega : r * 4 ≤ 1 * (x * (e + 1)))
  have distinguisher := calc 2 ^ S + r * (2 ^ (4 * n + 3) * (2 ^ β) ^ 2)
    _ ≤ 2 ^ (S + 1) :=
      add_le_pow_succ le_rfl le_rfl (mul_le_pow_add steps_le (mul_le_pow_add le_rfl (pow_mul ..).ge)) (by omega)
    _ ≤ 2 ^ (S + n + (7 * c + 120) * L) := pow (by omega)
    _ = 2 ^ ((7 * c + 26 + 101) * (L + n)) := by rw [hS]; ring
  have composed := compose_repeatedly node hβ start
    (fun u low high => (generators u low high).imp fun p generator =>
      generator.mono le_rfl le_rfl (pow (Nat.mul_le_mul_left c high)) le_rfl)
    r (2 ^ S) distinguisher
  rw [full, ← pow_mul] at composed
  obtain ⟨K, La, p, hK, hLa, composed⟩ :=
    (composed.mono le_rfl (size_of_composed_index_map_le (by omega) steps_le (by omega)) advantage)
      |>.hasComposedGenerator le_rfl
  -- Add up independent copies.
  have copies : L + 6 * n + 6 ≤ 2 ^ z := by rw [add_mul] at room; omega
  exact ⟨⟨K, hK.trans (pow (by omega)),
      lookup_matrix_of_composed composed (by omega) (by omega) (by omega) hzn (by omega) copies hS.ge⟩,
    r * (D₀ + 1) + 3, by omega,
      narrow_weak_prf_of_composed composed (by omega) (by omega) hzn copies hS.ge⟩

end Pke.LookupMatrices
