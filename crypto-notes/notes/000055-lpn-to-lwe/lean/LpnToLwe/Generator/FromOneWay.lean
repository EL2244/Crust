import LpnToLwe.Generator.Definition
import LpnToLwe.Generator.FirstLink
import LpnToLwe.Generator.Universal

/-!
# From a one-way function to a generator

Proposition 14.4, put together. A good length gives a fixed weakly one-way function (`GoodLength.exists_family`), which
gives a link with one more bit (`GoodLength.hasLink`), which a tree stretches as far as we need
(`HasLink.stretch`). The space grows only by a constant factor at each stage.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography

theorem GoodLength.mono {ℓ : ℕ} {h h' S S' τ τ' : ℝ} (good : GoodLength ℓ h S τ) (hh : h' ≤ h) (hS : S ≤ S')
    (hτ : τ ≤ τ') : GoodLength ℓ h' S' τ' :=
  let ⟨a, s, t, programs, ha, hℓ, hs, ht, oneWay⟩ := good
  ⟨a, s, t, programs, hh.trans ha, hℓ, hs.trans hS, ht.trans hτ, oneWay⟩

theorem GoodLength.le_space {ℓ : ℕ} {h S τ : ℝ} (good : GoodLength ℓ h S τ) : ℓ ≤ S :=
  let ⟨_, _, _, _, _, hℓ, hs, _⟩ := good
  (Nat.cast_le.2 hℓ).trans hs

/-- Trying all inputs inverts any program, so the hardness at a good length `ℓ` is at most about `ℓ`. -/
theorem GoodLength.hardness_le : ∃ C : ℕ, ∀ (ℓ S τ : ℕ) (hardness : ℝ), GoodLength ℓ hardness S τ →
    (2 : ℝ) ^ hardness ≤ 2 ^ ℓ * (S + τ + 2) ^ C := by
  refine ⟨34, fun ℓ S τ hardness good => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, S + τ + 2 = N := ⟨_, rfl⟩
  have two : 2 ≤ N := by omega
  have short : ℓ ≤ N := (Nat.cast_le.1 good.le_space).trans (by omega)
  obtain ⟨h, P, _, m, keys, f, hh, -, hm, computable, hard⟩ := good.exists_family two (by omega) (by omega)
  have small : ⌊(2 : ℝ) ^ h⌋₊ < 2 ^ ℓ * N ^ 34 := lt_of_not_ge fun large => by
    have inverted := one_le_of_oneWayFamily hard computable.hasCirc <| large.trans' <| Nat.mul_le_mul_left _ <| by
      simp only [len_fun, Fintype.card_fin, len_F2]; monomial_bound two
    linarith [Real.rpow_pos_of_pos two_pos (-h / 100)]
  subst hN
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two hh).trans (mod_cast (Nat.lt_of_floor_lt small).le)

/-- A link is a generator. A circuit for the attacker's view compares each output symbol with each of its values. -/
theorem HasLink.hasGenerator {ℓ s N b P S T space time : ℕ} {ε : ℝ} (h : HasLink ℓ s (N * b) ε P S time)
    (hℓ : ℓ ≤ space) (hS : S ≤ space) (size : T + (P + N * 2 ^ b) * (b + T + 4) ≤ s) :
    HasGenerator T ε N b space time := fun κ _ few => by
  obtain ⟨L, hides, length, runs⟩ := h (κ × Fin b) (by simpa using Nat.mul_le_mul_right b few)
  refine ⟨⟨L.Pub, L.law.map fun z => (z.1, Function.extend (Fin.castLE hℓ) z.2 0),
    fun z i t => L.out z.1 (fun r => z.2 (r.castLE hℓ)) (i, t), fun i t => ?_⟩, fun X _ g affine table => ?_⟩
  · refine (runs.computableIn (Y := (L.Pub → F2) × Str space) (pub := Prod.fst) (seed := fun z r => z.2 (r.castLE hℓ))
      Set.subset_union_left (bitsOf_subset.2 fun r => ?_) (i, t)).le hS le_rfl
    exact .inr ⟨_, rfl⟩
  let view : L.Pub ⊕ κ × Str b → (L.Pub → F2) × (κ × Fin b → F2) → F2 :=
    Sum.elim (fun p x => x.1 p) fun v x => if (fun t => x.2 (v.1, t)) = v.2 then 1 else 0
  have easy : ∀ i, HasCirc (view i) b := Sum.rec (fun p => ((IsProj.apply p).comp IsProj.id.fst).hasCirc) fun v =>
    ((hasCirc_eq_const v.2).comp_proj (f := fun (x : (L.Pub → F2) × (κ × Fin b → F2)) t => x.2 (v.1, t))
      (by fun_prop)).mono (by simp)
  have seen : (fun x => g x.1 + ∑ i, table i fun t => x.2 (i, t)) ∈ affineIn (Set.range view) X := by
    refine add_mem (affineIn.comp affine Prod.fst ?_) (affineIn.sum _ fun i _ => ?_)
    · rintro _ ⟨p, rfl⟩
      exact affineIn.of_bit (B := Set.range view) ⟨.inl p, rfl⟩
    · simpa [view] using affineIn.sum Finset.univ fun v _ =>
        affineIn.of_bit (B := Set.range view) ⟨.inr (i, v), rfl⟩ fun β => if β = 1 then table i v else 0
  convert AffIndist.of_indist (S := T) hides.pseudorandom easy seen (size.trans' ?_) using 1
  · simp only [Law.map_map, (Fin.castLE_injective hℓ).extend_apply]
  · exact Law.bind_congr L.law fun z => (law_equiv (Equiv.curry κ (Fin b) F2) fun u => g z.1 + ∑ i, table i (u i)).symm
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]; gcongr

/-- The hardness `2 ^ h` and the failure probability `2 ^ (-h / 100)`, in terms of `2 ^ ρ` for `ρ = ⌊h / 40⌋`. -/
theorem exists_scale {h : ℝ} {B : ℕ} (two : 2 ≤ B) (large : (B : ℝ) ^ 200 ≤ (2 : ℝ) ^ h) :
    ∃ ρ : ℕ, B ≤ 2 ^ ρ ∧ (2 ^ ρ) ^ 40 ≤ ⌊(2 : ℝ) ^ h⌋₊ ∧ B / (2 ^ ρ : ℕ) ≤ (2 : ℝ) ^ (-h / 100) := by
  have two' : (2 : ℝ) ≤ B := mod_cast two
  have root : B ≤ (2 : ℝ) ^ (h / 200) := le_of_pow_le_pow_left₀ (n := 200) (by omega) (by positivity) <| by
    rwa [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  have big : 1 ≤ h / 200 := (Real.rpow_le_rpow_left_iff one_lt_two).1 (by rw [Real.rpow_one]; exact two'.trans root)
  have lower := Nat.lt_floor_add_one (h / 40)
  have upper := Nat.floor_le (a := h / 40) (by linarith only [big])
  have cast (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by simp
  have mono {x y : ℝ} (le : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y := Real.rpow_le_rpow_of_exponent_le one_le_two le
  refine ⟨⌊h / 40⌋₊, Nat.cast_le (α := ℝ) |>.1 ?_, Nat.le_floor ?_, ?_⟩
  · rw [cast]; exact root.trans (mono (by linarith only [big, lower]))
  · rw [← pow_mul, cast]; exact mono (by push_cast; linarith only [upper])
  · rw [cast, div_le_iff₀ (by positivity), ← Real.rpow_add two_pos]
    exact root.trans (mono (by linarith only [big, lower]))

/-- **Steps 1 to 3.** A good length gives a link with one more bit. It fools circuits of any size `B` up to a fixed root
of the hardness. The number `M` bounds the space and the time of the one-way function. -/
theorem GoodLength.hasLink {ℓ S τ M B : ℕ} {hardness : ℝ} (good : GoodLength ℓ hardness S τ) (two : 2 ≤ M)
    (hS : S ≤ M) (hτ : τ ≤ M) (hB : M ^ 30 ≤ B) (large : (B : ℝ) ^ 200 ≤ (2 : ℝ) ^ hardness) :
    ∃ R ≥ B, HasLink ℓ R (ℓ + 1) (6 / R) (M ^ 15) (ℓ + (2 * S + 13)) (M ^ 34) := by
  obtain ⟨h, P, _, m, keys, f, hh, length, hm, computable, hard⟩ := good.exists_family two hS hτ
  have hℓ : ℓ ≤ M := (Nat.cast_le.1 good.le_space).trans hS
  have room : M + 1 ≤ B := hB.trans' (by monomial_bound two)
  obtain ⟨ρ, scale, size, failure⟩ :=
    exists_scale (by omega) (large.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hh))
  have weak : OneWayFamily keys f ((2 ^ ρ) ^ 40) (1 - (ℓ + 1) / (2 ^ ρ : ℕ)) := fun A hA =>
    (hard A (hA.mono size)).trans (sub_le_sub_left (failure.trans' (by gcongr; norm_cast; omega)) _)
  have link := hasLink_of_oneWayFamily rfl (by omega) (by omega) (by omega) (by omega) computable weak
  exact ⟨2 ^ ρ, scale, link.mono le_rfl le_rfl (by monomial_bound two) (by monomial_bound two)⟩

/-- By brute force, a good length `ℓ` of high hardness is long. So a tree with `N²` outputs has depth at most `ℓ`. -/
theorem GoodLength.exists_depth : ∃ C : ℕ, ∀ {ℓ S τ N : ℕ} {hardness : ℝ}, GoodLength ℓ hardness S τ → S + τ + 2 ≤ N →
    (N : ℝ) ^ C ≤ (2 : ℝ) ^ hardness → 4 ≤ ℓ ∧ ∃ d ≤ ℓ, N * N < 2 ^ d ∧ 2 ^ d ≤ N ^ 4 := by
  obtain ⟨c, bruteForce⟩ := GoodLength.hardness_le
  refine ⟨4 + c, fun {ℓ S τ N _} good hN large => ?_⟩
  have two : 2 ≤ N := by omega
  have long : N ^ 4 ≤ 2 ^ ℓ := by
    have : N ^ (4 + c) ≤ 2 ^ ℓ * (S + τ + 2) ^ c := by exact_mod_cast large.trans (bruteForce _ _ _ _ good)
    exact Nat.le_of_mul_le_mul_right (c := N ^ c) (pow_add N 4 c ▸ this.trans (by gcongr)) (by positivity)
  have depth {d : ℕ} (h : 2 ^ d ≤ N ^ 4) : d ≤ ℓ := (Nat.pow_le_pow_iff_right one_lt_two).1 (h.trans long)
  have few : 2 ^ Nat.clog 2 (N * N + 1) ≤ N ^ 4 :=
    (Nat.pow_clog_lt_mul one_lt_two (by omega)).le.trans (by monomial_bound two)
  exact ⟨depth (Nat.pow_le_pow_left two 4), _, depth few, Nat.le_pow_clog one_lt_two (N * N + 1), few⟩

/-- **Proposition 14.4.** A weak one-way function in space `S` and time `τ` gives a generator in space `O(S)` and time
polynomial in `S` and `τ`. It has up to `T` output symbols and fools circuits of size `T`, for any `T` up to a fixed
root of the hardness. -/
theorem generator_of_goodLength : ∃ C : ℕ, ∀ (ℓ S τ T b : ℕ) (hardness : ℝ), GoodLength ℓ hardness S τ →
    ((S + τ + T + 2 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ hardness → 2 ^ b ≤ T →
    ∀ space ≥ C * S, ∀ time ≥ (S + τ) ^ C, HasGenerator T (1 / T) T b space time := by
  obtain ⟨c, shallow⟩ := GoodLength.exists_depth
  obtain ⟨C, hc, hC⟩ : ∃ C, c ≤ C ∧ 30 * 200 ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨C, fun ℓ S τ T b hardness good large hb space hspace time htime => ?_⟩
  have hℓ : ℓ ≤ S := Nat.cast_le.1 good.le_space
  have hbT : b < T := Nat.lt_two_pow_self.trans_le hb
  generalize hN : S + τ + T + 2 = N at large
  generalize hM : S + τ = M at htime
  have below {k : ℕ} (le : k ≤ C) : (N : ℝ) ^ k ≤ (2 : ℝ) ^ hardness :=
    (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega)) le).trans large
  obtain ⟨four, d, depth, enough, few⟩ := shallow good (by omega) (below hc)
  obtain ⟨n, nodes⟩ : ∃ n, n + 1 = 2 ^ d := ⟨2 ^ d - 1, by omega⟩
  obtain ⟨two, _, _, _, _, _, _⟩ : 2 ≤ N ∧ ℓ ≤ N ∧ M ≤ N ∧ T ≤ N ∧ b ≤ N ∧ 2 ^ b ≤ N ∧ n ≤ N ^ 4 := by omega
  -- One more bit, then a tree with `n` outputs, read as a generator. The rest is counting.
  obtain ⟨R, hR, link⟩ := good.hasLink (M := M) (B := N ^ 30) (by omega) (by omega) (by omega) (by gcongr)
    (by rw [Nat.cast_pow, ← pow_mul]; exact below hC)
  refine ((link.stretch d nodes).mono ?outputs ?error le_rfl ?time).hasGenerator ?seed ?space ?size
  case outputs => exact le_trans (b := N * N) (by gcongr) (by omega)
  case size => exact le_trans (by monomial_bound two) hR
  case error =>
    have : 4 * n * (2 * ℓ + 1) * 6 * T ≤ R := le_trans (by monomial_bound two) hR
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (lt_of_lt_of_le (by positivity) hR))
      (Nat.cast_pos.2 (by omega)), one_mul]
    exact_mod_cast this
  case time =>
    obtain ⟨two, _, _⟩ : 2 ≤ M ∧ ℓ ≤ M ∧ d ≤ M := by omega
    exact le_trans (b := M ^ 45) (by monomial_bound two) (le_trans (by gcongr <;> omega) htime)
  all_goals have := Nat.mul_le_mul_right S hC; omega

end LpnToLwe
