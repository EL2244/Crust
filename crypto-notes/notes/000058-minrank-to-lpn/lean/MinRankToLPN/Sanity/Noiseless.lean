import MinRankToLPN.Subspace
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sanity
import Shared.Quantum.Circuits.Indist
import Shared.LinearAlgebra.GrowthTactic

/-!
# The conclusions need the noise

Without noise, Gaussian elimination solves the three problems. It is available to every class of attackers, at every level.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Filter Matrix

/-- Keeping one right-hand side of learning subspace with noise gives binary LPN, at half the rate of replacement. -/
theorem subspaceWithNoise_keep_one (k D : ℕ) {f : ℕ} (j : Fin f) {η : ℝ} (pos : 0 ≤ η) (le : η ≤ 1 / 2) :
    (subspaceWithNoise k f D (2 * η)).map (fun p => (p.1, fun i => p.2 i j)) = (lpn k D η).sample := by
  rw [← fieldLPN_binary k D pos le]
  refine Law.ext' fun ψ => ?_
  simp only [fieldLPN, subspaceWithNoise, Law.bind_eq, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun A => ?_
  rw [← ex_unif_comp (e := fun (M : Mat k f) i => M i j)
    (law_of_surjective (.mk' (fun (M : Mat k f) i => M i j) fun _ _ => rfl) fun s => ⟨.of fun i _ => s i, rfl⟩)]
  refine Law.ex_congr _ fun M => Law.ex_congr _ fun replaced => ?_
  rw [← ex_unif_comp (e := fun (u : Fin D → Str f) i => u i j)
    (law_of_surjective (.mk' (fun (u : Fin D → Str f) i => u i j) fun _ _ => rfl) fun s => ⟨fun i _ => s i, rfl⟩)]
  refine Law.ex_congr _ fun u => congrArg ψ (Prod.ext rfl (funext fun i => ?_))
  by_cases h : replaced i <;> simp [h, vecMul, dotProduct]

variable {𝒞 : Circuits} {level : Growth}

/-- Every class of attackers, at every level, includes the Boolean circuits of polynomial size. -/
theorem hard_for_boolean_circuits {X : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] {μ : ∀ n, Law (X n)}
    (hard : Hard 𝒞 level μ) : Hard .classical .polynomial μ := fun c => by
  filter_upwards [Level.polynomially (L := level.holds) hard (fun _ _ _ _ _ h => Circuits.Indist.mono h) (c + 1),
    eventually_ge_atTop 11] with n h large
  have pos : 0 < n ^ c := Nat.pow_pos (by omega)
  have size : 9 * n ^ c + 2 ≤ n ^ (c + 1) := by rw [pow_succ]; nlinarith
  refine Circuits.Indist.mono (𝒞 := .classical) (S := n ^ c) ?_ le_rfl (one_div_natCast_le pos (le_trans (by omega) size))
  cases 𝒞 with
  | classical => exact Circuits.Indist.mono h (le_trans (by omega) size) le_rfl
  | quantum G gates advice => exact Shared.Quantum.QIndist.indist gates.contains h size

/-- Gaussian elimination, at one size. -/
theorem eliminate {n S : ℕ} (large : 21 * (n + 2) ^ 5 + 2 * n * (n + 2) + 2 * n + 1 ≤ S) :
    ¬Circuits.classical.LooksUniform (lpn n (n + 3) 0).sample S (1 / 4) := fun h => by
  have decision : (lpn n (n + 2 + 1) 0).DecisionHard S (1 / 4) := h.congr rfl unif_prod_unif.symm
  have found := lpn_without_noise (lpn_search_of_decision decision le_rfl one_half_pos large) (by omega)
  rw [pow_add, div_mul_eq_div_div, div_self (by positivity)] at found
  norm_num at found

/-- The same, on one of several right-hand sides. -/
theorem eliminate_in_subspace {n f S : ℕ} (pos : 0 < f) (large : 21 * (n + 2) ^ 5 + 2 * n * (n + 2) + 2 * n + 1 ≤ S) :
    ¬Circuits.classical.LooksUniform (subspaceWithNoise n f (n + 3) 0) S (1 / 4) := fun h => by
  let keep (p : (Fin (n + 3) → Str n) × (Fin (n + 3) → Str f)) : Matrix (Fin (n + 3)) (Fin n) F2 × Str (n + 3) :=
    (p.1, fun i => p.2 i ⟨0, pos⟩)
  have real := subspaceWithNoise_keep_one n (n + 3) ⟨0, pos⟩ le_rfl one_half_pos.le
  have ideal : law keep = unif _ := law_of_surjective (.mk' keep fun _ _ => rfl) fun q => ⟨(q.1, fun i _ => q.2 i), rfl⟩
  rw [mul_zero] at real
  refine eliminate large fun D hD => ?_
  rw [← real, ← ideal]
  exact h (fun p => D (keep p)) (hD.comp_proj (IsProj.id.fst.prodMk (.pi fun i _ => .inl ⟨.inr ⟨i, ⟨0, pos⟩, ()⟩, rfl⟩)))

variable (𝒞 level)

/-- The conclusion of Theorem 1.1 fails at the noise rate 0. -/
theorem noiseless_lpn_is_easy : ¬Hard 𝒞 level fun k => (lpn k (k + 3) 0).sample := fun hard => by
  have cheap : ∀ᶠ k : ℕ in atTop, 21 * (k + 2) ^ 5 + 2 * k * (k + 2) + 2 * k + 1 ≤ k ^ 6 ∧ 4 ≤ k ^ 6 := by growth
  obtain ⟨k, h, cheap, four⟩ := ((hard_for_boolean_circuits hard 6).and cheap).exists
  exact eliminate cheap (Circuits.Indist.mono h le_rfl (one_div_natCast_le four_pos four))

/-- So does that of Corollary 8.3. -/
theorem noiseless_subspace_is_easy {f : ℕ → ℕ} (pos : ∀ k, 0 < f k) :
    ¬Hard 𝒞 level fun k => subspaceWithNoise k (f k) (k + 3) 0 := fun hard => by
  have cheap : ∀ᶠ k : ℕ in atTop, 21 * (k + 2) ^ 5 + 2 * k * (k + 2) + 2 * k + 1 ≤ k ^ 6 ∧ 4 ≤ k ^ 6 := by growth
  obtain ⟨k, h, cheap, four⟩ := ((hard_for_boolean_circuits hard 6).and cheap).exists
  exact eliminate_in_subspace (pos k) cheap (Circuits.Indist.mono h le_rfl (one_div_natCast_le four_pos four))

/-- So does that of Corollary 8.2, over all fields. -/
theorem noiseless_fieldLPN_is_easy (K : ℕ → BinaryField) (poly : Shared.PolyBounded fun k => (K k).degree) :
    ¬Hard 𝒞 level fun k => (K k).lpn k (k * (K k).degree + 3) 0 := fun hard => by
  let n (k : ℕ) := k * (K k).degree
  obtain ⟨c, cheap⟩ := Shared.polyBounded_iff_eventually.1 (show Shared.PolyBounded fun k =>
    (21 * (n k + 2) ^ 5 + 2 * n k * (n k + 2) + 2 * n k + 1) + 14 * (2 * ((n k + 3) * n k) + 1) by simp only [n]; fun_prop)
  obtain ⟨k, h, cheap, some⟩ := ((hard_for_boolean_circuits hard (c * 2)).and (cheap.and (eventually_gt_atTop 0))).exists
  have pos : 0 < (K k).degree := Nat.pos_of_ne_zero fun zero => by
    have := Fintype.one_lt_card (α := K k)
    simp [Fintype.card_congr (K k).bits.toEquiv, zero] at this
  simp only [pow_mul, Nat.cast_pow] at h
  have bits := (K k).subspace (S := k ^ c) (by simpa only [Nat.cast_pow] using h) some le_rfl (le_of_add_le_right cheap)
  exact eliminate_in_subspace pos (le_of_add_le_left cheap)
    (Circuits.Indist.mono bits le_rfl (one_div_natCast_le (S := 4) four_pos (show 4 ≤ k ^ c by omega)))

end MinRankToLPN
