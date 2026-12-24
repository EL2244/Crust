import MaskedHiding.SpanStep
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law

section two
variable {K : Type} [Field K] [Finite K] [Algebra (ZMod 2) K]

theorem rank_of_card {k K : Type} [Field k] [Field K] [Algebra k K] [Finite k] [Finite K] {a n : ℕ}
    (ha : 0 < a) (hk : Nat.card k = 2 ^ a) (hK : Nat.card K = 2 ^ (a * n)) : finrank k K = n := by
  have := Module.natCard_eq_pow_finrank (K := k) (V := K)
  rw [hK, hk, ← pow_mul] at this
  exact (Nat.eq_of_mul_eq_mul_left ha (Nat.pow_right_injective le_rfl this)).symm

theorem rank2 (hK : Nat.card K = 2 ^ 128) : finrank (ZMod 2) K = 128 :=
  rank_of_card (a := 1) one_pos (by simp) (by simpa using hK)

theorem sA (hK : Nat.card K = 2 ^ 128) (e : ℕ) (U : Submodule (ZMod 2) K) (h : e ≤ finrank (ZMod 2) U) :
    ((unif K).Pr fun r => finrank (ZMod 2) (U ⊔ scale r U : Submodule (ZMod 2) K) < 2 * e)
      ≤ 2 ^ (2 * e) / 2 ^ 128 := by
  refine (stepA U (rank2 hK) h).trans ?_
  simp only [Nat.card_zmod, Nat.cast_ofNat]
  rw [two_mul, pow_add, mul_div_assoc ((2:ℝ) ^ e), show (2:ℝ) - 1 = 1 by norm_num, div_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem sB (hK : Nat.card K = 2 ^ 128) (a d : ℕ) (hd : d ≤ 128) (U : Submodule (ZMod 2) K)
    (h : a ≤ finrank (ZMod 2) U) :
    ((unif K).Pr fun r => finrank (ZMod 2) (U ⊔ scale r U : Submodule (ZMod 2) K) < d)
      ≤ (2 ^ (128 - a) - 1) * (2 ^ (128 - a) / 2 ^ 128) / (2 ^ (128 - d + 1) - 1) := by
  simpa only [Nat.card_zmod, Nat.cast_ofNat] using stepB U U (rank2 hK) h h hd

theorem PS_small (hK : Nat.card K = 2 ^ 128) :
    PS (ZMod 2) K 1 2 ≤ 1 / 2 ^ 126 ∧ PS (ZMod 2) K 2 4 ≤ 1 / 2 ^ 123 ∧ PS (ZMod 2) K 3 8 ≤ 1 / 2 ^ 119 ∧
    PS (ZMod 2) K 4 16 ≤ 1 / 2 ^ 111 ∧ PS (ZMod 2) K 5 32 ≤ 1.0001 / 2 ^ 96 := by
  have h1 := PS_one (by positivity) (sA hK 1) (PS_zero (k := ZMod 2) (K := K)).le
  have h2 := PS_one (by positivity) (sA hK 2) h1
  have h3 := PS_one (by positivity) (sA hK 4) h2
  have h4 := PS_one (by positivity) (sA hK 8) h3
  have h5 := PS_one (by positivity) (sA hK 16) h4
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num),
    h4.trans (by norm_num), h5.trans (by norm_num)⟩

theorem PS_13 (hK : Nat.card K = 2 ^ 128) : PS (ZMod 2) K 13 128 ≤ 1.01 / 2 ^ 96 := by
  have h5 := (PS_small hK).2.2.2.2
  have h7 : PS (ZMod 2) K 7 64 ≤ 1.001 / 2 ^ 96 :=
    (PS_two (by positivity) (sA hK 32) h5).trans (by norm_num)
  have h9 : PS (ZMod 2) K 9 76 ≤ 1.003 / 2 ^ 96 :=
    (PS_two (by norm_num) (sB hK 64 76 (by norm_num)) h7).trans (by norm_num)
  have h11 : PS (ZMod 2) K 11 98 ≤ 1.005 / 2 ^ 96 :=
    (PS_two (by norm_num) (sB hK 76 98 (by norm_num)) h9).trans (by norm_num)
  exact (PS_two (by norm_num) (sB hK 98 128 (by norm_num)) h11).trans (by norm_num)

theorem pow959 : (1.01 : ℝ) / 2 ^ 96 ≤ 2 ^ (-95.9 : ℝ) := by
  rw [show (-95.9 : ℝ) = 0.1 - (96 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show (0.1 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
  rw [Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  norm_num
end two

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Finite k] [Finite K]

theorem top_of_rank {V : Type} [AddCommGroup V] [Module k V] [Finite V] {U : Submodule k V}
    (h : ¬ finrank k U < finrank k V) : U = ⊤ :=
  Submodule.eq_top_of_finrank_eq (le_antisymm U.finrank_le (not_lt.mp h))

theorem T3_fail (hk : Nat.card k = 2 ^ 32) (hK : Nat.card K = 2 ^ 128) :
    ((unif (Fin 7 → K)).Pr fun z => ¬ T3 k z) ≤ 1 / 2 ^ 159 := by
  have hn : finrank k K = 4 := rank_of_card (by norm_num) hk hK
  have a1 : ∀ U : Submodule k K, 1 ≤ finrank k U →
      ((unif K).Pr fun r => finrank k (U ⊔ scale r U : Submodule k K) < 2) ≤ 1 / 2 ^ 96 := fun U h =>
    (stepA U hn h).trans (by rw [hk]; norm_num)
  have a2 : ∀ U : Submodule k K, 2 ≤ finrank k U →
      ((unif K).Pr fun r => finrank k (U ⊔ scale r U : Submodule k K) < 4) ≤ 1.001 / 2 ^ 32 := fun U h =>
    (stepA U hn h).trans (by rw [hk]; norm_num)
  have h2 : PS k K 2 2 ≤ 1 / 2 ^ 192 :=
    (PS_two (by positivity) a1 (PS_zero (k := k) (K := K)).le).trans (by norm_num)
  have h3 := PS_mono.trans h2
  have h4 := PS_mono.trans h3
  have h5 := PS_mono.trans h4
  have h6 := PS_mono.trans h5
  have s : ∀ n x, PS k K n 2 ≤ 1 / 2 ^ 192 → PS k K n 4 ≤ x →
      PS k K (n + 1) 4 ≤ 1 / 2 ^ 192 + 1.001 / 2 ^ 32 * x := fun n x a b =>
    (PS_step (by positivity) a2).trans (add_le_add a (mul_le_mul_of_nonneg_left b (by positivity)))
  have := s _ _ h6 (s _ _ h5 (s _ _ h4 (s _ _ h3 (s _ _ h2 (Pr_le_one _ _)))))
  refine (Pr_le _ fun z hz => ?_).trans (this.trans (by norm_num))
  by_contra hc; exact hz (top_of_rank (by rwa [hn]))

omit [Finite K] in
theorem sum_eqv_cons {n : ℕ} (y : K) (z : Fin n → K) (h : (Fin (n + 1) → Bool) → K) :
    ∑ c, h c * eqv (Fin.cons y z : Fin (n + 1) → K) c = ∑ c, h (Fin.cons false c) * eqv z c
      + y * ∑ c, (h (Fin.cons true c) - h (Fin.cons false c)) * eqv z c := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  show h (Fin.cons true c) * eqv _ (Fin.cons true c) + h (Fin.cons false c) * eqv _ (Fin.cons false c) = _
  rw [eqv_cons, eqv_cons]; simp; ring

/-- a non-zero multilinear polynomial vanishes with chance at most n/q -/
theorem ml_zero : ∀ (n : ℕ) (h : (Fin n → Bool) → K), h ≠ 0 →
    ((unif (Fin n → K)).Pr fun η => ∑ c, h c * eqv η c = 0) ≤ n * (Nat.card K : ℝ)⁻¹
  | 0, h, h0 => by
    refine (Pr_false _ fun η e => h0 (funext fun c => ?_)).le.trans (by simp)
    rw [Fintype.sum_subsingleton _ c] at e; simpa [eqv] using e
  | n + 1, h, h0 => by
    rw [Pr_cons]; simp only [sum_eqv_cons]
    have q0 : 0 ≤ (Nat.card K : ℝ)⁻¹ := by positivity
    push_cast; rw [add_mul, one_mul]
    by_cases hd : (fun c : Fin n → Bool => h (Fin.cons true c) - h (Fin.cons false c)) = 0
    · have h1 : (fun c : Fin n → Bool => h (Fin.cons false c)) ≠ 0 := fun e => h0 (funext fun c => by
        rw [← Fin.cons_self_tail c]
        have a := congrFun hd (Fin.tail c); have b := congrFun e (Fin.tail c)
        simp only [Pi.zero_apply] at a b ⊢
        cases c 0
        · exact b
        · rw [b] at a; simpa using a)
      refine (E_le_bad _ q0 (fun _ => Pr_le_one _ _) fun z hz => (Pr_false _ fun y hy => hz ?_).le.trans q0).trans
        (add_le_add (ml_zero n _ h1) le_rfl)
      simpa [fun c => congrFun hd c] using hy
    · refine (E_le_bad _ q0 (fun _ => Pr_le_one _ _) fun z hz => ?_).trans
        (add_le_add (ml_zero n _ hd) le_rfl)
      refine (Pr_le _ fun y hy => ?_).trans (Pr_eq (-(∑ c, h (Fin.cons false c) * eqv z c) /
        ∑ c, (h (Fin.cons true c) - h (Fin.cons false c)) * eqv z c)).le
      rw [eq_div_iff hz]; exact eq_neg_of_add_eq_zero_right hy

omit [Finite k] [Finite K] in
theorem mlv_apply {n : ℕ} (η : Fin n → K) (h : (Fin n → Bool) → k) :
    mlv η h = ∑ c, algebraMap k K (h c) * eqv η c := by
  simp [mlv, Fintype.linearCombination_apply, Algebra.smul_def]

theorem rank_comap {V W : Type} [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W]
    [Finite W] (f : V →ₗ[k] W) (G : Submodule k W) :
    finrank k V + finrank k G ≤ finrank k (G.comap f) + finrank k W := by
  have a := (G.mkQ ∘ₗ f).finrank_range_add_finrank_ker
  have b := (LinearMap.range (G.mkQ ∘ₗ f)).finrank_le
  have c := G.finrank_quotient_add_finrank
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at a
  omega

theorem rank_map {V W : Type} [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (G : Submodule k V) :
    finrank k (G.map f) + finrank k (G ⊓ LinearMap.ker f : Submodule k V) = finrank k G := by
  have a := (f ∘ₗ G.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at a
  rw [← a, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem ml_dep {n i j : ℕ} (G : Submodule k ((Fin n → Bool) → k)) (hi : i ≤ finrank k G) (hj : 0 < j) :
    ((unif (Fin n → K)).Pr fun η => finrank k (G.map (mlv η)) + j ≤ i)
      ≤ ((Nat.card k : ℝ) ^ i - 1) * (n * (Nat.card K : ℝ)⁻¹) / ((Nat.card k : ℝ) ^ j - 1) := by
  obtain ⟨G', hG, rfl⟩ := exists_sub G hi
  refine (Pr_le _ fun η hη => ?_).trans (Pr_dim _ G' (fun η : Fin n → K => G' ⊓ LinearMap.ker (mlv η))
    (fun _ => inf_le_left) (fun v _ v0 => ?_) hj)
  · have a := rank_map (mlv η) G'
    have b := Submodule.finrank_mono (Submodule.map_mono (f := mlv η) hG)
    omega
  · refine (Pr_le _ fun η hη => ?_).trans (ml_zero n (fun c => algebraMap k K (v c)) fun e => v0 ?_)
    · rw [← mlv_apply]; exact hη.2
    · funext c; simpa using congrFun e c

theorem span_map_full_prob (hk : Nat.card k = 2 ^ 32) (hK : Nat.card K = 2 ^ 128)
    (G : Submodule k ((Fin 8 → Bool) → k)) (hG : 256 ≤ finrank k G + 125) :
    ((unif (Fin 8 → K)).Pr fun η => G.map (mlv η) ≠ ⊤) ≤ 29.01 / 2 ^ 96 := by
  have hn : finrank k K = 4 := rank_of_card (by norm_num) hk hK
  let f0 : ((Fin 7 → Bool) → k) →ₗ[k] ((Fin 8 → Bool) → k) := LinearMap.funLeft k k Fin.tail
  let f1 : ((Fin 7 → Bool) → k) →ₗ[k] ((Fin 8 → Bool) → k) :=
    LinearMap.pi fun c => if c 0 then LinearMap.proj (Fin.tail c) else 0
  have r0 : ∀ f : ((Fin 7 → Bool) → k) →ₗ[k] ((Fin 8 → Bool) → k), 3 ≤ finrank k (G.comap f) := fun f => by
    have := rank_comap f G
    simp at this; omega
  have key : ∀ (y : K) (z : Fin 7 → K), (G.comap f0).map (mlv z) ⊔ scale y ((G.comap f1).map (mlv z))
      ≤ G.map (mlv (Fin.cons y z : Fin 8 → K)) := fun y z => by
    refine sup_le ?_ ?_
    · rintro _ ⟨h, hh, rfl⟩
      refine ⟨f0 h, hh, ?_⟩
      rw [mlv_apply, mlv_apply, sum_eqv_cons]; simp [f0]
    · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨f1 h, hh, ?_⟩
      rw [mlv_apply, mlv_apply, sum_eqv_cons]; simp [f1, mul_sum]
  have inner : ∀ (z : Fin 7 → K) (a : ℕ), a ≤ finrank k ((G.comap f0).map (mlv z)) →
      a ≤ finrank k ((G.comap f1).map (mlv z)) →
      ((unif K).Pr fun y => G.map (mlv (Fin.cons y z : Fin 8 → K)) ≠ ⊤) ≤ _ := fun z a h0 h1 =>
    (Pr_le _ fun y hy => by
      by_contra hc
      exact hy (top_le_iff.mp ((top_of_rank (by rwa [hn])).ge.trans (key y z)))).trans
      (stepB _ _ hn h0 h1 le_rfl)
  have bad : ∀ j, 0 < j → ((unif (Fin 7 → K)).Pr fun z => finrank k ((G.comap f0).map (mlv z)) + j ≤ 3 ∨
      finrank k ((G.comap f1).map (mlv z)) + j ≤ 3) ≤ _ := fun j hj =>
    (Pr_or _ _ _).trans (add_le_add (ml_dep _ (r0 f0) hj) (ml_dep _ (r0 f1) hj))
  rw [Pr_cons]
  refine (E_le_bad2 _ (x := 1.0001 / 2 ^ 32) (y := 1 / 2 ^ 96) (by positivity) (by positivity)
    (fun _ => Pr_le_one _ _) (fun z hz => ?_) fun z hz => ?_).trans
    ((add_le_add (add_le_add (bad 2 two_pos) (mul_le_mul_of_nonneg_left (bad 1 one_pos) (by positivity)))
      le_rfl).trans ?_)
  · exact (inner z 2 (by omega) (by omega)).trans (by rw [hk]; norm_num)
  · exact (inner z 3 (by omega) (by omega)).trans (by rw [hk]; norm_num)
  · rw [hk, hK]; norm_num
end MaskedHiding
