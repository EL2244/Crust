import RedrawFloors.ChainCostTools
/-! The costs in Proposition 23. -/
open Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (unif_eq)

lemma bits_le {δ n A B b L m r e : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1 / 20) (n0 : 0 ≤ n) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (L0 : 0 ≤ L) (m0 : 0 ≤ m) (r0 : 0 ≤ r) (hb : b ≤ (1 + 2 * δ) * n) (hL : L ≤ (1 + δ) * A)
    (hm : m ≤ (1 + 8 * δ) * B) (hr : r ≤ δ * (A * B)) (he : e ≤ 2 * δ * (n * (A * B))) :
    b * (r + L * m) + e ≤ (1 + 20 * δ) * (n * (A * B)) := by
  have a : b * (r + L * m) ≤ (1 + 2 * δ) * n * (δ * (A * B) + (1 + δ) * A * ((1 + 8 * δ) * B)) := by gcongr
  have z : 0 ≤ n * (A * B) := by positivity
  have c : (1 + 2 * δ) * (δ + (1 + δ) * (1 + 8 * δ)) + 2 * δ ≤ 1 + 20 * δ := by
    nlinarith [mul_pos d0 d0, mul_le_mul_of_nonneg_left d1 (mul_pos d0 d0).le]
  nlinarith [mul_le_mul_of_nonneg_right c z]

lemma alpha_one {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0]
    [Fintype R] {sc : Scheme X Y M R0 R SK PK S} (a : ∀ z f ρ, sc.Acc z f ρ f) : sc.alpha = 1 := by
  simp [Scheme.alpha, Scheme.EW, ind_pos (a _ _ _)]

/-- What the ranges give, with G = log a log w or log a. -/
lemma range_facts {δ G X : ℝ} {C N n : ℕ} (d0 : 0 < δ) (G1 : 1 ≤ G)
    (h1 : (C * N + 2 + (2 * C + 26) / δ) * G ≤ X) (h2 : X ≤ C * n) :
    N ≤ n ∧ 2 * G ≤ δ * n ∧ 26 * G ≤ δ * X := by
  have a : 0 ≤ (2 * C + 26) / δ := by positivity
  have c0 : (0 : ℝ) ≤ C * N := by positivity
  have b : C * N + 2 ≤ X := by nlinarith
  have c : (2 * C + 26) / δ * G ≤ X := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ d0] at c
  have C0 : (0 : ℝ) < C := by
    rcases C with _ | C
    · simp at h2 b; linarith
    · positivity
  refine ⟨?_, le_of_mul_le_mul_left ?_ C0, by nlinarith⟩
  · exact_mod_cast le_of_mul_le_mul_left (show (C : ℝ) * N ≤ C * n by linarith) C0
  · nlinarith [mul_le_mul_of_nonneg_right h2 d0.le]

lemma wide {n u v : ℕ} (h : 2 * v + 3 ≤ 2 ^ u) : (2 * v + 3) * 2 ^ n ≤ Fintype.card (Word (n + u)) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ h

theorem costAdaptive : CostAdaptive := by
  intro ε C e0
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 20 ∧ 20 * δ ≤ ε :=
    ⟨min (1 / 20) (ε / 20), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 20) (ε / 20)]⟩
  obtain ⟨N, hN⟩ := margin d0 (12 * (C + 5))
  refine ⟨C * N + 2 + (2 * C + 26) / δ, fun n qs h w h1 hw hX hC => ?_⟩
  have w2' : (2 : ℝ) ≤ w := le_trans (by have : 0 ≤ (2 * C + 26) / δ := by positivity
                                         nlinarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) N]) hw
  have w2 : 2 ≤ w := by exact_mod_cast w2'
  have l1 : 1 ≤ logb 2 w := by rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using w2'
  have H1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  obtain ⟨f1, f2, f3⟩ := range_facts d0 (by nlinarith) hX hC
  obtain ⟨u, u1, u2, u3⟩ := hN n f1
  have big := u3 w (by omega) (by nlinarith)
  have n1' : (1 : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have n1 : 1 ≤ n := by exact_mod_cast n1'
  have un : u ≤ n := by exact_mod_cast (by nlinarith : (u : ℝ) ≤ n)
  have hn : h ≤ n := by exact_mod_cast (by nlinarith : (h : ℝ) ≤ n)
  have X0 : 0 < logb 2 qs := by nlinarith
  obtain ⟨L, L1, L2, L3⟩ := levels_pick h1 X0
  have LC : L ≤ C * n + 2 := by
    exact_mod_cast (by linarith [div_le_self X0.le H1] : (L : ℝ) ≤ C * n + 2)
  have nw : n ≤ n ^ 2 * w := by nlinarith
  obtain ⟨k, enc, k1, k2, hA, hD⟩ := chains_pick w2 n1 un (le_trans (by gcongr; omega) big)
  obtain ⟨c, k', r, b1, b2, sh⟩ := bottom (b := n + u) h1 L1 n1 (by omega) LC
    (le_trans (le_trans (by nlinarith) big) (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨A, hA'⟩ : ∃ A, A = logb 2 qs / h := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = n / logb 2 w := ⟨_, rfl⟩
  have eA : logb 2 qs = A * h := by rw [hA']; field_simp
  have eB : n = B * logb 2 w := by rw [hB]; field_simp
  have A1 : 26 * logb 2 w ≤ δ * A := le_of_mul_le_mul_right (by rw [eA] at f3; linarith) (show (0 : ℝ) < h by linarith)
  have B1 : 2 * h ≤ δ * B := le_of_mul_le_mul_right (by rw [eB] at f2; linarith) (show 0 < logb 2 w by linarith)
  have A0 : 0 ≤ A := by rw [hA']; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have k3 : k ≤ (1 + 5 * δ) * B := by
    have : (n + 2 * u) / logb 2 w ≤ (1 + 4 * δ) * B := by
      rw [hB, ← mul_div_assoc]; gcongr; linarith
    linarith
  have L4 : L ≤ (1 + δ) * A := by rw [← hA'] at L2; linarith
  have b3 : ((k' * (c + 1) : ℕ) : ℝ) ≤ 12 * n := by exact_mod_cast b1
  refine ⟨n + u, L, c, k, k', (n + u) * (1 + k' * (c + 1) + L * (k + h)) + h * L, enc, by push_cast; nlinarith,
    by rw [mul_div_assoc, ← hB]; nlinarith, by rw [mul_div_assoc, ← hA']; nlinarith, b1, b2, ?_, ?_, fun M _ _ => ?_⟩
  · have e : (n : ℝ) ^ 2 * logb 2 qs / (h * logb 2 w) = n * (A * B) := by rw [hA', hB]; field_simp
    have AB : 0 ≤ A * B := by positivity
    have hL : (h : ℝ) * L ≤ δ * B * ((1 + δ) * A) := by gcongr; linarith
    have := bits_le (n := n) (b := n + u) (L := L) (m := k + h) (r := 1 + (k' * (c + 1) : ℕ)) (e := h * L) d0 d1
      (by linarith) A0 B0 (by positivity) (by positivity) (by positivity) (by linarith) L4 (by nlinarith)
      (by nlinarith [mul_le_mul_of_nonneg_right A1 B0])
      (by nlinarith [mul_le_mul_of_nonneg_left n1' (mul_nonneg d0.le AB), mul_nonneg d0.le AB])
    rw [e]; push_cast at this ⊢
    exact this.trans (by gcongr)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact le_of_eq (by congr 1; ring)
  · obtain ⟨a1, -, a3, a4⟩ := chain_forge_bound _ _ _ _ _ _ _ _ M _ _ _ enc _ _ _ _ _ (sh w _ _ enc hA hD) rfl rfl rfl
    simp only [Fintype.card_fin] at a1 a4
    refine ⟨a1, alpha_one a3, (a4 _ L3).levels le_rfl (fun T => le_rfl) (wide (le_trans ?_ big))⟩
    have : L * (k * w + h + 1) ≤ ((C + 2) * n) * (6 * (n * w)) :=
      Nat.mul_le_mul (by nlinarith) (by nlinarith [Nat.mul_le_mul_right w k2])
    unfold verCost; nlinarith

theorem costFixed : CostFixed := by
  intro ε C e0
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 20 ∧ 20 * δ ≤ ε :=
    ⟨min (1 / 20) (ε / 20), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 20) (ε / 20)]⟩
  obtain ⟨N, hN⟩ := margin d0 (12 * (C + 5))
  refine ⟨C * N + 2 + (2 * C + 26) / δ, fun n qs h h1 hX hC => ?_⟩
  have H1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  obtain ⟨f1, f2, f3⟩ := range_facts d0 H1 hX hC
  obtain ⟨u, u1, u2, u3⟩ := hN n f1
  have big := u3 1 le_rfl (by simp; linarith)
  have n1' : (20 : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have n1 : 20 ≤ n := by exact_mod_cast n1'
  have un : 10 * u ≤ n := by exact_mod_cast (by nlinarith : (10 * u : ℝ) ≤ n)
  have hn : h ≤ n := by exact_mod_cast (by nlinarith : (h : ℝ) ≤ n)
  have X0 : 0 < logb 2 qs := by nlinarith
  obtain ⟨L, L1, L2, L3⟩ := levels_pick h1 X0
  have LC : L ≤ C * n + 2 := by
    exact_mod_cast (by linarith [div_le_self X0.le H1] : (L : ℝ) ≤ C * n + 2)
  have nw : n ≤ n ^ 2 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, k = n / 2 + u := ⟨_, rfl⟩
  obtain ⟨enc, hA, hD⟩ := sumKShort (k + 1) (Nat.clog 2 ((k + 1) ^ 2)) (Word (n + u))
    (le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)) (Nat.le_pow_clog (by norm_num) _)) (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      refine Nat.le_of_mul_le_mul_left (le_trans ?_ (central k)) (show 0 < 4 * (k + 1) by omega)
      calc _ = 8 * (k + 1) * 2 ^ (n + u) := by ring
        _ ≤ 2 ^ u * 2 ^ (n + u) := Nat.mul_le_mul_right _ (le_trans (by
            have : k + 1 ≤ n := by omega
            nlinarith) big)
        _ ≤ _ := by
          rw [← pow_add, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
          exact Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨lst, hl⟩ := listsExist _ (k + 1) _ (Fin (2 * (k + 1))) _ enc (fun x => (hD x).le) (by simp; omega)
  obtain ⟨c, k', r, b1, b2, sh⟩ := bottom (b := n + u) h1 L1 (by omega) (by omega) LC
    (le_trans (le_trans (by nlinarith) big) (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨A, hA'⟩ : ∃ A, A = logb 2 qs / h := ⟨_, rfl⟩
  have eA : logb 2 qs = A * h := by rw [hA']; field_simp
  have A1 : 26 ≤ δ * A := le_of_mul_le_mul_right (by rw [eA] at f3; linarith) (show (0 : ℝ) < h by linarith)
  have A0 : 0 ≤ A := by rw [hA']; positivity
  have k3 : 2 * ((k : ℝ) + 1) ≤ n + 2 * u + 2 := by exact_mod_cast (by omega : 2 * (k + 1) ≤ n + 2 * u + 2)
  have L4 : L ≤ (1 + δ) * A := by rw [← hA'] at L2; linarith
  have b3 : (k' * (c + 1) : ℝ) ≤ 12 * n := by exact_mod_cast b1
  refine ⟨n + u, L, c, k, k', _, (n + u) * (2 + k' * (2 * c + 2) + L * (2 * (k + 1) + 2 * h + 1)) + (h * L + c * k'),
    enc, lst, by push_cast; nlinarith, by nlinarith, rfl, by rw [mul_div_assoc, ← hA']; nlinarith, b1, b2, ?_, ?_,
    fun M _ _ => ?_⟩
  · have e : (n : ℝ) ^ 2 * logb 2 qs / h = n * (A * n) := by rw [hA']; field_simp
    have AB : 0 ≤ δ * (A * n) := by positivity
    have hL : 2 * (h : ℝ) * L ≤ δ * n * ((1 + δ) * A) := by gcongr
    have An := mul_le_mul_of_nonneg_right A1 (Nat.cast_nonneg (α := ℝ) n)
    have := bits_le (n := n) (b := n + u) (L := L) (m := 2 * (k + 1) + 2 * h + 1) (r := 2 + k' * (2 * c + 2))
      (e := h * L + c * k') d0 d1 (by linarith) A0 (show (0 : ℝ) ≤ n by linarith) (by positivity) (by positivity)
      (by positivity) (by linarith) L4 (by linarith) (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_left n1' AB, mul_le_mul_of_nonneg_left d1 AB, Nat.cast_nonneg (α := ℝ) k'])
    rw [e]; push_cast at this ⊢
    exact this.trans (by gcongr)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact le_of_eq (by congr 1; ring)
  · obtain ⟨a1, a0, -, a3, a4⟩ := chain_fixed_bound _ _ _ _ _ _ _ _ _ M _ _ _ enc lst _ _ _ _ _
      (sh _ _ _ enc hA fun x => (hD x).le) hl rfl rfl rfl
    simp only [Fintype.card_fin] at a1 a4
    refine ⟨a1, a0, alpha_one a3, (a4 _ L3).levels le_rfl (fun T => le_rfl) (wide (le_trans ?_ big))⟩
    have : L * (k + 1 + h + 1) ≤ ((C + 2) * n) * (6 * n) := Nat.mul_le_mul (by nlinarith) (by omega)
    unfold verCost; nlinarith

theorem costSlot : CostSlot := by
  intro ε e0
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 20 ∧ 20 * δ ≤ ε :=
    ⟨min (1 / 20) (ε / 20), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 20) (ε / 20)]⟩
  obtain ⟨N, hN⟩ := margin d0 20
  refine ⟨(1 : ℕ) * N + 2 + (2 * (1 : ℕ) + 26) / δ, fun n w hw hX => ?_⟩
  have w2' : (2 : ℝ) ≤ w := le_trans (by have : 0 ≤ (2 * (1 : ℕ) + 26) / δ := by positivity
                                         push_cast at this ⊢; linarith [Nat.cast_nonneg (α := ℝ) N]) hw
  have w2 : 2 ≤ w := by exact_mod_cast w2'
  have l1 : 1 ≤ logb 2 w := by rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using w2'
  obtain ⟨f1, f2, -⟩ := range_facts (n := n) d0 l1 hX (by simp)
  obtain ⟨u, u1, u2, u3⟩ := hN n f1
  have big := u3 w (by omega) (by linarith)
  have n1' : (1 : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have n1 : 1 ≤ n := by exact_mod_cast n1'
  have un : u ≤ n := by exact_mod_cast (by nlinarith : (u : ℝ) ≤ n)
  obtain ⟨k, enc, k1, k2, hA, hD⟩ := chains_pick w2 n1 un (le_trans (by gcongr; omega) big)
  obtain ⟨B, hB⟩ : ∃ B, B = n / logb 2 w := ⟨_, rfl⟩
  have eB : n = B * logb 2 w := by rw [hB]; field_simp
  have B1 : 2 ≤ δ * B := le_of_mul_le_mul_right (by rw [eB] at f2; linarith) (show 0 < logb 2 w by linarith)
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have k3 : k ≤ (1 + 5 * δ) * B := by
    have : (n + 2 * u) / logb 2 w ≤ (1 + 4 * δ) * B := by
      rw [hB, ← mul_div_assoc]; gcongr; linarith
    linarith
  refine ⟨n + u, k, (n + u) * (k + 2), enc, by rw [mul_div_assoc, ← hB]; nlinarith, ?_, ?_, fun M _ _ => ?_⟩
  · have e : (n : ℝ) ^ 2 / logb 2 w = n * (1 * B) := by rw [hB]; field_simp
    have := bits_le (n := n) (b := n + u) (A := 1) (L := 1) (m := k + 2) (r := 0) (e := 0) d0 d1 (by linarith) zero_le_one B0
      zero_le_one (by positivity) le_rfl (by linarith) (by linarith) (by nlinarith) (by positivity) (by positivity)
    rw [e]; push_cast
    exact le_trans (by linarith) (this.trans (by gcongr))
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact le_of_eq (by congr 1; ring)
  · have := word_nontrivial (b := n + u) (by omega)
    obtain ⟨a1, a3, a4, a5⟩ := (slot_forge_bound _ _ _ _ M id enc _ k
      (fun d => by convert unif_eq d; rfl) hA hD (by simp)).1
    have wd : (2 * (k * w + 2) + 3) * 2 ^ n ≤ Fintype.card (Word (n + u)) := wide (le_trans (by
      have := Nat.mul_le_mul_right w k2
      have := Nat.mul_le_mul_right (n * w) n1
      have := Nat.mul_pos n1 (show 0 < w by omega)
      nlinarith) big)
    exact ⟨a1, alpha_one a3, a4.levels le_rfl (fun T => le_add_of_nonneg_right (by positivity)) wd, a5.level wd⟩
end Chain
end PlainSigFloors
#print axioms PlainSigFloors.Chain.pageShape
#print axioms PlainSigFloors.Chain.costAdaptive
#print axioms PlainSigFloors.Chain.costFixed
#print axioms PlainSigFloors.Chain.costSlot
