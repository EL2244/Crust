import Mathlib
import TorusHashLemma
open Finset
noncomputable section
namespace CoinlessHash

/-- two arcs of radius ρ centred at 0 and y+1/2 lie in one arc of length 2ρ + 1/2 - ‖y‖ -/
theorem two_arcs (y : T) : ∃ c : T, ∀ (z : T) (ρ : ℝ),
    (‖z‖ ≤ ρ ∨ ‖z - y - ((1/2 : ℝ) : T)‖ ≤ ρ) → ‖c + z‖ ≤ ρ + (1/2 - ‖y‖)/2 := by
  obtain ⟨x, rfl, hx, hx2⟩ := exists_lift y
  rw [← hx]
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx2 ⊢
    refine ⟨(((1/2 - x)/2 : ℝ) : T), fun z ρ h => ?_⟩
    obtain ⟨w, rfl, -, -⟩ := exists_lift z
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, near_iff, near_iff] at h
    rw [← AddCircle.coe_add, near_iff]
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [abs_le] at hn
    · exact ⟨n, by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨n + 1, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
  · rw [abs_of_nonpos h0] at hx2 ⊢
    refine ⟨((-(1/2 + x)/2 : ℝ) : T), fun z ρ h => ?_⟩
    obtain ⟨w, rfl, -, -⟩ := exists_lift z
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, near_iff, near_iff] at h
    rw [← AddCircle.coe_add, near_iff]
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [abs_le] at hn
    · exact ⟨n, by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨n, by rw [abs_le]; constructor <;> linarith⟩

/-- ⟨g, x⟩ for a 0/1 row g -/
def gx {K : ℕ} (g : Fin K → Bool) (x : Fin K → T) : T := ∑ j, if g j then x j else 0

/-- mean of ‖⟨g,x⟩‖ over uniform 0/1 rows is at least ‖x_i‖/2 -/
theorem mean_gx {K : ℕ} (x : Fin K → T) (i : Fin K) :
    2 ^ K * (‖x i‖ / 2) ≤ ∑ g : Fin K → Bool, ‖gx g x‖ := by
  let fl : (Fin K → Bool) → (Fin K → Bool) := fun g => Function.update g i (!g i)
  have hinv : Function.Involutive fl := fun g => by simp [fl]
  have h1 : ∑ g, ‖gx (fl g) x‖ = ∑ g, ‖gx g x‖ :=
    Equiv.sum_comp hinv.toPerm (fun g => ‖gx g x‖)
  have h2 : ∀ g, ‖x i‖ ≤ ‖gx (fl g) x‖ + ‖gx g x‖ := by
    intro g
    refine le_trans ?_ (norm_sub_le _ _)
    unfold gx
    rw [← sum_sub_distrib, sum_eq_single i]
    · cases h : g i <;> simp [fl, h]
    · intro j _ hj; simp [fl, hj]
    · simp
  have h3 := sum_le_sum (s := univ) fun g _ => h2 g
  rw [sum_add_distrib, h1] at h3
  simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h3
  linarith

open Classical in
/-- row bound used by planted_key_hash -/
theorem row_count (q : ℕ) [NeZero q] {K : ℕ} (x : Fin K → T) (i : Fin K) (s : T) (ρ : ℝ)
    (hρ : 0 ≤ ρ) :
    ((univ.filter (fun w : (Fin K → Bool) × ZMod q => ‖s + pt w.2‖ ≤ ρ ∨
      ‖s + pt w.2 - gx w.1 x - ((1/2 : ℝ) : T)‖ ≤ ρ)).card : ℝ) ≤
      2 ^ K * (q * (2 * ρ + 1/2 - ‖x i‖ / 2) + 1) := by
  have hq : (0 : ℝ) ≤ q := by positivity
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  have h1 : ∀ g : Fin K → Bool, (∑ b : ZMod q, if ‖s + pt b‖ ≤ ρ ∨
      ‖s + pt b - gx g x - ((1/2 : ℝ) : T)‖ ≤ ρ then (1:ℝ) else 0) ≤
      (q * (2 * ρ + 1/2) + 1) - q * ‖gx g x‖ := by
    intro g
    obtain ⟨c, hc⟩ := two_arcs (gx g x)
    obtain ⟨_, -, e1, e2⟩ := exists_lift (gx g x)
    have := arc_count q (c + s) (ρ + (1/2 - ‖gx g x‖)/2) (by linarith)
    rw [sum_boole]
    refine le_trans (le_trans ?_ this) (le_of_eq (by ring))
    refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
    simp only [mem_filter] at hb ⊢
    exact ⟨mem_univ _, by rw [add_assoc]; exact hc _ _ hb.2⟩
  refine (sum_le_sum fun g _ => h1 g).trans ?_
  rw [sum_sub_distrib, ← mul_sum]
  have := mul_le_mul_of_nonneg_left (mean_gx x i) hq
  simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith

lemma grid (M : ℕ) [NeZero M] (x : T) : ∃ k : ZMod M, ‖x - pt k‖ ≤ 1 / (2 * M) := by
  have hq : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨z, rfl, -, -⟩ := exists_lift x
  refine ⟨((round (M * z) : ℤ) : ZMod M), ?_⟩
  rw [pt_eq, ZMod.toAddCircle_intCast, ← AddCircle.coe_sub]
  refine (norm_coe_le _ 0).trans ?_
  have e : z - (round (M * z) : ℝ) / M - ((0:ℤ):ℝ) = (M * z - round (M * z)) / M := by
    field_simp; simp
  rw [e, abs_div, abs_of_pos hq, ← div_div]
  gcongr
  exact abs_sub_round _

open Classical in
/-- Code-spreading lemma, generic constants: L rows, K columns, grid 1/M, slack δ, defect ≥ α. -/
theorem spread {H : Type*} [Fintype H] (q L K M : ℕ) [NeZero q] [NeZero M] (ρ : H → Fin L → T)
    (δ α : ℝ) (hδ : 0 ≤ δ) (hα : α ≤ 1/2) :
    ((univ.filter (fun w : Fin L → (Fin K → Bool) × ZMod q => ∃ (h : H) (x : Fin K → T),
      (∃ i, α ≤ ‖x i‖) ∧ ∀ j, ‖ρ h j + pt (w j).2‖ ≤ 1/4 + δ ∨
        ‖ρ h j + pt (w j).2 - gx (w j).1 x - ((1/2 : ℝ) : T)‖ ≤ 1/4 + δ)).card : ℝ) ≤
      Fintype.card H * (M : ℝ) ^ K *
        (2 ^ K * (q * (1 - α/2 + 2 * δ + K / M + 1 / (4 * M)) + 1)) ^ L := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have key := union_prod (I := H × (Fin K → ZMod M)) L
    (fun i j (w : (Fin K → Bool) × ZMod q) => (∃ a, α - 1/(2*M) ≤ ‖pt (i.2 a)‖) ∧
      (‖ρ i.1 j + pt w.2‖ ≤ 1/4 + δ + K/(2*M) ∨
      ‖ρ i.1 j + pt w.2 - gx w.1 (fun a => pt (i.2 a)) - ((1/2 : ℝ) : T)‖ ≤ 1/4 + δ + K/(2*M)))
    (2 ^ K * (q * (1 - α/2 + 2 * δ + K / M + 1 / (4 * M)) + 1)) (by
      intro i j
      by_cases h : ∃ a, α - 1/(2*M) ≤ ‖pt (i.2 a)‖
      · obtain ⟨a, ha⟩ := h
        have := row_count q (fun a => pt (i.2 a)) a (ρ i.1 j) (1/4 + δ + K/(2*M)) (by positivity)
        refine le_trans (le_trans ?_ this) ?_
        · refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
          simp only [mem_filter] at hb ⊢
          exact ⟨mem_univ _, hb.2.2⟩
        · have e1 : (K:ℝ) / (2*M) = K / M / 2 := by field_simp
          have e2 : (1:ℝ) / (4*M) = 1 / (2*M) / 2 := by field_simp; norm_num
          gcongr
          rw [e1, e2]; linarith
      · have : 0 ≤ 1 - α/2 := by linarith
        simp only [h, false_and, filter_false, card_empty, Nat.cast_zero]; positivity)
  refine le_trans ?_ (key.trans (le_of_eq (by simp)))
  refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
  simp only [mem_filter] at hw ⊢
  obtain ⟨-, h, x, ⟨i, hi⟩, hw⟩ := hw
  choose k hk using fun a => grid M (x a)
  refine ⟨mem_univ _, (h, k), fun j => ⟨⟨i, ?_⟩, ?_⟩⟩
  · have := norm_sub_norm_le (x i) (pt (k i))
    have := hk i
    show _ ≤ ‖pt (k i)‖
    linarith
  · have hK : (0:ℝ) ≤ K/(2*M) := by positivity
    rcases hw j with h1 | h1
    · left; show ‖ρ h j + _‖ ≤ _; linarith
    · right
      have h2 : ‖gx (w j).1 x - gx (w j).1 (fun a => pt (k a))‖ ≤ K/(2*M) := by
        unfold gx
        rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _a : Fin K, (1:ℝ) / (2*M) := by
              refine sum_le_sum fun a _ => ?_
              split_ifs
              · exact hk a
              · simp
          _ = _ := by simp; ring
      have e : ρ h j + pt (w j).2 - gx (w j).1 (fun a => pt (k a)) - ((1/2 : ℝ) : T) =
        (ρ h j + pt (w j).2 - gx (w j).1 x - ((1/2 : ℝ) : T)) +
          (gx (w j).1 x - gx (w j).1 (fun a => pt (k a))) := by abel
      show ‖ρ h j + pt (w j).2 - gx (w j).1 (fun a => pt (k a)) - _‖ ≤ _
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

open Classical in
/-- The count of Lemma 1(b) for any finite family of offsets: two cases, row mass 2/3 + 2δ + 1/q. -/
theorem code_mass_ones {H : Type*} [Fintype H] (q L : ℕ) [NeZero q] (ρ : H → Fin L → T) (δ : ℝ)
    (hδ : 0 ≤ δ) :
    ((univ.filter (fun b : Fin L → ZMod q => ∃ (h : H) (x : T), 1/3 ≤ ‖x‖ ∧ ∀ j,
      ‖ρ h j + pt (b j)‖ ≤ 1/4 + δ ∨ ‖ρ h j + pt (b j) - x - ((1/2 : ℝ) : T)‖ ≤ 1/4 + δ)).card : ℝ) ≤
      2 * Fintype.card H * (q * (2/3 + 2 * δ) + 1) ^ L := by
  have key := union_prod (I := Bool × H) L (fun i r (b : ZMod q) =>
      ‖((((if i.1 then 1/12 else -1/12 : ℝ)) : T) + ρ i.2 r) + pt b‖ ≤ 1/3 + δ)
    (q * (2/3 + 2 * δ) + 1)
    (fun i r => le_trans (by convert arc_count q _ (1/3 + δ) (by positivity))
      (le_of_eq (by ring)))
  refine le_trans ?_ (key.trans (le_of_eq (by simp)))
  refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  obtain ⟨h, x, hx, hb⟩ := hb
  obtain ⟨y, rfl, hy, hy'⟩ : ∃ y : ℝ, (y : T) = x ∧ 1/3 ≤ y ∧ y ≤ 2/3 := by
    obtain ⟨z, rfl, h1, h2⟩ := exists_lift x
    rw [← h1] at hx
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hx h2; exact ⟨z, rfl, hx, by linarith⟩
    · rw [abs_of_nonpos h0] at hx h2
      refine ⟨z + ((1:ℤ):ℝ), by rw [AddCircle.coe_add, coe_int, add_zero], ?_, ?_⟩ <;>
        push_cast <;> linarith
  obtain ⟨s, hs⟩ := hash_arc_two y hy hy'
  exact ⟨(s, h), fun r => by rw [add_assoc]; exact hs _ _ (hb r)⟩

open Classical in
/-- **Lemma 1(a)** (planted key, with the matrix Γ in the key): grid size M ≥ u/η, |ι| ≥ 4, 3|ι|(χ+1) ≤ qη; bad (Γ, b) are a fraction ≤ q^n M^u (5/6+3η)^m. -/
theorem planted_key_hash {ι : Type*} [Fintype ι] (q m n u M : ℕ) [NeZero q] [NeZero M] [NeZero u]
    (S : Matrix (Fin m) (Fin n) (ZMod q)) (A : Matrix (Fin n) ι (ZMod q))
    (E F : Matrix (Fin m) ι ℤ) (f : Matrix (Fin m) ι ℝ) (χ η : ℝ) (hχ : 0 ≤ χ)
    (hE : ∀ r i, |(E r i : ℝ)| ≤ χ) (hF : ∀ r i, |(F r i : ℝ) - q * f r i| ≤ 1/2)
    (hι : 4 ≤ Fintype.card ι) (hM : (u : ℝ) ≤ η * M)
    (hErrBound : 3 * Fintype.card ι * (χ + 1) ≤ q * η) :
    ((univ.filter (fun w : Fin m → (Fin u → Bool) × ZMod q => ∃ (X : ι → ℤ) (x : Fin u → T),
      (∀ i, X i = 0 ∨ X i = 1) ∧ (∃ i, 1/3 ≤ ‖x i‖) ∧ ∀ r, ‖((∑ i, f r i * X i : ℝ) : T) +
        round2 (pt (((S * A + E.map Int.cast + F.map Int.cast).mulVec
          (fun i => (X i : ZMod q)) + fun r => (w r).2) r)) • gx (w r).1 x‖ ≤ η/2)).card : ℝ) ≤
      (q : ℝ) ^ n * (M : ℝ) ^ u * (5/6 + 3 * η) ^ m * (2 ^ u * q : ℝ) ^ m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hu : (1 : ℝ) ≤ u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne u)
  have hι' : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have h3 : 12 ≤ q * η := by nlinarith
  have hη : 0 ≤ η := by by_contra h; nlinarith [not_le.1 h]
  have key := spread (H := Fin n → ZMod q) q m u M (fun h r => pt (S.mulVec h r)) (5*η/6) (1/3)
    (by positivity) (by norm_num)
  refine le_trans (le_trans ?_ key) ?_
  · refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
    simp only [mem_filter] at hw ⊢
    obtain ⟨-, X, x, hX, hx, hw⟩ := hw
    choose err h1 h2 using planted q m n S A E F f χ hE hF X hX (fun r => (w r).2)
    refine ⟨mem_univ _, A.mulVec fun i => (X i : ZMod q), x, hx, fun r => ?_⟩
    refine hash_arc _ ((∑ i, f r i * X i : ℝ) : T) (err r) _ η ((h1 r).trans ?_) ?_
    · rw [div_le_iff₀ hq]; nlinarith
    · rw [← h2 r]; exact hw r
  · rw [mul_assoc _ ((5/6 + 3 * η) ^ m), ← mul_pow, mul_left_comm (5/6 + 3 * η)]
    simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
    have e1 : (u:ℝ) / M ≤ η := by rw [div_le_iff₀ hM0]; exact hM
    have e2 : (1:ℝ) / (4 * M) ≤ η / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left e1 hq.le, mul_le_mul_of_nonneg_left e2 hq.le]

/-- The first standard set: at η = 1/48, t ≥ 7(n' log P + r log M + λ) rows bring the bound of Lemma 1(a) to 2^-λ. -/
theorem standard_set (P n M r t : ℕ) (lam : ℝ) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (ht : 7 * (n * Real.logb 2 P + r * Real.logb 2 M + lam) ≤ t) :
    (P : ℝ) ^ n * (M : ℝ) ^ r * (5/6 + 3 * (1/48)) ^ t ≤ (2 : ℝ) ^ (-lam) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h7 : 7 * Real.logb 2 (5/6 + 3 * (1/48)) ≤ -1 := by
    have : Real.logb 2 ((5/6 + 3 * (1/48)) ^ 7) ≤ -1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), Real.rpow_neg_one]; norm_num
    rwa [Real.logb_pow, Nat.cast_ofNat] at this
  rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow]
  nlinarith [mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) t)]
end CoinlessHash
#print axioms CoinlessHash.two_arcs
#print axioms CoinlessHash.mean_gx
#print axioms CoinlessHash.row_count
#print axioms CoinlessHash.spread
#print axioms CoinlessHash.code_mass_ones
#print axioms CoinlessHash.planted_key_hash
#print axioms CoinlessHash.standard_set
