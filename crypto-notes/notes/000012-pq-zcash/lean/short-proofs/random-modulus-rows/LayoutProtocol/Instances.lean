import LayoutProtocol.ColumnKnowledge
import LayoutProtocol.HonestLayout
import LayoutProtocol.Certificates
/-! Instances. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs

lemma cardB {b : ℕ} (hb : b ≠ 0) : Fintype.card (Bf b) = 2 ^ b := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 b hb]
lemma cardK {b : ℕ} (g : ℕ) [NeZero g] (hb : b ≠ 0) : Fintype.card (Kf b g) = 2 ^ (b * g) := by
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, GaloisField.card 2 b hb, pow_mul]

lemma near_id_any' {α : Type} [Fintype α] {fac : ℝ} (h : 1 ≤ fac) : Near (id : α → α) fac := fun a =>
  (Pr_le_of_card (n := 1) (card_le_one.2 fun b hb c hc => by
    simp only [mem_filter, mem_univ, true_and, id] at hb hc; rw [hb, hc])).trans (by
      gcongr; simpa using h)

lemma near_id_any {α : Type} {i i' : Fintype α} {fac : ℝ} (h : 1 ≤ fac) : @Near α α i i' id fac := by
  obtain rfl := Subsingleton.elim i i'
  exact near_id_any' h

lemma inst_gen {b g : ℕ} [NeZero g] {μ k₀ dd t s ns np : ℕ} {snd : ℝ} (hb : 1 < b) (hμ : 1 ≤ μ)
    (hk : 1 ≤ k₀) (hd : 1 ≤ dd) (ht : t ≤ ns) (hp : 1 ≤ np) (hn : ns * np ≤ 2 ^ b)
    [Nonempty (Theta (ZMod 2) (Kf b g))]
    (H : ∀ (x : First (Bf b) (Kf b g) (Option (Fin dd) × Fin g) (Fin g) (Fin dd) Unit s dd)
      (y : Layout (ZMod 2) (Bf b) (Fin b × Fin μ) μ k₀) (τ : Kf b g →ₗ[Bf b] Bf b), τ ≠ 0 →
      ∀ (pt : Fin ns × Fin np ↪ Bf b) i₀ j₀ a 𝓘 iM, ∃ As p e ε,
        Knows x y (toy (ZMod 2) i₀ j₀ a) τ 𝓘 iM pt (id : Coin7 (Fin ns) (Fin np) t → _) As p e ε ∧
        (∀ i, 0 ≤ ε i) ∧ ε 1 + ε 2 + ε 3 + ε 4 + ε 5 + ε 6 + ε 7 ≤ snd) :
    Instance b g μ k₀ dd t s ns np (1 - 2 ^ b / 2 ^ (b * g)) snd := by
  have hb0 : b ≠ 0 := by omega
  let κ := finBasisOfFinrankEq (Bf b) (Kf b g) (FiniteField.finrank_extension (Bf b) 2 g)
  obtain ⟨y, -, -, hy⟩ := layout_exists (k₀ := k₀) (finBasisOfFinrankEq (ZMod 2) (Bf b)
    (GaloisField.finrank 2 hb0)) (X ^ μ) (monic_X_pow _) (natDegree_X_pow _) hμ
  obtain ⟨pt⟩ : Nonempty (Fin ns × Fin np ↪ Bf b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [cardB hb0] using hn)
  obtain ⟨j₀, hj⟩ : ∃ j, y.cmp 1 j ≠ 0 := by
    by_contra h
    push Not at h
    simpa [h, lift_eq] using hy 1
  have two : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have d1 : (y.cmp 1 j₀).degree < (1 : ℕ) := y.cmp_deg j₀ 1 1 ((deg_lt_iff _ _).2 (.inr (by simp; omega)))
  have c1 : (y.pr (y.cmp 1 j₀)).coeff 0 = 1 := by
    rw [y.pr_fix _ (deg_lt_mono d1 hk)]
    refine (two _).resolve_left fun e => hj ?_
    rw [eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 d1), e, map_zero]
  have hτ : κ.coord 0 ≠ 0 := fun e => by simpa using DFunLike.congr_fun e (κ 0)
  have : Nonempty (Coin7 (Fin ns) (Fin np) t) := by
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ns))) (n := t) (by simpa)
    exact ⟨⟨T, hT⟩, fun _ => ⟨0, hp⟩⟩
  refine ⟨⟨Function.Embedding.refl _, κ, fun a => Finsupp.single () (a + 1), ⟨fun a a' e => ?_, by simp,
    fun a => by rw [Finsupp.sum_single_index rfl]; exact a.2⟩, fun j => X ^ (j : ℕ), fun j => degree_X_pow _⟩, y, κ.coord 0, pt, ⟨0, hd⟩, j₀,
    fun _ => rfl, ?_, fun 𝓘 => ⟨fun a ha => ?_, fun a h0 h1 σ => ?_⟩⟩
  · exact Fin.ext (by simpa using Finsupp.single_injective () e)
  · by_contra h
    push Not at h
    have : (univ : Finset (Kf b g)) ⊆ {0, 1} := fun a _ => by
      by_cases e : a = 0 <;> simp [e, h]
    have h2 := (card_le_card this).trans card_le_two
    rw [card_univ, cardK g hb0] at h2
    have : 2 ^ 2 ≤ 2 ^ (b * g) := Nat.pow_le_pow_right two_pos
      (le_trans hb (Nat.le_mul_of_pos_right _ (NeZero.pos g)))
    omega
  · have e : (2 ^ b / 2 ^ (b * g) : ℝ) = Fintype.card (Bf b) / Fintype.card (Kf b g) := by
      rw [cardB hb0, cardK g hb0]; push_cast; rfl
    rw [e]
    rcases ha with rfl | rfl
    · exact honest_wins (fun i => ⟨1, by simp [toy]⟩) hμ 0 (by simp [← Nat.cast_mul, - Nat.cast_mul])
        (fun _ => by simp [toy, Layout.pp, Layout.cmp]) rfl
    · exact honest_wins (fun i => ⟨1, by simp [toy]⟩) hμ (fun _ => 1)
        (fun _ => (deg_lt_iff _ _).2 (.inr (by simpa using ⟨hμ, hk⟩)))
        (fun _ => by simp [toy, Layout.pp, c1]) rfl
  · obtain ⟨As, p, e, ε, k1, k2, k3⟩ := H _ y _ hτ pt (some ⟨0, hd⟩, 0) j₀ a 𝓘 (none, 0)
    refine (knows_sound k1 k2 (fun w hw => ?_) σ).trans k3
    have e : algebraMap (ZMod 2) (Kf b g) _ = a := hw ()
    rcases two ((w (some ⟨0, hd⟩, 0) j₀).coeff 0) with c | c <;> rw [c] at e
    exacts [h0 (by simpa using e.symm), h1 (by simpa using e.symm)]

lemma theta_ge {b g a : ℕ} [NeZero g] (hb : b ≠ 0) (h : b * g = 2 ^ (a + 1)) :
    2 ^ 2 ^ (a + 1) ≤ Fintype.card (Theta (ZMod 2) (Kf b g)) + 2 ^ 2 ^ a := by
  have := theta_card (F := ZMod 2) (K := Kf b g) (a := a) (rank_of_card (by rw [cardK g hb, ZMod.card, h]))
  rwa [cardK g hb, ZMod.card, h] at this

lemma bits_le {b n : ℕ} (h : 1000 * n ≤ b) : bits b ≤ 1 / 2 ^ n := by
  rw [bits, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast (mul_comm _ _).trans_le h

theorem instance_real : ∀ r ∈ rowsMain,
    Instance 16 8 r.μ r.k₀ r.dd r.t r.s 64 1024 (1 - 1 / 2 ^ 112) (1 / 2 ^ 107) := fun r hr => by
  have h := rows_hold r (by simp [hr])
  have a : 1 ≤ r.k₀ ∧ 1 ≤ r.dd ∧ r.t ≤ 64 ∧ r.ℓ = 65536 ∧ 1000 * 119 ≤ r.b1 ∧ 1000 * 116 ≤ r.b6 ∧
      1000 * 108 ≤ r.b7 := by clear h; revert r; decide
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  have : Nonempty (Theta (ZMod 2) (Kf 16 8)) := Fintype.card_pos_iff.1 (by
    have := theta_ge (b := 16) (g := 8) (a := 6) (by norm_num) (by norm_num)
    norm_num at this
    omega)
  rw [show (1 - 1 / 2 ^ 112 : ℝ) = 1 - 2 ^ 16 / 2 ^ (16 * 8) by norm_num]
  refine inst_gen (by norm_num) h.sizes.hμ a1 a2 a3 (by norm_num) (by norm_num)
    fun x y τ hτ pt i₀ j₀ a 𝓘 iM => ⟨_, _, _, _, modulus_row_knowledge_b16 r h (ZMod.card 2) (cardB (by norm_num))
      (cardK 8 (by norm_num)) x y _ hτ 𝓘 iM pt (by simp [a4]) id (near_id_any (le_add_of_nonneg_right (by positivity))),
      fun i => ?_, ?_⟩
  · unfold Row.errs
    simp only [bits, toy, Nat.cast_zero, zero_div]
    split <;> positivity
  · simp only [Row.errs, toy, Nat.cast_zero, zero_div]
    have := bits_le a5; have := bits_le a6; have := bits_le a7
    linarith

lemma tiny_sum : epsLong 256 256 (2 * 30 + 8 * 2 * 2) 180 11 (1 / 256) (colN 65536 4 18 (2 * 30 + 2 * (8 * 2 * 2) + 2 * 11))
    + 8 / 65536 + eps6 256 65536 256 30 2 180 11 8 2 (1 / 256) 65280 + eps7 256 180 24 ≤ 1 / 128 := by
  have : ((4 / 65536) ^ 18 + ch 163 18 / 65536 ^ 18 : ℚ) *
      (256 * (∑ ν ∈ Icc 1 12, (ch 256 (92 + ν) / ch (180 - ν) 92 : ℚ)) / ((256 - 1) * (1 / 256))) ^ 2 + 8 / 65536 +
      (ch 256 104 / ch 168 92 / 256 ^ 12 + 1 / 256 + 1 / 65536 + 56 / 65280) + (179 / 256) ^ 24 ≤ 1 / 128 := by
    decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 this
  simp only [epsLong, eps6, eps7, colN, bb, ← ch_eq, badCls]
  push_cast at this ⊢
  rw [max_eq_left (by norm_num)]
  simpa using this

theorem instance_tiny : Instance 8 2 2 30 4 24 18 32 8 (1 - 1 / 256) (1 / 128) := by
  have th := theta_ge (b := 8) (g := 2) (a := 3) (by norm_num) (by norm_num)
  norm_num at th
  have : Nonempty (Theta (ZMod 2) (Kf 8 2)) := Fintype.card_pos_iff.1 (by omega)
  rw [show (1 - 1 / 256 : ℝ) = 1 - 2 ^ 8 / 2 ^ (8 * 2) by norm_num]
  have cB : Fintype.card (Bf 8) = 256 := cardB (by norm_num)
  have cK : Fintype.card (Kf 8 2) = 65536 := cardK 2 (by norm_num)
  have r1 : finrank (ZMod 2) (Bf 8) = 8 := GaloisField.finrank 2 (by norm_num)
  have r2 : finrank (Bf 8) (Kf 8 2) = 2 := FiniteField.finrank_extension _ 2 2
  have cl : Fintype.card (Fin 32 × Fin 8) = 256 := by simp
  refine inst_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fun x y τ hτ pt i₀ j₀ a 𝓘 iM => ?_
  have := modulus_row_knowledge x y (toy (ZMod 2) i₀ j₀ a) hτ 𝓘 iM pt (id : Coin7 (Fin 32) (Fin 8) 24 → _) (As := 180)
    (mm := 11) (e := 8) (ε' := 1 / 256) (nθ := 65280) (by norm_num) (by norm_num)
    (by exact_mod_cast (by omega)) zero_le_one (near_id_any le_rfl) (by
      rw [cB, cK, r1, r2, cl]
      exact ⟨by norm_num, by norm_num, by norm_num, by decide, by rw [← ch_eq]; decide +kernel⟩)
  rw [cB, cK, r1, r2, cl] at this
  refine ⟨_, _, _, _, this, fun i => ?_, ?_⟩
  · unfold errs
    have e1 : ∀ a b c d e f q dd s J, 0 ≤ epsLong a b c d e f (colN q dd s J) := fun _ _ _ _ _ _ _ _ _ _ =>
      mul_nonneg (by unfold colN; positivity) (sq_nonneg _)
    have e6 : ∀ a b c d e f g h i, 0 ≤ eps6 a b c d e f g h i (1 / 256) 65280 := fun _ _ _ _ _ _ _ _ _ => by
      unfold eps6 bb; positivity
    simp only [eps7, toy, Nat.cast_zero, zero_div]
    split <;> first | exact e1 .. | exact e6 .. | positivity
  · simp only [errs, toy, Nat.cast_zero, zero_div, add_zero, one_mul, Nat.cast_ofNat]
    exact tiny_sum
end ClaimLayer.LayerProofs
