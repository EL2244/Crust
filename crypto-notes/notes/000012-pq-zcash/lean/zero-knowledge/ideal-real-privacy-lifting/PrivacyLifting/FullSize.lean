import PrivacyLifting.MissOrStopJoin
/-! Instances of Theorem 3 at the parameters of Appendix C: 256-bit words, with the last word as the digest. -/
open Finset Classical
noncomputable section
namespace SearchSampler
variable (W : Type) [Fintype W] [Nonempty W]
def Tu : W → ℝ := fun _ => 1 / Fintype.card W
theorem cardW : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
theorem lawU : IsLaw (Tu W) := ⟨fun _ => (one_div_pos.mpr (cardW W)).le, by
  have := (cardW W).ne'; simp only [Tu, sum_const, card_univ, nsmul_eq_mul]; field_simp⟩
theorem lawU2 : IsLaw (both (Tu W) (Tu W)) := law_both (lawU W) (lawU W)
theorem lawU3 : IsLaw (both (Tu W) (both (Tu W) (Tu W))) := law_both (lawU W) (lawU2 W)
theorem last2 (v : W) : pr (both (Tu W) (Tu W)) (fun t => t.2 = v) = 1 / Fintype.card W := by
  rw [pr_snd' (lawU W) _ (· = v), pr_point]; rfl
theorem last3U (v : W) : pr (both (Tu W) (both (Tu W) (Tu W))) (fun t => t.2.2 = v) = 1 / Fintype.card W := by
  rw [pr_snd' (lawU W) _ (fun t : W × W => t.2 = v), last2]
/-- Draws whose digest is uniform repeat with the birthday chance. -/
theorem rep_unif {U : Type} [Fintype U] {Q : U → ℝ} (hQ : IsLaw Q) (f : U → W) (hf : ∀ v, pr Q (fun u => f u = v) = 1 / Fintype.card W) (n : ℕ) :
    pr (iid Q n) (fun b => Rep fun i => f (b i)) ≤ n * n * (1 / Fintype.card W) / 2 := by
  refine (rep_le hQ f n).trans (le_of_eq ?_)
  have : ∀ x, pr Q (fun y => f x = f y) = 1 / Fintype.card W := fun x => by
    rw [← hf (f x)]; exact congrArg _ (funext fun y => propext eq_comm)
  rw [pr_both]; simp only [this]; rw [← sum_mul, hQ.2, one_mul]

theorem passAny_unif (N N' n ρ : ℕ) (w : Fin ρ → W) (hn : 2 * √N' + 1 ≤ n) : let T := Tu W; let δ : ℝ := 1 / Fintype.card W
    pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid (both T T) N') ρ) (iid (both (both T (both T T)) (bit (1 / 2))) N)))
      (fun z => ∃ r, MissP (fun i => (z.2.1 r i).2) (fun j => (z.2.2 j).1.2.2) (fun j => (z.2.2 j).2 = true))
      ≤ ρ * (Real.exp (-N' / 32) + 5 * (n * n * δ / 2) + Real.exp (-δ * N * N' / 4)) := by
  intro T δ
  have p : ∀ v, pr (both (both T (both T T)) (bit (1 / 2))) (fun e => e.2 = true ∧ e.1.2.2 = v) = δ / 2 := fun v => by
    rw [pr_and _ _ (· = true) (fun t : W × W × W => t.2.2 = v), last3U, pr_point]; simp only [bit, δ]; norm_num; ring
  have := passAny W W _ Unit Unit (fun t => t.2.2) _ Prod.fst (fun _ e => e.2 = true) (both T T) (fun _ => 1) N N' n ρ (fun _ => w) (fun _ _ => ()) 0 (n * n * δ / 2)
    (law_both (lawU3 W) (law_bit (p := 1 / 2) (by norm_num) (by norm_num))) (lawU2 W) unit_law hn
    (by simp only [T, δ] at p; simp only [p]; norm_num [pr])
    (fun _ => by rw [pr_snd' unit_law _ (fun b : Fin n → W × W => Rep fun i => (b i).2)]; exact rep_unif W (lawU2 W) _ (last2 W) n)
  rwa [zero_add] at this

theorem passFixed_unif (N N' n : ℕ) (τ p : ℝ) (hτ : 0 ≤ τ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hn : 2 * √N' + 1 ≤ n) : let T := Tu W; let δ : ℝ := 1 / Fintype.card W
    pr (both T (both (iid (both T T) N') (iid (both (both T (both T T)) (bit (1 - p))) N)))
      (fun z => MissP (fun i => (z.2.1 i).2) (fun j => (z.2.2 j).1.2.2) (fun j => (z.2.2 j).2 = true))
      ≤ 4 * τ + 5 * (n * n * δ / 2) + Real.exp (-τ * δ * N * N' / 2) + 4 * p := by
  intro T δ
  have hb := law_bit (p := 1 - p) (by linarith) (by linarith)
  have := passFixed W W _ (fun t => t.2.2) T _ Prod.fst (fun e => e.2 = true) N N' n τ (lawU W) (law_both (lawU3 W) hb) hτ hn
    (fun x => by rw [pr_fst' _ hb (· = x), pr_point])
  have q : pr (both (both T (both T T)) (bit (1 - p))) (fun e => ¬ e.2 = true) = p := by
    rw [pr_snd' (lawU3 W) _ (fun b => ¬ b = true)]; simp [pr, bit]
  have r := rep_unif W (lawU2 W) _ (last2 W) n
  refine this.trans ?_
  rw [q, pr_snd' (lawU W) _ (fun b : Fin n → W × W => Rep fun i => (b i).2)]
  linarith

theorem stop_unif (N N' J k n ρ : ℕ) (w : Fin ρ → W) (hJ : 0 < J) (hk : N * N' ≤ k * J) (hn : 2 * √k + 1 ≤ n) : let T := Tu W; let δ : ℝ := 1 / Fintype.card W
    pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid (both T T) N') ρ) (iid (both T (both T T)) N)))
      (fun z => J ≤ (univ.filter fun x : Fin ρ × Fin N' × Fin N => (z.2.1 x.1 x.2.1).2 = (z.2.2 x.2.2).2.2).card) ≤ 5 * ρ * (n * n * δ / 2) := by
  intro T δ
  have hC := law_coin (lawU2 W) (lawU3 W)
  refine le_trans (le_of_eq ?_) (stopBound W W _ Unit (fun t => t.2.2) (both T (both T T)) (fun t => t) (both T T) (fun _ => 1) N N' J k n ρ (fun _ => w) (n * n * δ / 2)
    (lawU3 W) (lawU2 W) unit_law hJ hk hn (fun r => ?_))
  · congr
  · let F : (W × W) ⊕ (W × W × W) → W := fun x => (x.elim (fun u => (w r, u)) (fun t => t)).2.2
    rw [pr_snd' unit_law _ (fun b : Fin n → _ => Rep fun i => F (b i))]
    refine rep_unif W hC F (fun v => ?_) n
    have a := last2 W v; have b := last3U W v
    rw [pr_eq] at a b ⊢; rw [avg_coin]; simp only [F, Sum.elim_inl, Sum.elim_inr, T, a, b]; ring

theorem exp128 : Real.exp (-128) ≤ 1 / 2 ^ 170 := by
  have a : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have b : Real.exp 128 = Real.exp 1 ^ 128 := by rw [← Real.exp_nat_mul]; norm_num
  have c : (2 : ℝ) ^ 170 ≤ Real.exp 128 := by rw [b]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a 128)
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) c
theorem sqrt_room {a b : ℕ} (c : ℝ) (h0 : 0 ≤ c) (h : (a : ℝ) ≤ c ^ 2) (hb : 2 * c + 1 ≤ b) : 2 * √(a : ℝ) + 1 ≤ b := by
  linarith [Real.sqrt_le_iff.mpr ⟨h0, h⟩]

abbrev Word := Fin 256 → Bool
theorem cardWord : (Fintype.card Word : ℝ) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem castPow {a k : ℕ} (h : a = 2 ^ k) : (a : ℝ) = 2 ^ k := by rw [h, Nat.cast_pow, Nat.cast_ofNat]
theorem room {a : ℕ} (k : ℕ) (h : (a : ℝ) ≤ (2 ^ k) ^ 2) : 2 * √(a : ℝ) + 1 ≤ ((2 ^ (k + 1) + 1 : ℕ) : ℝ) :=
  sqrt_room (2 ^ k) (by positivity) h (by rw [Nat.cast_add, castPow rfl, Nat.cast_one, pow_succ]; linarith)

/-- Theorem 3(a) at N = 2^145, N' = 2^120, ρ = 2^30, for any words, with half of the entries failing. -/
theorem full_passAny (N N' ρ : ℕ) (hN : N = 2 ^ 145) (hN' : N' = 2 ^ 120) (hρ : ρ = 2 ^ 30) (w : Fin ρ → Word) : let T := Tu Word
    pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid (both T T) N') ρ) (iid (both (both T (both T T)) (bit (1 / 2))) N)))
      (fun z => ∃ r, MissP (fun i => (z.2.1 r i).2) (fun j => (z.2.2 j).1.2.2) (fun j => (z.2.2 j).2 = true)) ≤ 1 / 2 ^ 102 := by
  refine (passAny_unif Word N N' _ ρ w (room 60 (by rw [castPow hN']; norm_num))).trans ?_
  rw [cardWord, castPow hN, castPow hN', castPow hρ]
  have a : Real.exp (-2 ^ 120 / 32) ≤ Real.exp (-128) := Real.exp_le_exp.mpr (by norm_num)
  have b : (-(1 / 2 ^ 256) * 2 ^ 145 * 2 ^ 120 / 4 : ℝ) = -128 := by norm_num
  rw [b]; have c := exp128
  generalize Real.exp (-2 ^ 120 / 32) = x at a ⊢; generalize Real.exp (-128) = y at a c ⊢
  norm_num at c ⊢; linarith
/-- Theorem 3(b) at N = 2^180, N' = 2^151, τ = 2^-67, with entries failing at rate 2^-100. -/
theorem full_passFixed (N N' : ℕ) (hN : N = 2 ^ 180) (hN' : N' = 2 ^ 151) : let T := Tu Word
    pr (both T (both (iid (both T T) N') (iid (both (both T (both T T)) (bit (1 - 1 / 2 ^ 100))) N)))
      (fun z => MissP (fun i => (z.2.1 i).2) (fun j => (z.2.2 j).1.2.2) (fun j => (z.2.2 j).2 = true)) ≤ 5 / 2 ^ 67 := by
  refine (passFixed_unif Word N N' _ (1 / 2 ^ 67) (1 / 2 ^ 100) (by norm_num) (by norm_num) (by norm_num)
    (room 76 (by rw [castPow hN']; norm_num))).trans ?_
  rw [cardWord, castPow hN, castPow hN']
  have b : (-(1 / 2 ^ 67) * (1 / 2 ^ 256) * 2 ^ 180 * 2 ^ 151 / 2 : ℝ) = -128 := by norm_num
  rw [b]; have c := exp128
  generalize Real.exp (-128) = y at c ⊢
  norm_num at c ⊢; linarith
/-- The stop at the sizes of case (a), with J = 2^117. -/
theorem full_stop (N N' J ρ : ℕ) (hN : N = 2 ^ 145) (hN' : N' = 2 ^ 120) (hJ : J = 2 ^ 117) (hρ : ρ = 2 ^ 30) (w : Fin ρ → Word) : let T := Tu Word
    pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid (both T T) N') ρ) (iid (both T (both T T)) N)))
      (fun z => J ≤ (univ.filter fun x : Fin ρ × Fin N' × Fin N => (z.2.1 x.1 x.2.1).2 = (z.2.2 x.2.2).2.2).card) ≤ 1 / 2 ^ 74 := by
  have := stop_unif Word N N' J (2 ^ 148) _ ρ w (by rw [hJ]; norm_num) (by rw [hN, hN', hJ]; norm_num) (room 74 (by norm_num))
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · congr!
  · rw [cardWord, castPow hρ]; norm_num
/-- The Remark at N = 2^147, N' = 2^121, ρ = 2^30, on 2^256 words with f the identity: the digest is a random g of the triple,
and any program names the words from its coins and at most 2^119 answers of g. -/
theorem full_joined (hW : (Fintype.card W : ℝ) = 2 ^ 256) (C : Type) [Fintype C] (κ : C → ℝ) (hκ : IsLaw κ) (N N' ρ : ℕ)
    (hN : N = 2 ^ 147) (hN' : N' = 2 ^ 121) (hρ : ρ = 2 ^ 30) (A : C × (W × W × W → W) → Finset (W × W × W))
    (w : C × (W × W × W → W) → Fin ρ → W) (hA : ∀ ω, (A ω).card ≤ 2 ^ 119)
    (hq : ∀ c g g', (∀ x ∈ A (c, g), g' x = g x) → A (c, g') = A (c, g) ∧ w (c, g') = w (c, g)) : let T := Tu W
    pr (both (both κ (unif (W × W × W → W))) (both (iid (iid (both T T) N') ρ) (iid (both T (both T T)) N)))
      (fun z => ∃ r, Miss (fun i => z.1.2 (w z.1 r, z.2.1 r i)) (fun j => z.1.2 (z.2.2 j))) ≤ 1 / 2 ^ 79 := by
  intro T
  have tries := fun r => (pr_mono (law_both (law_both hκ (law_unif (Y := W × W × W → W))) (law_iid (lawU2 W) (2 ^ (61 + 1) + 1)))
      (E := fun z => Rep fun i => (w z.1 r, z.2 i)) (F := fun z => Rep fun i => (z.2 i).2) fun _ ⟨i, j, c, e⟩ => ⟨i, j, c, congrArg (·.2.2) e⟩).trans
    ((pr_snd' (law_both hκ law_unif) _ (fun b : Fin _ → W × W => Rep fun i => (b i).2)).trans_le (rep_unif W (lawU2 W) _ (last2 W) _))
  have := joined C W (W × W × W) W (fun t => t) T (both T T) κ N N' (2 ^ (74 + 1) + 1) (2 ^ (61 + 1) + 1) ρ A w _ _ (lawU W) (lawU2 W) hκ
    (room 74 (by rw [castPow hN]; norm_num)) (room 61 (by rw [castPow hN']; norm_num))
    (fun ω => by have := hA ω; rw [hN, hN']; norm_num at this ⊢; omega) (by rw [hN]; norm_num) (by rw [hN']; norm_num) hq
    (fun r => le_trans (le_of_eq (by congr!)) (tries r))
    ((pr_mono (law_iid (lawU3 W) _) (F := fun b => Rep fun j => (b j).2.2) fun _ ⟨i, j, c, e⟩ => ⟨i, j, c, congrArg (·.2.2) e⟩).trans
      (rep_unif W (lawU3 W) _ (last3U W) _))
  refine le_trans (le_of_eq (by congr!)) (this.trans ?_)
  rw [hW, castPow hN, castPow hN', castPow hρ]
  have b : (-(1 / 2 ^ 256) * 2 ^ 147 * 2 ^ 121 / 32 : ℝ) = -128 := by norm_num
  rw [b]; have c := exp128
  generalize Real.exp (-128) = y at c ⊢
  norm_num at c ⊢; linarith
/-- At the sizes of case (a), NN' = 2^265, the last term of the Remark's bound alone is above 1. -/
theorem joined_void : (1 : ℝ) < 2 ^ 30 * Real.exp (-(1 / 2 ^ 256) * 2 ^ 145 * 2 ^ 120 / 32) := by
  have b : (-(1 / 2 ^ 256) * 2 ^ 145 * 2 ^ 120 / 32 : ℝ) = -16 := by norm_num
  have e : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
  have c : Real.exp 16 < 2 ^ 30 := by
    rw [e]; exact (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 16).trans_lt (by norm_num)
  rw [b, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), one_mul]; exact c
end SearchSampler
