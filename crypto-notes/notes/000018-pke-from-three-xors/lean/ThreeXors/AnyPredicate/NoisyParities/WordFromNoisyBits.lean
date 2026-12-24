import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.AnyPredicate.NoisyParities.ShrinkingPotential

/-! # A word from noisy bits

There is a sampler that turns uniform bits into a uniform word, and noisy bits into a word that is almost determined by
the bits without their noise (`walkSt`).

Start from the uniform distribution on words, and let each bit choose the sign of a full step. A uniform bit changes
nothing on average. A bit with noise of bias g makes, on average, a step of length g with the sign of the noiseless bit.
The expected potential then falls geometrically, so one word takes almost all of the probability.

This belongs to step 2 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- The sign (-1)^s of a bit. -/
def wkSg (s : F2) : ℝ := if s = 0 then 1 else -1
theorem wkSg0 : wkSg 0 = 1 := ite_eq_left rfl
theorem wkSg1 : wkSg 1 = -1 := ite_eq_right (by decide)
theorem wkSg_flip (s : F2) : wkSg (s + 1) = -wkSg s := by
  rcases F2.eq_zero_or_one s with rfl | rfl
  · rw [zero_add, wkSg0, wkSg1]
  · rw [show (1 : F2) + 1 = 0 by decide, wkSg0, wkSg1, neg_neg]

/-- Losing a fraction 1/q for q steps at least halves the potential. -/
theorem one_sub_one_div_pow_le_half {q : ℕ} (hq : 0 < q) : (1 - 1 / (q : ℝ)) ^ q ≤ 1 / 2 :=
  (Real.one_sub_div_pow_le_exp_neg (Nat.one_le_cast.2 hq)).trans Real.exp_neg_one_lt_half.le

/-- The expectation of a function of one noise bit. -/
theorem wkNoise {a b : ℕ} (h : a ≤ b + 1) (φ : F2 → ℝ) :
    ((unif (Fin (b + 1))).ex fun ω => φ (nz a ω)) = (φ 1 - φ 0) * (a / (b + 1 : ℕ)) + φ 0 := by
  have e : (fun ω : Fin (b + 1) => φ (nz a ω)) = fun ω => (φ 1 - φ 0) * (if ω.1 < a then 1 else 0) + φ 0 :=
      funext fun ω => by
    unfold nz
    by_cases q : ω.1 < a
    · rw [ite_eq_left q, ite_eq_left q]; ring
    · rw [ite_eq_right q, ite_eq_right q]; ring
  have cd : (univ.filter fun c : Fin (b + 1) => c.1 < a) = univ.image (Fin.castLE h) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun q => ⟨⟨c.1, q⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  rw [e, Law.ex_add, Law.ex_const_mul, Law.ex_const, ← Law.pr_eq, pr_unif, cd,
    card_image_of_injective _ (Fin.castLE_injective h), card_univ, Fintype.card_fin, Fintype.card_fin]

section
variable {W : Type} [Fintype W] {top : (W → ℝ) → W} {de : (W → ℝ) → W → ℝ} {h : ℕ}

/-- The distribution after t steps of length g from p. The bits of v choose the signs of the steps. -/
def wkSt (de : (W → ℝ) → W → ℝ) (g : ℝ) (p : W → ℝ) (v : V h) : ℕ → W → ℝ
  | 0 => p
  | t + 1 => fun c => wkSt de g p v t c + wkSg (if q : t < h then v ⟨t, q⟩ else 0) * g * de (wkSt de g p v t) c

theorem wkSt_succ (g : ℝ) (p : W → ℝ) (v : V h) (t : Fin h) :
    wkSt de g p v (t + 1) = fun c => wkSt de g p v t c + wkSg (v t) * g * de (wkSt de g p v t) c := by
  simp only [wkSt, dite_eq_left t.2]

/-- The distribution after t steps depends only on the first t bits. -/
theorem walk_depends_on_prefix (g : ℝ) (p : W → ℝ) {v v' : V h} :
    ∀ t, (∀ i : Fin h, i.1 < t → v i = v' i) → wkSt de g p v t = wkSt de g p v' t
  | 0, _ => rfl
  | t + 1, e => by
    have ih := walk_depends_on_prefix g p t fun i hi => e i (by omega)
    have : (if q : t < h then v ⟨t, q⟩ else 0) = if q : t < h then v' ⟨t, q⟩ else 0 := by
      by_cases q : t < h
      · rw [dite_eq_left q, dite_eq_left q]; exact e _ (Nat.lt_succ_self t)
      · rw [dite_eq_right q, dite_eq_right q]
    simp only [wkSt, ih, this]

/-- A step whose sign is chosen by a bit gives a distribution again. -/
theorem wkMove.sstep (mv : wkMove top de) {M k : ℕ} {p : W → ℝ} (o : wkIn M p) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (n : ℤ)
    (hn : g * k = n) (s : F2) :
    wkIn (M * k) fun c => p c + wkSg s * g * de p c := by
  rcases F2.eq_zero_or_one s with rfl | rfl
  · rw [wkSg0]; exact mv.step o (by linarith) (by linarith) n (by rw [one_mul, hn])
  · rw [wkSg1]; exact mv.step o (by linarith) (by linarith) (-n) (by push_cast; rw [← hn]; ring)

/-- After t steps we still have a distribution, and its denominator has gained t factors of the denominator k of g. -/
theorem wkMove.st_in (mv : wkMove top de) {M k : ℕ} {p : W → ℝ} (o : wkIn M p) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (n : ℤ)
    (hn : g * k = n) (v : V h) :
    ∀ t, wkIn (M * k ^ t) (wkSt de g p v t)
  | 0 => o.mul _
  | t + 1 => by
    rw [pow_succ, ← mul_assoc]
    exact mv.sstep (mv.st_in o g0 g1 n hn v t) g0 g1 n hn _

/-- To bound an expectation, it is enough to bound the average over each pair of strings v and v + e. -/
theorem ex_le_of_paired_strings (φ ψ : V h → ℝ) (e : V h) (r : ℝ) (two : ∀ v, φ v + φ (v + e) ≤ 2 * r * ψ v) :
    (unif (V h)).ex φ ≤ r * (unif (V h)).ex ψ := by
  have sym : ((unif (V h)).ex fun v => φ (v + e)) = (unif (V h)).ex φ :=
    congrArg (fun μ : Law (V h) => μ.ex φ) (law_add_right e)
  have m := (unif (V h)).ex_mono two
  rw [Law.ex_add, Law.ex_const_mul, sym, mul_assoc] at m
  generalize r * (unif (V h)).ex ψ = y at *
  generalize (unif (V h)).ex φ = x at *
  linarith

/-- Two strings that first differ at bit i take opposite steps there, so their average potential shrinks. -/
theorem wkMove.potential_pair_le (mv : wkMove top de) {p : W → ℝ} {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (i : Fin h)
    (v v' : V h) (o : ∀ c, 0 ≤ wkSt de g p v i c) (lo : ∀ j : Fin h, j.1 < i.1 → v' j = v j) (ei : v' i = v i + 1) :
    rootPotential top (wkSt de g p v (i + 1)) + rootPotential top (wkSt de g p v' (i + 1)) ≤
      2 * (1 - g ^ 2 / 16) * rootPotential top (wkSt de g p v i) := by
  have s := mv.potential_shrinks o g0 g1
  rw [wkSt_succ g p v, wkSt_succ g p v', walk_depends_on_prefix g p i lo, ei, wkSg_flip]
  generalize wkSt de g p v i = x at s
  rcases F2.eq_zero_or_one (v i) with q | q <;> rw [q]
  · rw [wkSg0, one_mul, neg_one_mul]; exact s
  · rw [wkSg1, neg_neg, one_mul, neg_one_mul]; exact (add_comm _ _).trans_le s

/-- For uniform signs, the expected potential falls by a factor of 1 - g²/16 with each step. -/
theorem wkMove.pot (mv : wkMove top de) {M k : ℕ} {p : W → ℝ} (o : wkIn M p) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (n : ℤ)
    (hn : g * k = n) (t : ℕ) :
    t ≤ h → ((unif (V h)).ex fun v => rootPotential top (wkSt de g p v t)) ≤ (1 - g ^ 2 / 16) ^ t * Fintype.card W := by
  have r0 : 0 ≤ 1 - g ^ 2 / 16 := by nlinarith
  induction t with
  | zero => intro _; rw [pow_zero, one_mul]; exact Law.ex_le_const _ fun v => o.potential_le_card
  | succ t ih =>
    intro le
    rw [pow_succ', mul_assoc]
    refine le_trans (ex_le_of_paired_strings _ (fun v => rootPotential top (wkSt de g p v t))
      (fun j => if j.1 = t then 1 else 0) _ fun v => ?_) (mul_le_mul_of_nonneg_left (ih (by omega)) r0)
    refine mv.potential_pair_le g0 g1 ⟨t, le⟩ v _ (mv.st_in o g0 g1 n hn v t).1 (fun j hj => ?_) ?_
    · exact (congrArg (v j + ·) (ite_eq_right (Nat.ne_of_lt hj))).trans (add_zero _)
    · exact congrArg (v ⟨t, le⟩ + ·) (ite_eq_left rfl)
end

/-- For a bias g of at least 1/B, 16 B² (h' + z) steps bring the potential from 2^h' down to 2^-z. -/
theorem wkRate {g : ℝ} {B h h' z : ℕ} (B0 : 0 < B) (g1 : g ≤ 1) (gB : 1 ≤ g * B) (hh : 16 * B ^ 2 * (h' + z) ≤ h) :
    (1 - g ^ 2 / 16) ^ h * (2 ^ h' : ℕ) ≤ 1 / 2 ^ z := by
  have b0 : (0 : ℝ) < B := by exact_mod_cast B0
  have q0 : 0 < 16 * B ^ 2 := by positivity
  have g0 : 0 ≤ g := by by_contra n; have := mul_neg_of_neg_of_pos (not_le.1 n) b0; linarith
  have r0 : 0 ≤ 1 - g ^ 2 / 16 := by nlinarith
  have r1 : 1 - g ^ 2 / 16 ≤ 1 := by have := sq_nonneg g; linarith
  -- Every 16 B² steps halve the potential.
  have a : 1 / ((16 * B ^ 2 : ℕ) : ℝ) ≤ g ^ 2 / 16 := by
    have : (1 : ℝ) ≤ (g * B) ^ 2 := one_le_pow₀ gB
    have e : g ^ 2 / 16 * (16 * (B : ℝ) ^ 2) = (g * B) ^ 2 := by ring
    push_cast
    rw [div_le_iff₀ (by positivity), e]; exact this
  have b : (1 - g ^ 2 / 16) ^ (16 * B ^ 2) ≤ 1 / 2 :=
    (pow_le_pow_left₀ r0 (by linarith) _).trans (one_sub_one_div_pow_le_half q0)
  have c : (1 - g ^ 2 / 16) ^ h ≤ (1 / 2) ^ (h' + z) :=
    (pow_le_pow_of_le_one r0 r1 hh).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg r0 _) b _)
  refine (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [one_div_pow, pow_add]; push_cast; field_simp

/-- Take steps whose length is the bias of the noise, and let D be the most likely word at the end. The potential bounds
the probability of any other word. -/
theorem walkSt : WalkExists := by
  refine ⟨16, by omega, fun a b h h' z ab hh => ?_⟩
  -- Fix a rule for the steps, and a sampler for the denominator that h steps reach.
  obtain ⟨top, de, mv⟩ := wkMove_ex (W := V h')
  have cd : Fintype.card (V h') = 2 ^ h' := by simp
  have : NeZero (2 ^ h' * (b + 1) ^ h) := ⟨by positivity⟩
  obtain ⟨dr, hd⟩ := exists_exact_sampler (W := V h') (2 ^ h' * (b + 1) ^ h)
  have b0 : (0 : ℝ) < (b + 1 : ℕ) := by positivity
  have w0 : (0 : ℝ) < (2 ^ h' : ℕ) := by positivity
  -- The bias g of the noise lies between 1/(b + 1) and 1, and has denominator b + 1.
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 2 * (a / (b + 1 : ℕ)) := ⟨_, rfl⟩
  have ab' : 2 * (a : ℝ) ≤ b := by exact_mod_cast ab
  have gB : g * (b + 1 : ℕ) = (b + 1 : ℕ) - 2 * a := by rw [hg]; field_simp
  have hn : g * (b + 1 : ℕ) = ((b + 1 - 2 * a : ℤ) : ℝ) := by rw [gB]; push_cast; rfl
  have gB1 : 1 ≤ g * (b + 1 : ℕ) := by rw [gB]; push_cast; linarith
  have g0 : 0 ≤ g := by by_contra n; have := mul_neg_of_neg_of_pos (not_le.1 n) b0; linarith
  have g1 : g ≤ 1 := by
    have : (0 : ℝ) ≤ a / (b + 1 : ℕ) := by positivity
    linarith
  -- The walk starts from the uniform distribution p.
  have o : wkIn (2 ^ h') fun _ : V h' => 1 / ((2 ^ h' : ℕ) : ℝ) := ⟨fun _ => by positivity,
    by rw [Finset.sum_const, card_univ, cd, nsmul_eq_mul, mul_one_div_cancel w0.ne'],
    fun _ => ⟨1, by rw [one_div_mul_cancel w0.ne']; simp⟩⟩
  generalize hp : (fun _ : V h' => 1 / ((2 ^ h' : ℕ) : ℝ)) = p at o
  -- The sampler is exact at every stage of the walk, and after a full step from any stage.
  have st (v : V h) (t : ℕ) (le : t ≤ h) : wkIn (2 ^ h' * (b + 1) ^ h) (wkSt de g p v t) := by
    have := (mv.st_in o g0 g1 _ hn v t).mul ((b + 1) ^ (h - t))
    rwa [mul_assoc, ← pow_add, Nat.add_sub_cancel' le] at this
  have bg (v : V h) (t : Fin h) (s : F2) (c : V h') : ((unif (Fin (2 ^ h' * (b + 1) ^ h))).pr fun θ =>
      dr (fun c => wkSt de g p v t c + wkSg s * 1 * de (wkSt de g p v t) c) θ = c) =
          wkSt de g p v t c + wkSg s * 1 * de (wkSt de g p v t) c := by
    have := mv.sstep (k := 1) (st v t t.2.le) zero_le_one le_rfl 1 (by simp) s
    rw [Nat.mul_one] at this
    exact hd _ this c
  refine ⟨Fin (2 ^ h' * (b + 1) ^ h), inferInstance, inferInstance, fun t v => dr (wkSt de g p v t),
    fun t v s => dr fun c => wkSt de g p v t c + wkSg s * 1 * de (wkSt de g p v t) c, fun v => top (wkSt de g p v h),
    fun v => Law.ext_pr fun c => ?_, fun t v v' e => ?_, fun t v => Law.ext_pr fun c => ?_,
    fun t v => Law.ext_pr fun c => ?_, ?_⟩
  -- Before the first step the word is uniform.
  · rw [pr_law, hd _ (st v 0 h.zero_le), pr_unif_eq, cd, ← hp]; rfl
  -- Step t sees only the first t bits.
  · simp only [walk_depends_on_prefix g p t e]
  -- A full step with a uniform sign averages to no step.
  · rw [pr_law, pr_law, hd _ (st v t t.2.le), pr_unif_prod]
    simp only [bg]
    rw [ex_unif_F2, wkSg0, wkSg1]; ring
  -- A full step with a noisy sign averages to a step of length g.
  · rw [pr_law, pr_law, hd _ (st v (t + 1) t.2), pr_unif_prod]
    simp only [bg]
    rw [wkNoise (by omega) fun x => wkSt de g p v t c + wkSg (v t + x) * 1 * de (wkSt de g p v t) c, wkSt_succ,
      wkSg_flip, add_zero]
    have : (a : ℝ) / (b + 1 : ℕ) = (1 - g) / 2 := by linarith
    rw [this]; ring
  -- The final potential bounds the probability of missing the most likely word.
  · rw [pr_unif_prod]
    refine le_trans (Law.ex_mono _ fun v => ?_)
      ((mv.pot o g0 g1 _ hn h le_rfl).trans (by rw [cd]; exact wkRate b.succ_pos g1 gB1 hh))
    exact ((Law.pr_not _ _).trans (congrArg (1 - ·) (hd _ (st v h le_rfl) _))).trans_le (st v h le_rfl).err

end NoisyParity
