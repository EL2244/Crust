import Mathlib

/-!
# Moments of a balanced sum of exchangeable values (Theorem 8.1, Step 4)

The values `f z b` depend on a random `z`, and any four of them are exchangeable. We bound the second and the fourth
moment of `∑ b, c b * f z b` for weights `c` with sum zero. Such a sum is unchanged if the value at a spare point `o` is
subtracted from every value. In the expansion of a power each factor gets its own spare point. A term in which some `b`
occurs only once then changes sign when `b` and `o` are exchanged, so its mean is zero. This replaces the paper's appeal
to Hoeffding.
-/

namespace GraphIsomorphism

open Equiv Finset

variable {V Z : Type} [DecidableEq V] [Fintype Z]

/-- The joint distribution of four values is unchanged when two points of `U` are exchanged. -/
def Exchangeable (f : Z → V → ℚ) (U : Finset V) : Prop :=
  ∀ b ∈ U, ∀ o ∈ U, ∀ (G : ℚ → ℚ → ℚ → ℚ → ℚ) (x₁ x₂ x₃ x₄ : V),
    ∑ z, G (f z (swap b o x₁)) (f z (swap b o x₂)) (f z (swap b o x₃)) (f z (swap b o x₄)) =
      ∑ z, G (f z x₁) (f z x₂) (f z x₃) (f z x₄)

variable {f : Z → V → ℚ} {U W : Finset V} {c : V → ℚ} {o₁ o₂ o₃ o₄ : V}

omit [DecidableEq V] in
theorem sum_mul_eq_sum_mul_sub (balanced : ∑ b ∈ W, c b = 0) (g : V → ℚ) (o : V) :
    ∑ b ∈ W, c b * g b = ∑ b ∈ W, c b * (g b - g o) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, balanced, zero_mul, sub_zero]

/-- The second moment is large if the values at two different points often differ. -/
theorem Exchangeable.second_moment (h : Exchangeable f U) (sub : W ⊆ U) (balanced : ∑ b ∈ W, c b = 0)
    (spare₁ : o₁ ∈ U \ W) (spare₂ : o₂ ∈ U \ W) (ne : o₁ ≠ o₂) {L : ℚ}
    (varies : ∀ b ∈ U, ∀ o ∈ U, b ≠ o → L ≤ ∑ z, (f z b - f z o) ^ 2) :
    L * ∑ b ∈ W, c b ^ 2 ≤ 2 * ∑ z, (∑ b ∈ W, c b * f z b) ^ 2 := by
  rw [mem_sdiff] at spare₁ spare₂
  have expand : ∑ z, (∑ b ∈ W, c b * f z b) ^ 2 =
      ∑ b ∈ W, ∑ b' ∈ W, c b * c b' * ∑ z, (f z b - f z o₁) * (f z b' - f z o₂) := by
    simp only [mul_sum, sum_comm (t := (univ : Finset Z))]
    refine sum_congr rfl fun z _ => ?_
    rw [sq, congrArg₂ (· * ·) (sum_mul_eq_sum_mul_sub balanced (f z) o₁) (sum_mul_eq_sum_mul_sub balanced (f z) o₂),
      sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [expand, mul_sum, mul_sum]
  refine sum_le_sum fun b hb => ?_
  have exchange := h b (sub hb) o₁ spare₁.1
  have fixed : swap b o₁ o₂ = o₂ := swap_apply_of_ne_of_ne (by grind) ne.symm
  rw [sum_eq_single_of_mem b hb fun b' hb' other => ?_]
  · have same := exchange (fun x y _ _ => (x - y) ^ 2) b o₂ b b
    simp only [swap_apply_left, fixed] at same
    have polarize : 2 * ∑ z, (f z b - f z o₁) * (f z b - f z o₂) =
        ∑ z, (f z b - f z o₁) ^ 2 + ∑ z, (f z b - f z o₂) ^ 2 - ∑ z, (f z o₁ - f z o₂) ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have : L ≤ 2 * ∑ z, (f z b - f z o₁) * (f z b - f z o₂) := by linarith [varies b (sub hb) o₁ spare₁.1 (by grind)]
    linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (c b))]
  · have sign := exchange (fun x y x' y' => (x - y) * (x' - y')) b o₁ b' o₂
    simp only [swap_apply_left, swap_apply_right, fixed, swap_apply_of_ne_of_ne other (show b' ≠ o₁ by grind),
      ← neg_sub (f _ b) (f _ o₁), neg_mul, sum_neg_distrib] at sign
    exact mul_eq_zero.2 (.inr (by linarith))

/-- A term of the fourth moment, for four pairs of a point and a spare point. -/
def mixed (f : Z → V → ℚ) (p q r s : V × V) : ℚ :=
  ∑ z, (f z p.1 - f z p.2) * (f z q.1 - f z q.2) * (f z r.1 - f z r.2) * (f z s.1 - f z s.2)

omit [DecidableEq V] in
theorem mixed_rotate (p q r s : V × V) : mixed f p q r s = mixed f q r s p := sum_congr rfl fun _ _ => by ring

/-- A term vanishes if one of its pairs shares no point with the others: exchanging that pair changes the sign. -/
theorem Exchangeable.mixed_eq_zero (h : Exchangeable f U) {p q r s : V × V} (h₁ : p.1 ∈ U) (h₂ : p.2 ∈ U)
    (apart : ∀ x ∈ [q.1, q.2, r.1, r.2, s.1, s.2], x ≠ p.1 ∧ x ≠ p.2) : mixed f p q r s = 0 := by
  let π : V × V → V × V := Prod.map (swap p.1 p.2) (swap p.1 p.2)
  have same : mixed f (π p) (π q) (π r) (π s) = mixed f p q r s := by
    simp only [mixed, π, Prod.map_fst, Prod.map_snd, mul_sub, sub_mul, sum_sub_distrib,
      h _ h₁ _ h₂ fun x₁ x₂ x₃ x₄ => x₁ * x₂ * x₃ * x₄]
  have fixed (x hx) : swap p.1 p.2 x = x := swap_apply_of_ne_of_ne (apart x hx).1 (apart x hx).2
  simp only [List.forall_mem_cons] at fixed
  simp only [mixed, π, Prod.map_fst, Prod.map_snd, swap_apply_left, swap_apply_right, fixed,
    ← neg_sub (f _ p.1) (f _ p.2), neg_mul, sum_neg_distrib] at same
  rw [mixed]
  linarith

omit [DecidableEq V] in
theorem mixed_le (bounded : ∀ z b, |f z b| ≤ 1) (p q r s : V × V) :
    mixed f p q r s ≤ 4 * ∑ z, (|f z p.1| + |f z p.2|) * (|f z q.1| + |f z q.2|) := by
  rw [mul_sum]
  refine sum_le_sum fun z _ => (le_abs_self _).trans ?_
  have two (x y) : |f z x - f z y| ≤ 2 := by linarith [abs_sub (f z x) (f z y), bounded z x, bounded z y]
  rw [abs_mul, abs_mul, abs_mul]
  calc _ ≤ (|f z p.1| + |f z p.2|) * (|f z q.1| + |f z q.2|) * 2 * 2 := by gcongr <;> first | apply two | apply abs_sub
    _ = _ := by ring

/-- Only the terms whose four points are equal in pairs remain. -/
theorem Exchangeable.mixed_eq_zero_of_unpaired (h : Exchangeable f U) (sub : W ⊆ U)
    (spare : ∀ o ∈ [o₁, o₂, o₃, o₄], o ∈ U \ W) (nodup : [o₁, o₂, o₃, o₄].Nodup) {b₁ b₂ b₃ b₄ : V}
    (h₁ : b₁ ∈ W) (h₂ : b₂ ∈ W) (h₃ : b₃ ∈ W) (h₄ : b₄ ∈ W)
    (unpaired : ¬(b₂ = b₁ ∧ b₄ = b₃ ∨ b₃ = b₁ ∧ b₄ = b₂ ∨ b₃ = b₂ ∧ b₄ = b₁)) :
    mixed f (b₁, o₁) (b₂, o₂) (b₃, o₃) (b₄, o₄) = 0 := by
  simp only [List.forall_mem_cons, mem_sdiff] at spare
  obtain ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩, ⟨u₃, w₃⟩, ⟨u₄, w₄⟩, -⟩ := spare
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nodup
  -- One of the four points differs from the other three. Rotate it to the front.
  have z₁ := h.mixed_eq_zero (p := (b₁, o₁)) (q := (b₂, o₂)) (r := (b₃, o₃)) (s := (b₄, o₄)) (sub h₁) u₁
  have z₂ := h.mixed_eq_zero (p := (b₂, o₂)) (q := (b₃, o₃)) (r := (b₄, o₄)) (s := (b₁, o₁)) (sub h₂) u₂
  have z₃ := h.mixed_eq_zero (p := (b₃, o₃)) (q := (b₄, o₄)) (r := (b₁, o₁)) (s := (b₂, o₂)) (sub h₃) u₃
  have z₄ := h.mixed_eq_zero (p := (b₄, o₄)) (q := (b₁, o₁)) (r := (b₂, o₂)) (s := (b₃, o₃)) (sub h₄) u₄
  rw [← mixed_rotate] at z₂
  rw [mixed_rotate, mixed_rotate] at z₃
  rw [mixed_rotate] at z₄
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true] at z₁ z₂ z₃ z₄
  clear * - z₁ z₂ z₃ z₄ unpaired nodup h₁ h₂ h₃ h₄ w₁ w₂ w₃ w₄
  grind (splits := 30)

omit [DecidableEq V] in
/-- The expansion of the fourth moment, with one spare point for each factor. -/
theorem fourth_moment_eq (balanced : ∑ b ∈ W, c b = 0) (o₁ o₂ o₃ o₄ : V) :
    ∑ z, (∑ b ∈ W, c b * f z b) ^ 4 = ∑ b₁ ∈ W, ∑ b₂ ∈ W, ∑ b₃ ∈ W, ∑ b₄ ∈ W,
      c b₁ * c b₂ * c b₃ * c b₄ * mixed f (b₁, o₁) (b₂, o₂) (b₃, o₃) (b₄, o₄) := by
  simp only [mixed, mul_sum, sum_comm (t := (univ : Finset Z))]
  refine sum_congr rfl fun z _ => ?_
  have power {S S₁ S₂ S₃ S₄ : ℚ} : S = S₁ → S = S₂ → S = S₃ → S = S₄ → S ^ 4 = S₁ * (S₂ * (S₃ * S₄)) := by
    rintro rfl rfl rfl rfl
    ring
  have shift := sum_mul_eq_sum_mul_sub balanced (f z)
  rw [power (shift o₁) (shift o₂) (shift o₃) (shift o₄), sum_mul_sum, sum_mul_sum, sum_mul_sum]
  simp only [mul_sum]
  iterate 4 refine sum_congr rfl fun _ _ => ?_
  ring

/-- The fourth moment is small if the values at two different points are rarely nonzero together. -/
theorem Exchangeable.fourth_moment (h : Exchangeable f U) (sub : W ⊆ U) (balanced : ∑ b ∈ W, c b = 0)
    (spare : ∀ o ∈ [o₁, o₂, o₃, o₄], o ∈ U \ W) (nodup : [o₁, o₂, o₃, o₄].Nodup) (bounded : ∀ z b, |f z b| ≤ 1)
    {A B : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (together : ∀ b ∈ U, ∀ b' ∈ U, ∑ z, |f z b| * |f z b'| ≤ B + if b = b' then A else 0) :
    ∑ z, (∑ b ∈ W, c b * f z b) ^ 4 ≤ 48 * B * (∑ b ∈ W, c b ^ 2) ^ 2 + 12 * A * ∑ b ∈ W, c b ^ 4 := by
  have unpaired {b₁ b₂ b₃ b₄} :=
    h.mixed_eq_zero_of_unpaired (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) sub spare nodup
  simp only [List.forall_mem_cons, mem_sdiff] at spare
  obtain ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩, ⟨u₃, w₃⟩, -⟩ := spare
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nodup
  -- A term in which `b` and `b'` occur twice each is at most `K b b'`.
  let K (b b' : V) : ℚ := c b ^ 2 * c b' ^ 2 * (16 * B + 4 * if b = b' then A else 0)
  have nonneg (b b') : 0 ≤ K b b' := by simp only [K]; split_ifs <;> positivity
  have paired {b b' o o'} (hb : b ∈ W) (hb' : b' ∈ W) (u : o ∈ U) (u' : o' ∈ U) (w : o ∉ W) (w' : o' ∉ W)
      (ne : o ≠ o') (r s) : c b ^ 2 * c b' ^ 2 * mixed f (b, o) (b', o') r s ≤ K b b' := by
    refine mul_le_mul_of_nonneg_left ((mixed_le bounded ..).trans ?_) (by positivity)
    have apart {x y} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) : ∑ z, |f z x| * |f z y| ≤ B := by
      simpa only [ite_eq_right ne, add_zero] using together x hx y hy
    simp only [mul_add, add_mul, sum_add_distrib]
    linarith [together b (sub hb) b' (sub hb'), apart (sub hb) u' (ne_of_mem_of_not_mem hb w'),
      apart u (sub hb') (ne_of_mem_of_not_mem hb' w).symm, apart u u' ne]
  -- There are three ways to pair four points.
  have term {b₁ b₂ b₃ b₄} (h₁ : b₁ ∈ W) (h₂ : b₂ ∈ W) (h₃ : b₃ ∈ W) (h₄ : b₄ ∈ W) :
      c b₁ * c b₂ * c b₃ * c b₄ * mixed f (b₁, o₁) (b₂, o₂) (b₃, o₃) (b₄, o₄) ≤
        (if b₂ = b₁ then if b₄ = b₃ then K b₁ b₃ else 0 else 0) +
        (if b₃ = b₁ then if b₄ = b₂ then K b₁ b₂ else 0 else 0) +
        (if b₃ = b₂ then if b₄ = b₁ then K b₁ b₂ else 0 else 0) := by
    have pos (p q : Prop) [Decidable p] [Decidable q] (b b') : 0 ≤ if p then if q then K b b' else 0 else 0 := by
      split_ifs <;> simp only [nonneg, le_rfl]
    have p₁ := pos (b₂ = b₁) (b₄ = b₃) b₁ b₃
    have p₂ := pos (b₃ = b₁) (b₄ = b₂) b₁ b₂
    have p₃ := pos (b₃ = b₂) (b₄ = b₁) b₁ b₂
    have first := paired h₁ h₂ u₁ u₂ w₁ w₂ nodup.1.1 (b₃, o₃) (b₄, o₄)
    have middle := paired h₂ h₃ u₂ u₃ w₂ w₃ nodup.2.1.1 (b₄, o₄) (b₁, o₁)
    rw [← mixed_rotate] at middle
    by_cases pairs : b₂ = b₁ ∧ b₄ = b₃ ∨ b₃ = b₁ ∧ b₄ = b₂ ∨ b₃ = b₂ ∧ b₄ = b₁
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pairs <;> simp only [ite_true] <;> linarith
    · rw [unpaired h₁ h₂ h₃ h₄ pairs]
      linarith
  calc _ = _ := fourth_moment_eq balanced o₁ o₂ o₃ o₄
    _ ≤ _ := sum_le_sum fun _ h₁ => sum_le_sum fun _ h₂ => sum_le_sum fun _ h₃ => sum_le_sum fun _ h₄ =>
        term h₁ h₂ h₃ h₄
    _ = 3 * ∑ b ∈ W, ∑ b' ∈ W, K b b' := by
        simp +contextual only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', ite_true]
        ring
    _ = _ := by
        simp +contextual only [K, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, ite_true, ← sum_mul,
          ← mul_sum, ← pow_add]
        ring

end GraphIsomorphism
