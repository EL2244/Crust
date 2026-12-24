import RamLinearTime.Certificate

/-!
# Section 5 with the paper's constants

The main proof bundles records into packets and balances the labels exactly. Here are the scale, the inequalities (5.3), Lemma 5.4 and
the count of Lemma 6.2 as the paper prints them, with one set of XORs at each node and independent uniform labels.
-/

noncomputable section

namespace RamLinearTime.Certificate.Printed

open Finset BigOperators

/-! ## The scale -/

/-- The numbers of intervals: `a₀ = g`, and three exponentials from one round to the next. -/
def intervals (g : ℕ) : ℕ → ℕ
  | 0 => g
  | h + 1 => 2 ^ 2 ^ 2 ^ intervals g h

theorem intervals_le {g e : ℕ} (le : g ≤ tower e) (h : ℕ) : intervals g h ≤ tower (e + 3 * h) := by
  induction h with
  | zero => exact le
  | succ h ih =>
    rw [show e + 3 * (h + 1) = e + 3 * h + 1 + 1 + 1 by ring, tower_succ, tower_succ, tower_succ]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ih))

/-- **Section 5.1.** If `g` is the largest power of two up to `(log* t) / 4`, then `g ≥ 8`, `g > (log* t) / 8` and `a_g < log t`. -/
theorem scale {t : ℕ} (large : 32 ≤ logStar t) :
    let g := 2 ^ (logStar t / 4).log2
    8 ≤ g ∧ 4 * g ≤ logStar t ∧ logStar t < 8 * g ∧ 2 ^ intervals g g < t := by
  intro g
  have below : g ≤ logStar t / 4 := Nat.log2_self_le (by omega)
  have above : logStar t / 4 < 2 ^ ((logStar t / 4).log2 + 1) := Nat.lt_log2_self
  have three : 3 ≤ (logStar t / 4).log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have eight : 8 ≤ g := Nat.pow_le_pow_right two_pos three
  rw [pow_succ] at above
  refine ⟨eight, by omega, by omega, ?_⟩
  have small : g ≤ tower (g - 2) := by
    obtain ⟨e, he⟩ : ∃ e, g = e + 3 := ⟨g - 3, by omega⟩
    have := lt_tower e
    have two : 2 * tower e ≤ 2 ^ tower e := by
      obtain ⟨u, hu⟩ : ∃ u, tower e = u + 1 := ⟨tower e - 1, by omega⟩
      have := u.lt_two_pow_self
      rw [hu, pow_succ]; omega
    rw [show g - 2 = e + 1 by omega, tower_succ]
    omega
  calc 2 ^ intervals g g ≤ tower (g - 2 + 3 * g + 1) := tower_succ _ ▸ Nat.pow_le_pow_right two_pos (intervals_le small g)
    _ < t := lt_logStar_iff.1 (by omega)

/-! ## The inequalities (5.3) -/

theorem four_sq_le_two_pow {a : ℕ} (large : 8 ≤ a) : 4 * a ^ 2 ≤ 2 ^ a := by
  induction a, large using Nat.le_induction with
  | base => norm_num
  | succ a large ih => rw [pow_succ 2]; nlinarith

/-- **(5.3), first part:** `g k ^ a ≤ 2 ^ (k / 2)` at `k = 2 a²`. -/
theorem tree_le {g a : ℕ} (large : 8 ≤ a) (le : g ≤ a) : g * (2 * a ^ 2) ^ a ≤ 2 ^ a ^ 2 := by
  have := four_sq_le_two_pow large
  calc g * (2 * a ^ 2) ^ a ≤ 2 ^ a * (2 * a ^ 2) ^ a := Nat.mul_le_mul_right _ (le.trans Nat.lt_two_pow_self.le)
    _ ≤ (2 ^ a) ^ a := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [sq, pow_mul]

/-- **(5.3), second part:** `2 ^ (2 k) ≤ Q ≤ A ^ (1 / 4)` for the alphabet of each level. -/
theorem alphabet_le {a j : ℕ} (large : 8 ≤ a) (lt : j < a) :
    let k := 2 * a ^ 2
    2 ^ (2 * k) ≤ 2 ^ (2 * k * k ^ j) ∧ (2 ^ (2 * k * k ^ j)) ^ 4 ≤ 2 ^ 2 ^ 2 ^ a := by
  intro k
  have pos : 0 < k := by positivity
  refine ⟨Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  calc _ = 8 * k ^ (j + 1) := by ring
    _ ≤ 8 * k ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos lt)
    _ ≤ 2 ^ a ^ 2 := tree_le large large
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by have := four_sq_le_two_pow large; omega)

/-! ## Means over uniform labels -/

section Means

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]

omit [DecidableEq Γ] in
theorem expect_split (i : ι) (F : Γ → ({j // j ≠ i} → Γ) → ℝ) :
    𝔼 h : ι → Γ, F (h i) (fun j => h j) = 𝔼 y, 𝔼 rest, F y rest := by
  rw [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (Equiv.funSplitAt i Γ) _ _ fun _ => rfl

omit [DecidableEq Γ] in
/-- One coordinate of a uniform string is uniform. -/
theorem expect_coordinate (i : ι) (f : Γ → ℝ) : 𝔼 h : ι → Γ, f (h i) = 𝔼 y, f y := by
  rw [expect_split i fun y _ => f y]
  simp

/-- 1 if `p` has the label `r`, and otherwise 0. -/
def has (label : ι → Γ) (r : Γ) (p : ι) : ℝ := if label p = r then 1 else 0

theorem expect_has (r : Γ) (p : ι) : 𝔼 label : ι → Γ, has label r p = (Fintype.card Γ : ℝ)⁻¹ := by
  unfold has
  rw [expect_coordinate p fun y => if y = r then 1 else 0]
  simp [expect, NNRat.smul_def]

theorem expect_has_mul (r : Γ) (p p' : ι) : 𝔼 label : ι → Γ, has label r p * has label r p' =
    if p = p' then (Fintype.card Γ : ℝ)⁻¹ else (Fintype.card Γ : ℝ)⁻¹ ^ 2 := by
  split_ifs with eq
  · subst eq
    rw [← expect_has r p]
    exact expect_congr rfl fun _ _ => by unfold has; split_ifs <;> simp
  · have := expect_split (Γ := Γ) p fun y rest => (if y = r then 1 else 0) * has rest r ⟨p', Ne.symm eq⟩
    refine Eq.trans this ?_
    simp only [← mul_expect, expect_has, ← expect_mul]
    simp [expect, NNRat.smul_def, sq]

/-- **The reader labels.** The size of a class has mean `A / Q` and variance at most `A / Q`. -/
theorem expect_class [Nonempty ι] (s : Γ) :
    𝔼 label : ι → Γ, ((∑ p, has label s p) * Fintype.card Γ / Fintype.card ι - 1) ^ 2 ≤ (Fintype.card Γ : ℝ) / Fintype.card ι := by
  have hQ : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hA : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have first : 𝔼 label : ι → Γ, ∑ p, has label s p = Fintype.card ι * (Fintype.card Γ : ℝ)⁻¹ := by
    simp [expect_sum_comm, expect_has]
  have second : 𝔼 label : ι → Γ, (∑ p, has label s p) ^ 2 ≤
      Fintype.card ι * ((Fintype.card Γ : ℝ)⁻¹ + Fintype.card ι * (Fintype.card Γ : ℝ)⁻¹ ^ 2) := by
    simp only [sq, sum_mul_sum, expect_sum_comm, expect_has_mul]
    calc _ ≤ ∑ p : ι, ∑ p' : ι, ((if p = p' then (Fintype.card Γ : ℝ)⁻¹ else 0) + (Fintype.card Γ : ℝ)⁻¹ * (Fintype.card Γ : ℝ)⁻¹) :=
          sum_le_sum fun p _ => sum_le_sum fun p' _ => by split_ifs <;> simp [mul_self_nonneg]
      _ = _ := by simp [sum_add_distrib]; ring
  have expand (c : ℝ) : (c * Fintype.card Γ / Fintype.card ι - 1) ^ 2 =
      (Fintype.card Γ / Fintype.card ι : ℝ) ^ 2 * c ^ 2 + (-2 * (Fintype.card Γ / Fintype.card ι : ℝ)) * c + 1 := by ring
  simp only [expand, expect_add_distrib, ← mul_expect, first, expect_const univ_nonempty]
  refine (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left second (sq_nonneg _)) _) _).trans_eq ?_
  field_simp
  ring

variable {M : ι → ι → ℝ} {B : ℝ}

/-- The length of the message `r → s`, if `p` sends `M p q` records to `q`. -/
def weight (M : ι → ι → ℝ) (wr rd : ι → Γ) (μ : Γ × Γ) : ℝ := ∑ x : ι × ι, M x.1 x.2 * (has wr μ.1 x.1 * has rd μ.2 x.2)

/-- **One message.** Its length has mean `E / Q²` and variance at most `2 B E / Q²`. -/
theorem expect_weight (nonneg : ∀ p q, 0 ≤ M p q) (sends : ∀ p, ∑ q, M p q ≤ B) (receives : ∀ q, ∑ p, M p q ≤ B) (μ : Γ × Γ) :
    𝔼 rd : ι → Γ, 𝔼 wr : ι → Γ, (weight M wr rd μ - (∑ x : ι × ι, M x.1 x.2) * (Fintype.card Γ : ℝ)⁻¹ ^ 2) ^ 2 ≤
      2 * B * (∑ x : ι × ι, M x.1 x.2) * (Fintype.card Γ : ℝ)⁻¹ ^ 2 := by
  have hu : 0 ≤ (Fintype.card Γ : ℝ)⁻¹ := by positivity
  have one : (Fintype.card Γ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 Fintype.card_pos)
  have first : 𝔼 rd : ι → Γ, 𝔼 wr : ι → Γ, weight M wr rd μ = (∑ x : ι × ι, M x.1 x.2) * (Fintype.card Γ : ℝ)⁻¹ ^ 2 := by
    simp only [weight, expect_sum_comm, ← mul_expect, ← expect_mul, expect_has, sum_mul, sq]
  have regroup (wr rd : ι → Γ) (x y : ι × ι) :
      M x.1 x.2 * (has wr μ.1 x.1 * has rd μ.2 x.2) * (M y.1 y.2 * (has wr μ.1 y.1 * has rd μ.2 y.2)) =
        M x.1 x.2 * M y.1 y.2 * ((has wr μ.1 x.1 * has wr μ.1 y.1) * (has rd μ.2 x.2 * has rd μ.2 y.2)) := by ring
  have second : 𝔼 rd : ι → Γ, 𝔼 wr : ι → Γ, weight M wr rd μ ^ 2 ≤
      ((∑ x : ι × ι, M x.1 x.2) * (Fintype.card Γ : ℝ)⁻¹ ^ 2) ^ 2 + 2 * B * (∑ x : ι × ι, M x.1 x.2) * (Fintype.card Γ : ℝ)⁻¹ ^ 2 := by
    simp only [weight, sq (∑ x : ι × ι, _), sum_mul_sum, regroup, expect_sum_comm, ← mul_expect, ← expect_mul, expect_has_mul]
    generalize (Fintype.card Γ : ℝ)⁻¹ = u at hu one
    have row (x : ι × ι) : ∑ y : ι × ι, M y.1 y.2 * ((if x.1 = y.1 then u else u ^ 2) * if x.2 = y.2 then u else u ^ 2) ≤
        (∑ y : ι × ι, M y.1 y.2) * u ^ 4 + 2 * B * u ^ 2 :=
      calc _ ≤ ∑ y : ι × ι, (M y.1 y.2 * u ^ 4 + ((if x.1 = y.1 then M y.1 y.2 else 0) + if x.2 = y.2 then M y.1 y.2 else 0) * u ^ 2) := by
            refine sum_le_sum fun y _ => ?_
            have m := nonneg y.1 y.2
            have two := mul_nonneg m (pow_nonneg hu 2)
            have four := mul_nonneg m (pow_nonneg hu 4)
            have three := mul_le_mul_of_nonneg_left one two
            split_ifs <;> nlinarith
        _ ≤ _ := by
            rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_add_distrib]
            have a : ∑ y : ι × ι, (if x.1 = y.1 then M y.1 y.2 else 0) ≤ B := by
              rw [Fintype.sum_prod_type, sum_comm]; simpa using sends x.1
            have b : ∑ y : ι × ι, (if x.2 = y.2 then M y.1 y.2 else 0) ≤ B := by
              rw [Fintype.sum_prod_type]; simpa using receives x.2
            exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu 2)) _
    calc _ ≤ ∑ x : ι × ι, M x.1 x.2 * ((∑ y : ι × ι, M y.1 y.2) * u ^ 4 + 2 * B * u ^ 2) := by
          refine sum_le_sum fun x _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (row x) (nonneg ..))
          simp only [mul_sum, mul_assoc]
      _ = _ := by rw [← sum_mul]; ring
  generalize (∑ x : ι × ι, M x.1 x.2) * (Fintype.card Γ : ℝ)⁻¹ ^ 2 = m at first second ⊢
  have expand (c : ℝ) : (c - m) ^ 2 = c ^ 2 + (-2 * m) * c + m ^ 2 := by ring
  simp only [expand, expect_add_distrib, ← mul_expect, first, expect_const univ_nonempty]
  linarith

end Means

/-! ## One node -/

section Node

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {k A B : ℕ} (N : Fin A → Fin A → ℕ) (phase : Fin A → ℕ)

/-- The length of the message `r → s` at a node that serves the phases `0, …, j`. This is (5.5). -/
def len {Λ : Type} [DecidableEq Λ] (j : ℕ) (wr rd : Fin A → Λ) (μ : Λ × Λ) : ℕ :=
  ∑ x : Fin A × Fin A with phase x.1 < phase x.2 ∧ phase x.2 ≤ j ∧ wr x.1 = μ.1 ∧ rd x.2 = μ.2, N x.1 x.2

/-- The total length of the coded messages of a node. Each is as long as the longest message of its orbit. -/
def coded (j : ℕ) (wr rd : Fin A → Fin k → Γ) : ℕ := ∑ Ω ∈ orbits Γ k, Ω.sup (len N phase j wr rd)

theorem sum_orbits_le_real {F : Message Γ k → ℝ} (nonneg : ∀ μ, 0 ≤ F μ) : ∑ Ω ∈ orbits Γ k, ∑ μ ∈ Ω, F μ ≤ ∑ μ, F μ := by
  refine (sum_biUnion (t := id) fun Ω h Ω' h' ne => ?_).ge.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => nonneg _)
  obtain ⟨μ, -, rfl⟩ := mem_image.1 (mem_coe.1 h)
  obtain ⟨μ', -, rfl⟩ := mem_image.1 (mem_coe.1 h')
  exact disjoint_left.2 fun ν mem mem' => ne ((Message.orbit_eq mem).symm.trans (Message.orbit_eq mem'))

/-- The longest message of an orbit exceeds `m` by at most the sum of the deviations, and `|z| ≤ (z² / δ + δ) / 2`. -/
theorem sum_sup_le (F : Message Γ k → ℕ) (m : ℝ) {δ : ℝ} (pos : 0 < δ) :
    (∑ Ω ∈ orbits Γ k, Ω.sup F : ℕ) ≤ #(orbits Γ k) * m + ∑ μ, ((F μ - m) ^ 2 / δ + δ) / 2 := by
  refine le_trans ?_ (add_le_add_right (sum_orbits_le_real fun μ => by positivity) _)
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun Ω hΩ => ?_
  obtain ⟨μ, mem, longest⟩ := Ω.exists_mem_eq_sup (card_pos.1 (card_of_mem_orbits hΩ ▸ Nat.two_pow_pos k)) F
  have term := single_le_sum (f := fun μ => ((F μ - m) ^ 2 / δ + δ) / 2) (fun _ _ => by positivity) mem
  have : (F μ : ℝ) - m ≤ ((F μ - m) ^ 2 / δ + δ) / 2 := by
    rw [div_add' _ _ _ pos.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (F μ - m - δ)]
  rw [longest]
  linarith

variable {N phase}

/-- **The coded messages** of a node have mean length at most `2 t / 2 ^ k`. -/
theorem expect_coded [Nonempty Γ] (sends : ∀ p, ∑ q, N p q ≤ B) (receives : ∀ q, ∑ p, N p q ≤ B) (pos : 0 < A * B)
    (many : 2 * 4 ^ k * Fintype.card (Fin k → Γ) ^ 2 ≤ A) (j : ℕ) :
    𝔼 rd : Fin A → Fin k → Γ, 𝔼 wr : Fin A → Fin k → Γ, (coded N phase j wr rd : ℝ) ≤ 2 * (A * B) / 2 ^ k := by
  let M (p q : Fin A) : ℝ := if phase p < phase q ∧ phase q ≤ j then N p q else 0
  have below (p q) : M p q ≤ N p q := by dsimp only [M]; split_ifs <;> simp
  have nonneg (p q) : 0 ≤ M p q := by dsimp only [M]; split_ifs <;> simp
  have sends' (p) : ∑ q, M p q ≤ B := (sum_le_sum fun q _ => below p q).trans (by exact_mod_cast sends p)
  have receives' (q) : ∑ p, M p q ≤ B := (sum_le_sum fun p _ => below p q).trans (by exact_mod_cast receives q)
  have same (wr rd : Fin A → Fin k → Γ) (μ) : (len N phase j wr rd μ : ℝ) = weight M wr rd μ := by
    rw [len, weight, sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [M, has]
    split_ifs <;> simp_all
  have variance := expect_weight (Γ := Fin k → Γ) nonneg sends' receives'
  have total : ∑ x : Fin A × Fin A, M x.1 x.2 ≤ A * B := by
    rw [Fintype.sum_prod_type]
    simpa using sum_le_sum (s := univ) fun p _ => sends' p
  have total₀ : 0 ≤ ∑ x : Fin A × Fin A, M x.1 x.2 := sum_nonneg fun _ _ => nonneg ..
  have few : (#(orbits Γ k) : ℝ) * 2 ^ k ≤ Fintype.card (Fin k → Γ) ^ 2 := by exact_mod_cast card_orbits_le
  have many' : (2 * (2 ^ k) ^ 2 * Fintype.card (Fin k → Γ) ^ 2 : ℝ) ≤ A := by
    rw [← pow_mul, mul_comm k, pow_mul]; norm_num only; exact_mod_cast many
  have pos' : (0 : ℝ) < A * B := by exact_mod_cast pos
  have hQ : (0 : ℝ) < Fintype.card (Fin k → Γ) := Nat.cast_pos.2 Fintype.card_pos
  have messages : (Fintype.card (Message Γ k) : ℝ) = Fintype.card (Fin k → Γ) ^ 2 := by rw [Fintype.card_prod, Nat.cast_mul, sq]
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  generalize ∑ x : Fin A × Fin A, M x.1 x.2 = E at variance total total₀
  generalize (Fintype.card (Fin k → Γ) : ℝ) = Q at variance few many' hQ messages
  generalize (2 : ℝ) ^ k = P at *
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = A * B / (P * Q ^ 2) := ⟨_, rfl⟩
  have δpos : 0 < δ := by rw [hδ]; positivity
  have small : 2 * B * E * Q⁻¹ ^ 2 ≤ δ ^ 2 :=
    calc _ ≤ 2 * B * (A * B) * Q⁻¹ ^ 2 := by gcongr
      _ = (2 * P ^ 2 * Q ^ 2) * (B * (A * B) / (P * Q ^ 2) ^ 2) := by field_simp
      _ ≤ A * (B * (A * B) / (P * Q ^ 2) ^ 2) := by gcongr
      _ = _ := by rw [hδ]; field_simp
  refine (expect_le_expect fun rd _ => expect_le_expect fun wr _ => sum_sup_le (len N phase j wr rd) (E * Q⁻¹ ^ 2) δpos).trans ?_
  simp only [same, div_eq_mul_inv _ δ, div_eq_mul_inv _ (2 : ℝ), expect_add_distrib, expect_const univ_nonempty, expect_sum_comm,
    ← expect_mul]
  have deviations : ∑ μ : Message Γ k, ((𝔼 rd : Fin A → Fin k → Γ, 𝔼 wr, (weight M wr rd μ - E * Q⁻¹ ^ 2) ^ 2) * δ⁻¹ + δ) * 2⁻¹ ≤
      Q ^ 2 * δ := by
    refine (sum_le_card_nsmul _ _ δ fun μ _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul, messages])
    have : _ * δ⁻¹ ≤ δ := (mul_le_mul_of_nonneg_right ((variance μ).trans small) (inv_nonneg.2 δpos.le)).trans_eq (by field_simp)
    linarith
  have means : (#(orbits Γ k) : ℝ) * (E * Q⁻¹ ^ 2) ≤ A * B / P :=
    calc _ = #(orbits Γ k) * P * (E * Q⁻¹ ^ 2 / P) := by field_simp
      _ ≤ Q ^ 2 * (A * B * Q⁻¹ ^ 2 / P) := by gcongr
      _ = _ := by field_simp
  refine (add_le_add means deviations).trans_eq ?_
  rw [hδ]
  field_simp
  ring

end Node

/-! ## The tree -/

/-- The alphabet at the height `j = a - ℓ` above the leaves. -/
def Alphabet (k : ℕ) : ℕ → Type
  | 0 => Fin (2 * k) → Bool
  | j + 1 => Fin k → Alphabet k j

instance Alphabet.fintype (k : ℕ) : ∀ j, Fintype (Alphabet k j)
  | 0 => inferInstanceAs (Fintype (Fin (2 * k) → Bool))
  | j + 1 => @Pi.instFintype (Fin k) (fun _ => Alphabet k j) _ _ fun _ => Alphabet.fintype k j

instance Alphabet.decidableEq (k j : ℕ) : DecidableEq (Alphabet k j) := Classical.decEq _

instance Alphabet.nonempty (k : ℕ) : ∀ j, Nonempty (Alphabet k j)
  | 0 => ⟨fun _ => true⟩
  | j + 1 => (Alphabet.nonempty k j).elim fun c => ⟨fun _ => c⟩

theorem card_alphabet (k : ℕ) : ∀ j, Fintype.card (Alphabet k j) = 2 ^ (2 * k * k ^ j)
  | 0 => (Fintype.card_fun (α := Fin (2 * k)) (β := Bool)).trans (by simp)
  | j + 1 => (Fintype.card_fun (α := Fin k) (β := Alphabet k j)).trans (by
      rw [card_alphabet k j, Fintype.card_fin, ← pow_mul, pow_succ, mul_assoc _ _ k])

/-- The writer labels of a tree of height `j`. With the reader labels at its root they make a labelling (Definition 5.3): the `i`th
coordinates of the writer labels of a node are the reader labels of its `i`th child. -/
def Writers (k A : ℕ) : ℕ → Type
  | 0 => Unit
  | j + 1 => (Fin A → Fin k → Alphabet k j) × (Fin k → Writers k A j)

variable {k A B g : ℕ} (N : Fin A → Fin A → ℕ) (phase : Fin A → ℕ)

/-- The left side of (5.7): the total length of the coded messages. -/
def total : ∀ j, (Fin A → Alphabet k j) → Writers k A j → ℕ
  | 0, _, _ => 0
  | j + 1, rd, (wr, below) => coded N phase (j + 1) wr rd + ∑ i, total j (wr · i) (below i)

/-- (5.8) at one node: no reader label is on more than `2 A / Q` blocks. -/
def Rare {Λ : Type} [Fintype Λ] [DecidableEq Λ] (rd : Fin A → Λ) : Prop := ∀ s, #{q | rd q = s} * Fintype.card Λ ≤ 2 * A

/-- (5.8) at every node. -/
def AllRare : ∀ j, (Fin A → Alphabet k j) → Writers k A j → Prop
  | 0, rd, _ => Rare rd
  | j + 1, rd, (wr, below) => Rare rd ∧ ∀ i, AllRare j (wr · i) (below i)

/-- The number of nodes. -/
def nodes (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 1 + k * nodes k j

theorem nodes_lt (two : 2 ≤ k) : ∀ j, nodes k j < k ^ (j + 1)
  | 0 => by rw [nodes, Nat.zero_add, pow_one]; omega
  | j + 1 => by
    have := Nat.mul_le_mul_left k (nodes_lt two j)
    rw [nodes, pow_succ' k (j + 1)]
    rw [Nat.mul_succ] at this
    omega

/-- How far the classes of the reader labels are from their mean size. -/
def spread {Λ : Type} [Fintype Λ] [DecidableEq Λ] (rd : Fin A → Λ) : ℝ :=
  ∑ s, ((∑ p, has rd s p) * Fintype.card Λ / Fintype.card (Fin A) - 1) ^ 2

theorem spread_nonneg {Λ : Type} [Fintype Λ] [DecidableEq Λ] (rd : Fin A → Λ) : 0 ≤ spread rd := sum_nonneg fun _ _ => sq_nonneg _

theorem rare_of_spread {Λ : Type} [Fintype Λ] [DecidableEq Λ] {rd : Fin A → Λ} (pos : 0 < A) (h : spread rd ≤ 1) : Rare rd := fun s => by
  have term := (single_le_sum (f := fun s => ((∑ p, has rd s p) * Fintype.card Λ / Fintype.card (Fin A) - 1 : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ s)).trans h
  have size : ∑ p, has rd s p = #{q | rd q = s} := by simp [has]
  rw [size, Fintype.card_fin] at term
  have : (#{q | rd q = s} * Fintype.card Λ / A : ℝ) ≤ 2 := by nlinarith
  rw [div_le_iff₀ (Nat.cast_pos.2 pos)] at this
  exact_mod_cast this

theorem expect_spread {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (pos : 0 < A) :
    𝔼 rd : Fin A → Λ, spread rd ≤ (Fintype.card Λ : ℝ) ^ 2 / A := by
  have : Nonempty (Fin A) := ⟨⟨0, pos⟩⟩
  simp only [spread, expect_sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun s _ => expect_class s).trans_eq ?_
  rw [card_univ, nsmul_eq_mul, Fintype.card_fin]
  ring

/-- The spread of all the nodes. -/
def allSpread : ∀ j, (Fin A → Alphabet k j) → Writers k A j → ℝ
  | 0, rd, _ => spread rd
  | j + 1, rd, (wr, below) => spread rd + ∑ i, allSpread j (wr · i) (below i)

theorem allSpread_nonneg : ∀ j (rd : Fin A → Alphabet k j) (L : Writers k A j), 0 ≤ allSpread j rd L
  | 0, rd, _ => spread_nonneg rd
  | j + 1, rd, (_, _) => add_nonneg (spread_nonneg rd) (sum_nonneg fun _ _ => allSpread_nonneg j _ _)

theorem allRare_of_allSpread (pos : 0 < A) : ∀ j (rd : Fin A → Alphabet k j) (L : Writers k A j), allSpread j rd L ≤ 1 → AllRare j rd L
  | 0, _, _, h => rare_of_spread pos h
  | j + 1, rd, (wr, below), h => by
    have own := spread_nonneg rd
    have rest (i) := single_le_sum (f := fun i => allSpread j (wr · i) (below i)) (fun _ _ => allSpread_nonneg ..) (mem_univ i)
    have all : 0 ≤ ∑ i, allSpread j (wr · i) (below i) := sum_nonneg fun _ _ => allSpread_nonneg ..
    rw [allSpread] at h
    exact ⟨rare_of_spread pos (by linarith), fun i => allRare_of_allSpread pos j _ _ (by linarith [rest i])⟩

variable {N phase}

/-- For uniform reader labels at the root and suitable writer labels, a node adds at most `c` to the mean of the two costs. -/
theorem exists_writers (sends : ∀ p, ∑ q, N p q ≤ B) (receives : ∀ q, ∑ p, N p q ≤ B) (pos : 0 < A * B) {x c : ℝ} (hx : 0 ≤ x) (j : ℕ)
    (many : ∀ i ≤ j, 2 * 4 ^ k * Fintype.card (Alphabet k i) ^ 2 ≤ A)
    (node : ∀ i ≤ j, x * (2 * (A * B) / 2 ^ k) + (Fintype.card (Alphabet k i) : ℝ) ^ 2 / A ≤ c) :
    ∃ L : (Fin A → Alphabet k j) → Writers k A j,
      𝔼 rd, (x * total N phase j rd (L rd) + allSpread j rd (L rd)) ≤ nodes k j * c := by
  have hA : 0 < A := Nat.pos_of_mul_pos_right pos
  induction j with
  | zero =>
    refine ⟨fun _ => (), ?_⟩
    have : 0 ≤ x * (2 * (A * B) / 2 ^ k) := by positivity
    simp only [total, allSpread, nodes, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, one_mul]
    linarith [expect_spread (Λ := Alphabet k 0) hA, node 0 le_rfl]
  | succ j ih =>
    obtain ⟨L, mean⟩ := ih (fun i le => many i (by omega)) fun i le => node i (by omega)
    let cost (rd wr : Fin A → Fin k → Alphabet k j) : ℝ :=
      x * total N phase (j + 1) rd (wr, fun i => L (wr · i)) + allSpread (j + 1) rd (wr, fun i => L (wr · i))
    choose best _ good using fun rd => exists_le_of_expect_le (s := univ) (f := cost rd) univ_nonempty le_rfl
    refine ⟨fun rd => (best rd, fun i => L (best rd · i)), (expect_le_expect fun rd _ => good rd).trans ?_⟩
    have split (rd wr : Fin A → Fin k → Alphabet k j) : cost rd wr = x * coded N phase (j + 1) wr rd + spread (Λ := Alphabet k (j + 1)) rd +
        ∑ i, (x * total N phase j (wr · i) (L (wr · i)) + allSpread j (wr · i) (L (wr · i))) := by
      simp only [cost, total, allSpread, Nat.cast_add, Nat.cast_sum, sum_add_distrib, ← mul_sum]
      ring
    have child (i : Fin k) : 𝔼 wr : Fin A → Fin k → Alphabet k j,
        (x * total N phase j (wr · i) (L (wr · i)) + allSpread j (wr · i) (L (wr · i))) ≤ nodes k j * c := by
      refine le_of_eq_of_le ?_ mean
      rw [← expect_coordinate i fun rd => x * total N phase j rd (L rd) + allSpread j rd (L rd)]
      exact Fintype.expect_equiv (Equiv.piComm _) _ _ fun _ => rfl
    have own := mul_le_mul_of_nonneg_left (expect_coded (Γ := Alphabet k j) (phase := phase) sends receives pos (many _ le_rfl) (j + 1)) hx
    have children := sum_le_card_nsmul univ _ _ fun i _ => child i
    have classes := expect_spread (Λ := Alphabet k (j + 1)) hA
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at children
    change 𝔼 rd : Fin A → Fin k → Alphabet k j, 𝔼 wr, cost rd wr ≤ _
    have distribute {α : Type} [Fintype α] [Nonempty α] (f : α → α → ℝ) (e : α → ℝ) (F : Fin k → α → ℝ) :
        𝔼 rd, 𝔼 wr, (x * f rd wr + e rd + ∑ i, F i wr) = x * (𝔼 rd, 𝔼 wr, f rd wr) + 𝔼 rd, e rd + ∑ i, 𝔼 wr, F i wr := by
      simp only [expect_add_distrib, expect_sum_comm, expect_const univ_nonempty, ← mul_expect]
    simp only [split]
    rw [nodes, Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_mul, one_mul, mul_assoc]
    exact (distribute ..).trans_le (add_le_add ((add_le_add own classes).trans (node _ le_rfl)) children)

/-- **Lemma 5.4.** There are `a` phases, `A = 2 ^ 2 ^ 2 ^ a` blocks of `B` steps, and `t = A B`. Block `p` sends `N p q` records to
block `q`, subject to (5.1). Then some labelling of the tree with `a` levels satisfies (5.7) and (5.8). -/
theorem exists_labelling {a : ℕ} (large : 8 ≤ g) (le : g ≤ a) (blocks : A = 2 ^ 2 ^ 2 ^ a) (pos : 0 < B)
    (sends : ∀ p, ∑ q, N p q ≤ B) (receives : ∀ q, ∑ p, N p q ≤ B) :
    ∃ (rd : Fin A → Alphabet (2 * a ^ 2) (a - 1)) (L : Writers (2 * a ^ 2) A (a - 1)),
      g * total N phase (a - 1) rd L ≤ 2 * (A * B) ∧ AllRare (a - 1) rd L := by
  have eight : 8 ≤ a := large.trans le
  have hA : 0 < A := blocks ▸ Nat.two_pow_pos _
  have square : 64 ≤ a ^ 2 := Nat.pow_le_pow_left eight 2
  have tree := tree_le eight le
  have sizes (i) (hi : i ≤ a - 1) : (2 ^ a ^ 2) ^ 4 ≤ Fintype.card (Alphabet (2 * a ^ 2) i) ∧
      Fintype.card (Alphabet (2 * a ^ 2) i) ^ 4 ≤ A := by
    rw [card_alphabet, blocks, ← pow_mul, show a ^ 2 * 4 = 2 * (2 * a ^ 2) by ring]
    exact alphabet_le eight (by omega)
  have count := nodes_lt (k := 2 * a ^ 2) (by omega) (a - 1)
  rw [Nat.sub_add_cancel (by omega)] at count
  have power : (2 : ℝ) ^ (2 * a ^ 2) = (2 ^ a ^ 2 : ℕ) ^ 2 := by rw [pow_mul']; norm_cast
  have four : 4 ^ (2 * a ^ 2) = (2 ^ a ^ 2) ^ 4 := by rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
  have three : 3 ≤ 2 ^ a ^ 2 := le_trans (by omega) Nat.lt_two_pow_self.le
  generalize 2 ^ a ^ 2 = H at tree sizes power four three
  have hH : (3 : ℝ) ≤ H := by exact_mod_cast three
  have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (by omega)
  have hA' : (0 : ℝ) < A := Nat.cast_pos.2 hA
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 pos
  have fourth : H ^ 2 ≤ H ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have many (i) (hi : i ≤ a - 1) : 2 * 4 ^ (2 * a ^ 2) * Fintype.card (Alphabet (2 * a ^ 2) i) ^ 2 ≤ A := by
    obtain ⟨lower, upper⟩ := sizes i hi
    generalize Fintype.card (Alphabet (2 * a ^ 2) i) = Q at lower upper
    have : 2 ≤ Q := le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) H)) lower
    calc 2 * 4 ^ (2 * a ^ 2) * Q ^ 2 ≤ Q * Q * Q ^ 2 := by rw [four]; gcongr
      _ ≤ A := le_of_eq_of_le (by ring) upper
  have node (i) (hi : i ≤ a - 1) : (g / (2 * (A * B)) : ℝ) * (2 * (A * B) / 2 ^ (2 * a ^ 2)) +
      (Fintype.card (Alphabet (2 * a ^ 2) i) : ℝ) ^ 2 / A ≤ 2 * g / H ^ 2 := by
    obtain ⟨lower, upper⟩ := sizes i hi
    generalize Fintype.card (Alphabet (2 * a ^ 2) i) = Q at lower upper
    have product : Q ^ 2 * H ^ 2 ≤ A :=
      calc Q ^ 2 * H ^ 2 ≤ Q ^ 2 * Q ^ 2 := Nat.mul_le_mul_left _ ((fourth.trans lower).trans (Nat.le_self_pow two_ne_zero Q))
        _ ≤ A := le_of_eq_of_le (by ring) upper
    have : (Q : ℝ) ^ 2 / A ≤ g / H ^ 2 := by
      rw [div_le_div_iff₀ hA' (by positivity)]
      exact le_trans (by exact_mod_cast product) (le_mul_of_one_le_left hA'.le hg)
    refine (add_le_add_right this _).trans_eq ?_
    rw [power]
    field_simp
    ring
  obtain ⟨L, mean⟩ := exists_writers (k := 2 * a ^ 2) (phase := phase) sends receives (Nat.mul_pos hA pos)
    (by positivity) (a - 1) many node
  have below : (nodes (2 * a ^ 2) (a - 1) : ℝ) * (2 * g / H ^ 2) ≤ 1 := by
    have : (g * nodes (2 * a ^ 2) (a - 1) : ℝ) ≤ H := by exact_mod_cast (Nat.mul_le_mul_left g count.le).trans tree
    rw [← mul_div_assoc, div_le_one (by positivity)]
    nlinarith
  obtain ⟨rd, -, good⟩ := exists_le_of_expect_le univ_nonempty (mean.trans below)
  have spread := allSpread_nonneg _ rd (L rd)
  have length : 0 ≤ (g / (2 * (A * B)) : ℝ) * total N phase (a - 1) rd (L rd) := by positivity
  refine ⟨rd, L rd, ?_, allRare_of_allSpread hA _ _ _ (by linarith)⟩
  have : (g / (2 * (A * B)) : ℝ) * total N phase (a - 1) rd (L rd) ≤ 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_one (by positivity)] at this
  exact_mod_cast this

/-! ## Replaying -/

variable (phase)

/-- The blocks that the call `Replay(v, s)` runs in its step 3, at a node of height `j` with the reader labels `rd`. -/
def own {Λ : Type} [DecidableEq Λ] (j : ℕ) (rd : Fin A → Λ) (s : Λ) : Finset (Fin A) := {q | rd q = s ∧ phase q ≤ j}

/-- The number of runs in the call and in all its recursive calls. -/
def runs : ∀ j, (Fin A → Alphabet k j) → Writers k A j → Alphabet k j → ℕ
  | 0, rd, _, s => #(own phase 0 rd s)
  | j + 1, rd, (wr, below), s => #(own phase (j + 1) rd s) + ∑ i, runs j (wr · i) (below i) (s i)

variable {phase}

/-- A call at a leaf needs no record from an earlier phase. -/
theorem own_leaf {Λ : Type} [DecidableEq Λ] {rd : Fin A → Λ} {s : Λ} {q : Fin A} (h : q ∈ own phase 0 rd s) (p : Fin A) :
    ¬ phase p < phase q := by
  have := (mem_filter.1 h).2.2
  omega

/-- **Construction 6.1.** Let a call for `s` run `q`, and let `p` be in an earlier phase. Either a recursive call runs `p`, or the message
from `p` to `q` is in an orbit, and every pair `(p', q')` that (5.5) puts into another message of the orbit has its writer run by a
recursive call. -/
theorem own_decodes {Γ : Type} [Fintype Γ] [DecidableEq Γ] {j : ℕ} {wr rd : Fin A → Fin k → Γ} {s : Fin k → Γ} {p q : Fin A}
    (h : q ∈ own phase (j + 1) rd s) (earlier : phase p < phase q) :
    (∃ i, p ∈ own phase j (wr · i) (s i)) ∨ ∃ Ω ∈ orbits Γ k, (wr p, rd q) ∈ Ω ∧ ∀ p' q', phase p' < phase q' → phase q' ≤ j + 1 →
      (wr p', rd q') ∈ Ω → (wr p', rd q') ≠ (wr p, rd q) → ∃ i, p' ∈ own phase j (wr · i) (s i) := by
  obtain ⟨-, rfl, served⟩ := mem_filter.1 h
  have known {p' : Fin A} (early : phase p' ≤ j) (share : Share (wr p') (rd q)) : ∃ i, p' ∈ own phase j (wr · i) (rd q i) :=
    share.imp fun i eq => mem_filter.2 ⟨mem_univ _, eq, early⟩
  by_cases share : Share (wr p) (rd q)
  · exact .inl (known (by omega) share)
  · exact .inr ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ (wr p, rd q), share⟩), Message.mem_orbit_self _,
      fun p' q' lt le mem ne => known (by omega) (Message.share_of_mem_orbit mem ne)⟩

/-- The messages that a call obtains in its step 2 have at most `B` records for each block that it runs. -/
theorem sum_len_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] (receives : ∀ q, ∑ p, N p q ≤ B) (j : ℕ) (wr rd : Fin A → Λ) (s : Λ) :
    ∑ r, len N phase j wr rd (r, s) ≤ #(own phase j rd s) * B :=
  calc _ ≤ ∑ r, ∑ x ∈ univ ×ˢ own phase j rd s with wr x.1 = r, N x.1 x.2 :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset fun x => by simp +contextual [own]
    _ = ∑ q ∈ own phase j rd s, ∑ p, N p q := by rw [sum_fiberwise, sum_product_right]
    _ ≤ _ := sum_le_card_nsmul _ _ _ fun q _ => receives q

theorem runs_le : ∀ j (rd : Fin A → Alphabet k j) (L : Writers k A j) (s : Alphabet k j), 0 < k → AllRare j rd L →
    runs phase j rd L s * 2 ^ (2 * k) ≤ nodes k j * (2 * A) := by
  have here {j i} {rd : Fin A → Alphabet k j} (pos : 0 < k) (rare : Rare rd) (s) : #(own phase i rd s) * 2 ^ (2 * k) ≤ 2 * A := by
    refine le_trans (Nat.mul_le_mul (card_le_card fun q mem => ?_) ?_) (rare s)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 mem).2.1⟩
    · exact card_alphabet k j ▸ Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos))
  intro j
  induction j with
  | zero => exact fun rd _ s pos rare => (here pos rare s).trans_eq (one_mul _).symm
  | succ j ih =>
    rintro rd ⟨wr, below⟩ s pos ⟨rare, rest⟩
    have children := sum_le_card_nsmul univ _ _ fun i _ => ih (wr · i) (below i) (s i) pos (rest i)
    rw [card_univ, Fintype.card_fin, smul_eq_mul] at children
    rw [runs, nodes, add_mul, add_mul, one_mul, sum_mul, mul_assoc k]
    exact Nat.add_le_add (here pos rare s) children

/-- **The count of Lemma 6.2.** Even if each run is charged for the `2 ^ k` terms of an XOR, a replay costs at most `2 A / g` blocks, which
is `2 t / g` steps. -/
theorem runs_mul_le {a : ℕ} (large : 8 ≤ g) (le : g ≤ a) {rd : Fin A → Alphabet (2 * a ^ 2) (a - 1)} {L : Writers (2 * a ^ 2) A (a - 1)}
    (rare : AllRare (a - 1) rd L) (s : Alphabet (2 * a ^ 2) (a - 1)) : g * (2 ^ (2 * a ^ 2) * runs phase (a - 1) rd L s) ≤ 2 * A := by
  have eight : 8 ≤ a := large.trans le
  have square : 64 ≤ a ^ 2 := Nat.pow_le_pow_left eight 2
  have count := nodes_lt (k := 2 * a ^ 2) (by omega) (a - 1)
  rw [Nat.sub_add_cancel (by omega)] at count
  have tree : g * nodes (2 * a ^ 2) (a - 1) ≤ 2 ^ (2 * a ^ 2) :=
    ((Nat.mul_le_mul_left g count.le).trans (tree_le eight le)).trans (Nat.pow_le_pow_right two_pos (by omega))
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (2 * a ^ 2))
  calc _ = g * (runs phase (a - 1) rd L s * 2 ^ (2 * (2 * a ^ 2))) := by rw [two_mul (2 * a ^ 2), pow_add]; ring
    _ ≤ g * (nodes (2 * a ^ 2) (a - 1) * (2 * A)) := Nat.mul_le_mul_left _ (runs_le _ _ _ _ (by omega) rare)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ tree

end RamLinearTime.Certificate.Printed
