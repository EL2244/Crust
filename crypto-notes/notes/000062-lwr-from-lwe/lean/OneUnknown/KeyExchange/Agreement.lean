import OneUnknown.Statements
import OneUnknown.Rounding.Tiling

/-!
# Alice recovers the key (Section 7.3)

Alice's estimate of an entry of Bob's product is off by an eighth of `⟨e, s⟩ - ⟨e', x⟩`, where `x` and `s` are the two
secrets and `e` and `e'` are the rounding errors of the two messages. Each inner product is nearly a sum of 977
independent products, and Chernoff's bound keeps it within 1900 of its mean. Then Alice reads the entry correctly.
-/

noncomputable section
namespace OneUnknown.Agreement
open Matrix

/-! ## When Alice is right -/

section
variable {q k p : ℕ} [NeZero q] [NeZero p] {ι : Type} [Fintype ι]

/-- The inner product of `s` with the rounding errors of `A x`. -/
def noise (k p : ℕ) (o : ℤ) (A : Matrix ι ι (ZMod q)) (x s : ι → ℤ) : ℤ := (errorOf k p o ∘ (A *ᵥ Int.cast ∘ x)) ⬝ᵥ s

/-- Each party's product stands for `sᵀ A x`, up to this noise. -/
theorem lift_product (hq : q = k * p) (o : ℤ) (A : Matrix ι ι (ZMod q)) (x s : ι → ℤ) :
    lift q k ((roundTo p o ∘ (A *ᵥ Int.cast ∘ x)) ⬝ᵥ Int.cast ∘ s) =
      (A *ᵥ Int.cast ∘ x) ⬝ᵥ Int.cast ∘ s + noise k p o A x s := by
  have linear (w : ι → ZMod p) : lift q k (w ⬝ᵥ Int.cast ∘ s) = (lift q k ∘ w) ⬝ᵥ Int.cast ∘ s := by
    obtain ⟨w, rfl⟩ := (ZMod.intCast_surjective (n := p)).comp_left w
    rw [show Int.cast ∘ w ⬝ᵥ Int.cast ∘ s = ((w ⬝ᵥ s : ℤ) : ZMod p) by simp [dotProduct], lift_intCast hq]
    simp [dotProduct, lift_intCast hq, Finset.mul_sum, mul_assoc]
  rw [linear]
  simp [noise, dotProduct, lift_roundTo hq, add_mul, Finset.sum_add_distrib]

end

/-- Within 1900 of the mean, which is 977 / 4. -/
def Typical (x : ℤ) : Prop := -1656 < x ∧ x < 2145

/-- If the products `u` and `v` of Bob and Alice stand for the same number up to typical noise, then she reads two bits
of the key correctly. -/
theorem reads_correctly {u v : ZMod (2 ^ 12)} {y : ZMod (2 ^ 15)} {a b : ℤ} (M : ZMod 4)
    (bob : lift (2 ^ 15) 8 u = y + Int.cast a) (alice : lift (2 ^ 15) 8 v = y + Int.cast b)
    (ha : Typical a) (hb : Typical b) :
    roundTo 4 (2 ^ 11) (lift (2 ^ 12) 64 (roundTo (2 ^ 6) 2304 u + lift (2 ^ 6) 16 M) - v) = M := by
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective v
  obtain ⟨M, rfl⟩ := ZMod.intCast_surjective M
  rw [lift_intCast (show 2 ^ 15 = 8 * 2 ^ 12 from rfl)] at bob alice
  have close : ((8 * (u - v) : ℤ) : ZMod (2 ^ 15)) = (a - b : ℤ) := by
    push_cast at bob alice ⊢
    linear_combination bob - alice
  rw [roundTo_intCast, lift_intCast (show 2 ^ 6 = 16 * 4 from rfl), ← Int.cast_natCast 16, ← Int.cast_mul,
    ← Int.cast_add, lift_intCast (show 2 ^ 12 = 64 * 2 ^ 6 from rfl), ← Int.cast_natCast 64, ← Int.cast_mul,
    ← Int.cast_sub, roundTo_intCast]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at close ⊢
  unfold Typical at ha hb
  norm_num at close ⊢
  omega

/-! ## The noise is nearly always typical -/

/-- The secrets and the rounding errors are uniform on `[-3, 4]`. -/
abbrev ξ := interval 8 4

/-- The generating function of the product of two draws. -/
def moment (z : ℝ) : ℝ := 𝔼 a ← ξ, 𝔼 b ← ξ, z ^ (a * b)

/-- Chernoff's bound for an inner product of independent draws. -/
theorem chernoff (N : ℕ) {z bound : ℝ} (threshold : ℤ) {E : ℤ → Prop} (positive : 0 < z) (le : moment z ≤ bound)
    (large : ∀ x, E x → z ^ threshold ≤ z ^ x) :
    ((ξ.iid (Fin N)).prod (ξ.iid (Fin N))).pr (fun x => E (x.1 ⬝ᵥ x.2)) ≤ bound ^ N / z ^ threshold := by
  have product : 𝔼 x ← (ξ.iid (Fin N)).prod (ξ.iid (Fin N)), z ^ (x.1 ⬝ᵥ x.2) = moment z ^ N := by
    have power (f : Fin N → ℤ) (s : Finset (Fin N)) : z ^ ∑ i ∈ s, f i = ∏ i ∈ s, z ^ f i := by
      exact_mod_cast Real.rpow_sum_of_pos positive (fun i => f i) s
    have := Law.ex_pi_prod (fun _ : Fin N => ξ.prod ξ) fun _ x => z ^ (x.1 * x.2)
    rw [Law.pi_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    simp only [dotProduct, power]
    exact this
  refine (Law.pr_mono _ fun x => large _).trans ((Law.pr_ge_le _ (fun _ => by positivity) (by positivity)).trans ?_)
  rw [product]
  gcongr
  exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => by positivity

theorem moment_eq (z : ℝ) :
    moment z = (∑ a ∈ Finset.range 8, (∑ b ∈ Finset.range 8, z ^ ((4 - (a : ℤ)) * (4 - (b : ℤ)))) / 8) / 8 := by
  simp [moment, interval, ex_unif, Finset.sum_range]

set_option exponentiation.threshold 3000 in
theorem pr_atypical :
    ((ξ.iid (Fin 977)).prod (ξ.iid (Fin 977))).pr (fun x => ¬ Typical (x.1 ⬝ᵥ x.2)) ≤ 2⁻¹ ^ 85 - 2⁻¹ ^ 977 := by
  have lower := chernoff 977 (z := 15 / 16) (bound := 1.0462) (-1656) (E := (· ≤ -1656)) (by norm_num)
    (by norm_num [moment_eq, Finset.sum_range_succ]) fun _ => zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num)
  have upper := chernoff 977 (z := 17 / 16) (bound := 1.07507) 2145 (E := (2145 ≤ ·)) (by norm_num)
    (by norm_num [moment_eq, Finset.sum_range_succ]) fun _ => zpow_le_zpow_right₀ (by norm_num)
  refine ((Law.pr_le_add _ fun x => ?_).trans (add_le_add lower upper)).trans (by norm_num)
  unfold Typical
  omega

/-- Half of the values are even. -/
theorem nonUnit_interval : nonUnit (modulo (2 ^ 15) ξ) = 2⁻¹ := by
  have : nonUnit (modulo (2 ^ 15) ξ) = (unif (Fin 8)).pr fun i => (2 : ℤ) ∣ 4 - i.val :=
    Law.pr_congr (unif (Fin 8)) fun i => (isUnit_intCast_iff (e := 15) Nat.prime_two (by decide) rfl _).not_left
  rw [this, pr_unif, show Finset.card _ = 4 by decide]
  norm_num

/-- The noise is rarely atypical. The secret `x` nearly always has an odd entry, and then the rounding errors of `A x`
are independent draws. -/
theorem pr_noise_atypical : 𝔼 x ← ξ.iid (Fin 977), 𝔼 A : Matrix (Fin 977) (Fin 977) (ZMod (2 ^ 15)),
    (ξ.iid (Fin 977)).pr (fun s => ¬ Typical (noise 8 (2 ^ 12) (2 ^ 14) A x s)) ≤ 2⁻¹ ^ 85 := by
  have allEven : (ξ.iid (Fin 977)).pr (fun x => ¬ HasUnit (Int.cast ∘ x : _ → ZMod (2 ^ 15))) = 2⁻¹ ^ 977 := by
    have := pr_not_hasUnit (κ := Fin 977) (modulo (2 ^ 15) ξ)
    rwa [iid_modulo, nonUnit_interval, Fintype.card_fin] at this
  rw [← sub_add_cancel (2⁻¹ ^ 85 : ℝ) (2⁻¹ ^ 977)]
  refine (Law.ex_le_add_pr _ ((Law.pr_nonneg _ _).trans pr_atypical)
    (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
    fun x odd => ?_).trans (add_le_add le_rfl allEven.le)
  let atypical (e : Fin 977 → ℤ) := (ξ.iid (Fin 977)).pr fun s => ¬ Typical (e ⬝ᵥ s)
  calc _ = 𝔼 y : Fin 977 → ZMod (2 ^ 15), atypical (errorOf 8 (2 ^ 12) (2 ^ 14) ∘ y) := (not_not.1 odd).ex_mulVec _
    _ = 𝔼 e ← ξ.iid (Fin 977), atypical e :=
      (ex_roundTo_errorOf (k := 8) (p := 2 ^ 12) rfl (2 ^ 14) fun _ e => atypical e).trans (Law.ex_const _ _)
    _ ≤ _ := pr_atypical

/-! ## The union bound -/

/-- The public matrix and the two secrets. -/
def coins :=
  (unif (Matrix (Fin 977) (Fin 977) (ZMod (2 ^ 15)))).prod ((randomMatrix 8 977 ξ).prod (randomMatrix 977 8 ξ))

theorem ex_coins (i j : Fin 8) (F : _ → (Fin 977 → ℤ) → (Fin 977 → ℤ) → ℝ) :
    𝔼 c ← coins, F c.1 (c.2.1 i) (c.2.2 · j) = 𝔼 A : _, 𝔼 x ← ξ.iid _, 𝔼 s ← ξ.iid _, F A x s := by
  simp only [coins, randomMatrix, iid_transpose (ι := Fin 977) (κ := Fin 8), Law.ex_prod, Law.ex_map]
  exact Law.ex_congr _ fun A => Eq.trans (Law.ex_congr _ fun X => Law.ex_pi_apply (fun _ => ξ.iid _) j (F A (X i)))
    (Law.ex_pi_apply (fun _ => ξ.iid _) i fun x => 𝔼 s ← ξ.iid _, F A x s)

open Classical in
theorem pr_entry_atypical (i j : Fin 8) : coins.pr (fun (A, X, S) =>
    ¬ Typical (noise 8 (2 ^ 12) (2 ^ 14) Aᵀ (X i) (S · j)) ∨ ¬ Typical (noise 8 (2 ^ 12) (2 ^ 14) A (S · j) (X i))) ≤
      2⁻¹ ^ 85 + 2⁻¹ ^ 85 := by
  let bad (A : Matrix (Fin 977) (Fin 977) (ZMod (2 ^ 15))) (x s) : ℝ :=
    if ¬ Typical (noise 8 (2 ^ 12) (2 ^ 14) A x s) then 1 else 0
  have rare : 𝔼 A : _, 𝔼 x ← ξ.iid _, 𝔼 s ← ξ.iid _, bad A x s ≤ 2⁻¹ ^ 85 := by
    rw [Law.ex_comm]
    simpa only [Law.pr_eq] using pr_noise_atypical
  refine (Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_) <;> rw [Law.pr_eq]
  · rw [← ex_transpose] at rare
    exact (ex_coins i j fun A => bad Aᵀ).trans_le rare
  · exact ((ex_coins i j fun A x s => bad A s x).trans (Law.ex_congr _ fun A => Law.ex_comm ..)).trans_le rare

/-- The key that Alice reads in `sendKey`. -/
def aliceReads (M : Matrix (Fin 8) (Fin 8) (ZMod 4)) (A : Matrix (Fin 977) (Fin 977) (ZMod (2 ^ 15)))
    (X : Matrix (Fin 8) (Fin 977) ℤ) (S : Matrix (Fin 977) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  of fun i j =>
    let bob := (roundTo (2 ^ 12) (2 ^ 14) ∘ (Int.cast ∘ X i ᵥ* A)) ⬝ᵥ Int.cast ∘ (S · j)
    let alice := Int.cast ∘ X i ⬝ᵥ (roundTo (2 ^ 12) (2 ^ 14) ∘ (A *ᵥ Int.cast ∘ (S · j)))
    roundTo 4 (2 ^ 11) (lift (2 ^ 12) 64 (roundTo (2 ^ 6) 2304 bob + lift (2 ^ 6) 16 (M i j)) - alice)

end Agreement

open Agreement Matrix in
/-- **Section 7.3.** -/
theorem alice_recovers_key : AliceRecoversKey := by
  intro M
  have union := coins.pr_exists_le_card_mul_const fun ij : Fin 8 × Fin 8 => pr_entry_atypical ij.1 ij.2
  refine le_trans ?_ (union.trans (by norm_num))
  refine Law.pr_mono coins (E := fun c => aliceReads M c.1 c.2.1 c.2.2 ≠ M) ?_
  rintro ⟨A, X, S⟩ wrong
  by_contra typical
  simp only [not_exists, not_or, not_not] at typical
  refine wrong (Matrix.ext fun i j => ?_)
  have bob := lift_product (k := 8) (p := 2 ^ 12) rfl (2 ^ 14) Aᵀ (X i) (S · j)
  have alice := lift_product (k := 8) (p := 2 ^ 12) rfl (2 ^ 14) A (S · j) (X i)
  rw [dotProduct_comm, dotProduct_comm (A *ᵥ _), dotProduct_mulVec _ A] at alice
  rw [mulVec_transpose] at bob
  exact reads_correctly (M i j) bob alice (typical (i, j)).1 (typical (i, j)).2

end OneUnknown
