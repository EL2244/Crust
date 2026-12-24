import ShannonKEM.Background.Circuits.GateCounts
/-! This file shows that a surjective linear map over the field of two elements preserves the
uniform distribution, and develops Fourier analysis on binary matrices. Its main result, `conc`,
shows that additional checks make a test `ψ` with values in [0, 1] concentrate. For a uniform matrix
with additional checks `γ`, the average of `ψ` over all ways of adding combinations of these
checks to the other rows has a mean square deviation from `avg ψ` of at most
`(1 / 2) ^ Nat.card γ * avg ψ`. -/
noncomputable section
namespace ShannonKEM
open Classical
variable {ι ρ κ γ α β : Type}
theorem F01 : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
theorem ne0 : ∀ {a : Bit}, a ≠ 0 → a = 1 := by decide
theorem ne1 : ∀ {a : Bit}, a ≠ 1 → a = 0 := by decide
/-- The unit vector of position `j`. -/
def unit (j : κ) : κ → Bit := fun k => if k = j then 1 else 0
variable [Fintype ι] [Fintype ρ] [Fintype κ] [Fintype γ]
/-! The rules for inner products, in the form in which they apply to vectors given entry by entry. -/
theorem dot_add (x y z : κ → Bit) : (fun k => x k + y k) ⬝ᵥ z = (x ⬝ᵥ z) + y ⬝ᵥ z :=
  add_dotProduct x y z
theorem dot_smul (c : Bit) (x z : κ → Bit) : (fun k => c * x k) ⬝ᵥ z = c * (x ⬝ᵥ z) :=
  smul_dotProduct c x z
theorem dot_zero {x z : κ → Bit} (h : ∀ k, z k = 0) : x ⬝ᵥ z = 0 := by simp [dotProduct, h]
theorem dot_swap (r : γ → Bit) (M : Table γ κ) (z : κ → Bit) : (fun k => r ⬝ᵥ (fun c => M c k)) ⬝ᵥ z = r ⬝ᵥ (fun c => M c ⬝ᵥ z) :=
  (Matrix.dotProduct_mulVec r (.of M) z).symm
theorem dot_unit (j : κ) (z : κ → Bit) : unit j ⬝ᵥ z = z j := by simp [dotProduct, unit]
theorem dot_sum [Fintype α] [Fintype β] (x y : α ⊕ β → Bit) : x ⬝ᵥ y = ((x ∘ .inl) ⬝ᵥ (y ∘ .inl)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inr) := Fintype.sum_sum_type _
/-- A surjective linear map preserves the uniform distribution. -/
theorem unif_lin (φ : (ρ → Bit) → κ → Bit) (add : ∀ x y, φ (fun k => x k + y k) = fun k => φ x k + φ y k) (on : ∀ z, ∃ x, φ x = z) : Unif φ :=
  avg_push φ (fun z x k => x k + (on z).choose k)
    (fun z a b q => funext fun k => add_right_cancel (congrFun q k)) fun x z z' q => by
      simp only [add, (on z).choose_spec, (on z').choose_spec] at q
      exact funext fun k => add_left_cancel (congrFun q k)
/-- The inner product of a uniform vector with a nonzero one is a uniform bit. -/
theorem unif_dot {y : ρ → Bit} {j : ρ} (h : y j ≠ 0) : Unif fun x => x ⬝ᵥ y :=
  avg_push _ (fun c x k => x k + c * unit j k)
    (fun c a b q => funext fun k => add_right_cancel (congrFun q k)) fun x c c' q => by
      simpa only [dot_add, dot_smul, dot_unit, ne0 h, mul_one, add_right_inj] using q
theorem card_F : (Nat.card Bit : ℚ) = 2 := by simp
theorem half : (avg fun a : Bit => ind (a = 0)) = 1 / 2 := by rw [avg_eq, card_F, one_div]
/-- The probability that all rows of a uniform matrix are orthogonal to a given nonzero vector. -/
theorem pr_ker {y : κ → Bit} {j : κ} (h : y j ≠ 0) : (Pr fun M : Table γ κ => ∀ c, M c ⬝ᵥ y = 0) = (1 / 2) ^ Nat.card γ :=
  avg_all (fun _ x => x ⬝ᵥ y = 0) _ fun _ => (unif_dot h fun a => ind (a = 0)).trans half

/-- The sign of a bit. -/
def χ (a : Bit) : ℚ := if a = 0 then 1 else -1
theorem χ_add (a b : Bit) : χ (a + b) = χ a * χ b := by
  rcases F01 a with rfl | rfl <;> rcases F01 b with rfl | rfl <;> decide +kernel
theorem χ_mean : avg χ = 0 := by
  have := Unif.of_inj (φ := fun a : Bit => a + 1) (fun _ _ => add_right_cancel) χ
  simp only [χ_add, show χ 1 = -1 from ite_eq_right one_ne_zero, avg_mul'] at this
  linarith
/-- Every character but the trivial one has mean zero. -/
theorem χ_dot (y : ρ → Bit) : (avg fun x => χ (x ⬝ᵥ y)) = ind (∀ k, y k = 0) := by
  by_cases q : ∀ k, y k = 0
  · rw [ind_pos q]
    exact (avg_congr fun x => by rw [dot_zero q]; rfl).trans (avg_const _)
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 q
    rw [unif_dot hj χ, χ_mean, ind_neg q]
/-- The inner product of two matrices, entry by entry. -/
def ip (Y X : Table ι ρ) : Bit := ∑ a, Y a ⬝ᵥ X a
/-- On matrices too, every character but the trivial one has mean zero. -/
theorem χ_ip (X : Table ι ρ) : (avg fun Y => χ (ip Y X)) = ind (∀ i k, X i k = 0) := by
  have u : Unif fun (Y : Table ι ρ) (p : ι × ρ) => Y p.1 p.2 := avg_inv _ (fun y a k => y (a, k)) (fun _ => rfl) fun _ => rfl
  have := u fun x => χ (x ⬝ᵥ (fun p => X p.1 p.2))
  rw [χ_dot] at this
  exact Eq.trans (avg_congr fun Y => by simp only [ip, dotProduct, Fintype.sum_prod_type]) (this.trans (ind_congr ⟨fun q a k => q (a, k), fun q p => q _ _⟩))
theorem ip_add (Y X X' : Table ι ρ) : ip Y (fun i k => X i k + X' i k) = ip Y X + ip Y X' := by
  simp only [ip, dotProduct, left_distrib, Finset.sum_add_distrib]
/-- The Fourier coefficient of `f` at the frequency `Y`. -/
def hat (f : Table ι ρ → ℚ) (Y : Table ι ρ) : ℚ := avg fun X => f X * χ (ip Y X)
/-- The characters are orthonormal. -/
theorem orth (X X' : Table ι ρ) : (avg fun Y => χ (ip Y X) * χ (ip Y X')) = ind (X' = X) := by
  simp only [← χ_add, ← ip_add, χ_ip]
  exact ind_congr ⟨fun q => funext fun a => funext fun k => (CharTwo.add_eq_zero.1 (q a k)).symm,
    fun q a k => q ▸ CharTwo.add_self_eq_zero _⟩
theorem sum_avg [Fintype α] [Nonempty α] (f : α → ℚ) : ∑ i, f i = (Nat.card α : ℚ) * avg f := by
  rw [avg_def, mul_comm, inv_mul_cancel_right₀ cast_card_pos.ne']
/-- Fourier inversion. -/
theorem inversion (f : Table ι ρ → ℚ) (X) : (∑ Y, χ (ip Y X) * hat f Y) = f X := by
  rw [sum_avg, avg_congr (g := fun Y => avg fun X' => f X' * (χ (ip Y X) * χ (ip Y X'))) fun Y => by
    rw [hat, ← avg_mul]; exact avg_congr fun _ => mul_left_comm .., avg_comm, ← sum_avg]
  simp only [avg_mul, orth]
  rw [Fintype.sum_eq_single X fun _ n => by rw [ind_neg n, Rat.mul_zero], ind_pos rfl, Rat.mul_one]
/-- Parseval's identity. -/
theorem parseval (f : Table ι ρ → ℚ) : (∑ Y, hat f Y * hat f Y) = avg fun X => f X * f X := by
  rw [avg_congr (g := fun X => ∑ Y, f X * χ (ip Y X) * hat f Y) fun X => by
    simp only [Rat.mul_assoc, ← Finset.mul_sum, inversion], avg_sum]
  simp only [avg_mul']; rfl

/-- The matrix `recombine A R S` is `A + R S`. -/
def recombine (A : Table ι κ) (R : Table ι γ) (S : Table γ κ) : Table ι κ := fun i l => A i l + R i ⬝ᵥ (fun c => S c l)
/-- Adding fixed combinations of the checks to a uniform matrix leaves it uniform. -/
theorem unif_mix (R : Table ι γ) (S : Table γ κ) : Unif fun A => recombine A R S := Unif.of_inj fun A A' q =>
  funext fun i => funext fun l => add_right_cancel (congrFun (congrFun q i) l)
/-- The mean over all combinations keeps a Fourier coefficient if its frequency is orthogonal to all
the checks `S`, and removes it otherwise. -/
theorem hat_mix (f : Table ι κ → ℚ) (S : Table γ κ) (Y) :
    hat (fun A => avg fun R => f (recombine A R S)) Y = hat f Y * ind (∀ i c, S c ⬝ᵥ Y i = 0) := by
  rw [← χ_ip, ← avg_mul, hat]
  simp only [← avg_mul']
  rw [avg_comm]
  refine avg_congr fun R => ?_
  rw [hat, ← avg_mul', ← unif_mix R S fun X => f X * χ (ip Y X) * χ (ip R fun i c => S c ⬝ᵥ Y i)]
  refine avg_congr fun A => ?_
  rw [Rat.mul_assoc, ← χ_add]
  refine congrArg (fun t => _ * χ t) ?_
  have : (ip R fun i c => S c ⬝ᵥ Y i) = ip Y fun i l => R i ⬝ᵥ (fun c => S c l) := Fintype.sum_congr _ _ fun i => by rw [← dot_swap, dotProduct_comm]
  rw [this, show ip Y (recombine A R S) = _ from ip_add .., add_assoc, CharTwo.add_self_eq_zero, add_zero]
/-- The mean square deviation of `h` from `p`. -/
def meanSquareDeviation (h : α → ℚ) (p : ℚ) : ℚ := avg fun x => (h x - p) * (h x - p)
/-- This is the lemma on additional checks, which are the rows indexed by `γ`. -/
theorem conc (ψ : Table ι κ → ℚ) (hψ : ∀ A, 0 ≤ ψ A ∧ ψ A ≤ 1) :
    meanSquareDeviation (fun M : Table (ι ⊕ γ) κ => avg fun R => ψ (recombine (M ∘ .inl) R (M ∘ .inr))) (avg ψ) ≤ (1 / 2) ^ Nat.card γ * avg ψ := by
  have e (A) (S : Table γ κ) : (avg fun R => ψ (recombine A R S)) - avg ψ = avg fun R : Table ι γ => ψ (recombine A R S) - avg ψ := by rw [avg_sub, avg_const]
  have hp : (0 : ℚ) ≤ (1 / 2) ^ Nat.card γ := by positivity
  have hv : var ψ ≤ avg ψ := by
    have h1 : (avg fun a => ψ a * ψ a) ≤ avg ψ := avg_le fun a =>
      mul_le_of_le_one_right (hψ a).1 (hψ a).2
    have := mul_self_nonneg (avg ψ); unfold var; linarith
  rw [meanSquareDeviation, avg_elim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, e]
  rw [avg_comm, avg_congr fun S => (parseval fun A => avg fun R => (fun X => ψ X - avg ψ) (recombine A R S)).symm, avg_sum]
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left hv hp)
  rw [var_eq, ← parseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [avg_congr fun S => by rw [hat_mix fun X => ψ X - avg ψ]]
  have s := mul_self_nonneg (hat (fun X => ψ X - avg ψ) Y)
  by_cases q : ∀ i l, Y i l = 0
  · have z : hat (fun X => ψ X - avg ψ) Y = 0 := by
      rw [hat, avg_congr (g := fun X => ψ X - avg ψ) fun X => by
        rw [show ip Y X = 0 from Fintype.sum_eq_zero _ fun i => by rw [dotProduct_comm, dot_zero (q i)]]; exact Rat.mul_one _, avg_sub, avg_const, Rat.sub_self]
    simp only [z, Rat.zero_mul, Rat.mul_zero, avg_const]; exact Rat.le_refl
  · obtain ⟨i, hi⟩ := Classical.not_forall.1 q
    obtain ⟨l, hl⟩ := Classical.not_forall.1 hi
    rw [← pr_ker hl, Pr, ← avg_mul']
    refine avg_le fun S => ?_
    by_cases w : ∀ i c, S c ⬝ᵥ Y i = 0
    · rw [ind_pos w, ind_pos (w i)]; linarith
    · rw [ind_neg w]; have := Rat.mul_nonneg (ind_nonneg (∀ c, S c ⬝ᵥ Y i = 0)) s; linarith
/-- The mean square deviation of a mean is at most the mean of the mean square deviations. -/
theorem dev_avg [Finite β] [Nonempty β] (h : α → β → ℚ) (p : β → ℚ) :
    meanSquareDeviation (fun x => avg fun y => h x y) (avg p) ≤ avg fun y => meanSquareDeviation (fun x => h x y) (p y) := by
  simp only [meanSquareDeviation]
  rw [avg_comm fun y x => (h x y - p y) * (h x y - p y)]
  exact avg_le fun a => by rw [← avg_sub]; exact jensen _
/-- Markov's inequality. -/
theorem markov {f : α → ℚ} {E : α → Prop} {c : ℚ} (h0 : ∀ a, 0 ≤ f a) (h : ∀ a, E a → c ≤ f a) : c * Pr E ≤ avg f := by
  rw [Pr, ← avg_mul]
  exact avg_le fun a => by
    by_cases q : E a
    · rw [ind_pos q, Rat.mul_one]; exact h a q
    · rw [ind_neg q, Rat.mul_zero]; exact h0 a
/-- The union bound, for events of probability at most `c` each. -/
theorem union [Finite β] {E : α → Prop} (D : β → α → Prop) (h : ∀ a, E a → ∃ b, D b a) {c : ℚ} (hc : ∀ b, Pr (D b) ≤ c) :
    Pr E ≤ c * (Nat.card β : ℚ) := by
  have := Fintype.ofFinite β
  rw [← sum_const_eq_mul_card]
  refine Rat.le_trans ?_ (Finset.sum_le_sum fun i _ => hc i)
  simp only [Pr]
  rw [← avg_sum]
  refine avg_le fun a => ?_
  by_cases q : E a
  · obtain ⟨b, hb⟩ := h a q
    exact Rat.le_trans (ind_le fun _ => hb) (Finset.single_le_sum (f := fun b => ind (D b a)) (fun _ _ => ind_nonneg _) (Finset.mem_univ b))
  · rw [ind_neg q]; exact Finset.sum_nonneg fun _ _ => ind_nonneg _
end ShannonKEM
