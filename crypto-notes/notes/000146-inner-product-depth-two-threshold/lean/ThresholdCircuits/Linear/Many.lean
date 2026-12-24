import ThresholdCircuits.Linear.Near
import ThresholdCircuits.Networks.Kronecker

/-!
# Many crossings at once

A network contains many copies of a matrix, which has a binary expansion whose digits split into large and small parts.
The digits of the whole are integers, so only the fractional parts of their coefficients matter. The terms with many
small parts are then negligible. This is the paper's lemma of the same name, with an exponential moment in the place of
Cauchy's estimate.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-- A network with holes `Γ` for matrices. Its legs take the values `Ω`, and its wires the values `U`. -/
structure Holes (Γ α Ω U : Type) where
  weight : Ω → U → ℤ
  (row column : Γ → U → α)

variable {Γ α Ω U A O R : Type} [Fintype Γ] [Fintype U] [CommRing R]

/-- The operator norm of an integer matrix. -/
def intNorm [Fintype α] (M : α → α → ℤ) : ℝ := (Matrix.of fun r c => (M r c : ℝ)).opNorm

/-- The sum of the matrices `M a` whose name is `o`. -/
def gather [Fintype A] [DecidableEq O] (name : A → O) (M : A → α → α → ℤ) (o : O) (r c : α) : ℤ :=
  ∑ a, if name a = o then M a r c else 0

namespace Holes

variable (Θ : Holes Γ α Ω U)

/-- The value of the network, with `M g` in the hole `g`. -/
def fill (M : Γ → α → α → R) (ω : Ω) : R := ∑ u, Θ.weight ω u * ∏ g, M g (Θ.row g u) (Θ.column g u)

/-- The value is at most `B` times the product of the operator norms of the matrices in the holes. -/
def Bounded [Fintype α] (B : ℝ) : Prop :=
  ∀ (M : Γ → α → α → ℝ) ω, |Θ.fill M ω| ≤ B * ∏ g, (Matrix.of (M g)).opNorm

theorem cast_fill (M : Γ → α → α → ℤ) (ω) : ((Θ.fill M ω : ℤ) : ℝ) = Θ.fill (fun g r c => (M g r c : ℝ)) ω := by
  simp [fill]

/-- Disjoint copies. -/
def copies (I : Type) [Fintype I] : Holes (I × Γ) α (I → Ω) (I → U) :=
  ⟨fun ω u => ∏ i, Θ.weight (ω i) (u i), fun g u => Θ.row g.2 (u g.1), fun g u => Θ.column g.2 (u g.1)⟩

theorem fill_copies {I : Type} [Fintype I] [DecidableEq I] (M : I × Γ → α → α → R) (ω) :
    (Θ.copies I).fill M ω = ∏ i, Θ.fill (fun g => M (i, g)) (ω i) := by
  simp only [fill, Fintype.prod_sum, prod_mul_distrib, copies, Int.cast_prod, Fintype.prod_prod_type]

theorem Bounded.copies [Fintype α] {Θ : Holes Γ α Ω U} {B : ℝ} (h : Θ.Bounded B) (n : ℕ) :
    (Θ.copies (Fin n)).Bounded (B ^ n) := fun M ω => by
  rw [fill_copies, abs_prod, Fintype.prod_prod_type, ← Fin.prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h _ _

variable [DecidableEq Γ] [Fintype A]

/-- The value is linear in each hole. -/
theorem fill_sum (w : Γ → A → R) (M : A → α → α → R) (ω) :
    Θ.fill (fun g r c => ∑ a, w g a * M a r c) ω = ∑ a : Γ → A, (∏ g, w g (a g)) * Θ.fill (fun g => M (a g)) ω := by
  simp only [fill, Fintype.prod_sum, prod_mul_distrib, mul_sum, mul_left_comm (Θ.weight ω _ : R)]
  exact sum_comm

/-- If the coefficients depend only on the names, then the matrices with the same name can be added up in each hole. -/
theorem sum_gather [Fintype O] [DecidableEq O] (name : A → O) (φ : (Γ → O) → ℝ) (M : A → α → α → ℤ) (ω) :
    ∑ a : Γ → A, φ (fun g => name (a g)) * Θ.fill (fun g => M (a g)) ω =
      ∑ o, φ o * Θ.fill (fun g => gather name M (o g)) ω := by
  unfold gather
  simp only [← boole_mul _ (M _ _ _), Θ.fill_sum, Fintype.prod_boole, ← funext_iff, Int.cast_sum, mul_sum]
  rw [sum_comm]
  simp

/-- Put a binary expansion in each hole. Modulo 1, the coefficients can be replaced by their fractional parts. -/
theorem fill_digits (Z : A → α → α → ℤ) (place : A → ℕ) {Q : ℕ} (Q0 : 0 < Q) (ρ : ℝ) (ω) :
    ∃ z : ℤ, ρ * Θ.fill (fun _ r c => ∑ j, 2 ^ place j * Z j r c) ω - z =
      ∑ j : Γ → A, Int.fract (ρ * 2 ^ ∑ g, place (j g)) / Q ^ Fintype.card Γ *
        Θ.fill (fun g r c => Q * Z (j g) r c) ω := by
  refine ⟨∑ j : Γ → A, ⌊ρ * 2 ^ ∑ g, place (j g)⌋ * Θ.fill (fun g => Z (j g)) ω, ?_⟩
  simp only [Θ.fill_sum (fun _ j => (2 : ℤ) ^ place j), prod_pow_eq_pow_sum, Int.cast_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have scaled : Θ.fill (fun g r c => Q * Z (j g) r c) ω = Q ^ Fintype.card Γ * Θ.fill (fun g => Z (j g)) ω := by
    simp only [Holes.fill, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_left_comm]
  rw [scaled, Int.fract]
  generalize ⌊ρ * 2 ^ ∑ g, place (j g)⌋ = m
  push_cast
  field_simp

/-- **The exponential moment.** The terms of positive total slack are small, if their coefficients are bounded. -/
theorem Bounded.tail_le [Fintype α] {Θ : Holes Γ α Ω U} {B t Q ε : ℝ} (h : Θ.Bounded B) (B0 : 0 ≤ B) (t1 : 1 ≤ t)
    (Q0 : 0 < Q) {M : A → α → α → ℤ} {slack : A → ℝ} (small : ∑ a, t ^ slack a * intNorm (M a) ≤ Q * ε)
    {φ : (Γ → A) → ℝ} (hφ : ∀ a, |φ a| ≤ 1 / Q ^ Fintype.card Γ) (ω) :
    |∑ a : Γ → A, (if ∑ g, slack (a g) ≤ 0 then 0 else φ a) * Θ.fill (fun g => M (a g)) ω| ≤
      B * ε ^ Fintype.card Γ := by
  have t0 : 0 < t := by linarith
  have power := pow_le_pow_left₀
    (sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg t0.le _) (Matrix.opNorm_nonneg _)) small (Fintype.card Γ)
  rw [mul_pow, ← div_le_iff₀' (by positivity), ← card_univ, ← prod_const, Fintype.prod_sum] at power
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left power B0))
  rw [sum_div, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul, Θ.cast_fill, prod_mul_distrib, ← Real.rpow_sum_of_pos t0, mul_div_right_comm, mul_left_comm]
  refine mul_le_mul ?_ (h _ ω) (abs_nonneg _) (by positivity)
  split_ifs with positive
  · rw [abs_zero]; positivity
  · exact (hφ a).trans (div_le_div_of_nonneg_right (Real.one_le_rpow t1 (not_le.1 positive).le) (by positivity))

end Holes

/-- Wherever the matrix `W` fills the holes of a bounded network, it can be replaced by a few good matrices, whose
slacks add up to at most 0. The error falls by the factor `ε` with each hole. -/
def Splits [Fintype α] (W : α → α → ℤ) (ε : ℝ) (count : ℕ) (Good : ℝ → (α → α → ℤ) → Prop) : Prop :=
  ∀ (Γ Ω U : Type) [Fintype Γ] [Fintype U] (Θ : Holes Γ α Ω U) (B : ℝ), 0 ≤ B → Θ.Bounded B →
    Near (B * ε ^ Fintype.card Γ) (Θ.fill fun _ => W) (count ^ Fintype.card Γ) fun F =>
      ∃ (slack : Γ → ℝ) (G : _), (∀ g, Good (slack g) (G g)) ∧ ∑ g, slack g ≤ 0 ∧ F = Θ.fill G

/-- **Many crossings at once.** The digit `Z j` of `W` is the sum of the parts `M (j, s) / Q`. We gather the parts in
two ways: by their digit and kind to bound their norms, and by their name to get the good matrices. -/
theorem splits_of_digits {J State Kind : Type} [Fintype α] [Fintype J] [Fintype State] [Fintype Kind] [DecidableEq Kind]
    [Fintype O] [DecidableEq O] {W : α → α → ℤ} {Q count : ℕ} {t ε : ℝ} {Good} (Z : J → α → α → ℤ) (place : J → ℕ)
    (M : J × State → α → α → ℤ) (kind : State → Kind) (slack : Kind → ℝ) (name : J × State → O) (place' : O → ℕ)
    (slack' : O → ℝ) (Q0 : 0 < Q) (t1 : 1 ≤ t) (few : Fintype.card O ≤ count)
    (digits : ∀ r c, ∑ j, 2 ^ place j * Z j r c = W r c) (parts : ∀ j r c, ∑ s, M (j, s) r c = Q * Z j r c)
    (small : ∑ p : J × Kind, t ^ slack p.2 * intNorm (gather kind (fun s => M (p.1, s)) p.2) ≤ Q * ε)
    (named : ∀ a, place' (name a) = place a.1 ∧ slack' (name a) = slack (kind a.2))
    (good : ∀ o, Good (slack' o) (gather name M o)) : Splits W ε count Good := by
  intro Γ Ω U _ _ Θ B B0 bounded
  have := Classical.decEq Γ
  have := Classical.decEq J
  obtain rfl := funext₂ digits
  refine (Near.of_family (fun o : Γ → O => Θ.fill fun g => gather name M (o g)) fun ρ => ?_).mono le_rfl
    (Fintype.card_fun.trans_le (Nat.pow_le_pow_left few _)) fun _ => id
  let f (x : ℕ) : ℝ := Int.fract (ρ * 2 ^ x) / Q ^ Fintype.card Γ
  have f_le (x : ℕ) : |f x| ≤ 1 / Q ^ Fintype.card Γ := by
    rw [abs_of_nonneg (div_nonneg (Int.fract_nonneg _) (by positivity))]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
  refine ⟨fun o => if ∑ g, slack' (o g) ≤ 0 then f (∑ g, place' (o g)) else 0,
    fun o ne => ⟨_, _, fun g => good (o g), (ite_ne_right_iff.1 ne).1, rfl⟩, fun ω => ?_⟩
  obtain ⟨z, modulo⟩ := Θ.fill_digits Z place Q0 ρ ω
  have all := Θ.sum_gather Prod.fst (fun j => f (∑ g, place (j g))) M ω
  have kept := Θ.sum_gather name (fun o => if ∑ g, slack' (o g) ≤ 0 then f (∑ g, place' (o g)) else 0) M ω
  have lost := Θ.sum_gather (fun a => (a.1, kind a.2))
    (fun p => if ∑ g, slack (p g).2 ≤ 0 then 0 else f (∑ g, place (p g).1)) M ω
  have digit (j : J) : gather Prod.fst M j = fun r c => Q * Z j r c := by
    ext; simp [gather, Fintype.sum_prod_type_right, parts]
  have part (p : J × Kind) : gather (fun a => (a.1, kind a.2)) M p = gather kind (fun s => M (p.1, s)) p.2 := by
    ext; simp [gather, Fintype.sum_prod_type_right, Prod.ext_iff, ite_and]
  simp only [digit, part, named] at all kept lost
  refine ⟨z, le_of_eq_of_le (congrArg _ (.trans ?_ lost))
    (bounded.tail_le B0 t1 (Nat.cast_pos.2 Q0) small (fun _ => f_le _) ω)⟩
  rw [← kept, sub_right_comm, sub_eq_iff_eq_add, ← sum_add_distrib]
  exact (modulo.trans all.symm).trans (sum_congr rfl fun a _ => by split_ifs <;> simp)

end ThresholdCircuits
