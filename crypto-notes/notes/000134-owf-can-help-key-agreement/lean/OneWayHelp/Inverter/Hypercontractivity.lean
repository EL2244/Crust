import OneWayHelp.Inverter.Norms

/-!
# A function that does not know which blocks are safe

Let `ψ` be a nonnegative function of a list of blocks. Choose at random which block of each pair is safe, and average
`ψ` over the unsafe blocks. The result is flatter than `ψ`: its norm with the exponent `2 + δ` is hardly more than the
norm of `ψ` with the exponent `2`, where `1 / δ` is about the length of a block.

This is the count of Section 4.4: a function that singles out `u` bits of the list has to pick out `u / L` safe blocks,
and each guess is wrong half the time. The paper says it with entropy (Lemma 12.3), of which this inequality is the dual
form.
-/

noncomputable section
namespace OneWayHelp

variable {P Z Y X : Type} {q C : ℝ}

/-- Averaging `ψ (mix p z)` over the noise `z` takes the exponent from `2` to `q`, at the cost of a factor `C`. -/
def Flattens (q C : ℝ) (μ : Law P) (ν : Law Z) (mix : P → Z → Y) : Prop :=
  ∀ (ψ : Y → ℝ) (c : ℝ), (∀ y, 0 ≤ ψ y) → 0 ≤ c → (μ.ex fun p => ν.ex fun z => ψ (mix p z) ^ 2) ≤ c ^ 2 →
    NormLE μ q (fun p => ν.ex fun z => ψ (mix p z)) (C * c)

/-- By Minkowski's inequality, this passes to independent copies. -/
theorem Flattens.iid {μ : Law P} {ν : Law Z} {mix : P → Z → Y} (h : Flattens q C μ ν mix) (hq : 1 ≤ q) (hC : 0 ≤ C)
    (n : ℕ) : Flattens q (C ^ n) (μ.iid (Fin n)) (ν.iid (Fin n)) fun p z i => mix (p i) (z i) := by
  induction n with
  | zero =>
    intro ψ c hψ hc le
    have e (p : Fin 0 → P) (z : Fin 0 → Z) : (fun i => mix (p i) (z i)) = Fin.elim0 := funext fun i => i.elim0
    simp only [e, Law.ex_const, pow_zero, one_mul] at le ⊢
    exact (NormLE.const hq (hψ _)).trans (le_of_sq_le_sq le hc)
  | succ n ih =>
    intro ψ c hψ hc le
    have cons {A : Type} (ρ : Law A) (φ : (Fin (n + 1) → A) → ℝ) :
        (ρ.iid (Fin (n + 1))).ex φ = ρ.ex fun a => (ρ.iid (Fin n)).ex fun x => φ (Fin.cons a x) := by
      rw [Law.iid, Law.pi_finCons]; rfl
    have e (p₀ : P) (p : Fin n → P) (z₀ : Z) (z : Fin n → Z) :
        (fun i => mix ((Fin.cons p₀ p : _ → P) i) ((Fin.cons z₀ z : _ → Z) i)) =
          (Fin.cons (mix p₀ z₀) fun i => mix (p i) (z i) : _ → Y) := funext (Fin.cases rfl fun _ => rfl)
    -- The norm of `ψ` when its first coordinate is `y`.
    let g (y : Y) : ℝ := √((μ.iid (Fin n)).ex fun p => (ν.iid (Fin n)).ex fun z =>
      ψ (Fin.cons y fun i => mix (p i) (z i)) ^ 2)
    have g_sq (y : Y) : g y ^ 2 = _ := Real.sq_sqrt (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _)
    have first := (h g c (fun _ => Real.sqrt_nonneg _) hc (by
      simp only [cons, e] at le
      simp only [g_sq]
      exact (μ.ex_congr fun _ => Law.ex_comm ..).trans_le le)).const_mul (pow_nonneg hC n)
    have rest (p₀ : P) := NormLE.ex ν fun z₀ =>
      ih (fun y => ψ (Fin.cons (mix p₀ z₀) y)) (g (mix p₀ z₀)) (fun _ => hψ _) (Real.sqrt_nonneg _) (g_sq _).ge
    rw [pow_succ, mul_assoc]
    refine ⟨hq, fun _ => Law.ex_nonneg _ _ fun _ => hψ _, first.bound_nonneg, le_trans ?_ first.le⟩
    simp only [cons, e]
    exact μ.ex_mono fun p₀ => by simpa only [Law.ex_const_mul] using (rest p₀).le

/-- A pair of blocks: `p.2` in the safe place `p.1`, and the noise `z` in the other. -/
def mixPair (p : Bool × X) (z : X) : Bool → X := fun b => if b = p.1 then p.2 else z

/-- The two one-variable averages of a function are orthogonal, apart from their common mean. -/
theorem sq_marginals_le (μ : Law X) (f : X → X → ℝ) :
    (μ.ex fun x => μ.ex (f x) ^ 2) + (μ.ex fun y => (μ.ex fun x => f x y) ^ 2) - (μ.ex fun x => μ.ex (f x)) ^ 2 ≤
      μ.ex fun x => μ.ex fun y => f x y ^ 2 := by
  have h : μ.variance (fun y => μ.ex fun x => f x y) ≤ μ.ex fun x => μ.variance (f x) := by
    simp only [Law.variance]
    rw [μ.ex_comm μ fun x y => (f x y - μ.ex (f x)) ^ 2, μ.ex_comm μ fun y x => f x y]
    exact μ.ex_mono fun y => by simpa only [Law.ex_sub] using μ.ex_sq_le fun x => f x y - μ.ex (f x)
  simp only [Law.variance_eq, Law.ex_sub] at h
  rw [μ.ex_comm μ fun y x => f x y] at h
  linarith

/-- One pair. A value far above the mean gains at most a factor `13 / 9` from the larger exponent, and pays for it with
its contribution to the variance. -/
theorem flattens_pair [Fintype X] [Nonempty X] {δ : ℝ} (hδ : 0 ≤ δ) (short : (Fintype.card X : ℝ) ^ δ ≤ 13 / 9) :
    Flattens (2 + δ) (3 ^ δ) (unif (Bool × X)) (unif X) mixPair := by
  intro ψ c hψ hc le
  let μ := unif X
  let f (x y : X) : ℝ := ψ (mixPair (false, x) y)
  have swap (x y : X) : mixPair (true, y) x = mixPair (false, x) y := funext fun b => by cases b <;> rfl
  simp only [ex_unif_pair, ex_unif_bool, swap] at le
  rw [μ.ex_comm μ fun y x => f x y ^ 2] at le
  have square : (μ.ex fun x => μ.ex fun y => f x y ^ 2) ≤ c ^ 2 := by linarith
  have mean : (μ.ex fun x => μ.ex (f x)) ≤ c :=
    (NormLE.two (μ := μ.prod μ) (f := fun p => f p.1 p.2) (fun _ => hψ _) hc square).ex_le
  have K0 : 0 ≤ (3 * c) ^ δ := Real.rpow_nonneg (by positivity) δ
  have marginal (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (hm : μ.ex g ≤ c) :
      (μ.ex fun x => g x ^ δ * g x ^ 2) ≤ (3 * c) ^ δ * (2 * (μ.ex fun x => g x ^ 2) - μ.ex g ^ 2) := by
    have pointwise (x : X) : g x ^ δ * g x ^ 2 ≤ (3 * c) ^ δ * (g x ^ 2 + (g x - μ.ex g) ^ 2) := by
      rcases le_total (g x) (3 * c) with small | large
      · exact mul_le_mul (Real.rpow_le_rpow (hg x) small hδ) (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) K0
      have top : g x ≤ Fintype.card X * (3 * c) :=
        (le_card_mul_ex hg x).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      have gain : g x ^ δ ≤ 13 / 9 * (3 * c) ^ δ := (Real.rpow_le_rpow (hg x) top hδ).trans <| by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]; gcongr
      have far : (2 / 3 * g x) ^ 2 ≤ (g x - μ.ex g) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_right gain (sq_nonneg (g x)), mul_le_mul_of_nonneg_left far K0]
    refine (μ.ex_mono pointwise).trans_eq ?_
    rw [Law.ex_const_mul, Law.ex_add, ← Law.variance, Law.variance_eq]
    ring
  refine .two_add hδ (by norm_num) (fun _ => Law.ex_nonneg _ _ fun _ => hψ _) hc ?_
  have h₀ := marginal (fun x => μ.ex (f x)) (fun _ => Law.ex_nonneg _ _ fun _ => hψ _) mean
  have h₁ := marginal (fun y => μ.ex fun x => f x y) (fun _ => Law.ex_nonneg _ _ fun _ => hψ _)
    ((Law.ex_comm ..).trans_le mean)
  rw [μ.ex_comm μ fun y x => f x y] at h₁
  simp only [ex_unif_pair, ex_unif_bool, swap]
  linarith [mul_le_mul_of_nonneg_left ((sq_marginals_le μ f).trans square) K0]

end OneWayHelp
