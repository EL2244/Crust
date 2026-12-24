import SearchToDecision.Analysis.Noise

/-!
# Two idle columns can stand for one step

Let a function ignore two columns `a` and `b`. Their difference is then a free random direction, and averaging the function
along that direction is like a step of `T`. If a monomial map puts any multiple of any column in the place of `b`, the new
direction is as good as independent of the old one. So the result survives averaging over such maps, and `b` need not be marked.
This is the last part of (f) in the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Matrix

variable {F ρ ι : Type} {ψ : Matrix ρ ι F → ℝ} {I J : Finset ι} {a b : ι}

/-- `ψ` does not depend on the columns in `I`. -/
def Ignores (ψ : Matrix ρ ι F → ℝ) (I : Finset ι) : Prop := DependsOn (fun columns => ψ (of columns)ᵀ) (↑I)ᶜ

theorem Ignores.eq (idle : Ignores ψ I) (Y Y' : Matrix ρ ι F) (same : ∀ j ∉ I, ∀ r, Y' r j = Y r j) : ψ Y' = ψ Y :=
  idle (x := Y'.col) (y := Y.col) fun j hj => funext (same j hj)

theorem Ignores.of_eq (eq : ∀ Y Y' : Matrix ρ ι F, (∀ j ∉ I, ∀ r, Y' r j = Y r j) → ψ Y' = ψ Y) : Ignores ψ I :=
  fun _ _ same => eq _ _ fun j hj => congrFun (same j hj)

theorem Ignores.subset (idle : Ignores ψ I) (sub : J ⊆ I) : Ignores ψ J := idle.mono (Set.compl_subset_compl.2 sub)

variable [Field F] [Fintype F] [Fintype ι]

/-- The mean of `ψ` after a random multiple of `d` has been added to each column. -/
def lineMean (d : ρ → F) (ψ : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := 𝔼 v : ι → F, ψ (Y + vecMulVec d v)

/-- The mean of `ψ` along the difference of the columns `a` and `b`. -/
def alongDifference (a b : ι) (ψ : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := lineMean (Y.col a - Y.col b) ψ Y

theorem Ignores.lineMean_eq (idle : Ignores ψ I) {d : ρ → F} {Y Y' : Matrix ρ ι F} (w : ι → F)
    (same : ∀ j ∉ I, ∀ r, Y' r j = Y r j + d r * w j) : lineMean d ψ Y' = lineMean d ψ Y := by
  refine Eq.trans (Law.ex_congr _ fun v => idle.eq _ _ fun j hj r => ?_) (mean_add_left w fun v => ψ (Y + vecMulVec d v))
  simp only [Matrix.add_apply, vecMulVec_apply, same j hj, Pi.add_apply, mul_add, add_assoc]

protected theorem Ignores.lineMean (idle : Ignores ψ I) (d : ρ → F) : Ignores (lineMean d ψ) I := .of_eq fun _ _ same =>
  idle.lineMean_eq 0 fun j hj r => by simp [same j hj]

variable [Fintype ρ]

protected theorem Ignores.T (idle : Ignores ψ I) (m : ℕ) : Ignores (T m ψ) I := .of_eq fun _ _ same =>
  Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => idle.eq _ _ fun j hj r => congrArg (· + _) (same j hj r)

theorem mean_lineMean (ψ : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : 𝔼 d, lineMean d ψ Y = T 1 ψ Y := (T_one ψ Y).symm

variable [DecidableEq ι]

/-- A step also changes the direction, but only by something that the step absorbs. -/
theorem Ignores.T_alongDifference (idle : Ignores ψ I) (ha : a ∈ I) (hb : b ∈ I) (m : ℕ) :
    T m (alongDifference a b ψ) = alongDifference a b (T m ψ) := funext fun Y => by
  simp only [T, alongDifference, lineMean, Law.ex_comm _ (unif (ι → F))]
  refine Law.ex_congr _ fun v => Law.ex_congr _ fun D => ?_
  let change (B : Matrix (Fin m) ι F) : Matrix (Fin m) ι F := .of fun i j => if j ∈ I then 0 else (B i a - B i b) * v j
  refine Eq.trans (Law.ex_congr _ fun B => idle.eq _ _ fun j hj r => ?_)
    (mean_of_leftInverse (fun B => B + change B) (fun B => B - change B) (fun B => by ext; simp [change, ha, hb])
      fun B => ψ (Y + vecMulVec (Y.col a - Y.col b) v + D * B))
  have product : (D * change B) r j = ((D * B) r a - (D * B) r b) * v j := by
    simp only [change, Matrix.mul_apply, of_apply, hj, ite_false, ← Finset.sum_sub_distrib, Finset.sum_mul, ← mul_sub, mul_assoc]
  simp only [Matrix.mul_add, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, col_apply, product]
  ring

/-- A column that a function otherwise ignores is an independent uniform vector. -/
theorem mean_idle_column (c : ι) (φ : (ρ → F) → Matrix ρ ι F → ℝ) (idle : ∀ d, Ignores (φ d) {c}) :
    𝔼 Y : Matrix ρ ι F, φ (Y.col c) Y = 𝔼 d, 𝔼 Y, φ d Y := calc
  _ = 𝔼 d : ρ → F, 𝔼 Y : Matrix ρ ι F, φ (Y.col c + d) Y := by
    refine ((Law.ex_congr _ fun d => ?_).trans (Law.ex_const _ _)).symm
    refine Eq.trans (Law.ex_congr _ fun Y => ?_) (mean_add_right (vecMulVec d (Pi.single c 1)) fun Y => φ (Y.col c) Y)
    rw [(idle _).eq Y (Y + vecMulVec d (Pi.single c 1)) fun j hj r => by simp [vecMulVec_apply, Finset.notMem_singleton.1 hj]]
    exact congrArg (φ · Y) (funext fun r => by simp [vecMulVec_apply])
  _ = _ := by
    rw [Law.ex_comm, Law.ex_comm (unif (ρ → F))]
    exact Law.ex_congr _ fun Y => mean_add_left (Y.col c) (φ · Y)

theorem mean_idle_pair (ne : b ≠ a) (φ : (ρ → F) → (ρ → F) → Matrix ρ ι F → ℝ) (idle : ∀ x y, Ignores (φ x y) I) (ha : a ∈ I)
    (hb : b ∈ I) : 𝔼 Y : Matrix ρ ι F, φ (Y.col a) (Y.col b) Y = 𝔼 y, 𝔼 x, 𝔼 Y, φ x y Y := by
  have one {c} (hc : c ∈ I) (x y) : Ignores (φ x y) {c} := (idle x y).subset (Finset.singleton_subset_iff.2 hc)
  refine (mean_idle_column b (fun y Y => φ (Y.col a) y Y) fun y => .of_eq fun Y Y' same => ?_).trans
    (Law.ex_congr _ fun y => mean_idle_column a (φ · y) fun x => one ha x y)
  exact ((one hb _ y).eq Y Y' same).trans (congrArg (φ · y Y) (funext (same a (Finset.notMem_singleton.2 ne.symm))))

/-- The correlation when the column `b` is rescaled by `l`. -/
theorem Ignores.correlation_rescaled (idle : Ignores ψ I) (ne : b ≠ a) (ha : a ∈ I) (hb : b ∈ I) (l : F) :
    𝔼 Y, T 1 ψ Y ^ 2 ≤ 𝔼 Y : Matrix ρ ι F, alongDifference a b ψ Y * lineMean (Y.col a - l • Y.col b) ψ Y := by
  refine le_of_le_of_eq ?_ (mean_idle_pair ne (fun x y Y => lineMean (x - y) ψ Y * lineMean (x - l • y) ψ Y)
    (fun x y _ _ same => congrArg₂ _ (idle.lineMean _ same) (idle.lineMean _ same)) ha hb).symm
  simp only [Law.ex_comm _ (unif (Matrix ρ ι F))]
  refine Law.ex_mono _ fun Y => ?_
  have shift (y : ρ → F) : 𝔼 x, lineMean (x - y) ψ Y * lineMean (x - l • y) ψ Y =
      𝔼 x, lineMean x ψ Y * lineMean (x + (1 - l) • y) ψ Y := by
    rw [← mean_add_right y]
    simp only [add_sub_assoc, sub_self, add_zero, sub_smul, one_smul]
  rw [Law.ex_congr _ shift, Law.ex_comm, ← mean_lineMean]
  by_cases one : 1 - l = 0
  · simpa only [one, zero_smul, add_zero, Law.ex_const, sq] using Law.ex_sq_le (unif _) (lineMean · ψ Y)
  · have free (x : ρ → F) : 𝔼 y : ρ → F, lineMean (x + (1 - l) • y) ψ Y = 𝔼 d, lineMean d ψ Y :=
      mean_of_leftInverse _ (fun d => (1 - l)⁻¹ • (d - x))
        (fun y => by rw [add_sub_cancel_left, inv_smul_smul₀ one]) (lineMean · ψ Y)
    simp only [Law.ex_const_mul, free, Law.ex_mul_const, sq, le_refl]

/-- The correlation when the column `b` is exchanged with `l` times a column `c` that is not idle. -/
theorem Ignores.correlation_exchanged (idle : Ignores ψ I) (ne : b ≠ a) (ha : a ∈ I) (hb : b ∈ I) {c : ι} (hc : c ∉ I) {l : F}
    (hl : l ≠ 0) :
    𝔼 Y : Matrix ρ ι F, alongDifference a b ψ Y * lineMean (Y.col a - l • Y.col c) ψ (Y.updateCol c (l⁻¹ • Y.col b)) =
      𝔼 Y, T 1 ψ Y ^ 2 := by
  refine (mean_idle_pair ne (fun x y Y => lineMean (x - y) ψ Y * lineMean (x - l • Y.col c) ψ (Y.updateCol c (l⁻¹ • y)))
    (fun x y => .of_eq fun Y Y' same => ?_) ha hb).trans ?_
  · refine congrArg₂ _ ((idle.lineMean _).eq Y Y' same) ?_
    rw [show Y'.col c = Y.col c from funext (same c hc)]
    exact (idle.lineMean _).eq _ _ fun j hj r => by simp only [updateCol_apply, same j hj]
  -- After a shift of the column `c` along the first direction, the second direction is free.
  have shift (y : ρ → F) :
      𝔼 x, 𝔼 Y : Matrix ρ ι F, lineMean (x - y) ψ Y * lineMean (x - l • Y.col c) ψ (Y.updateCol c (l⁻¹ • y)) =
        𝔼 x, 𝔼 Y : Matrix ρ ι F, lineMean x ψ Y * lineMean (y - l • Y.col c) ψ Y := by
    rw [← mean_add_right y]
    refine Law.ex_congr _ fun x => ?_
    rw [← mean_add_right (vecMulVec x (Pi.single c l⁻¹)), add_sub_cancel_right]
    refine Law.ex_congr _ fun Y => congrArg₂ _ (idle.lineMean_eq (Pi.single c l⁻¹) fun _ _ _ => rfl) ?_
    have direction : x + y - l • (Y + vecMulVec x (Pi.single c l⁻¹)).col c = y - l • Y.col c := funext fun r => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, col_apply, Matrix.add_apply, vecMulVec_apply, Pi.single_eq_same,
        smul_eq_mul]
      field
    rw [direction]
    refine idle.lineMean_eq (Pi.single c l⁻¹) fun j _ r => ?_
    obtain rfl | other := eq_or_ne j c
    · simp only [updateCol_self, Pi.sub_apply, Pi.smul_apply, col_apply, Pi.single_eq_same, smul_eq_mul]
      field
    · simp [other, vecMulVec_apply]
  rw [Law.ex_congr _ shift]
  simp only [Law.ex_comm _ (unif (Matrix ρ ι F)), Law.ex_mul_const, Law.ex_const_mul]
  exact Law.ex_congr _ fun Y => by rw [mean_sub_right (l • Y.col c) (lineMean · ψ Y), mean_lineMean, sq]

end SearchToDecision
