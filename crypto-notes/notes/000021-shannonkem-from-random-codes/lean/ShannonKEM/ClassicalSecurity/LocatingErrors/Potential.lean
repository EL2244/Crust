import ShannonKEM.ClassicalSecurity.LocatingErrors.AdaptiveRuns
/-!
# The stack and its potential

The solver's stack is one of a nested sequence of random sets of columns, selected by a *height*. Before
each run the height falls by `D`, and the sets above it are drawn again. If the run accepts, the height
rises by `K`. An ideal run accepts with probability `p₁` if the stack is free of errors, and with the
smaller probability `p₀` if it is not.

The potential has a factor `1 - u` for each height up to the present one at which the stack is free of
errors, and a factor `1 + u` for each other height. Its mean shrinks in every run (`potential_shrinks`),
and it is small only if the stack is full and free of errors (`pow_le_stackPotential`). A full stack
rarely leaves many columns for the final linear system (`pr_manyLeft_le`).
-/
noncomputable section
namespace ShannonKEM.Search
open Classical Sum
variable {κ Ξ Θ : Type} {h l D K : ℕ} {u m p₀ p₁ k : ℚ} {good good' : ℕ → Prop}

theorem one_sub_mul_le_pow (hu : u ≤ 1) (n : ℕ) : 1 - n * u ≤ (1 - u) ^ n := by
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -u) (by linarith) n

/-! ## Products over heights -/

/-- The product, over the heights from 1 to `l`, of `1 - u` for a good height and `1 + u` for any
other. -/
def heightProduct (u : ℚ) (good : ℕ → Prop) : ℕ → ℚ
  | 0 => 1
  | l + 1 => (if good (l + 1) then 1 - u else 1 + u) * heightProduct u good l

theorem heightProduct_congr (same : ∀ j ≤ l, good j ↔ good' j) :
    heightProduct u good l = heightProduct u good' l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [heightProduct, heightProduct, ih fun j _ => same j (by omega), propext (same _ le_rfl)]

theorem heightProduct_add_of_good (anti : Antitone good) (j : ℕ) (top : good (l + j)) :
    heightProduct u good (l + j) = (1 - u) ^ j * heightProduct u good l := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc] at top ⊢
    rw [heightProduct, ite_eq_left top, ih (anti (Nat.le_succ _) top)]
    ring

theorem heightProduct_add_of_not_good (anti : Antitone good) (bad : ¬ good l) (j : ℕ) :
    heightProduct u good (l + j) = (1 + u) ^ j * heightProduct u good l := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, heightProduct, ite_eq_right fun top => bad (anti (by omega) top), ih]
    ring

/-- A push by `j` heights, from a stack without errors, takes at least this fraction off the mean of the
potential, where `w = j u`. The second term is for the risk of pushing an error. -/
def pushGain (m u w : ℚ) : ℚ := w - (m + 1 / 2) * (w * (w + u))

section
variable (hu : 0 ≤ u ∧ u ≤ 1)
include hu

theorem heightProduct_nonneg (l : ℕ) : 0 ≤ heightProduct u good l := by
  induction l with
  | zero => exact zero_le_one
  | succ l ih => exact mul_nonneg (by split <;> linarith [hu.1, hu.2]) ih

theorem pow_mul_le_heightProduct (j : ℕ) :
    (1 - u) ^ j * heightProduct u good l ≤ heightProduct u good (l + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, heightProduct, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hu.2)).trans
      (mul_le_mul_of_nonneg_right (by split <;> linarith [hu.1]) (heightProduct_nonneg hu _))

theorem pow_le_heightProduct {j : ℕ} (le : l ≤ j) : (1 - u) ^ j ≤ heightProduct u good l :=
  (pow_le_pow_of_le_one (sub_nonneg.2 hu.2) (sub_le_self 1 hu.1) le).trans
    (by simpa [heightProduct] using pow_mul_le_heightProduct (good := good) (l := 0) hu l)

/-- Let the heights above `l` be random, each of them the first bad one with probability at most `u m`.
Then `j` more heights lower the mean of the product by the fraction `pushGain`. -/
theorem avg_heightProduct_le [Finite Θ] [Nonempty Θ] {good : Θ → ℕ → Prop} {P : ℚ} (hm : 1 / 2 ≤ m)
    (anti : ∀ Z, Antitone (good Z)) (start : ∀ Z, heightProduct u (good Z) l = P)
    (risk : ∀ j : ℕ, (Pr fun Z => ¬ good Z (l + j)) ≤ j * u * m) (j : ℕ) (short : j * u ≤ 1) :
    (avg fun Z => heightProduct u (good Z) (l + j)) ≤ (1 - pushGain m u (j * u)) * P := by
  have hP : 0 ≤ P := start ofNonempty ▸ heightProduct_nonneg hu l
  have u₀ := hu.1
  induction j with
  | zero => exact avg_le_const fun Z => by simp [start, pushGain]
  | succ j ih =>
    have likely := risk (j + 1)
    simp only [Pr, ind_not, avg_sub, avg_const] at likely
    push_cast at short likely ⊢
    have oneMore (Z) : heightProduct u (good Z) (l + (j + 1)) =
        (1 + u) * heightProduct u (good Z) (l + j) -
          2 * u * P * (1 - u) ^ j * ind (good Z (l + (j + 1))) := by
      rw [← add_assoc, heightProduct, ind]
      split_ifs with top
      · rw [heightProduct_add_of_good (anti Z) j (anti Z (Nat.le_succ _) top), start]
        ring
      · ring
    have saved : (1 - j * u) * (1 - (j + 1) * u * m) ≤
        (1 - u) ^ j * avg fun Z => ind (good Z (l + (j + 1))) :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (one_sub_mul_le_pow hu.2 j) (avg_nonneg fun _ => ind_nonneg _))
    have before := mul_le_mul_of_nonneg_left (ih (by linarith)) (show 0 ≤ 1 + u by linarith)
    have m₀ := sub_nonneg.2 hm
    have : 0 ≤ u * P * u := by positivity
    have : 0 ≤ u * P * (m - 1 / 2) * (j * u * (j * u + u)) := by positivity
    rw [avg_congr oneMore, avg_sub, avg_mul, avg_mul]
    unfold pushGain at before ⊢
    linarith [mul_le_mul_of_nonneg_left saved (mul_nonneg u₀ hP)]

end

/-! ## The stack -/

/-- A column has one coin for each height from 0 to `h`. -/
abbrev ColumnCoins (h : ℕ) (Ξ : Type) : Type := Fin (h + 1) → Ξ

/-- The height, and the coins of all columns. -/
abbrev StackState (κ : Type) (h : ℕ) (Ξ : Type) : Type := ℕ × (κ → ColumnCoins h Ξ)

variable (heads : Ξ → Prop) (e : κ → Bit)

/-- A column is on the stack of height `l` if one of its coins below `l` shows heads. -/
def OnStack (s : ColumnCoins h Ξ) (l : ℕ) : Prop := ∃ i : Fin (h + 1), i < l ∧ heads (s i)

/-- The columns on the present stack. -/
def Stacked (a : StackState κ h Ξ) (c : κ) : Prop := OnStack heads (a.2 c) a.1

/-- Keep the coins `s` below the height `l`, and go on with the new coins `z`. -/
def redrawAbove (l : ℕ) (s z : ColumnCoins h Ξ) (i : Fin (h + 1)) : Ξ :=
  if i < l then s i else z ⟨i - l, by omega⟩

/-- Lower the height by `D`, and take the coins above it from `Z`. -/
def popStack (D : ℕ) (a : StackState κ h Ξ) (Z : κ → ColumnCoins h Ξ) : StackState κ h Ξ :=
  (a.1 - D, fun c => redrawAbove (a.1 - D) (a.2 c) (Z c))

/-- Raise the height by `K`. -/
def pushStack (K : ℕ) (a : StackState κ h Ξ) : StackState κ h Ξ := (a.1 + K, a.2)

/-- The stack of height `l` has none of the errors `e`. -/
def ErrorFreeAt (S : κ → ColumnCoins h Ξ) (l : ℕ) : Prop := ∀ c, e c = 1 → ¬ OnStack heads (S c) l

/-- The potential of a state. -/
def stackPotential (u : ℚ) (a : StackState κ h Ξ) : ℚ := heightProduct u (ErrorFreeAt heads e a.2) a.1

/-- The acceptance probability of an ideal run. -/
def idealAcceptance (p₀ p₁ : ℚ) (a : StackState κ h Ξ) : ℚ :=
  if ErrorFreeAt heads e a.2 a.1 then p₁ else p₀

/-- More than `n` columns without errors are missing from the full stack. -/
def ManyLeft [Fintype κ] (n : ℕ) (S : κ → ColumnCoins h Ξ) : Prop :=
  (n : ℚ) < ∑ c, ind (e c ≠ 1 ∧ ¬ OnStack heads (S c) (h + 1))

/-- The coins `A` for the errors, and the coins `B` for the other columns. -/
def mixCoins (A B : κ → Θ) (c : κ) : Θ := if e c = 1 then A c else B c

variable {heads e}

theorem OnStack.mono {s : ColumnCoins h Ξ} {j : ℕ} (on : OnStack heads s l) (le : l ≤ j) :
    OnStack heads s j := on.imp fun _ coin => ⟨coin.1.trans_le le, coin.2⟩

theorem onStack_redrawAbove (j : ℕ) (s z : ColumnCoins h Ξ) :
    OnStack heads (redrawAbove l s z) j ↔
      OnStack heads s (min j l) ∨ OnStack heads z (min j (h + 1) - l) := by
  constructor
  · rintro ⟨i, below, coin⟩
    by_cases old : i.1 < l
    · exact .inl ⟨i, by omega, by rwa [redrawAbove, ite_eq_left old] at coin⟩
    · exact .inr ⟨⟨i - l, by omega⟩, by dsimp only; omega, by rwa [redrawAbove, ite_eq_right old] at coin⟩
  · rintro (⟨i, below, coin⟩ | ⟨i, below, coin⟩)
    · exact ⟨i, by omega, by rwa [redrawAbove, ite_eq_left (by omega)]⟩
    · exact ⟨⟨l + i, by omega⟩, by dsimp only; omega, by simpa [redrawAbove] using coin⟩

theorem errorFreeAt_antitone (S : κ → ColumnCoins h Ξ) : Antitone (ErrorFreeAt heads e S) :=
  fun _ _ le free c error on => free c error (on.mono le)

theorem errorFreeAt_redrawAbove {j : ℕ} (le : j ≤ l) (S Z : κ → ColumnCoins h Ξ) :
    ErrorFreeAt heads e (fun c => redrawAbove l (S c) (Z c)) j ↔ ErrorFreeAt heads e S j := by
  have same (s z : ColumnCoins h Ξ) : OnStack heads (redrawAbove l s z) j ↔ OnStack heads s j := by
    rw [onStack_redrawAbove, min_eq_left le]
    exact or_iff_left fun ⟨_, below, _⟩ => by omega
  simp only [ErrorFreeAt, same]

/-- The potential is at least `(1 - u) ^ h`, unless the stack is full and free of errors. -/
theorem pow_le_stackPotential (hu : 0 ≤ u ∧ u ≤ 1) {a : StackState κ h Ξ}
    (unfinished : ¬ (h < a.1 ∧ ErrorFreeAt heads e a.2 a.1)) :
    (1 - u) ^ h ≤ stackPotential heads e u a := by
  obtain ⟨l, S⟩ := a
  rcases le_or_gt l h with low | full
  · exact pow_le_heightProduct hu low
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show h + 1 ≤ l from full)
  have spoiled : ¬ ErrorFreeAt heads e S (h + 1) := fun free =>
    unfinished ⟨full, fun c error ⟨i, _, coin⟩ => free c error ⟨i, i.2, coin⟩⟩
  rw [stackPotential, heightProduct_add_of_not_good (errorFreeAt_antitone S) spoiled, heightProduct,
    ite_eq_right spoiled, ← mul_assoc, ← pow_succ]
  exact (pow_le_heightProduct hu le_rfl).trans
    (le_mul_of_one_le_left (heightProduct_nonneg hu h) (one_le_pow₀ (by linarith [hu.1])))

/-! ## The potential shrinks -/

/-- With pushes by `K` and pops by `D`, a run multiplies the mean of the potential by at most `k`. -/
structure Drifts (u m p₀ p₁ k : ℚ) (K D : ℕ) : Prop where
  short_push : K * u ≤ 1
  /-- Without an error on the stack, the pushes outweigh the pop. -/
  rises : 1 - p₁ * pushGain m u (K * u) ≤ k * (1 - D * u)
  /-- With one, the pop outweighs the pushes. -/
  falls : 1 + p₀ * (K * u + K * u * (K * u)) ≤ k * (1 + D * u)

variable [Fintype κ] [Finite Ξ] [Nonempty Ξ]

theorem avg_coordinate [Finite Θ] [Nonempty Θ] (c : κ) (f : Θ → ℚ) :
    (avg fun Z : κ → Θ => f (Z c)) = avg f := by
  rw [avg_set c]
  simp only [Function.update_self, avg_const]

/-- A push by `j` heights brings in an error only if one of `t j` coins shows heads. -/
theorem pr_push_error_le {t : ℕ} (errors : Nat.card {c // e c = 1} = t) {S : κ → ColumnCoins h Ξ}
    (free : ErrorFreeAt heads e S l) (j : ℕ) :
    (Pr fun Z : κ → ColumnCoins h Ξ =>
      ¬ ErrorFreeAt heads e (fun c => redrawAbove l (S c) (Z c)) (l + j)) ≤ j * (t * Pr heads) := by
  refine (union (c := Pr heads) (fun (p : {c // e c = 1} × Fin j) (Z : κ → ColumnCoins h Ξ) =>
    ∃ inside : p.2 < h + 1, heads (Z p.1 ⟨p.2, inside⟩)) (fun Z spoiled => ?_) fun p => ?_).trans_eq ?_
  · by_contra tails
    refine spoiled fun c error on => ?_
    rcases (onStack_redrawAbove ..).1 on with old | ⟨i, below, coin⟩
    · exact free c error (old.mono (min_le_right ..))
    · exact tails ⟨(⟨c, error⟩, ⟨i, by omega⟩), i.2, coin⟩
  · by_cases inside : p.2 < h + 1
    · exact (avg_le fun Z => ind_le fun coin => coin.2).trans_eq
        ((avg_coordinate p.1.1 fun s : ColumnCoins h Ξ => ind (heads (s ⟨p.2, inside⟩))).trans
          (avg_coordinate _ fun x => ind (heads x)))
    · exact avg_le_const fun Z =>
        (ind_neg fun coin => inside coin.1).trans_le (avg_nonneg fun _ => ind_nonneg _)
  · rw [cast_card_prod, Nat.card_fin, errors]
    ring

/-- **One ideal run multiplies the mean of the potential by at most `k`.** -/
theorem potential_shrinks {t : ℕ} (hu : 0 ≤ u ∧ u ≤ 1) (hm : 1 / 2 ≤ m)
    (errors : Nat.card {c // e c = 1} = t) (rare : t * Pr heads ≤ u * m)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hk : 0 ≤ k) (drifts : Drifts u m p₀ p₁ k K D)
    (a : StackState κ h Ξ) :
    meanAfterRuns (popStack D) (pushStack K) (idealAcceptance heads e p₀ p₁)
      (stackPotential heads e u) 1 a ≤ k * stackPotential heads e u a := by
  obtain ⟨l, S⟩ := a
  -- `P` is the potential after the pop.
  obtain ⟨P, hP⟩ : ∃ P, heightProduct u (ErrorFreeAt heads e S) (l - D) = P := ⟨_, rfl⟩
  have P₀ : 0 ≤ P := hP ▸ heightProduct_nonneg hu _
  have popped (Z : κ → ColumnCoins h Ξ) :
      heightProduct u (ErrorFreeAt heads e fun c => redrawAbove (l - D) (S c) (Z c)) (l - D) = P :=
    (heightProduct_congr fun j le => errorFreeAt_redrawAbove le S Z).trans hP
  simp only [meanAfterRuns, idealAcceptance, stackPotential, popStack, pushStack,
    errorFreeAt_redrawAbove le_rfl, popped]
  rw [avg_add, avg_const, avg_mul]
  split_ifs with free
  · -- No error is on the stack: the push lowers the potential, and the pop may have raised it.
    have push := avg_heightProduct_le hu hm (fun Z => errorFreeAt_antitone _) popped
      (fun j => (pr_push_error_le errors free j).trans (by rw [mul_assoc]; gcongr _ * ?_))
      K drifts.short_push
    have pop : (1 - D * u) * P ≤ heightProduct u (ErrorFreeAt heads e S) l := by
      refine (mul_le_mul_of_nonneg_right (one_sub_mul_le_pow hu.2 D) P₀).trans ?_
      rcases le_total D l with high | low
      · simpa only [hP, Nat.sub_add_cancel high] using
          pow_mul_le_heightProduct (good := ErrorFreeAt heads e S) (l := l - D) hu D
      · rw [← hP, Nat.sub_eq_zero_of_le low, heightProduct, mul_one]
        exact pow_le_heightProduct hu low
    linarith [mul_le_mul_of_nonneg_left push hp₁, mul_le_mul_of_nonneg_left pop hk,
      mul_le_mul_of_nonneg_left drifts.rises P₀]
  · -- An error is on the stack: the pop has lowered the potential, and the push raises it.
    have high : D ≤ l := not_lt.1 fun low => free fun _ _ ⟨_, below, _⟩ => by omega
    have pop := heightProduct_add_of_not_good (u := u) (errorFreeAt_antitone S) free D
    rw [Nat.sub_add_cancel high, hP] at pop
    have push (Z : κ → ColumnCoins h Ξ) := (heightProduct_add_of_not_good (errorFreeAt_antitone _)
      (mt (errorFreeAt_redrawAbove le_rfl S Z).1 free) K).trans (congrArg _ (popped Z))
    rw [avg_congr push, avg_const, pop]
    have bernoulli := one_add_mul_le_pow (a := u) (by linarith [hu.1]) D
    linarith [mul_le_mul_of_nonneg_left (pow_up hu.1 K drifts.short_push) (mul_nonneg hp₀ P₀),
      mul_le_mul_of_nonneg_left bernoulli (mul_nonneg hk P₀),
      mul_le_mul_of_nonneg_left drifts.falls P₀]

/-! ## Few columns are left -/

/-- Uniform coins stay uniform when some of them are drawn again. -/
theorem avg_redrawAbove (f : (κ → ColumnCoins h Ξ) → ℚ) :
    (avg fun S : κ → ColumnCoins h Ξ => avg fun Z : κ → ColumnCoins h Ξ =>
      f fun c => redrawAbove l (S c) (Z c)) = avg f := by
  let source (i : Fin (h + 1)) : Fin (h + 1) ⊕ Fin (h + 1) :=
    if i < l then inl i else inr ⟨i - l, by omega⟩
  have distinct (i j) (same : source i = source j) : i = j := by
    by_cases hi : i.1 < l <;> by_cases hj : j.1 < l <;> simp [source, hi, hj] at same <;> omega
  have oneColumn : Unif fun p : ColumnCoins h Ξ × ColumnCoins h Ξ => redrawAbove l p.1 p.2 := by
    intro f
    rw [← unif_restrict (X := Ξ) distinct f, avg_elim, avg_prod]
    refine avg_congr fun s => avg_congr fun z => congrArg f (funext fun i => ?_)
    simp only [redrawAbove, source]
    split <;> rfl
  rw [← oneColumn.pi f, avg_zip]

theorem avg_mixCoins [Finite Θ] [Nonempty Θ] (e : κ → Bit) (f : (κ → Θ) → ℚ) :
    avg f = avg fun A => avg fun B => f (mixCoins e A B) := by
  let swap (p : (κ → Θ) × (κ → Θ)) := (mixCoins e p.1 p.2, mixCoins e p.2 p.1)
  have twice (p) : swap (swap p) = p := by
    ext c <;> simp only [swap, mixCoins] <;> split <;> rfl
  simpa only [avg_prod, avg_const] using (avg_inv swap swap twice twice fun p => f p.1).symm

/-- Ideal runs read only the coins of the errors. So the coins of the other columns stay uniform. -/
theorem avg_meanAfterRuns_manyLeft (most n l : ℕ) :
    (avg fun S : κ → ColumnCoins h Ξ => meanAfterRuns (popStack D) (pushStack K)
      (idealAcceptance heads e p₀ p₁) (fun a => ind (ManyLeft heads e most a.2)) n (l, S)) =
        Pr (ManyLeft (h := h) heads e most) := by
  -- This holds even for fixed coins `A` of the errors.
  rw [avg_mixCoins e]
  refine (avg_congr fun A => ?_).trans (avg_const _)
  induction n generalizing l A with
  | zero =>
    refine avg_congr fun B => congrArg (fun z => ind (_ < z)) (Fintype.sum_congr _ _ fun c => ?_)
    exact ind_congr (and_congr_right fun other => by simp only [mixCoins, ite_eq_right other])
  | succ n ih =>
    have pop (B Z Z' : κ → ColumnCoins h Ξ) : popStack D (l, mixCoins e A B) (mixCoins e Z Z') =
        (l - D, mixCoins e (fun c => redrawAbove (l - D) (A c) (Z c))
          fun c => redrawAbove (l - D) (B c) (Z' c)) :=
      Prod.ext rfl (funext fun c => by simp only [popStack, mixCoins]; split <;> rfl)
    have blind (A B : κ → ColumnCoins h Ξ) (j) :
        idealAcceptance heads e p₀ p₁ (j, mixCoins e A B) = idealAcceptance heads e p₀ p₁ (j, A) :=
      if_congr (forall₂_congr fun c error => by simp only [mixCoins, ite_eq_left error]) rfl rfl
    simp only [meanAfterRuns]
    rw [avg_congr fun B => avg_mixCoins e _, avg_comm]
    refine (avg_congr fun Z => ?_).trans (avg_const _)
    simp only [pop, blind, pushStack]
    generalize (fun c => redrawAbove (l - D) (A c) (Z c)) = A'
    generalize idealAcceptance heads e p₀ p₁ (l - D, A') = p
    generalize meanAfterRuns (A := StackState κ h Ξ) (popStack D) (pushStack K) _ _ n = rest at ih ⊢
    rw [avg_redrawAbove fun B =>
      p * rest (l - D + K, mixCoins e A' B) + (1 - p) * rest (l - D, mixCoins e A' B),
      avg_add, avg_mul, avg_mul, ih, ih]
    ring

/-- The variance of the mean of independent samples from the unit interval. -/
theorem deviation_sampleMean_le [Nonempty κ] [Finite Θ] [Nonempty Θ] {ψ : Θ → ℚ}
    (hψ : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) :
    meanSquareDeviation (fun G : κ → Θ => avg fun i => ψ (G i)) (avg ψ) ≤ 1 / 4 * (Nat.card κ : ℚ)⁻¹ := by
  have centered (G : κ → Θ) : (avg fun i => ψ (G i)) - avg ψ = avg fun i => ψ (G i) - avg ψ := by
    rw [avg_sub, avg_const]
  -- Expand the square into pairs `i`, `j`. Only those with `j = i` contribute.
  simp only [meanSquareDeviation, centered]
  rw [avg_congr fun G => (avg_mul' ..).symm, avg_comm]
  refine avg_le_const fun i => ?_
  rw [avg_congr fun G => (avg_mul ..).symm, avg_comm, ← avg_eq i, ← avg_mul]
  refine avg_le fun j => ?_
  rw [avg_set i]
  refine avg_le_const fun G => ?_
  by_cases same : j = i
  · simpa only [same, Function.update_self, ind_pos trivial, ← var_eq, mul_one] using var_le hψ
  · simp [same, ind_neg, avg_mul', avg_sub, avg_const]

/-- A column misses the full stack with probability at most `p`. By Chebyshev's inequality, a fraction
above `p + g` rarely does. -/
theorem pr_manyLeft_le [Nonempty κ] {most : ℕ} {p g tail : ℚ} (missed : (1 - Pr heads) ^ (h + 1) ≤ p)
    (hg : 0 < g) (room : (p + g) * (Nat.card κ : ℚ) ≤ most)
    (chebyshev : 1 ≤ 4 * (Nat.card κ : ℚ) * (g * g) * tail) :
    Pr (ManyLeft (h := h) heads e most) ≤ tail := by
  let left (s : ColumnCoins h Ξ) := ind (¬ OnStack heads s (h + 1))
  have mean : avg left ≤ p := by
    have allTails := avg_all (κ := Fin (h + 1)) (fun _ x => ¬ heads x) (1 - Pr heads) fun _ => by
      simp only [ind_not, avg_sub, avg_const, Pr]
    rw [Nat.card_fin] at allTails
    exact (avg_le fun s => ind_le fun off i coin => off ⟨i, i.2, coin⟩).trans (allTails.trans_le missed)
  have columns := cast_card_pos (α := κ)
  have far (S : κ → ColumnCoins h Ξ) (many : ManyLeft heads e most S) :
      g ≤ (avg fun c => left (S c)) - avg left := by
    have total : (most : ℚ) ≤ ∑ c, left (S c) :=
      (le_of_lt many).trans (Finset.sum_le_sum fun c _ => ind_le And.right)
    rw [sum_avg, mul_comm] at total
    linarith [le_of_mul_le_mul_right (room.trans total) columns]
  have bound := (markov (fun _ => mul_self_nonneg _) fun S many =>
    mul_self_le_mul_self hg.le (far S many)).trans (deviation_sampleMean_le (ψ := left) fun _ => ind_01 _)
  rw [le_mul_inv_iff₀ columns] at bound
  exact le_of_mul_le_mul_left (a := (Nat.card κ : ℚ) * (g * g)) (by linarith) (by positivity)

end ShannonKEM.Search
