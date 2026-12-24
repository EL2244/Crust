import Toolkit.ErrorDistributions.CheapSampler.SignedMixtures
import Toolkit.ErrorDistributions.CheapSampler.Slots
import Toolkit.Statements.ErrorDistributions
/-!
# Shifting an error, or setting it

The reduction can do two things to a sample. It can shift the error, by adding a constant to the label. Or it can set
the error to a chosen value, by using an error-free sample in its place. It draws one such term for each sample, and for
decision it reverses the solver's answer once for each negative weight.
-/
namespace Toolkit.CheapSampler
noncomputable section
open Classical Law Matrix Finset
variable {R : Type} {n m J : ℕ}

/-- `(false, t)` is the shift by `t`, and `(true, x)` is the point mass at `x`. -/
abbrev Term (R : Type) := Bool × R

/-- For each sample, whether its weight is negative, and its term. -/
abbrev Terms (R : Type) (m : ℕ) := Fin m → Bool × Term R

/-- At most `J` of the terms are point masses. -/
abbrev Enough (J : ℕ) (τ : Terms R m) : Prop := count (fun i => (τ i).2.1) m ≤ J

/-- The product of the weights is negative. -/
abbrev reverses (τ : Terms R m) : Bool := negativeProduct univ fun i => (τ i).1

variable [CommRing R]

/-- The distribution that a term stands for, if the errors of the source are drawn from `ψ`. -/
def termLaw (ψ : Law R) (t : Term R) : Law R := ψ.map fun e => (if t.1 then 0 else e) + t.2

/-- What the terms do to the labels, and hence to the errors. -/
def moved (τ : Terms R m) (b : Fin (m + J) → R) : Fin m → R := fun i => b (slot J (fun i => (τ i).2.1) i) + (τ i).2.2

/-- The instance that the solver is given. -/
def applyTerms (τ : Terms R m) (x : Samples R (Fin (m + J)) (Fin n)) : Samples R (Fin m) (Fin n) :=
  (x.1.submatrix (slot J fun i => (τ i).2.1) id, moved τ x.2)

/-- The program for decision, with terms from `ω`. It rejects if it runs out of error-free samples. -/
def distinguish (ω : Law (Bool × Term R)) (D : Samples R (Fin m) (Fin n) → Law Bool)
    (x : Samples R (Fin (m + J)) (Fin n)) : Law Bool := do
  let τ ← ω.iid (Fin m)
  let accepts ← D (applyTerms τ x)
  pure (decide (Enough J τ) && xor (reverses τ) accepts)

/-- The program for search. It ignores the signs. -/
def find (ω : Law (Bool × Term R)) (S : Samples R (Fin m) (Fin n) → Law (Fin n → R))
    (x : Samples R (Fin (m + J)) (Fin n)) : Law (Fin n → R) := do
  let τ ← ω.iid (Fin m)
  S (applyTerms τ x)

/-! ## What the solver sees -/

/-- If there are enough error-free samples, the new errors are independent draws from the chosen terms. -/
theorem ex_moved_real (ψ : Law R) {τ : Terms R m} (enough : Enough J τ) (F : (Fin m → R) → ℝ) :
    ((withZeros (ψ.iid (Fin m)) J).ex fun e => F (moved τ e)) = (pi fun i => termLaw ψ (τ i).2).ex F := by
  unfold moved
  simp only [withZeros, termLaw, pi_map, ex_map, append_slot enough]

variable [Finite R]

/-- Uniform labels stay uniform. -/
theorem ex_moved_uniform (τ : Terms R m) (F : (Fin m → R) → ℝ) :
    ((unif (Fin (m + J) → R)).ex fun b => F (moved τ b)) = (unif _).ex F := by
  rw [← ex_unif_add_right (fun i => (τ i).2.2) F, ← uniform_comp (slot_injective (J := J) (marked := fun i => (τ i).2.1)),
    ex_map]
  rfl

/-- The matrix stays uniform, and the secret stays the same. -/
theorem ex_applyTerms (τ : Terms R m) (s : Fin n → R) (e : Fin (m + J) → R) (F : Samples R (Fin m) (Fin n) → ℝ) :
    ((unif _).ex fun A => F (applyTerms τ (A, A *ᵥ s + e))) = (unif _).ex fun A => F (A, A *ᵥ s + moved τ e) := by
  have distinct := slot_injective (J := J) (marked := fun i => (τ i).2.1)
  rw [← submatrix_uniform distinct (Function.injective_id (α := Fin n)), ex_map]
  exact ex_congr _ fun A => congrArg F (Prod.ext rfl (funext fun i => add_assoc _ _ _))

variable (ω : Law (Bool × Term R)) (ψ : Law R)

variable (J) in
/-- The paper's `E[S F · 1_{Z ≤ J}]`, where `F` is the mean of `G` for errors from the chosen terms. -/
def signedMean (G : (Fin m → R) → ℝ) : ℝ :=
  (ω.iid (Fin m)).ex fun τ => if Enough J τ then signOf (reverses τ) * (pi fun i => termLaw ψ (τ i).2).ex G else 0

omit [Finite R] in
variable (J) in
/-- It differs from `E[S F]` by at most the probability of running out of error-free samples. -/
theorem abs_le_signedMean {G : (Fin m → R) → ℝ} (bounded : ∀ e, |G e| ≤ 1) :
    |(ω.iid (Fin m)).ex fun τ => signOf (reverses τ) * (pi fun i => termLaw ψ (τ i).2).ex G|
      ≤ |signedMean J ω ψ G| + (ω.iid (Fin m)).pr fun τ => ¬ Enough J τ := by
  rw [← sub_le_iff_le_add', signedMean]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← ex_sub]
  refine (abs_ex_le _ _).trans (ex_mono _ fun τ => ?_)
  by_cases enough : Enough J τ
  · rw [ite_eq_left enough, ite_eq_right (not_not.2 enough), sub_self, abs_zero]
  · rw [ite_eq_right enough, ite_eq_left enough, sub_zero, abs_mul, abs_signOf, one_mul]
    exact (abs_ex_le _ _).trans (ex_le_const _ bounded)

/-! ## Decision -/

/-- The mean of the gap over a uniform secret, when the error is `e`. -/
def gapAtError (D : Samples R (Fin m) (Fin n) → Law Bool) (e : Fin m → R) : ℝ :=
  accAt (unif _) (unif _) D e - (unif _).ex (accAt (unif _) (unif _) D)

theorem abs_gapAtError_le (D : Samples R (Fin m) (Fin n) → Law Bool) (e) : |gapAtError D e| ≤ 1 :=
  abs_ex_sub_le_one (fun _ => ⟨ex_nonneg _ _ fun _ => acc_nonneg _ _, ex_le_const _ fun _ => acc_le_one _ _⟩) fun _ =>
    ⟨ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => acc_nonneg _ _,
      ex_le_const _ fun _ => ex_le_const _ fun _ => acc_le_one _ _⟩

theorem decision_adv_eq (χ : Law (Fin m → R)) (D) : (Plain R n m χ).adv D = |χ.ex (gapAtError D)| := by
  unfold gapAtError
  rw [ex_sub, ex_const]
  exact decision_adv _ _ χ D

omit [Finite R] in
theorem acc_distinguish (D : Samples R (Fin m) (Fin n) → Law Bool) (x : Samples R (Fin (m + J)) (Fin n)) :
    acc (distinguish ω D) x = (ω.iid (Fin m)).ex fun τ =>
      (if Enough J τ then 1 else 0) * ((1 - signOf (reverses τ)) / 2 + signOf (reverses τ) * acc D (applyTerms τ x)) := by
  rw [acc, distinguish, pr_bind']
  refine ex_congr _ fun τ => ?_
  have rejects := pr_not (D (applyTerms τ x)) (· = true)
  by_cases enough : Enough J τ
  · rw [ite_eq_left enough, decide_eq_true enough]
    cases reverses τ
    · simp [acc]
    · simpa [acc, pr_eq, sub_eq_add_neg] using rejects
  · rw [ite_eq_right enough, decide_eq_false enough]; simp

/-- For decision, the program's advantage is that signed mean of the solver's gap. -/
theorem advantage_distinguish (D : Samples R (Fin m) (Fin n) → Law Bool) :
    (Plain R n (m + J) (withZeros (ψ.iid _) J)).adv (distinguish ω D) = |signedMean J ω ψ (gapAtError D)| := by
  unfold gapAtError
  have accepts : accAt (unif _) (unif _) (distinguish (J := J) ω D) = fun e => (ω.iid (Fin m)).ex fun τ =>
      (if Enough J τ then 1 else 0) *
        ((1 - signOf (reverses τ)) / 2 + signOf (reverses τ) * accAt (unif _) (unif _) D (moved τ e)) := by
    funext e
    simp only [accAt, acc_distinguish, ex_comm (unif _) (ω.iid (Fin m)), ex_const_mul, ex_add, ex_const, ex_applyTerms]
  refine (decision_adv _ _ _ _).trans (congrArg _ ?_)
  rw [accepts, ex_comm, ex_comm (unif _), ← ex_sub]
  refine ex_congr _ fun τ => ?_
  by_cases enough : Enough J τ
  · simp only [ite_eq_left enough, ex_const_mul, ex_add, ex_sub, ex_const, ex_moved_real ψ enough, ex_moved_uniform]; ring
  · simp only [ite_eq_right enough, zero_mul, ex_const, sub_self]

/-! ## Search -/

/-- The probability that `S` finds the secret when the error is `e`. -/
def successAt (S : Samples R (Fin m) (Fin n) → Law (Fin n → R)) (e : Fin m → R) : ℝ :=
  (unif _).ex fun s => (unif _).ex fun A => (S (A, A *ᵥ s + e)).pr (· = s)

theorem successAt_nonneg (S : Samples R (Fin m) (Fin n) → Law (Fin n → R)) (e) : 0 ≤ successAt S e :=
  ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _

theorem abs_successAt_le (S : Samples R (Fin m) (Fin n) → Law (Fin n → R)) (e) : |successAt S e| ≤ 1 :=
  (abs_of_nonneg (successAt_nonneg S e)).trans_le (ex_le_const _ fun _ => ex_le_const _ fun _ => pr_le_one _ _)

theorem search_adv (χ : Law (Fin m → R)) (S) : (Plain R n m χ).search.adv S = χ.ex (successAt S) :=
  (noisySearch_adv _ _ _ S).trans (ex_reverse _ _ _ _)

/-- For search, the probability of success is not negative, so dropping the signs can only help. -/
theorem advantage_find (S : Samples R (Fin m) (Fin n) → Law (Fin n → R)) :
    |signedMean J ω ψ (successAt S)| ≤ (Plain R n (m + J) (withZeros (ψ.iid _) J)).search.adv (find ω S) := by
  have succeeds : successAt (find (J := J) ω S) = fun e => (ω.iid (Fin m)).ex fun τ => successAt S (moved τ e) := by
    funext e
    simp only [successAt, find, pr_bind', ex_comm (unif _) (ω.iid (Fin m))]
    exact ex_congr _ fun τ => ex_congr _ fun s => ex_applyTerms τ s e fun x => (S x).pr (· = s)
  rw [search_adv, succeeds, ex_comm]
  refine (abs_ex_le _ _).trans (ex_mono _ fun τ => ?_)
  split
  · next enough =>
    rw [abs_mul, abs_signOf, one_mul, abs_of_nonneg (ex_nonneg _ _ (successAt_nonneg S)), ex_moved_real ψ enough]
  · rw [abs_zero]; exact ex_nonneg _ _ fun _ => successAt_nonneg S _

/-! ## Steps -/

variable {B : Operations} [Arith B R] {c : ℕ}

theorem applyTerms_steps : Computes B (fun p : Samples R (Fin (m + J)) (Fin n) × Terms R m => applyTerms p.2 p.1)
    ((m + J + 1) * (4 * n + 31)) := by
  have slots : Computes B (fun p : Samples R (Fin (m + J)) (Fin n) × Terms R m => slot J fun i => (p.2 i).2.1) _ :=
    Program.call slot_steps (Computes.array fun _ => Computes.id.snd.get.snd.fst)
  have select : Computes B (fun p : (Samples R (Fin (m + J)) (Fin n) × Terms R m) × (Fin m → Fin (m + J)) =>
      ((p.1.1.1.submatrix p.2 id, fun i => p.1.1.2 (p.2 i) + (p.1.2 i).2.2) : Samples R (Fin m) (Fin n))) _ :=
    Computes.pair (Program.call₂ rows_program Computes.id.fst.fst.fst Computes.id.snd)
      (Computes.array fun _ => (Computes.id.fst.fst.snd.lookupCell Computes.id.snd.get).add Computes.id.fst.snd.get.snd.snd)
  exact (Program.call₂ select Computes.id slots).le (by cost)

variable {ω} (draw : Draws B ω c)
include draw

theorem distinguish_calls : Calls B (distinguish (n := n) (m := m) (J := J) ω) 1 (m * c + (m + J + 1) * (4 * n + 52)) := by
  have answer : Computes B (fun p : Terms R m × Bool => decide (Enough J p.1) && xor (reverses p.1) p.2) _ :=
    Computes.boolAnd (Program.call enough_steps (Computes.array fun _ => Computes.id.fst.get.snd.fst))
      (Program.call₂ Computes.xorPair (negativeProduct_steps fun _ => Computes.id.fst.get.fst) Computes.id.snd)
  exact ((Calls.of_program (Program.draw (Program.pi fun _ => draw))).bind <| (Calls.ask applyTerms_steps).bind <|
    .of_program (Program.call₂ answer Computes.id.fst.snd Computes.id.snd)).le le_rfl (by cost)

theorem find_calls : Calls B (find (n := n) (m := m) (J := J) ω) 1 (m * c + (m + J + 1) * (4 * n + 52)) :=
  ((Calls.of_program (Program.draw (Program.pi fun _ => draw))).bind (Calls.ask applyTerms_steps)).le le_rfl (by cost)

end
end Toolkit.CheapSampler
