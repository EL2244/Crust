import ShannonKEM.DecryptionFailures.NoiseWeight.SingleWeights
import ShannonKEM.DecryptionFailures.OneBlock.Moments.SumOverCodewords
import ShannonKEM.DecryptionFailures.PackedTables.Products
import ShannonKEM.DecryptionFailures.NotCovered.OverBudget
/-! This file bounds the joint distribution of the noise weight in one inner block and the distances
to the codewords of two choices of slots, such as those that two pairs of symbols select. The main
result, `gen`, shows that if `ψ` bounds the probability of each noise weight in a component, then
the expectation of any nonnegative function of these three quantities is at most the finite sum `K`.
This sum depends on the two choices only through the numbers of components in which they agree with
each other or with the correct slot. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon
variable {Ω : Type} {l b n : ℕ} {μ ν ψ f g : ℕ → ℚ} {w : Ω → ℕ}
/-- The sum of `f` over the weights from 0 to `l` of one component, with the masses `μ`. -/
def M (l : ℕ) (μ f : ℕ → ℚ) : ℚ := ∑ x ∈ Finset.range (l + 1), μ x * f x
/-- The sum of `f (x₁ + … + xₙ)` over all `n` terms from `0` to `l`, weighted by the product of
their masses under `μ`. If `μ` is a distribution on this range, it is the expectation of `f` at a
sum of `n` independent terms with that distribution. -/
def I (l : ℕ) (μ : ℕ → ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => M l μ fun x => I l μ n fun s => f (x + s)
theorem M_M (f : ℕ → ℕ → ℚ) : (M l μ fun x => M l ν (f x)) = M l ν fun y => M l μ (f · y) := by
  simp only [M, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_range_congr _ fun _ _ => sum_range_congr _ fun _ _ => by grind
theorem I_M : ∀ n (f : ℕ → ℕ → ℚ), (I l μ n fun s => M l ν (f s)) = M l ν fun y => I l μ n (f · y)
  | 0, _ => rfl
  | n + 1, f => by simp only [I, I_M n]; exact M_M _
theorem I_mul (c : ℚ) : ∀ n (f : ℕ → ℚ), (I l μ n fun s => c * f s) = c * I l μ n f
  | 0, _ => rfl
  | n + 1, f => by simp only [I, I_mul c n, M, Finset.mul_sum]; exact sum_range_congr _ fun _ _ => by grind
theorem I_mul' (c : ℚ) (f : ℕ → ℚ) : (I l μ n fun s => f s * c) = I l μ n f * c := by simp only [Rat.mul_comm _ c, I_mul]
theorem I_le (h : ∀ x, 0 ≤ μ x) : ∀ n {f g : ℕ → ℚ}, (∀ x, x ≤ n * l → f x ≤ g x) → I l μ n f ≤ I l μ n g
  | 0, _, _, q => q 0 (Nat.zero_le _)
  | n + 1, _, _, q => sum_range_le _ fun x a => mul_le_mul_of_nonneg_left (I_le h n fun s e => q _ (by rw [Nat.succ_mul]; omega)) (h x)
theorem I_zero : (I l μ n fun _ => 0) = 0 := by simpa only [Rat.zero_mul] using I_mul (l := l) (μ := μ) 0 n fun _ => 0
theorem I_nn (h : ∀ x, 0 ≤ μ x) (q : ∀ x, 0 ≤ f x) : 0 ≤ I l μ n f := I_zero (n := n) ▸ I_le h n fun x _ => q x
/-- The probability that `l` fair bits have the weight `x`. -/
def bin (l x : ℕ) : ℚ := (Nat.choose l x : ℕ) / (2 ^ l : ℕ)
theorem div_nn (x s : ℕ) : (0 : ℚ) ≤ (x : ℕ) / (2 ^ s : ℕ) := by positivity
/-- The weighted sum of `φ` at the total noise weight and the distances for two pairs of symbols.
The noise terms have masses `ψ`: `b` of them enter only the second distance, `e` enter both, `a`
only the first, and `t` neither. The other terms are independent of the noise and have the binomial
distribution `bin l`: `c` of them enter both distances, `p` only the first, and `q` only the
second. -/
def K (l : ℕ) (ψ : ℕ → ℚ) (b e c a t p q : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  I l ψ b fun v => I l ψ e fun x => I l (bin l) c fun y => I l ψ a fun z => I l ψ t fun i => I l (bin l) p fun j => I l (bin l) q fun k => φ (v + x + z + i) (x + y + z + j) (v + x + y + k)
theorem K_nn (h : ∀ x, 0 ≤ ψ x) {φ : ℕ → ℕ → ℕ → ℚ} (q : ∀ i j k, 0 ≤ φ i j k) {b e c a t p r} : 0 ≤ K l ψ b e c a t p r φ :=
  have z x : 0 ≤ bin l x := div_nn ..
  I_nn h fun _ => I_nn h fun _ => I_nn z fun _ => I_nn h fun _ => I_nn h fun _ => I_nn z fun _ => I_nn z fun _ => q ..
/-- The weight of a uniform string is binomial. -/
theorem fair (f : ℕ → ℚ) : (avg fun y : Fin l → Bit => f (cn fun x => y x = 1)) = M l (bin l) f := by
  rw [each (p := 1 / 2) (fun _ (b : Bit) => b = 1) f fun _ => by rw [Pr, avg_eq, card_F]; decide +kernel,
    Bn_congr (g := fun j => if j < l + 1 then f j else 0) _ fun j q => (ite_eq_left (by omega)).symm, Bn_head]
  refine sum_range_congr _ fun j q => ?_
  rw [pm, show (1 : ℚ) - 1 / 2 = 1 / 2 by decide +kernel, ← pow_add, Nat.add_sub_cancel' (by omega), Rat.mul_comm, bin, Rat.div_def, Rat.one_mul, Rat.div_def, NoiseLaw.cast2, inv_pow]
/-- What the slot `a` contributes to a distance: the noise weight for slot 0, and otherwise the
weight of its string. -/
def cw (w : ℕ) (X : Symbol b → Fin l → Bit) (a : Symbol b) : ℕ := if a = 0 then w else cn fun x => X a x = 1
/-- The strings of two different slots have independent weights. -/
theorem slot2 {α β : Symbol b} (q : β ≠ α) (f : ℕ → ℕ → ℚ) : (avg fun X : Symbol b → Fin l → Bit => f (cn fun x => X α x = 1) (cn fun x => X β x = 1)) =
    avg fun X : Symbol b → Fin l → Bit => M l (bin l) (f · (cn fun x => X β x = 1)) := by
  rw [avg_set α]
  exact avg_congr fun X => by simp only [Function.update_self, Function.update_of_ne q]; exact fair (f · _)
theorem slot1 {α : Symbol b} (q : α ≠ 0) (f : ℕ → ℚ) : (avg fun X : Symbol b → Fin l → Bit => f (cn fun x => X α x = 1)) = M l (bin l) f :=
  (slot2 q.symm fun x _ => f x).trans (avg_const _)
section
variable {b' e c a t p q : ℕ} {φ : ℕ → ℕ → ℕ → ℚ}
/-- One more component, in which both inner messages select slot 0. -/
theorem Ke : K l ψ b' (e + 1) c a t p q φ = M l ψ fun s => K l ψ b' e c a t p q fun i j k => φ (s + i) (s + j) (s + k) := by simp only [K, I, I_M, Nat.add_assoc, Nat.add_left_comm]
/-- One in which only the first selects slot 0. -/
theorem Ka : K l ψ b' e c (a + 1) t p (q + 1) φ = M l ψ fun s => M l (bin l) fun y => K l ψ b' e c a t p q fun i j k => φ (s + i) (s + j) (y + k) := by simp only [K, I, I_M, Nat.add_assoc, Nat.add_left_comm]
/-- One in which only the second selects slot 0. -/
theorem Kb : K l ψ (b' + 1) e c a t (p + 1) q φ = M l ψ fun s => M l (bin l) fun y => K l ψ b' e c a t p q fun i j k => φ (s + i) (y + j) (s + k) := by simp only [K, I, I_M, Nat.add_assoc, Nat.add_left_comm]
/-- One in which both select the same other slot. -/
theorem Kc : K l ψ b' e (c + 1) a (t + 1) p q φ = M l (bin l) fun y => M l ψ fun s => K l ψ b' e c a t p q fun i j k => φ (s + i) (y + j) (y + k) := by simp only [K, I, I_M, Nat.add_assoc, Nat.add_left_comm]
/-- One in which they select two different other slots. -/
theorem Kt : K l ψ b' e c a (t + 1) (p + 1) (q + 1) φ = M l ψ fun s => M l (bin l) fun x => M l (bin l) fun y => K l ψ b' e c a t p q fun i j k => φ (s + i) (x + j) (y + k) := by simp only [K, I, I_M, Nat.add_assoc, Nat.add_left_comm]
attribute [local irreducible] avg M K
def bit (p : Prop) : ℕ := if p then 1 else 0
/-- A component with the slots `x` and `y` falls under one of these five cases, and raises the
matching counts. -/
theorem step (x y : Symbol b) : (M l ψ fun v => avg fun X : Symbol b → Fin l → Bit => K l ψ b' e c a t p q fun i j k => φ (v + i) (cw v X x + j) (cw v X y + k)) =
    K l ψ (b' + bit (x ≠ 0 ∧ y = 0)) (e + bit (x = 0 ∧ y = 0)) (c + bit (x ≠ 0 ∧ y = x)) (a + bit (x = 0 ∧ y ≠ 0))
      (t + bit (x ≠ 0 ∧ y ≠ 0)) (p + bit (x ≠ 0 ∧ y ≠ x)) (q + bit (y ≠ 0 ∧ y ≠ x)) φ := by
  by_cases u : x = 0 <;> by_cases v : y = 0
  · simp only [u, v, cw, ne_eq, bit, not_true_eq_false, true_and, false_and, and_self, and_true, and_false, ite_true, ite_false, Nat.add_zero, Ke, avg_const]
  · simp only [u, v, cw, ne_eq, bit, not_true_eq_false, true_and, false_and, not_false_iff, and_self, and_true, and_false, ite_true, ite_false, Nat.add_zero, Ka]
    exact congrArg _ (funext fun s => slot1 v fun y => K _ _ _ _ _ _ _ _ _ fun i j k => φ (s + i) (s + j) (y + k))
  · simp only [u, Ne.symm u, v, cw, ne_eq, bit, not_true_eq_false, true_and, false_and, not_false_iff, and_self, and_true, and_false, ite_true, ite_false, Nat.add_zero, Kb]
    exact congrArg _ (funext fun s => slot1 u fun y => K _ _ _ _ _ _ _ _ _ fun i j k => φ (s + i) (y + j) (s + k))
  by_cases r : y = x
  · simp only [u, r, cw, ne_eq, bit, not_true_eq_false, true_and, false_and, not_false_iff, and_self, and_true, and_false, ite_true, ite_false, Nat.add_zero, Kc]
    exact (congrArg _ (funext fun s => slot1 u fun y => K _ _ _ _ _ _ _ _ _ fun i j k => φ (s + i) (y + j) (y + k))).trans (M_M _)
  · simp only [u, v, r, cw, ne_eq, bit, not_true_eq_false, true_and, false_and, not_false_iff, and_self, and_true, and_false, ite_true, ite_false, Nat.add_zero, Kt]
    exact congrArg _ (funext fun s => (slot2 (Ne.symm r) fun y x => K _ _ _ _ _ _ _ _ _ fun i j k => φ (s + i) (x + j) (y + k)).trans
      (slot1 u fun x => M _ _ fun y => K _ _ _ _ _ _ _ _ _ fun i j k => φ (s + i) (x + j) (y + k)))
end
variable [Fintype Ω] [Nonempty Ω] (P : Point l w ψ)
include P
theorem Point.nn (x) : 0 ≤ ψ x := Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (P.2 x)
/-- In one component, the distribution of the noise weight may be replaced by its bound `ψ`. -/
theorem column {f : ℕ → (Symbol b → Fin l → Bit) → ℚ} (q : ∀ v X, 0 ≤ f v X) : (avg fun x : Ω × (Symbol b → Fin l → Bit) => f (w x.1) x.2) ≤ M l ψ fun v => avg (f v) := by
  rw [avg_prod, avg_pt w P.1 fun v => avg (f v)]
  exact sum_range_le _ fun v _ => by rw [Rat.mul_comm (ψ v)]; exact mul_le_mul_of_nonneg_left (P.2 v) (avg_nonneg (q v))
attribute [local irreducible] avg M cn
/-- `K` bounds the mean of any nonnegative function of the noise weight and the two distances, by
induction over the components. -/
theorem gen : ∀ {G : ℕ} (α β : Fin G → Symbol b) (φ : ℕ → ℕ → ℕ → ℚ) (b' e c a t p q : ℕ), (∀ i j k, 0 ≤ φ i j k) →
    (cn fun i => α i ≠ 0 ∧ β i = 0) = b' → (cn fun i => α i = 0 ∧ β i = 0) = e → (cn fun i => α i ≠ 0 ∧ β i = α i) = c → (cn fun i => α i = 0 ∧ β i ≠ 0) = a →
    (cn fun i => α i ≠ 0 ∧ β i ≠ 0) = t → (cn fun i => α i ≠ 0 ∧ β i ≠ α i) = p → (cn fun i => β i ≠ 0 ∧ β i ≠ α i) = q →
    (avg fun ξ : Fin G → Ω × (Symbol b → Fin l → Bit) => φ (∑ i, w (ξ i).1) (∑ i, cw (w (ξ i).1) (ξ i).2 (α i)) (∑ i, cw (w (ξ i).1) (ξ i).2 (β i))) ≤ K l ψ b' e c a t p q φ
  | 0, α, β, φ, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl => by
    simp only [cn_nil]; exact le_of_eq (avg_nil _ nofun)
  | G + 1, α, β, φ, _, _, _, _, _, _, _, z, rfl, rfl, rfl, rfl, rfl, rfl, rfl => by
    rw [avg_cons, avg_comm]
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    refine Rat.le_trans (avg_le fun x => gen (fun i => α i.succ) (fun i => β i.succ) (fun i j k => φ (w x.1 + i) (cw (w x.1) x.2 (α 0) + j) (cw (w x.1) x.2 (β 0) + k))
      _ _ _ _ _ _ _ (fun _ _ _ => z ..) rfl rfl rfl rfl rfl rfl rfl) (Rat.le_trans (column P (f := fun v X => K l ψ _ _ _ _ _ _ _ fun i j k => φ (v + i) (cw v X (α 0) + j) (cw v X (β 0) + k))
        fun _ _ => K_nn P.nn fun _ _ _ => z ..) (le_of_eq ?_))
    rw [cn_succ, cn_succ fun i => α i = 0 ∧ β i = 0, cn_succ fun i => α i ≠ 0 ∧ β i = α i, cn_succ fun i => α i = 0 ∧ β i ≠ 0, cn_succ fun i => α i ≠ 0 ∧ β i ≠ 0,
      cn_succ fun i => α i ≠ 0 ∧ β i ≠ α i, cn_succ fun i => β i ≠ 0 ∧ β i ≠ α i]
    exact step (α 0) (β 0)
end ShannonKEM.Slots
