import TriangleKeys.Cost.Samples
import TriangleKeys.Definitions.Problems
import Shared.Complexity.Circuit.Majority
import Shared.Probability.Concentration.Hoeffding

/-!
# Between an error of 1/3 and a negligible error

A problem is solved with error 1/3, whereas the rules for building algorithms allow only a negligible error. A majority vote
closes the distance, at a polylogarithmic cost. (For matrix products the paper uses Freivalds' check instead.)
-/

noncomputable section
namespace TriangleKeys
open Filter Finset

namespace Sizes.Satisfy
variable {sizes : Sizes} {p q : ℕ → Prop}

theorem mp (h : sizes.Satisfy p) (imp : ∀ᶠ n in atTop, p n → q n) : sizes.Satisfy q := by
  cases sizes
  exacts [Frequently.mp h imp, Eventually.mp h imp]

theorem frequently (h : sizes.Satisfy p) : ∃ᶠ n in atTop, p n := by
  cases sizes
  exacts [h, Eventually.frequently h]

end Sizes.Satisfy

variable {m : Model} {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {a b s t w : ℝ} {A : ∀ n, X n → Law (Y n)}
  {f : ∀ n, X n → Y n}

/-- A success probability of 3/4 leaves room for the negligible error of an implementation. -/
theorem Implemented.solves (h : Implemented m a A) :
    ∃ B, HasExponent m a B ∧ ∀ᶠ n in atTop, ∀ f : X n → Y n, (∀ x, 3 / 4 ≤ (A n x).pr (· = f x)) → Solves (B n) f := by
  obtain ⟨B, δ, cost, small, close⟩ := h
  have tiny : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ 1 ≤ 1 / 12 := by clear * -; growth
  refine ⟨B, cost, ?_⟩
  filter_upwards [close, small.abs_le_inv_pow 1, tiny] with n close small tiny f right x
  linarith [(close x).symm.pr_le (· = f x), right x, le_abs_self (δ n)]

theorem Samples.solvable (h : Samples m a A) (right : ∀ n x, 3 / 4 ≤ (A n x).pr (· = f n x)) (lt : a < w) : Solvable m w f :=
  let ⟨B, cost, solves⟩ := h.implemented.solves
  ⟨B, cost.hasCost lt, solves.mono fun n solves => solves (f n) (right n)⟩

theorem Computes.solvable (h : Computes m a f) (lt : a < w) : Solvable m w f :=
  h.samples.solvable (fun _ _ => by classical norm_num [Law.pr_pure]) lt

/-- So many repetitions turn a constant error into a negligible one. -/
def repetitions (n : ℕ) : ℕ := Nat.clog 2 n * Nat.clog 2 n

instance : Param repetitions 0 := (Param.mul (M := fun n => Nat.clog 2 n) (N := fun n => Nat.clog 2 n)).mono (by exponents)

theorem negligible_repetitions (pos : 0 < a) : Negligible fun n => Real.exp (-(a * repetitions n)) :=
  Cryptography.negligible_def.2 fun c => by
    simp only [Real.abs_exp, repetitions]
    growth

@[locality] theorem Local.majority {N : ℕ → ℕ} [Sized X s] [Param N t] {f : ∀ n, X n → Str (N n)} (le : t ≤ b)
    (h : Local (b - t) f) : Local b fun n x => Complexity.majority (f n x) := by
  simp only [Complexity.majority, Fintype.card_fin]
  locality

/-- The majority at each written bit. -/
def vote {N : ℕ} {Y : Type} [Written Y] [Finite Y] [Full Y] (y : Fin N → Y) : Y :=
  (Full.bits Y).symm fun k => Complexity.majority fun j => bit (y j) k

theorem vote_eq {N : ℕ} {Y : Type} [Written Y] [Finite Y] [Full Y] [DecidableEq Y] {y : Fin N → Y} {z : Y}
    (most : N < 2 * #{j | y j = z}) : vote y = z := by
  refine (Equiv.symm_apply_eq _).2 (funext fun k => by_contra fun wrong => ?_)
  have agree : #{j | y j = z} ≤ #{j | bit (y j) k = bit z k} := card_le_card fun j => by simp +contextual
  have few := Complexity.card_le_of_majority_ne (c := bit z k) wrong
  have total := card_filter_add_card_filter_not (s := univ) fun j => bit (y j) k = bit z k
  rw [card_fin] at total
  omega

theorem Solvable.computes [∀ n, Finite (Y n)] [∀ n, Full (Y n)] [Sized X s] [Sized Y t] (h : Solvable m w f)
    (le : max w (max s t) ≤ a := by exponents) : Computes m a f := by
  classical
  obtain ⟨A, cost, solves⟩ := h
  have once : Samples m a A := cost.hasExponent.implemented.samples le
  simp only [max_le_iff] at le
  have runs : Samples m a fun n x => (A n x).iid (Fin (repetitions n)) := once.each fun n x (_ : Fin (repetitions n)) => x
  refine ⟨(runs.step fun _ _ y => vote y).of_close (negligible_repetitions (a := 1 / 18) (by norm_num))
    (solves.mono fun n solves x => ?_)⟩
  have minority := Law.hoeffding_majority (ε := 1 / 6) (fun _ : Fin (repetitions n) => A n x) (fun _ y => y = f n x)
    (fun _ => by linarith [solves x]) (by norm_num)
  have close := close_map_map ((A n x).iid (Fin (repetitions n))) vote fun _ => f n x
  rw [Law.map_const] at close
  rw [Fintype.card_fin] at minority
  refine close.mono ((Law.pr_mono _ fun y wrong => not_lt.1 fun most => wrong (vote_eq most)).trans (minority.trans_eq ?_))
  ring_nf

end TriangleKeys
