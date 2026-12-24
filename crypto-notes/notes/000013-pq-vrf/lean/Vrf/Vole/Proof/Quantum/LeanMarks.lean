import Vrf.Vole.Proof.Quantum.LeanPaths
import Vrf.Vole.Proof.Quantum.MarkTools
/-! # The commitments of the leftmost leaves of correlated trees -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function
open Finset hiding pi
open scoped ENNReal
namespace LeanForm
variable {F : LeanForm} (g : Tab (S := F.S) F.X F.R) (σ : F.z.Salt) (i : Fin F.G.τ)
/-- The leftmost node after n + 1 turns. -/
def leftmost : ℕ → Bits F.Head → Bits F.Head
  | 0, a => a
  | n + 1, a => val g (hashT σ i n 0 (leftmost n a))
theorem val_left (a δ : Bits F.Head) : ∀ n, val g (growTree (hashT σ i) a δ n) 0 = leftmost g σ i n a
  | 0 => by simp [growTree, leftmost]
  | n + 1 => by
    have : Fin.init (0 : Idx (n + 1)) = 0 := rfl
    simp [growTree, split, leftmost, this, val_left a δ n]
theorem left_near {g g' : Tab (S := F.S) F.X F.R} (e : ∀ z, z.isTree σ → g z = g' z) (a) : ∀ n, leftmost g σ i n a = leftmost g' σ i n a
  | 0 => rfl
  | n + 1 => by rw [leftmost, leftmost, left_near e a n]; exact (within_hashT (I := Pt.isTree σ) fun _ => rfl).2 _ _ e
def leftStep (p : F.G.Inner) (s : Bits F.Head) : Bits F.Head := g (.node σ ⟨p.1, p.2, 0⟩ s)
def leftCom (s : Bits F.Head) : F.Com := (g (.leaf σ i 0 s)).1
def Narrow (B : ℕ) : Prop := (∀ σ p, Fib (leftStep g σ p) B) ∧ ∀ σ i, Fib (leftCom g σ i) B
theorem fib_left {B : ℕ} (h : Narrow g B) : ∀ n ≤ F.G.n i, Fib (leftmost g σ i n) (B ^ n)
  | 0, _ => fib_id
  | n + 1, l => by
    have := (fib_left h n (by omega)).comp (h.1 σ ⟨i, n, l⟩)
    have e : leftmost g σ i (n + 1) = fun a => leftStep g σ ⟨i, n, l⟩ (leftmost g σ i n a) := funext fun a => by
      rw [leftmost, hashT, dif_pos (show n < F.G.n i from l)]; rfl
    rwa [e, pow_succ]

theorem choose_le (N B : ℕ) (h : 0 < N) : N.choose (B + 1) * ENNReal.ofReal (1 / N) ^ B ≤ .ofReal (N / (B + 1).factorial) := by
  have p : (0 : ℝ) < N := by exact_mod_cast h
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)).trans_eq ?_)
  rw [one_div, inv_pow]; field_simp; ring
theorem wide_rare [Fintype F.Pts] (B : ℕ) (h : 2 ^ Fintype.card F.Head ≤ Fintype.card F.Com) :
    mean (pi Pt.law) (fun g : Tab (S := F.S) F.X F.R => ind (¬ Narrow g B)) ≤ .ofReal (F.fibre B) := by
  have N : Fintype.card (Bits F.Head) = 2 ^ Fintype.card F.Head := by simp
  let ε := ENNReal.ofReal ((2 ^ Fintype.card F.Head : ℕ) / (B + 1).factorial)
  have node (σ) (p : F.G.Inner) : mean (pi Pt.law) (fun g : Tab (S := F.S) F.X F.R => ind (¬ Fib (leftStep g σ p) B)) ≤ ε := by
    refine le_trans (mean_ind_mono _ fun g _ h => ⟨trivial, h⟩) ((fib_rare (ρ := .ofReal (1 / Fintype.card (Bits F.Head))) Pt.law
      (fun s => (.node σ ⟨p.1, p.2, 0⟩ s : F.Pts)) (fun g => leftStep g σ p) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun g a b v n => update_of_ne (fun e => n (by injection e)) ..) (fun g a y _ => ?_) B).trans ?_)
    · simp only [leftStep, update_self]
      exact mean_unif_one (α := Bits F.Head) fun _ _ e e' => e.trans e'.symm
    · rw [N]; exact choose_le _ _ (by positivity)
  have leaf (σ i) : mean (pi Pt.law) (fun g : Tab (S := F.S) F.X F.R => ind (¬ Fib (leftCom g σ i) B)) ≤ ε := by
    have : ((Fintype.card (Bits F.Head)).choose (B + 1) : ℝ≥0∞) * ENNReal.ofReal (1 / Fintype.card F.Com) ^ B ≤ ε := by
      rw [N]
      refine le_trans (mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) _) _) (choose_le _ _ (by positivity))
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    exact (leaf_rare (S := F.S) (R := F.R) (X := F.X) σ i 0 B).trans this
  refine (mean_ind_mono _ (E' := fun g => (∃ σ p, ¬ Fib (leftStep g σ p) B) ∨ ∃ σ i, ¬ Fib (leftCom g σ i) B)
    fun g _ n => by simpa only [Narrow, not_and_or, not_forall] using n).trans ((mean_ind_or_le ..).trans ((add_le_add
      (mean_some_le _ fun σ => mean_some_le _ (node σ)) (mean_some_le _ fun σ => mean_some_le _ (leaf σ))).trans_eq ?_))
  rw [← mul_add, ← add_mul, ← Nat.cast_add, fibre, mul_div_assoc, mul_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simp [ε, sum_add_distrib]
end LeanForm

theorem leanMarks : LeanMarks := fun F _ B h => ⟨{
  M := Fin F.G.τ → F.Com
  mark c i := c i 0
  key σ a g i := LeanForm.leftCom g σ i (LeanForm.leftmost g σ i (F.G.n i) (a i))
  good g := LeanForm.Narrow g B
  eq σ a δ g := funext fun i => by
    have : val g (F.trees.grow σ a δ) = fun i => val g (growTree (LeanForm.hashT σ i) (a i) δ (F.G.n i)) := val_allD ..
    rw [this, ← LeanForm.val_left g σ i _ δ]; rfl
  near σ a g g' e := funext fun i => by rw [LeanForm.left_near σ i e]; exact congrArg Prod.fst (e _ rfl)
  spread g σ k good := by
    refine (mean_unif_card (A := Fin F.G.τ → Bits F.Head) (k := B ^ ∑ i, (F.G.n i + 1))
      (s := Fintype.piFinset fun i => {a | LeanForm.leftCom g σ i (LeanForm.leftmost g σ i (F.G.n i) a) = k i})
      (fun a e => by simpa using congrFun e) ?_).trans_eq (by simp [LeanForm.spread])
    rw [Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => pow_succ B _ ▸ ((LeanForm.fib_left g σ i good _ le_rfl).comp (good.2 σ i)).le _
  rare := LeanForm.wide_rare B h }⟩
end Vrf.Vole
