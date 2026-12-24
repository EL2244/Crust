import RingLPN.Ring.Basic
import Shared.Complexity.PolyTime.Search.Elimination

/-! # Arithmetic and Gaussian elimination in the ring take polynomial time

These are rules for the tactic `ptime`. It finds the rules for a type by its unabbreviated name, so those for `R n` spell it
out. -/

noncomputable section
namespace RingLPN
open Complexity Finset Matrix

/-! ## Linear equations in the secret -/

section
variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] [Coded ι]

/-- The triple `(a, j, b)` stands for the linear equation `(a x)[j] = b` in the coefficients of `x`. -/
abbrev Equation (n : ℕ) : Type := R n × ZMod n × F2

/-- `x` satisfies the equation. -/
def Equation.Holds (E : Equation n) (x : R n) : Prop := (E.1 * x).coeff E.2.1 = E.2.2

/-- The matrix of a system of equations. -/
def systemMatrix (E : ι → Equation n) : Matrix ι (ZMod n) F2 := .of fun i k => (E i).1.coeff ((E i).2.1 - k)

open Classical in
/-- The solution of a system of equations that Gaussian elimination finds. -/
def solve (E : ι → Equation n) : R n := R.ofTable (genInverse (systemMatrix E) *ᵥ fun i => (E i).2.2)

/-- Gaussian elimination finds a solution if there is one. -/
theorem holds_solve {E : ι → Equation n} {x : R n} (h : ∀ i, (E i).Holds x) (i : ι) : (E i).Holds (solve E) := by
  classical
  have row (y : R n) (i : ι) : (systemMatrix E *ᵥ y.coeff) i = ((E i).1 * y).coeff (E i).2.1 := by
    rw [mul_comm (E i).1, R.coeff_mul]
    exact sum_congr rfl fun _ _ => mul_comm ..
  exact (row (solve E) i).symm.trans
    (congrFun (mulVec_genInverse (systemMatrix E) ⟨x.coeff, funext fun i => (row x i).trans (h i)⟩) i)

end

variable {α : Type} {e : α → Tree} {n : α → ℕ} [∀ a, NeZero (n a)] {x : ∀ a, R (n a)}

@[ptime] theorem ptime_prime {p : α → Nat.Primes} (h : PTime e p) : PTime e fun a => (p a : ℕ) := h

theorem ptime_of_coeff (h : PTime e fun a j => (x a).coeff j) : PTime e x := h

@[ptime] theorem ptime_ofTable {f : ∀ a, ZMod (n a) → F2} (h : PTime e f) : PTime e fun a => R.ofTable (f a) := h

@[ptime] theorem ptime_coeff (h : PTime e x) : PTime e (β := fun a => ZMod (n a) → F2) fun a => ⇑(x a).coeff := h

@[ptime] theorem bounded_ring (hn : PTime e n) : Bounded e fun a => AddMonoidAlgebra F2 (ZMod (n a)) :=
  let ⟨b, hb, le⟩ : Bounded e fun a => ZMod (n a) → F2 := by ptime
  ⟨b, hb, fun a x => le a x.coeff⟩

@[ptime] theorem ptime_mono {j : ∀ a, ZMod (n a)} (hn : PTime e n) (hj : PTime e j) : PTime e fun a => mono (j a) :=
  ptime_of_coeff (by simp only [R.coeff_mono]; ptime)

@[ptime] theorem ptime_Φ (hn : PTime e n) : PTime e fun a => (Φ : R (n a)) := by unfold Φ; ptime

@[ptime] theorem padd_ring (hn : PTime e n) : PAdd e fun a => AddMonoidAlgebra F2 (ZMod (n a)) :=
  ⟨bounded_ring hn, ptime_of_coeff (by simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; ptime),
    ptime_of_coeff (by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ptime)⟩

@[ptime] theorem pmul_ring (hn : PTime e n) : PMul e fun a => AddMonoidAlgebra F2 (ZMod (n a)) :=
  ⟨bounded_ring hn, ptime_mono (j := fun _ => 0) hn (by ptime), ptime_of_coeff (by simp only [R.coeff_mul]; ptime)⟩

@[ptime] theorem ptime_reindex {σ : ∀ a, ZMod (n a) → ZMod (n a)} (hn : PTime e n) (hσ : PTime e σ) (hx : PTime e x) :
    PTime e fun a => (x a).reindex (σ a) := by unfold R.reindex; ptime

@[ptime] theorem ptime_weight (hn : PTime e n) (hx : PTime e x) : PTime e fun a => (x a).weight := by
  simp only [R.weight_eq_sum]; ptime

@[ptime] theorem ptime_parity (hn : PTime e n) (hx : PTime e x) : PTime e fun a => (x a).parity := by unfold R.parity; ptime

@[ptime] theorem ptime_modΦ (hn : PTime e n) (hx : PTime e x) : PTime e fun a => (x a).modΦ := by unfold R.modΦ; ptime

variable {ι : α → Type} [∀ a, Coded (ι a)]

@[ptime] theorem ptime_samplesOf [∀ a, Finite (ι a)] {m y : ∀ a, ι a → R (n a)} (hn : PTime e n) (hm : PTime e m)
    (hx : PTime e x) (hy : PTime e y) : PTime e fun a => samplesOf (m a) (x a) (y a) := by
  have := hm.listed
  unfold samplesOf; ptime

@[ptime] theorem ptime_reduce {ℓ : α → ℕ} {S : ∀ a, Samples (n a) (ℓ a)} (hn : PTime e n) (hS : PTime e S) :
    PTime e fun a => reduce (S a) := by
  have := hS.listed
  unfold reduce; ptime

@[ptime] theorem ptime_solve [∀ a, Fintype (ι a)] {E : ∀ a, ι a → Equation (n a)} (hn : PTime e n) (hE : PTime e E) :
    PTime e fun a => solve (E a) := by
  have := hE.listed
  unfold solve systemMatrix; ptime

end RingLPN
