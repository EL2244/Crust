import Shared.Quantum.Queries.Indicators
import Shared.Quantum.Queries.PolynomialMethod

/-! # The degree of a function of an oracle

This file tests `DegreeIn`. It is the total degree of a polynomial in the bits of a string, or in the indicators of the entries
of a table. The parity of `n` bits has degree `n` over the reals, which gives the known bound of `n / 2` queries. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumQueryDegrees
open Matrix Finset Function
open scoped Kronecker

section Degrees
variable {Ω X M : Type} {Y : X → Type} {table : Ω → ∀ x, Y x} {d : ℕ}

/-- Degree zero means constant. -/
theorem degreeIn_zero_iff [AddCommMonoid M] {f : Ω → M} : DegreeIn table 0 f ↔ ∀ ω ω', f ω = f ω' := by
  refine ⟨fun h ω ω' => ?_, fun h => .reads ∅ le_rfl fun ω ω' _ => h ω ω'⟩
  induction h with
  | reads S card only => exact only ω ω' (by simp [card_eq_zero.1 (Nat.le_zero.1 card)])
  | add _ _ ih ih' => exact congrArg₂ (· + ·) ih ih'

/-- The functions of degree at most the size of the table are all the functions of the table. -/
theorem degreeIn_card_iff [AddCommMonoid M] [Fintype X] {f : Ω → M} :
    DegreeIn table (Fintype.card X) f ↔ f.FactorsThrough table := by
  refine ⟨fun h ω ω' same => ?_, fun h => .reads univ le_rfl fun ω ω' same => h (funext fun x => same x (mem_univ x))⟩
  induction h with
  | reads S _ only => exact only ω ω' fun x _ => congrFun same x
  | add _ _ ih ih' => exact congrArg₂ (· + ·) ih ih'

/-- On the cube, `DegreeIn` is the total degree of a polynomial in the bits, over any commutative ring. -/
theorem degreeIn_iff_hasCubeDegreeLE {R : Type} [CommRing R] [Finite X] {f : (X → Bool) → R} :
    DegreeIn (fun x : X → Bool => x) d f ↔ HasCubeDegreeLE f d := by
  refine ⟨DegreeIn.hasCubeDegreeLE, fun h => ?_⟩
  induction h using HasDegreeLEIn.induction with
  | const a d => exact .const a
  | add f g d _ _ hf hg => exact .add hf hg
  | mul_coord f d i _ hf => exact hf.mul (.entry (table := fun x : X → Bool => x) i fun b => if b then (1 : R) else 0)

section
variable {σ R : Type}

/-- A polynomial of degree at most `d` in quantities that each read one entry has degree at most `d` in the table. -/
theorem degreeIn_of_polynomial [CommRing R] {f : Ω → R} (position : σ → X) (φ : ∀ i, Y (position i) → R)
    (h : HasDegreeLEIn (fun ω i => φ i (table ω (position i))) f d) : DegreeIn table d f := by
  obtain ⟨p, low, same⟩ := h
  refine (DegreeIn.sum (s := p.support) fun m hm => ?_).congr fun ω => ((same ω).trans (MvPolynomial.eval_eq _ p)).symm
  have powers := DegreeIn.prod (table := table) (s := m.support) (d := m) (f := fun i ω => φ i (table ω (position i)) ^ m i)
    fun i hi => (DegreeIn.entry (position i) fun y => φ i y ^ m i).mono (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
  exact ((DegreeIn.const (d := 0) (p.coeff m)).mul powers).mono
    ((zero_add _).trans_le ((MvPolynomial.le_totalDegree hm).trans low))

/-- For any table, `DegreeIn` is the total degree in the indicators of the entries. -/
theorem degreeIn_iff_indicators [CommRing R] [Finite Ω] [∀ x, DecidableEq (Y x)] {f : Ω → R} :
    DegreeIn table d f ↔ HasDegreeLEIn (fun ω (p : Σ x, Y x) => if table ω p.1 = p.2 then 1 else 0) f d :=
  ⟨DegreeIn.hasDegreeLEIn_indicators, degreeIn_of_polynomial Sigma.fst fun p y => if y = p.2 then 1 else 0⟩

end

variable [Fintype X] [DecidableEq X]

/-- The parity of a string, as a sign. -/
def paritySign (x : X → Bool) : ℝ := ∏ i, if x i then -1 else 1

private theorem paritySign_flip (x : X → Bool) (i : X) : paritySign (update x i (!x i)) = -paritySign x := by
  rw [paritySign, paritySign, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), update_self,
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
  cases x i <;> simp

private theorem paritySign_mul_self (x : X → Bool) : paritySign x * paritySign x = 1 := by
  rw [paritySign, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by cases x i <;> simp

/-- A function of degree below `n` has no correlation with the parity of `n` bits. -/
theorem sum_paritySign_mul {f : (X → Bool) → ℝ} (h : DegreeIn (fun x : X → Bool => x) d f) (small : d < Fintype.card X) :
    ∑ x, paritySign x * f x = 0 := by
  induction h with
  | @reads f S card only =>
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra! all
      have := card_le_card (show univ ⊆ S from fun i _ => all i)
      rw [card_univ] at this; omega
    have twice : Involutive fun x : X → Bool => update x i (!x i) := fun x => by simp
    have flipped := Equiv.sum_comp twice.toPerm fun x => paritySign x * f x
    have same (x : X → Bool) : f (update x i (!x i)) = f x :=
      only _ _ fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
    simp only [Involutive.coe_toPerm, paritySign_flip, same, neg_mul, sum_neg_distrib] at flipped
    linarith
  | add _ _ ih ih' => simp only [mul_add, sum_add_distrib, ih, ih', add_zero]

/-- Over the reals, the parity of `n` bits has degree exactly `n`. -/
theorem degreeIn_paritySign_iff : DegreeIn (fun x : X → Bool => x) d paritySign ↔ Fintype.card X ≤ d := by
  refine ⟨fun h => not_lt.1 fun small => ?_, fun le => .reads univ le fun x y same => congrArg _ (funext fun i => same i (mem_univ i))⟩
  simpa [paritySign_mul_self] using sum_paritySign_mul h small

/-- The degree depends on where the values lie: modulo two, the parity has degree at most one. -/
theorem degreeIn_parity_mod_two : DegreeIn (fun x : X → Bool => x) 1 fun x => ∑ i, if x i then (1 : ZMod 2) else 0 :=
  .sum fun i _ => .entry (table := fun x : X → Bool => x) i fun b => if b then (1 : ZMod 2) else 0

/-- The bound of Beals, Buhrman, Cleve, Mosca and de Wolf: with fewer than `n / 2` queries, no algorithm accepts every odd string
of `n` bits with probability above one half and every even string with probability below.
`QuantumQueryOracles.deutsch` shows that one query is enough for `n = 2`. -/
theorem parity_needs_half (A : QueryAlgorithm (X × Bool) Bool) (few : 2 * A.queries < Fintype.card X) :
    ¬∀ x, paritySign x * (A.acceptance (phaseOracle x) - 1 / 2) < 0 := fun wins => by
  have degree := (A.degreeIn_prob (degreeIn_phaseOracle fun x : X → Bool => x) (· = true)).add (.const (-(1 / 2)))
  have zero := sum_paritySign_mul degree few
  have neg := sum_neg (fun x _ => wins x) (univ_nonempty (α := X → Bool))
  simp only [← sub_eq_add_neg] at zero
  exact neg.ne zero

end Degrees

end Shared.Quantum.Sanity.QuantumQueryDegrees
