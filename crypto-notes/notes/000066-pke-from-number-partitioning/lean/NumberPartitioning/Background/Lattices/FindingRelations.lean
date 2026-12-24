import NumberPartitioning.Definitions.BlockReduction
import NumberPartitioning.Background.BinarySpaces

/-!
# Finding a small relation by block reduction

This is the use that Step 3 of Theorem 6.1 makes of the cited algorithm. The relations among some residues form a lattice, of
which a basis is easily written down. If one relation has small coefficients, then block reduction, which is taken as given,
finds another whose coefficients are not much larger.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Filter Finset
open WithLp (toLp)

namespace Lattices
variable {r q D K : ℕ}

theorem length_le (z : Fin r → Coeff D) : ‖toLp 2 fun j => (z j).val‖ ≤ √r * D := by
  have entry (j : Fin r) : ‖(z j).val‖ ≤ D := by rw [Int.norm_eq_abs]; exact_mod_cast (z j).abs_val_le
  calc _ = √(∑ j, ‖(z j).val‖ ^ 2) := PiLp.norm_eq_of_L2 _
    _ ≤ √(∑ _j : Fin r, (D : ℝ) ^ 2) := by gcongr with j; exact entry j
    _ = √r * D := by simp

theorem isRelation_ofInt {y : Fin r → ZMod q} {v : Fin r → ℤ} (ne : v ≠ 0) (small : ∀ j, ‖v j‖ ≤ K)
    (zero : ∑ j, (v j : ZMod q) * y j = 0) : IsRelation y fun j => Coeff.ofInt K (v j) := by
  have same (j) : (Coeff.ofInt K (v j)).val = v j :=
    Coeff.val_ofInt (by exact_mod_cast (Int.norm_eq_abs _).ge.trans (small j))
  simp only [IsRelation, combination, same]
  exact ⟨Function.ne_iff.1 ne, zero⟩

/-! ## The lattice of relations -/

variable [Fact q.Prime] {y : Fin (r + 1) → ZMod q}

/-- If `y 0 ≠ 0`, the relations have the basis `q e₀` and `eᵢ - (yᵢ / y₀) e₀` for `i > 0`. -/
def relationBasis (y : Fin (r + 1) → ZMod q) (i j : Fin (r + 1)) : ℤ :=
  if j = 0 then (if i = 0 then q else -((y i / y 0).val : ℤ)) else if i = j then 1 else 0

theorem sum_relationBasis_succ (c : Fin (r + 1) → ℤ) (j : Fin r) : (∑ i, c i • relationBasis y i) j.succ = c j.succ := by
  simp [relationBasis, Finset.sum_apply, Fin.succ_ne_zero]

theorem sum_relationBasis_zero (c : Fin (r + 1) → ℤ) :
    (∑ i, c i • relationBasis y i) 0 = c 0 * q - ∑ i : Fin r, c i.succ * (y i.succ / y 0).val := by
  rw [Finset.sum_apply, Fin.sum_univ_succ]
  simp only [Pi.smul_apply, smul_eq_mul, relationBasis, Fin.succ_ne_zero, ite_true, ite_false, mul_neg, sum_neg_distrib,
    sub_eq_add_neg]

theorem linearIndependent_relationBasis : LinearIndependent ℤ (relationBasis y) := by
  refine Fintype.linearIndependent_iff.2 fun c zero => ?_
  have rest (j : Fin r) : c j.succ = 0 := (sum_relationBasis_succ c j).symm.trans (congrFun zero j.succ)
  have first := (sum_relationBasis_zero c).symm.trans (congrFun zero 0)
  exact Fin.cases (by simpa [rest, NeZero.ne q] using first) rest

theorem mem_span_relationBasis (ne : y 0 ≠ 0) (v : Fin (r + 1) → ℤ) :
    v ∈ Submodule.span ℤ (Set.range (relationBasis y)) ↔ ∑ j, (v j : ZMod q) * y j = 0 := by
  have scaled : ∑ j, (v j : ZMod q) * y j = ((v 0 + ∑ i : Fin r, v i.succ * (y i.succ / y 0).val : ℤ) : ZMod q) * y 0 := by
    simp [Fin.sum_univ_succ, add_mul, sum_mul, mul_assoc, ne]
  rw [scaled, mul_eq_zero, or_iff_left ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [sum_relationBasis_succ, sum_relationBasis_zero, sub_add_cancel, dvd_mul_left]
  · rintro ⟨k, hk⟩
    refine ⟨Fin.cons k fun i => v i.succ, funext (Fin.cases ?_ fun j => ?_)⟩
    · simp only [sum_relationBasis_zero, Fin.cons_zero, Fin.cons_succ]
      linarith
    · rw [sum_relationBasis_succ, Fin.cons_succ]

/-! ## From a short vector to a small relation -/

/-- Finding a relation with the help of an algorithm `A` for short lattice vectors. -/
def findRelation (A : (Fin (r + 1) → Fin (r + 1) → ℤ) → Fin (r + 1) → ℤ) (K : ℕ) (y : Fin (r + 1) → ZMod q) :
    Fin (r + 1) → Coeff K :=
  if y 0 = 0 then fun j => .ofInt K (if j = 0 then 1 else 0) else fun j => .ofInt K (A (relationBasis y) j)

theorem isRelation_findRelation {A : (Fin (r + 1) → Fin (r + 1) → ℤ) → Fin (r + 1) → ℤ} {γ : ℝ} (hγ : 1 ≤ γ)
    (short : ∀ B, LinearIndependent ℤ B → IsNearlyShortest γ (.span ℤ (Set.range B)) (A B)) {z : Fin (r + 1) → Coeff D}
    (relation : IsRelation y z) (room : γ * (√(r + 1 : ℕ) * D) ≤ K) : IsRelation y (findRelation A K y) := by
  obtain ⟨⟨i, ne⟩, zero⟩ := relation
  have fits := (mul_le_mul_of_nonneg_left (length_le z) (zero_le_one.trans hγ)).trans room
  unfold findRelation
  split_ifs with first
  · have entry : 1 ≤ ‖(z i).val‖ := by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs ne
    have one := entry.trans (PiLp.norm_apply_le (toLp 2 fun j => (z j).val) i)
    refine isRelation_ofInt (Function.ne_iff.2 ⟨0, by simp⟩) (fun j => ?_) (by simp [first])
    exact le_trans (by split_ifs <;> simp) ((one_le_mul_of_one_le_of_one_le hγ one).trans fits)
  · obtain ⟨member, nonzero, shortest⟩ := short _ (linearIndependent_relationBasis (y := y))
    have small := shortest (fun j => (z j).val) ((mem_span_relationBasis first _).2 zero) (Function.ne_iff.2 ⟨i, ne⟩)
    exact isRelation_ofInt nonzero (fun j => (PiLp.norm_apply_le (toLp 2 _) j).trans (small.trans fits))
      ((mem_span_relationBasis first _).1 member)

/-! ## Its size as a circuit -/

/-- The numbers that are built into the circuit, and a bound on their lengths. -/
structure Sizes : Type where
  (r m q K : ℕ)
  [prime : Fact q.Prime]
  q_le : q ≤ 2 ^ m
  K_le : K ≤ 2 ^ m

attribute [local instance] Sizes.prime

variable {A : ∀ r, (Fin r → Fin r → ℤ) → Fin r → ℤ}
  (fast : PolyTime fun (B : Σ r, Fin r → Fin r → Binary ℤ) j => Binary.mk (A B.1 (fun i j => (B.2 i j).val) j))
include fast

theorem ptime_findRelation {α : Type} {e : α → Tree} {r q K : α → ℕ} [∀ a, Fact (q a).Prime]
    {y : ∀ a, Fin (r a + 1) → Binary (ZMod (q a))} (hr : PTime e r) (hq : BTime e q) (hK : BTime e K) (hy : PTime e y) :
    PTime e fun a => findRelation (A (r a + 1)) (K a) fun i => (y a i).val := by
  have basis : PTime e fun a i j => Binary.mk (relationBasis (fun i => (y a i).val) i j) := by unfold relationBasis; polytime
  have short : PTime e fun a j => Binary.mk (A (r a + 1) (relationBasis fun i => (y a i).val) j) :=
    (fast.call (PTime.sigmaMk (β := fun _ => ℕ) (δ := fun _ r => Fin r → Fin r → Binary ℤ) hr.succ basis) :)
  have entry : BTime (ext e fun a => Fin (r a + 1)) fun p => A (r p.1 + 1) (relationBasis fun i => (y p.1 i).val) p.2 :=
    short.unlam
  have found : PTime e fun a j => Coeff.ofInt (K a) (A (r a + 1) (relationBasis fun i => (y a i).val) j) :=
    .lam short.listed (ptime_coeffOfInt (hK.weaken (ι := fun a => Fin (r a + 1))) entry)
  have first : PDec e fun a => (y a 0).val = 0 := by polytime
  have unit : PTime e fun a (j : Fin (r a + 1)) => Coeff.ofInt (K a) (if j = 0 then 1 else 0) := by polytime
  exact PTime.ite first unit found

theorem hasCirc_findRelation :
    ∃ c : ℕ, ∀ a : Sizes, HasCirc (findRelation (q := a.q) (A (a.r + 1)) a.K) ((a.r + 1 + a.m) ^ c) := by
  let e (a : Sizes) : Tree := enc (a.r, Binary.mk a.q, Binary.mk a.K)
  have hr : PTime e Sizes.r := PTree.self.fst
  have hq : BTime e Sizes.q := PTree.self.snd.fst
  have hK : BTime e Sizes.K := PTree.self.snd.snd
  have input : PTime (ext e fun a => Fin (a.r + 1) → Binary (ZMod a.q)) fun p => p.2 := .var
  have quick := ptime_findRelation fast
    (hr.weaken (ι := fun a => Fin (a.r + 1) → Binary (ZMod a.q))) hq.weaken hK.weaken input
  obtain ⟨s, polynomial, circuit⟩ := PTime.hasCirc (X := fun a : Sizes => Fin (a.r + 1) → Binary (ZMod a.q))
    (Y := fun a => Fin (a.r + 1) → Coeff a.K) (f := fun a y => findRelation (A (a.r + 1)) a.K fun i => (y i).val) quick
    (.arrow (.fin hr.succ) (pspace_binaryZMod hq)) (.arrow (.fin hr.succ) (pspace_coeff hK))
  -- The built-in numbers have a code of length polynomial in r + m.
  have total : PTime (fun a : Sizes => enc (a.r + 1 + a.m)) fun a => a.r + 1 + a.m := PTree.self
  obtain ⟨b, hb, le⟩ := (SmallIf.le total.pbound).prod ((SmallIf.lt_two_pow total.pbound).prod (.lt_two_pow total.pbound))
  have power (a : Sizes) : 2 ^ a.m < 2 ^ (a.r + 1 + a.m) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have code := hb.of_le (m := fun a => (e a).size) fun a =>
    le a _ ⟨by dsimp only; omega, a.q_le.trans_lt (power a), a.K_le.trans_lt (power a)⟩
  obtain ⟨c, hc⟩ := (polynomial.pull_of_size (fun a => a) code).exists_le_pow fun a => by
    have : a.m ≠ 0 := fun zero => by have := a.prime.out.two_le.trans a.q_le; simp [zero] at this
    omega
  refine ⟨c, fun a => ?_⟩
  have wrap : IsProj fun (y : Fin (a.r + 1) → ZMod a.q) i => Binary.mk (y i) := by fun_prop
  exact (((circuit a).mono (hc a)).comp_proj wrap :)

end Lattices

/-- If `r` residues have a relation with coefficients up to `D`, a circuit of polynomial size finds one with coefficients up
to `2 ^ (ε r) √r D`. -/
theorem finding_small_relations (h : BlockReduction) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (m q K : ℕ) [Fact q.Prime], q ≤ 2 ^ m → K ≤ 2 ^ m →
      ∃ find : (Fin r → ZMod q) → Fin r → Coeff K, HasCirc find ((r + m) ^ c) ∧
        ∀ (D : ℕ) (y : Fin r → ZMod q) (z : Fin r → Coeff D), IsRelation y z → 2 ^ (ε * r) * (√r * D) ≤ K →
          IsRelation y (find y) := by
  obtain ⟨A, fast, short⟩ := h ε hε
  obtain ⟨c, circuit⟩ := Lattices.hasCirc_findRelation fast
  refine ⟨c, ?_⟩
  filter_upwards [short, eventually_ge_atTop 1] with r short positive m q K _ hq hK
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' positive
  exact ⟨Lattices.findRelation (A (r + 1)) K, circuit ⟨r, m, q, K, hq, hK⟩, fun D y z =>
    Lattices.isRelation_findRelation (Real.one_le_rpow one_le_two (by positivity)) short⟩

end NumberPartitioning
