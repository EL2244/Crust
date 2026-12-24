import StatisticalDifference.Idea.Bias
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Noise.Sampling
import Shared.Cryptography.ZeroKnowledge.EntropySums

/-!
# Entropies can be subtracted (Lemma 3.3)

A mutual information is a difference of two entropies. Differences add when circuits are run side by side, and change sign when
the two circuits are exchanged. So any integer combination of mutual informations is the entropy gap of one pair of circuits.
The library's `PEntropy e q` says that `q` is such a gap, for circuits that can be written in polynomial time from the code `e`.
Likewise `PTime e f` says that `f` can be computed and `PSample e μ` that `μ` can be sampled, and `ext e β` adds a variable to
the code.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-- A dyadic number in `[0, 1]`. The numerator is written in unary, which is enough for the levels that occur. -/
structure NoiseLevel where
  (numerator exponent : ℕ)
  le : numerator ≤ 2 ^ exponent

namespace NoiseLevel

instance : Coded NoiseLevel :=
  .comap (fun l : NoiseLevel => (l.numerator, l.exponent)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-- The number itself. -/
def val (l : NoiseLevel) : ℝ := l.numerator / 2 ^ l.exponent

theorem val_nonneg (l : NoiseLevel) : 0 ≤ l.val := by unfold val; positivity

theorem val_le_one (l : NoiseLevel) : l.val ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast l.le)

theorem abs_val_le (l : NoiseLevel) : |l.val| ≤ 1 := (abs_of_nonneg l.val_nonneg).trans_le l.val_le_one

/-- The level at which the copy is independent of the bit. -/
def zero : NoiseLevel := ⟨0, 0, Nat.zero_le _⟩

@[simp] theorem val_zero : zero.val = 0 := by simp [val, zero]

end NoiseLevel

/-- An integer combination `N₀ + ∑ Nⱼ I_{λⱼ}` of mutual informations. The integers are written in unary, since each is a number of
samples. -/
structure Combination where
  constant : ℤ
  size : ℕ
  weight : Fin size → ℤ
  level : Fin size → NoiseLevel

namespace Combination

instance : Coded Combination :=
  .comap (fun c : Combination => (c.constant, (⟨c.size, c.weight, c.level⟩ : Σ K, (Fin K → ℤ) × (Fin K → NoiseLevel))))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

variable (c : Combination) {Y : Type} (P : F2 → Law Y)

/-- The value of the combination on a pair of distributions. -/
def value : ℝ := c.constant + ∑ j, c.weight j * information P (c.level j).val

/-- The function of the bias whose average it is. -/
def shape (x : ℝ) : ℝ := c.constant + ∑ j, c.weight j * φ ((c.level j).val * x)

theorem value_eq_ex_shape : c.value P = (bias P).ex c.shape := by
  unfold value shape
  simp only [Law.ex_add, Law.ex_const, Law.ex_sum, Law.ex_const_mul, information_eq_ex_φ P (NoiseLevel.abs_val_le _)]

/-- The value is at least 1 on every pair at distance at least `α`, and at most -1 on every pair at distance at most `β`. -/
def Separates (α β : ℝ) : Prop :=
  ∀ (Y : Type) (P : F2 → Law Y), (α ≤ statDist (P 0) (P 1) → 1 ≤ c.value P) ∧ (statDist (P 0) (P 1) ≤ β → c.value P ≤ -1)

end Combination

variable {ι : Type} {e : ι → Tree} {Y : ι → Type} [∀ a, Coded (Y a)] {P : ∀ a, F2 → Law (Y a)}

/-- A bit of dyadic bias can be sampled exactly. -/
theorem psample_biasedBit {z : ι → ℤ} {t : ι → ℕ} (hz : PTime e z) (ht : PTime e t) (le : ∀ a, z a ≤ 2 ^ t a) :
    PSample e fun a => biasedBit (z a / 2 ^ t a) := by
  have ones : BTime e fun a => 2 ^ t a + (-z a).toNat - (z a).toNat :=
    .subNat (.addNat (.powNat (PTime.btime (.const 2)) ht) (PTime.btime (by polytime))) (PTime.btime (by polytime))
  refine (psample_dyadic ones ht.succ).congr fun a => congrArg bernoulliBit ?_
  have count : ((2 ^ t a + (-z a).toNat - (z a).toNat : ℕ) : ℤ) = (2 ^ t a : ℕ) - z a := by
    have : z a ≤ (2 ^ t a : ℕ) := by exact_mod_cast le a
    omega
  rw [← Int.cast_natCast (R := ℝ), count]
  push_cast
  rw [pow_succ, ← div_div, sub_div (2 ^ t a), div_self (by positivity)]

theorem NoiseLevel.psample_biasedBit {l : ι → NoiseLevel} (hl : PTime e l) : PSample e fun a => biasedBit (l a).val :=
  (StatisticalDifference.psample_biasedBit (z := fun a => (l a).numerator) (t := fun a => (l a).exponent)
    (by polytime) (by polytime) fun a => by exact_mod_cast (l a).le).congr fun a => by simp [NoiseLevel.val]

theorem psample_noisySample {l : ι → NoiseLevel} (hP : PSample (ext e fun _ => F2) fun p => P p.1 p.2) (hl : PTime e l) :
    PSample e fun a => noisySample (P a) (l a).val := by
  have sample : PSample e fun a => labelledSample (P a) :=
    (PSample.unif (.const F2)).bind (f := fun a b => (P a b).map (b, ·)) (hP.map (f := fun p y => (p.2, y)) (by ptime))
  exact (sample.prod (NoiseLevel.psample_biasedBit hl)).map (f := fun _ p => (p.1.1 + p.2, p.1.2)) (by ptime)

/-- A mutual information is an entropy difference. -/
theorem pentropy_information {l : ι → NoiseLevel} (hP : PSample (ext e fun _ => F2) fun p => P p.1 p.2) (hl : PTime e l) :
    PEntropy e fun a => information (P a) (l a).val :=
  .intro (psample_noisySample hP (.const .zero)) (psample_noisySample hP hl) fun a => by
    rw [information_eq_sub _ (l a).abs_val_le, NoiseLevel.val_zero]

/-- So is any integer multiple of an entropy difference. -/
theorem pentropy_int_mul {N : ι → ℤ} {q : ι → ℝ} (hN : PTime e N) (h : PEntropy e q) : PEntropy e fun a => N a * q a := by
  refine ((h.nat_mul (n := fun a => (N a).toNat) (by polytime)).sub (h.nat_mul (n := fun a => (-N a).toNat) (by polytime))).congr
    fun a => ?_
  rw [← sub_mul, ← Int.cast_natCast (R := ℝ), ← Int.cast_natCast (R := ℝ), ← Int.cast_sub, Int.toNat_sub_toNat_neg]

/-- So is a sum of a constant number of entropy differences. -/
theorem pentropy_sum {κ : Type} {q : κ → ι → ℝ} (s : Finset κ) (h : ∀ j, PEntropy e (q j)) :
    PEntropy e fun a => ∑ j ∈ s, q j a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (PEntropy.intCast 0).congr fun _ => by simp
  | insert j s new ih => exact ((h j).add ih).congr fun _ => Finset.sum_insert new

theorem Combination.pentropy_value {c : ι → Combination} (hP : PSample (ext e fun _ => F2) fun p => P p.1 p.2) (hc : PTime e c) :
    PEntropy e fun a => (c a).value (P a) := by
  have constant : PEntropy e fun a => (c a).constant :=
    (pentropy_int_mul (N := fun a => (c a).constant) (by polytime) (.intCast 1)).congr fun a => by simp
  refine constant.add (.sum (q := fun a j => (c a).weight j * information (P a) ((c a).level j).val) (by polytime) ?_)
  exact pentropy_int_mul (by polytime) (pentropy_information (P := fun p : Σ a, Fin (c a).size => P p.1)
    (hP.pull _ (ptree_ext.ext_map fun _ => F2)) (by polytime))

/-- **Lemma 3.3.** From a combination and two circuits, one computes in polynomial time two circuits whose entropy gap is the
value of the combination. -/
theorem exists_circuits_of_combination :
    ∃ f : Combination × CircuitPair → CircuitPair, PolyTime f ∧ ∀ c C, (f (c, C)).entropyGap = c.value C.output := by
  obtain ⟨X, Y, hX, hY, value⟩ := Combination.pentropy_value (e := enc) (P := fun x : Combination × CircuitPair => x.2.output)
    (c := Prod.fst) (by ptime) (by ptime)
  obtain ⟨f, hf, -, gap⟩ := hX.exists_circuitPair hY
  exact ⟨f, hf.polyTime, fun c C => (gap _).trans (value (c, C)).symm⟩

end StatisticalDifference
