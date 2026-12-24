import ShannonKEM.DecryptionFailures.KeyClasses.TotalOverlap
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.OverlapConditions
import ShannonKEM.DecryptionFailures.Steps.Rejection
import ShannonKEM.Specification.Fields.Linearity
/-! How often uniform secret vectors fall outside a class of keys. A class limits the overlaps in
all, the shared ones of each vector, and the common ones of each pair. A union bound over the three
tails gives `strays`. It follows that the overlap test rarely fails for a draw with no multiplicity
above 5 (`loose`), and then for any draw (`drops`). -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Basic Overlaps Scheme
variable {κ : Type} {n t l : ℕ} {K : OverlapBounds} {ρ : Rung} {y z x ε β : ℚ}
attribute [local irreducible] avg
/-- The numerical condition: the tail bounds for the three limits of the class `ρ` add up to at most
`ε`. The numbers `z`, `y` and `x` are those of Markov's inequality in `Heavy`. -/
def Far (n l t : ℕ) (ρ : Rung) (z y x ε : ℚ) : Prop := Heavy n l t (fun v => bend (min v 5)) ρ.Q z y x ∧ (l - 1) * t + t < n ∧ t + t < n ∧
  x + (tl t ((l - 1) * t) (n - t - (l - 1) * t) (ρ.o + 1) * l + tl t t (n - t - t) (ρ.c + 1) * (l - 1) * l) ≤ ε
instance : Decidable (Far n l t ρ z y x ε) := by unfold Far; infer_instance
/-- If no multiplicity is above 5, the limit on multiplicities above 6 holds trivially. -/
theorem light [Fintype κ] {e : Table (Fin l) κ} (h : ∀ x, onesAt e x ≤ 5) (U : ℕ) : (∑ x, ((onesAt e x - 6 : ℕ) : ℚ)) ≤ U :=
  Rat.le_trans (le_of_eq (Fintype.sum_eq_zero _ fun x => by rw [show onesAt e x - 6 = 0 by have := h x; omega]; rfl)) Rat.natCast_nonneg
/-- With probability at most `ε`, the multiplicities are at most 5 and yet the vectors lie outside
the class `ρ`. -/
theorem strays [Fintype κ] (h : Far (Nat.card κ) l t ρ z y x ε) : (Pr fun e : Fin l → OfWeight κ t => ¬ ((∀ x, onesAt (fun i => (e i).1) x ≤ 5) → In ρ fun i => (e i).1)) ≤ ε := by
  obtain ⟨a, b, c, d⟩ := h
  refine Rat.le_trans (ReedSolomon.pr_or (fun e u v w => ⟨?_, light w _, v⟩) (heavy (fun v => ?_) a) (ReedSolomon.pr_or (fun _ => And.intro) (shared (by omega) (by omega)) (paired (by omega) (by omega)))) d
  · simpa only [Nat.min_eq_left (w _)] using u
  · by_cases q : v < 5
    · revert v; decide
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
/-- The sum in condition (i) of the overlap test is its value for disjoint vectors, plus
`2 ^ ν - 1 - ν` for each position of multiplicity `ν`. -/
theorem twos [Fintype κ] (e : Fin l → OfWeight κ t) (h : ∀ x, onesAt (fun i => (e i).1) x ≤ 5) :
    (∑ x, (2 : ℚ) ^ onesAt (fun i => (e i).1) x) = (Nat.card κ + l * t : ℕ) + ∑ x, (bend (onesAt (fun i => (e i).1) x) : ℚ) := by
  have := sum_mu (fun i => (e i).1) fun i => (e i).2
  simp only [Nat.card_fin, ← onesAt_eq_mu] at this
  rw [Rat.natCast_add, Rat.natCast_mul, ← this, cast_card_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun x => (by decide +kernel : ∀ v, v ≤ 5 → (2 : ℚ) ^ v = 1 + (v : ℕ) + bend v) _ (h x)
/-- The probability that `l` independent uniform vectors of length `n` and weight `t` have
multiplicity at most 5 in every position and yet fail the overlap test with bounds `K` is at most
`ε`. -/
def ClassBound (n l t : ℕ) (K : OverlapBounds) (ε : ℚ) : Prop := ∀ (κ : Type) [Fintype κ], Nat.card κ = n → (Pr fun e : Fin l → OfWeight κ t => (∀ x, onesAt (fun i => (e i).1) x ≤ 5) ∧ ¬ PassesOverlapTest K fun i => (e i).1) ≤ ε
/-- If the class `ρ` lies within the limits `K`, its tail bound is a bound on failing the overlap
test with multiplicities at most 5. -/
theorem loose (h : Far n l t ρ z y x ε) (k : n + l * t + ρ.Q ≤ K.B1 ∧ ρ.o ≤ K.B2 ∧ ρ.c ≤ K.B3 ∧ ε ≤ β) : ClassBound n l t K β := fun κ _ e => by
  subst e
  obtain ⟨b, c, d, f⟩ := k
  refine Rat.le_trans ?_ (Rat.le_trans (strays h) f)
  refine avg_le fun u => ind_le fun ⟨q, v⟩ w => v <| passesOverlapTest_iff_passes.2
    ⟨q, ?_, fun i => Nat.le_trans ((w q).2.2.1 i) c, fun i j o => Nat.le_trans ((w q).2.2.2 i j o) d⟩
  rw [twos u q]
  exact Rat.le_trans (Rat.add_le_add_left.2 (w q).1) (by rw [← Rat.natCast_add]; exact Rat.natCast_le_natCast.2 b)
/-- The rejection rate of the overlap test: add the probability that some multiplicity is above 5. -/
theorem drops (h : ClassBound n l t K ε) (k : Heavy n l t (fun v => min (v - 5) 1) 0 z y x ∧ x + ε ≤ β) : RejectionBound n l t K β := fun κ _ e => by
  subst e
  refine Rat.le_trans (ReedSolomon.pr_or (r := fun u => ¬ ((∀ x, onesAt (fun i => (u i).1) x ≤ 5) ∧ ¬ PassesOverlapTest K fun i => (u i).1)) (fun u v w => byContradiction fun o => w ⟨fun x => ?_, o⟩) (heavy (fun v => by omega) k.1)
    (Rat.le_trans (avg_le fun _ => ind_le Classical.not_not.1) (h κ rfl))) k.2
  have := Rat.natCast_le_natCast.1 (Rat.le_trans (Finset.single_le_sum (fun _ _ => Rat.natCast_nonneg) (Finset.mem_univ x)) v); omega
end ShannonKEM.Slots
