import Choiceless.Statements
import Choiceless.Transfer
import Choiceless.LowerBound.Growth
import Choiceless.LowerBound.SameRun
/-!
# The lower bound for grid families

Theorem 5.6 and Corollary 9.1. This is where the argument is put together:

    each state of one of the two runs has at most 2^(εm) active objects
    ⟹ each step uses few objects, and automorphisms permute them    few_used, used_invariant   (Runs)
    ⟹ each of them has a small orbit, and so few obstacles          few_faces_move             (SmallOrbits)
    ⟹ the second player wins the pebble game on them                secondPlayerWins           (Transfer)
    ⟹ the two runs agree                                            runs_agree                 (Runs)
-/
namespace Choiceless
open Filter

variable {τ : Vocabulary} [τ.IsRelational]

section
variable {p m : ℕ} {A : Type} [Fintype A] [GridAtoms p m A] (P : Program τ) (F : GridFamily p m τ A) {c : C₀ p m}

/-- **A program that cannot choose builds whole orbits.** -/
theorem orbit_subset_used {i : ℕ} {x : HF A} (used : x ∈ P.used (F.member c) i) :
    MulAction.orbit (G p m) x ⊆ P.used (F.member c) i := by
  rintro _ ⟨g, rfl⟩
  exact P.used_invariant (F.automorphism c g) used

/-- So an object with many obstacles is expensive. -/
theorem obstacles_cost [Fact (1 < p)] {i : ℕ} {x : HF A} (used : x ∈ P.used (F.member c) i) :
    2 ^ (M x).card ≤ (P.used (F.member c) i).ncard ^ 2 :=
  (large_orbit x).trans
    (Nat.pow_le_pow_left (Set.ncard_le_ncard (orbit_subset_used P F used) (P.isDomain_used (F.member c) i).finite) 2)

/-- The objects used up to step `n` meet the hypotheses of Proposition 7.3, if each has few obstacles. -/
theorem fewObstacles_used {k n : ℕ} (hk : 3 ≤ k)
    (few : ∀ i ≤ n, ∀ x : HF A, x ∈ P.used (F.member c) i → 2 * k * (M x).card ≤ m) :
    FewObstacles k {x : HF A | ∃ i ≤ n, x ∈ P.used (F.member c) i} :=
  have domain := P.isDomain_used (F.member c)
  { finite := ((Set.finite_le_nat n).biUnion fun i _ => (domain i).finite).subset
      fun _ ⟨_, hi, h⟩ => Set.mem_biUnion hi h
    transitive := fun y ⟨i, hi, h⟩ x hx => ⟨i, hi, (domain i).transitive y h x hx⟩
    atom := fun a => ⟨n, le_rfl, (domain n).atom a⟩
    one := ⟨n, le_rfl, (domain n).one⟩
    three_le := hk
    invariant := fun ζ cycle _ ⟨i, hi, h⟩ => ⟨i, hi, orbit_subset_used P F h ⟨⟨T ζ, cycle⟩, rfl⟩⟩
    few := fun x ⟨i, hi, h⟩ => few i hi x h }

end

/-- **Theorem 5.6.** If every state of the run on one member of a grid family has at most `2 ^ (ε m)` active objects,
the program behaves in the same way on every other member. Here `ε` depends only on the program. -/
theorem lower_bound (P : Program τ) : ∃ ε > (0 : ℝ),
    ∀ {p m : ℕ} [Fact (1 < p)] {A : Type} [Fintype A] [GridAtoms p m A] (F : GridFamily p m τ A) (c c' : C₀ p m),
      ¬P.NeedsMoreThan (F.member c) (2 ^ (ε * m)) → P.SameRun (F.member c) (F.member c') := by
  obtain ⟨d, hd, few_used⟩ := P.few_used
  obtain ⟨k, hk, runs_agree⟩ := P.runs_agree
  have k_pos : 0 < k := by omega
  refine ⟨1 / (4 * d * k), by positivity, fun {p m} _ A _ _ F c c' small => .of_agreesAt fun n run => ?_⟩
  -- Every object that is used in the first `n` steps has few obstacles.
  have few := fewObstacles_used P F (c := c) (n := n) hk fun i hi x used =>
    exponent_bound hd k_pos ((obstacles_cost P F used).trans (Nat.pow_le_pow_left (few_used _ i) 2))
      (not_lt.1 fun large => small ⟨i, fun j hj => run j (hj.trans_le hi), large⟩)
  -- So the second player wins the pebble game on these objects, and the runs agree.
  exact runs_agree (F.member c) (F.member c') _ _ n few.toIsDomain (isDomain_images few _)
    (secondPlayerWins few F c c') fun i hi x used => ⟨i, hi.le, used⟩

/-- **Corollary 9.1.** If `m` is large, a program that accepts one member of a grid family of size `O(m³)` with
polynomially many active objects accepts every member, in the same number of steps and with as many objects. -/
theorem accepts_all (P : Program τ) (B : ℕ) (q : Polynomial ℕ) : ∀ᶠ m in atTop,
    ∀ {p : ℕ} [Fact (1 < p)] {A : Type} [Fintype A] [GridAtoms p m A] (F : GridFamily p m τ A) (c c' : C₀ p m),
      Fintype.card A ≤ B * m ^ 3 → P.Accepts (F.member c) →
      (P.activeInRun (F.member c)).ncard ≤ q.eval (Fintype.card A) → P.SameRun (F.member c) (F.member c') := by
  obtain ⟨ε, pos, lower_bound⟩ := lower_bound P
  filter_upwards [polynomial_le_exponential B q pos] with m below p _ A _ _ F c c' size ⟨n, halts, _⟩ few
  refine lower_bound F c c' fun ⟨i, run, large⟩ => large.not_ge (le_trans (Nat.cast_le.2 ?_) (below _ size))
  exact (halts.active_le run).trans few

/-! ## Classes that separate grid families -/

/-- For every `m`, two members of a grid family of size `O(m³)` lie in `C`, and exactly one of them lies in `K`. -/
def SeparatesGridFamilies (p : ℕ) (C K : Set (FinStructure τ)) : Prop :=
  ∃ B : ℕ, ∀ (m : ℕ) [NeZero m],
    ∃ (A : Type) (_ : Fintype A) (_ : GridAtoms p m A) (F : GridFamily p m τ A) (c c' : C₀ p m),
      Fintype.card A ≤ B * m ^ 3 ∧ F.member c ∈ C ∩ K ∧ F.member c' ∈ C \ K

namespace SeparatesGridFamilies
variable {p : ℕ} [Fact (1 < p)] {C K : Set (FinStructure τ)} (h : SeparatesGridFamilies p C K)
include h

/-- On `C`, such a class differs from the class that a program accepts with polynomially many active objects, -/
theorem not_accepted (P : Program τ) (steps objects : ℕ → ℕ) (q : Polynomial ℕ) (poly : ∀ n, objects n ≤ q.eval n) :
    ¬∀ 𝔄 ∈ C, (𝔄 ∈ K ↔
      P.Accepts 𝔄 ∧ (∃ n ≤ steps 𝔄.size, P.HaltsAt 𝔄 n) ∧ (P.activeInRun 𝔄).ncard ≤ objects 𝔄.size) := by
  intro correct
  obtain ⟨B, families⟩ := h
  obtain ⟨m, all, pos⟩ := ((accepts_all P B q).and (eventually_gt_atTop 0)).exists
  obtain ⟨A, _, _, F, c, c', size, yes, no⟩ := @families m ⟨pos.ne'⟩
  obtain ⟨accepts, ⟨n, time, halts⟩, space⟩ := (correct _ yes.1).1 yes.2
  have same := all F c c' size accepts (space.trans (poly _))
  exact no.2 ((correct _ no.1).2
    ⟨same.accepts.1 accepts, ⟨n, time, (same.haltsAt n).1 halts⟩, (same.active n halts).ge.trans space⟩)

/-- and so from every class that is definable in CPT. -/
theorem not_definable : ¬∃ K', Definable K' ∧ ∀ 𝔄 ∈ C, (𝔄 ∈ K ↔ 𝔄 ∈ K') := fun ⟨_, ⟨P, q, defines⟩, agree⟩ =>
  h.not_accepted P q.eval _ q (fun _ => le_rfl) fun 𝔄 mem =>
    (agree 𝔄 mem).trans ((and_iff_left (defines 𝔄).1).trans (defines 𝔄).2).symm

theorem not_capturesOn [Finite τ.Symbols] (hK : PolyTimeProperty K) : ¬CapturesOn C :=
  fun captures => h.not_definable (captures K hK)

end SeparatesGridFamilies
end Choiceless
