import ShannonKEM.DecryptionFailures.Steps.Rejection
/-! This file defines the statements that join the parts of the failure bound for every key that
passes the overlap test. The main one, `MessageCode.RangeBound`, concerns one range of total
overlap. It combines a bound on the distribution of the noise weight with bounds, for each of the
two polynomials, on the probabilities that the correct polynomial is covered by no test pattern and
that it is not the nearest. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon Scheme
variable {κ : Type} [Fintype κ] {l : ℕ}
/-- The total overlap of the vectors `e` is the number of pairs of them that share a position,
summed over all positions. -/
def totalOverlap (e : Table (Fin l) κ) : ℚ := ∑ x, (onesAt e x * (onesAt e x - 1) / 2 : ℕ)
/-- The secret vectors `e` of a key pass the overlap test, and their total overlap is at least `a`
and at most `z`. -/
def InRange (K : OverlapBounds) (a z : ℕ) (e : Table (Fin l) κ) : Prop := PassesOverlapTest K e ∧ a ≤ totalOverlap e ∧ totalOverlap e ≤ z
/-- For every key in the range, the noise caused by a uniform vector of weight `t` obeys the bounds
`As`. -/
def NoiseWeightBound (n l ta t : ℕ) (K : OverlapBounds) (a z s : ℕ) (As : List (ℕ × ℕ × ℕ)) : Prop := ∀ (κ : Type) [Fintype κ], Nat.card κ = n → ∀ u : Table (Fin l) κ, (∀ i, (cn fun x => u i x = 1) = ta) → InRange K a z u →
  WeightBounds (fun f : OfWeight κ t => Basic.noiseWeight u f.1) l s As
variable (L : Level) (G b l u s : ℕ) (As : List (ℕ × ℕ × ℕ))
/-- The probability that no test pattern covers the correct Reed-Solomon codeword is at most `δ`. -/
def NotCoveredBound (n : ℕ) (δ : ℚ) : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num L.h u → Symbol b) f, WeightBounds w l s As → Mds σ → Mult f →
  (Pr fun ξ : Fin n → BlockInput Ω G b l L.h => ¬ L.Covered (fun i => symbolRank (sc L.lo L.clip w σ f (ξ i)) (ξ i).2.2.1 0) fun i => reliability L.theta (sc L.lo L.clip w σ f (ξ i))) ≤ δ
/-- The probability that the correct Reed-Solomon codeword is not the nearest is at most `δ`. This
is the statement `Beat` with one more hypothesis: the slots selected by the pairs of symbols whose
first symbol is 0 also satisfy `Mds`. -/
def NotNearestBound (n e : ℕ) (δ : ℚ) : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num L.h u → Symbol b) f, WeightBounds w l s As → Mds σ → Mds (fun c (r : Num u 0) => σ c (0, r.1)) → Mult f →
  ∀ v : (Fin L.k → Symbol L.h) → Fin n → Symbol L.h, Lin e v → (Pr fun ξ : Fin n → BlockInput Ω G b l L.h => ¬ Nearest v (fun i => sc L.lo L.clip w σ f (ξ i)) fun _ => 0) ≤ δ
theorem Beat.more {L G b l u s As n e δ} (q : Beat L G b l u s As n e δ) : NotNearestBound L G b l u s As n e δ := fun Ω _ _ w σ f d m _ => q Ω w σ f d m
/-- The bounds on the two failure events of one polynomial add up to at most `δ`. -/
def LevelBound (n : ℕ) (δ : ℚ) : Prop := ∃ e δ1 δ2, (n = L.k + e ∧ δ1 + δ2 ≤ δ) ∧ NotCoveredBound L G b l u s As n δ1 ∧ NotNearestBound L G b l u s As n e δ2
/-- For one range of total overlap, from `a` to `z`, there is a bound on the distribution of the
noise weight under which the two polynomials have failure bounds that add up to at most `δ`. -/
def MessageCode.RangeBound (C : MessageCode) (k ta t : ℕ) (K : OverlapBounds) (a z : ℕ) (δ : ℚ) : Prop := ∃ s As δ1 δ2, δ1 + δ2 ≤ δ ∧ NoiseWeightBound (k + k) C.l ta t K a z s As ∧
  LevelBound C.first C.G C.b C.l C.second.h s As C.n δ1 ∧ LevelBound C.second C.G C.b C.l 0 s As C.n δ2
end ShannonKEM.Slots
