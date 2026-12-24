import ShiftConjugacy.Reduction
import ShiftConjugacy.Completeness.Unwinding
import ShiftConjugacy.Completeness.Residues
import ShiftConjugacy.Completeness.NearIdentity
/-!
# The obstruction is complete (Section 12)

When periods are missing, an order isomorphism is still the effect of a single closed word (`Reduction`). A closed word
has a residue modulo each k (`Completeness/Residues`), and this file shows that the class of these residues is the
obstruction of the isomorphism. If it is 0, the word is made of small loops and of the rotations and exchanges that are
available (`Completeness/Unwinding`), so it acts by a conjugacy.

As in the proof of Proposition 12.6, the rotation of length k has order k modulo small loops and longer rotations. The
upper bound is `ContainsSmallLoops.full_turn`, and the residues themselves are the lower bound.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Filter WordGroups
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {ν : Type} [Fintype ν] [DecidableEq ν] {q : ℕ}

/-- Let R be a chain from A to a graph N, then a word P that changes only the long edges of N, and then a chain to B.
The chains contribute nothing to the obstruction, so it is the class of the residues of P. -/
theorem ob_eq_winding {N P : SeriesMatrix ν} {m : Matrix ι ν Series} (hA : Mixing A) (hB : Mixing B)
    (hR : IsEquivalence A B R) (long : ∀ d, q ≤ d → 0 < orbits A d)
    (hP : CongruentWord (q + 2) P) (hN : Plain N) (hN' : Plain (P * N))
    (chainA : Chain (presentationOf A) 1 N m) (chainB : Chain (presentationOf B) (toSeries R) (P * N) m) :
    Ob.mk (orbits A) (residue A B R) = Ob.mk (orbits A) (winding P) := by
  -- Cut the edges into unit steps. The chains become strong shift equivalences R₁ and R₂, and the word becomes T.
  obtain ⟨_, _, L, L', Z, T, hL, hL', hT, residues⟩ := residue_eq_winding hN hN' hP
  obtain ⟨R₁, a, c, steps₁, marks₁⟩ := chainA.stepsTake hA.nonneg .one hN hL
  obtain ⟨R₂, b, d, steps₂, marks₂⟩ := chainB.stepsTake hB.nonneg (toSeries_polys R) hN' hL'
  have left := steps₁.isEquivalence.trans hT
  have right := hR.trans steps₂.isEquivalence
  -- The markings show that the square commutes.
  obtain ⟨i, j, square⟩ : ∃ i j : ℕ, A ^ i * (R₁ * T) = A ^ j * (R * R₂) := by
    have marks₁ := (marks₁.intertwine hT.AR).intertwine (pow_mul_comm' L' d).symm
    have marks₂ := marks₂.intertwine (pow_mul_comm' L' c).symm
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc m, ← toSeries_mul] at marks₁ marks₂
    rw [Matrix.mul_assoc Z, pow_intertwine hT.AR, ← Matrix.mul_assoc Z, Matrix.mul_assoc (Z * T), pow_mul_comm,
      ← Matrix.mul_assoc (Z * T)] at marks₁
    obtain ⟨k, l, same⟩ := (marks₁.trans marks₂.symm).eq_mul_pow
    rw [Matrix.mul_assoc (R₁ * T), Matrix.mul_assoc (R * R₂), ← pow_add, ← pow_add, ← pow_intertwine left.AR,
      ← pow_intertwine right.AR] at same
    exact ⟨_, _, same⟩
  have zero₂ := ob_eq_zero_of_steps hB steps₂
  rw [← hR.orbits_eq hA.nonneg hB.nonneg] at zero₂
  calc Ob.mk (orbits A) (residue A B R)
    _ = Ob.mk (orbits A) (residue A L' (R * R₂)) := by
      rw [residue_mul hR steps₂.isEquivalence, Ob.mk_add, zero₂, add_zero]
    _ = Ob.mk (orbits A) (residue A L' (R₁ * T)) := by rw [← ob_pow_mul hA right, ← square, ob_pow_mul hA left]
    _ = Ob.mk (orbits A) (residue L L' T) := by
      rw [residue_mul steps₁.isEquivalence hT, Ob.mk_add, ob_eq_zero_of_steps hA steps₁, zero_add]
    _ = Ob.mk (orbits A) (winding P) := Ob.mk_congr fun k _ missing => residues k (by have := long k; omega)

/-- **The obstruction of R is the class of the residues of its closed word.** -/
theorem ClosedRoute.ob_eq [Radius] [ThreeIndices ν] [Nonempty ν] (hA : Mixing A) (hB : Mixing B)
    (hR : IsEquivalence A B R) (long : ∀ d, q ≤ d → 0 < orbits A d)
    (ρ : ClosedRoute ν (chainClass (presentationOf A) 1) (chainClass (presentationOf B) (toSeries R)) (orbits A) q) :
    Ob.mk (orbits A) (residue A B R) = Ob.mk (orbits A) (lateResidues (Signed.secondCopy ν) ρ.word) := by
  -- A late term of the word acts on a doubled graph N, followed by letters L that do not change the residues.
  have hub := ρ.admissible
  have doubled :=
    Signed.class_near_identity ρ.room hub.polynomial hub.firstReturns hub.frame hub.plain ρ.closed ρ.mark (q + 2)
  have congruent := ρ.closed.congruent (Signed.secondCopy ν) (q + 2)
  have residues := eventually_all.2 fun k : Fin q => ρ.closed.hasLateResidue (Signed.secondCopy ν) k
  obtain ⟨n, ⟨N, L, m, hL, hN, hN', before, after⟩, arrives, congruent, residues⟩ :=
    (doubled.and (ρ.arrives.and (congruent.and residues))).exists
  obtain ⟨congruent, same⟩ := congruent.letters_mul hL
  rw [ob_eq_winding hA hB hR long congruent hN hN' (chain_of_class_eq hN.presentation (ρ.starts.symm.trans before))
    (chain_of_class_eq hN'.presentation (arrives.symm.trans after))]
  refine Ob.mk_congr fun k _ missing => ?_
  have short : k < q := by have := long k; omega
  exact (same k (by omega)).trans (residues ⟨k, short⟩)

/-- **An order isomorphism between mixing shifts whose obstruction is 0 is realizable.** This is the hard half of
Theorem 3.1(b). -/
theorem realizable_of_ob_eq_zero (hA : Mixing A) (hB : Mixing B) (hR : IsPositiveEquivalence A B R)
    (ob : Ob.mk (orbits A) (residue A B R) = 0) : RealizableBySteps A B R := by
  obtain ⟨q, long⟩ := hA.eventually_orbits_pos
  obtain ⟨_, ν, _, _, _, _, ⟨route⟩⟩ := exists_closedRoute hA hB hR q
  rw [route.ob_eq hA hB hR.isEquivalence long] at ob
  have harmless := route.small_loops.of_class_zero (residueMap_lateResidues _) route.closed long
    (fun _ => route.rotates) (fun _ => route.exchanges) ob
  exact realizable_of_chain hA.nonneg hB.nonneg hR.isEquivalence.AR
    (chain_of_class_eq (plain_presentationOf hB.nonneg).presentation (route.start_eq_finish harmless))

end ShiftConjugacy
