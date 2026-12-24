import SixRounds.Statements
import SixRounds.Rounds.Extension

/-!
# Adding rounds to the two constructions

Proposition 9.9 follows from `indifferentiable_extension`. For each construction we check that the longer one is the shorter
one followed by a permutation that depends only on the further primitives, and that the primitives have the right law.
-/

noncomputable section
namespace SixRounds
open Cryptography

variable {K W : Type} [AddGroup W] {r r' : ℕ}

/-- The queries to the first `r` rounds. -/
def firstRounds (r : ℕ) {T : Type} (z : Fin r' × T) : Option (Fin r × T) :=
  if h : z.1.val < r then some (⟨z.1, h⟩, z.2) else none

theorem unif_firstRounds {T R : Type} [Finite T] [Finite R] [Nonempty R] (le : r ≤ r') :
    ((unif (Fin r' × T → R)).bind fun new => (unif (Fin r × T → R)).map (together (firstRounds r) new)) = unif _ :=
  unif_together (fun z => (z.1.castLE le, z.2)) fun ⟨i, x⟩ ⟨j, y⟩ => by
    simp only [firstRounds, Prod.ext_iff, Fin.ext_iff]
    grind

/-- The Feistel rounds after the first `r`. -/
def laterRounds (r : ℕ) (F : Fin r' × K × W → W) (k : K) : Equiv.Perm (W × W) :=
  inTurnFrom r fun i => roundPerm fun x => F (i, k, x)

theorem feistel_together (le : r ≤ r') (new : Fin r' × K × W → W) (F : Fin r × K × W → W) :
    feistel (together (firstRounds r) new F) = followedBy (laterRounds r new) (feistel F) := by
  rw [feistel_eq_oracleOf, feistel_eq_oracleOf, followedBy_oracleOf]
  refine congrArg oracleOf (funext fun k => Eq.trans (congrArg inTurn (funext fun i => ?_)) (inTurn_split le _ _))
  by_cases h : i.val < r <;> simp [together, firstRounds, h]

/-- **Proposition 9.9 for Feistel networks.** -/
theorem adding_feistel_rounds : AddingFeistelRounds := fun K W _ _ _ r r' _ _ _ le h =>
  indifferentiable_extension h (unif (Fin r' × K × W → W)) (firstRounds r) (fun new => new) (laterRounds r)
    (fun new F _ => feistel_together le new F) (unif_firstRounds le)

/-- **Proposition 9.9 for Even–Mansour ciphers.** The shorter cipher has already added the round key `γ r`, so that is taken
off again before the further rounds are applied. -/
theorem adding_evenMansour_rounds : AddingEvenMansourRounds := by
  intro K W _ _ _ γ r r' q qS ε le h
  let old (i : Fin r') : Option (Fin r) := if h : i.val < r then some ⟨i, h⟩ else none
  have oracle (new : Fin r' → Equiv.Perm W) (P : Fin r → Equiv.Perm W) :
      together (firstRounds r) (oracleOf new) (oracleOf P) = oracleOf (together old new P) := by
    funext z
    by_cases h : z.1.val < r <;> simp [together, firstRounds, oracleOf, old, h]
  refine indifferentiable_extension h (unif (Fin r' → Equiv.Perm W)) (firstRounds r) oracleOf
    (fun new k => ((Equiv.addRight (γ r k)).symm.trans
      (inTurnFrom r fun i : Fin r' => (Equiv.addRight (γ i k)).trans (new i))).trans (Equiv.addRight (γ r' k)))
    (fun new p hp => ?_) ?_
  · obtain ⟨P, rfl⟩ : ∃ P, oracleOf P = p := mem_support_law.1 hp
    rw [oracle, evenMansour_eq_oracleOf, evenMansour_eq_oracleOf, followedBy_oracleOf]
    refine congrArg oracleOf (funext fun k => ?_)
    have split : inTurn (fun i : Fin r' => (Equiv.addRight (γ i k)).trans (together old new P i)) =
        (inTurn fun i : Fin r => (Equiv.addRight (γ i k)).trans (P i)).trans
          (inTurnFrom r fun i : Fin r' => (Equiv.addRight (γ i k)).trans (new i)) := by
      refine Eq.trans (congrArg inTurn (funext fun i => ?_)) (inTurn_split le _ _)
      by_cases h : i.val < r <;> simp [together, old, h]
    ext x
    simp [split]
  · have uniform := unif_together (R := Equiv.Perm W) (old := old) (Fin.castLE le) fun i j => by
      simp only [old, Fin.ext_iff]
      grind
    refine Eq.trans ?_ (congrArg (Law.map · oracleOf) uniform)
    exact Law.bind_congr _ fun new => law_congr (oracle new)

end SixRounds
