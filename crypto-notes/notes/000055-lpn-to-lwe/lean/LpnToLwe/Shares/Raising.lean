import LpnToLwe.Circuits.Monomial
import LpnToLwe.Shares.PartyCircuit

/-!
# Raising the degree

A frame for the monomial reader of arity `t₀` consists of the monomials of degree less than `t₀`. A party that is given
only those of degree less than `t` computes the others with product gates, one degree after another. For this it needs
an instance that fits the product gates of arity `t`.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

/-- The monomials of degree less than `t` in the bits `σ` are forms. -/
def HasMonomials {R Y B : Type} [CommRing R] (V : Submodule R (Y → R)) (σ : Y → B → F2) (t : ℕ) : Prop :=
  ∀ s : Finset B, #s < t → (fun y => 𝟙[monomial s (σ y)]) ∈ V

theorem monomialCount_mono {n n' t t' : ℕ} (hn : n ≤ n') (ht : t ≤ t') : monomialCount n t ≤ monomialCount n' t' :=
  (sum_le_sum fun i _ => Nat.choose_le_choose i hn).trans (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ ht)))

/-- A monomial in a party's memory is either zero or a monomial in bits that the party sees. -/
theorem hasMonomials_memory {R D : Type} [CommRing R] {V : Submodule R ((D → F2) → R)} {H : Set D} {t : ℕ} (w : ℕ)
    (given : ∀ u : Finset D, #u < t → (∀ y, monomial u (blank H y) ↔ monomial u y) → (fun y => 𝟙[monomial u y]) ∈ V) :
    HasMonomials V (memory w H) t := fun s degree => by
  classical
  by_cases visible : (s : Set (D ⊕ Fin w)) ⊆ Sum.inl '' Hᶜ
  · obtain ⟨u, seen, rfl⟩ := subset_set_image_iff.1 visible
    have same (y) : monomial u (blank H y) ↔ monomial u y :=
      forall₂_congr fun p hp => by rw [blank_of_notMem (seen hp)]
    have inMemory (y) : monomial (u.image Sum.inl) (memory w H y) ↔ monomial u y := forall_mem_image.trans (same y)
    rw [card_image_of_injective _ Sum.inl_injective] at degree
    simpa only [inMemory] using given u degree same
  · obtain ⟨p, hp, invisible⟩ := Set.not_subset.1 visible
    have zero (y) : memory w H y p = 0 := by
      obtain p | p := p
      exacts [blank_of_mem (by_contra fun h => invisible ⟨p, h, rfl⟩) y, rfl]
    have never (y) : ¬monomial s (memory w H y) := fun h => zero_ne_one ((zero y).symm.trans (h p hp))
    simp only [never, ind_false]
    exact zero_mem _

namespace Kit
variable {Q : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {S : ℕ} {ε : ℝ} (K : Kit Q ι S ε) {n t t' t₀ p p' : ℕ}

/-- At the given price, a circuit gets from the monomials of degree less than `t` in `n` bits to those of degree less
than `t'`. -/
def Raises (n t t' price : ℕ) : Prop :=
  ∀ (Y B : Type) [Fintype B] (σ : Y → B → F2) (V : Submodule (ZMod Q) (Y → ZMod Q)), Fintype.card B ≤ n →
    HasMonomials V σ t → K.pricing.Builds V price (HasMonomials · σ t')

variable {K}

theorem Raises.trans (first : K.Raises n t t' p) (second : K.Raises n t' t₀ p') : K.Raises n t t₀ (p + p') :=
  fun Y B _ σ V hn low => (first Y B σ V hn low).andThen fun V' _ => second Y B σ V' hn

/-- An instance that fits the product gates of arity `t` also fits all larger ones. -/
theorem Has.raises (has : K.Has (2 ^ (t - 1)) 1 p) (pos : 0 < t) (n t' : ℕ) :
    K.Raises n t t' (monomialCount n t' * (p + 2)) := by
  intro Y B _ σ V hn low
  have degrees (e : ℕ) : K.pricing.Builds V ((∑ i ∈ range e, n.choose i) * (p + 2)) (HasMonomials · σ e) := by
    induction e with
    | zero => exact .done fun _ _ _ h => (Nat.not_lt_zero _ h).elim
    | succ e ih =>
      rcases Nat.lt_or_ge e t with small | large
      · exact .done fun V' le s hs => le (low s (by omega))
      rw [sum_range_succ, add_mul]
      refine ih.andThen fun V' _ lower => ?_
      have gate (s : Finset B) (hs : s ∈ univ.powersetCard e) :=
        have degree := (mem_powersetCard.1 hs).2
        Pricing.Builds.product (V := V') (P := K.pricing) (n := p + 2) (π := fun _ => True) (p := fun r y => σ y r = 1)
          (s := s) (fun g fits => by
            simpa using has.costs <| List.forall_mem_singleton.2 <|
              fits.mono (Nat.pow_le_pow_right two_pos (by omega)) le_rfl)
          (card_pos.1 (by omega)) fun u hu => by simpa [monomial] using lower u (degree ▸ card_lt_card hu)
      refine ((Pricing.Builds.all_mem _ gate).le ?_).imp fun V'' le new s hs => ?_
      · simpa using Nat.choose_le_choose e hn
      · rcases (Nat.le_of_lt_succ hs).lt_or_eq with lt | eq
        · exact le (lower s lt)
        · simpa [monomial] using new s (mem_powersetCard.2 ⟨subset_univ s, eq⟩)
  exact (degrees (t' + 1)).imp fun _ _ all s hs => all s (by omega)

end Kit
end LpnToLwe
