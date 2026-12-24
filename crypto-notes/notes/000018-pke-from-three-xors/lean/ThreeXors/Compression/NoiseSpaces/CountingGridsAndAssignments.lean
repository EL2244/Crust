import ThreeXors.Background.Probability.RandomCoversAndCodes
import ThreeXors.Compression.NoiseSpaces.TracksColorsAndGrids
import ThreeXors.ThinTables.Windows.LargeIntersections
import Foundations.Math.CardEx

/-! # Counting grids and reference labels

The number of grids of bounded term width is polynomial in the number of literals (`cardLe_valid`, a form of
Lemma 24.56). And if there are 2^O(u) literals, then O(u) random labels are likely to be universal
(`exists_rare_labels`, a form of Lemma 24.15(a)). This is why O(u) noise products for each level are enough.

`CardLe U α a` says that `α` has at most U^a elements, or in the paper's words that it has exponent a. -/

open scoped Classical

noncomputable section

namespace Pke

/-- Exponents add under finite products. -/
theorem CardLe.fun {α ι : Type} [Fintype ι] {U a : ℕ} (h : CardLe U α a) : CardLe U (ι → α) (Fintype.card ι * a) :=
  have := h.finite
  ⟨h.two_le, inferInstance, by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), pow_mul']
    exact Nat.pow_le_pow_left h.le _⟩

namespace IndependentFactors

open Finset Pke.Keys

variable {p : Consts} {Nd : Type} {C : Codes}

/-- An exponent that bounds both the literals and the grids of term width `wt`, if there are fewer than U^a literals. -/
def Consts.Q₀ (p : Consts) (a : ℕ) : ℕ := Fintype.card (Fam p.R) * (p.R + 1) * (a * p.wt + 2) + a + 1

/-- The sets of at most `M` literals have exponent `a * M`. -/
theorem card_terms_le [Finite Nd] {U a : ℕ} (lits : Fintype.card (Lit Nd C) + 1 ≤ U ^ a) (M : ℕ) :
    Nat.card {t : Finset (Lit Nd C) // #t ≤ M} ≤ U ^ (a * M) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, pow_mul]
  exact (card_filter_card_le M).trans (Nat.pow_le_pow_left lits M)

/-- A grid of term width `wt` is given by a term, a pass and a grade for each track and index. -/
theorem Palette.cardLe_valid [Finite Nd] (L : Palette p Nd C) (c : Bool) {U a : ℕ} (hU : p.R + 2 ≤ U)
    (lits : Fintype.card (Lit Nd C) + 1 ≤ U ^ a) :
    CardLe U {x : Grid p Nd C // L.Valid c p.wt x} (Fintype.card (Fam p.R) * (p.R + 1) * (a * p.wt + 2)) := by
  have two : 2 ≤ U := by omega
  have num : CardLe U {j // j < p.R + 2} 1 := .lt two (by rwa [pow_one])
  have terms : CardLe U {t : Finset (Lit Nd C) // #t ≤ p.wt} (a * p.wt) :=
    ⟨two, inferInstance, card_terms_le lits _⟩
  refine (((terms.prod (num.prod num)).fun (ι := Fam p.R × p.Ix)).of_injective
    (f := fun x i => (⟨x.1.term i.1 i.2, (x.2.fresh ..).card_le⟩, ⟨x.1.len i.1, Nat.lt_succ_of_le (x.2.len_le _)⟩,
      ⟨x.1.dep i.2, by have := x.2.dep_lt i.2; omega⟩)) fun x y e => Subtype.ext ?_).mono (by simp)
  simp only [funext_iff, Prod.mk.injEq, Subtype.mk.injEq, Prod.forall] at e
  exact Grid.ext (funext fun f => (e f 0).2.1) (funext₂ fun f q => (e f q).1) (funext fun q => (e .inp q).2.2)

/-- A form of Lemma 24.15(a). With at most `m` regions, fewer than `m` parts and fewer than 2^(a u) literals, O(u)
random labels are `M`-universal with probability at least 1/2. A random label satisfies a given consistent term with
constant probability, and there are 2^O(u) terms. -/
theorem exists_rare_labels (M m a : ℕ) : ∃ b, ∀ (Nd : Type) [Finite Nd] (C : Codes) (u : ℕ), 0 < u →
    Fintype.card C.Area ≤ m → Fintype.card C.Cell < m → Fintype.card (Lit Nd C) + 1 ≤ 2 ^ (a * u) →
    Rare 1 fun ω : Fin (b * u) → C.Coins =>
      ¬∀ t : Finset (Lit Nd C), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (ω i).label := by
  classical
  refine ⟨2 * (4 * m ^ 2) ^ M * (a * M + 1), fun Nd _ C u hu area cell lits => ?_⟩
  have hm : 0 < m := Nat.zero_lt_of_lt cell
  -- A union bound over the at most 2^(a u M) consistent terms, each of which a random label satisfies with probability
  -- at least (4 m²)^(-M).
  refine (BiasedNoise.Node.rare_not_cover (Ω := C.Coins)
    (Task := {t : {t : Finset (Lit Nd C) // #t ≤ M} // NoClash t.1}) (serves := fun ω t => ∀ l ∈ t.1.1, l.Holds ω.label)
    (Q := (4 * m ^ 2) ^ M) (T := a * u * M) (by positivity)
    (fun t => (pow_le_pr_holds area cell t.1.2 t.2).trans_eq' (Eq.symm <| by push_cast; rw [one_div_pow]))
    ((Fintype.card_subtype_le _).trans (Nat.card_eq_fintype_card.ge.trans (card_terms_le lits M))) ?_).mono
    fun _ => mt fun h t clash le => h ⟨⟨t, le⟩, clash⟩
  rw [Fintype.card_fin, mul_assoc _ _ u, add_mul, one_mul, mul_right_comm a]
  gcongr
  exact hu

/-- In particular there is an `M`-universal family of O(u) labels. -/
theorem exists_universal_labels (M m a : ℕ) : ∃ b, ∀ (Nd : Type) [Finite Nd] (C : Codes) (u : ℕ), 0 < u →
    Fintype.card C.Area ≤ m → Fintype.card C.Cell < m → Fintype.card (Lit Nd C) + 1 ≤ 2 ^ (a * u) →
    ∃ ids : Fin (b * u) → C.Label, ∀ t : Finset (Lit Nd C), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (ids i) :=
  (exists_rare_labels M m a).imp fun _ h Nd _ C u hu area cell lits =>
    let ⟨ω, hω⟩ := exists_not_of_rare (h Nd C u hu area cell lits)
    ⟨fun i => (ω i).label, not_not.1 hω⟩

end IndependentFactors

end Pke
