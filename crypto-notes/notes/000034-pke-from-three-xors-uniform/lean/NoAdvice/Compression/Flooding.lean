import ThreeXors.Compression.Encoding.EncodingHidesInput

/-! # The hybrids between two noisy encodings

The hybrids change the input at one point at a time. At each point, Three XORs changes the guesses by a permutation,
after which the two encodings differ by multiples of the arguments of the noise. A circuit can have the permutation and
the multiples built in, and Proposition 20.2 gives formulas for them.

Here nobody computes them. We first *flood* both hybrids with uniform multiples of the arguments. Then they have exactly
the same law, and for this it is enough that the permutation exists. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Compression
open Pke Pke.Keys Pke.Keys.W

/-- Two inputs v and v' of a program. -/
abbrev TwoInputs (X ι : Type) : Type := (ι → Table X) × (ι → Table X)

/-- Two inputs v and v', and tables c₀ and c₁. With the mark l, the input v' is used where c₀ + l c₁ = 1. -/
abbrev Mixture (X ι : Type) : Type := TwoInputs X ι × Table X × Table X

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] (B : NoiseSystem X) (P : W.Shape ι)

/-- A guess and a multiplier for every wire. -/
abbrev Guesses (ι : Type) : Type := (ι → B.guess) × (ι → B.guess)

/-- Both inputs consist of words, and they give the same output. -/
def SameOutput (v : TwoInputs X ι) : Prop :=
  (∀ w, v.1 w ∈ B.word) ∧ (∀ w, v.2 w ∈ B.word) ∧ ∃ t t', P.Runs v.1 t ∧ P.Runs v.2 t' ∧ t P.out = t' P.out

/-- The encoding of a mixture without its noise. -/
def mixedBody (m : Mixture X ι) (l : Table X) (g : Guesses B ι) : Table X :=
  P.body (fun w => m.1.1 w + (m.2.1 + l * m.2.2) * (m.1.1 w + m.1.2 w)) (fun w => g.1 w) fun w => g.2 w

/-- The encoding of a mixture, with the known summands a₀ and a₁ in the arguments of the noise. -/
def hybrid (m : Mixture X ι) (a₀ a₁ : Table X) : Law (Table X) :=
  law fun ω : B.TextCoins ι =>
    mixedBody B P m ω.2.1.1 ω.1 + B.blk 0 (ω.2.1.1 + a₀) ω.2.1.2 + B.blk 1 (ω.2.2.1 + a₁) ω.2.2.2

/-- The sum of the two noises, with the arguments l. -/
def noises (l : Table X × Table X) (ξ : B.Coins 0 × B.Coins 1) : Table X := B.blk 0 l.1 ξ.1 + B.blk 1 l.2 ξ.2

/-- The two noises, plus uniform multiples of their arguments. -/
def flood (l : Table X × Table X) (ω : (B.cof 0 × B.cof 1) × B.Coins 0 × B.Coins 1) : Table X :=
  l.1 * ω.1.1 + l.2 * ω.1.2 + noises B l ω.2

/-- The hybrid, plus uniform multiples of the arguments of the noise. -/
def flooded (m : Mixture X ι) (a₀ a₁ : Table X) : Law (Table X) :=
  (unif ((B.mark × B.mark) × Guesses B ι)).bind fun q =>
    (law (flood B (q.1.1 + a₀, q.1.2 + a₁))).map (mixedBody B P m q.1.1 q.2 + ·)

variable {B P}

/-! ## A hybrid is a noise plus a table that does not depend on its coins -/

theorem hybrid_eq_noises (m : Mixture X ι) (a₀ a₁ : Table X) : hybrid B P m a₀ a₁ =
    (unif ((B.mark × B.mark) × Guesses B ι)).bind fun q =>
      (law (noises B (q.1.1 + a₀, q.1.2 + a₁))).map (mixedBody B P m q.1.1 q.2 + ·) := by
  let regroup : ((B.mark × B.mark) × Guesses B ι) × B.Coins 0 × B.Coins 1 ≃ B.TextCoins ι :=
    ⟨fun p => (p.1.2, (p.1.1.1, p.2.1), p.1.1.2, p.2.2), fun ω => (((ω.2.1.1, ω.2.2.1), ω.1), ω.2.1.2, ω.2.2.2),
      fun _ => rfl, fun _ => rfl⟩
  exact ((law_equiv regroup _).symm.trans (law_prod _)).trans
    (Law.bind_congr _ fun _ => law_congr fun _ => add_assoc ..)

theorem hybrid_eq_second (m : Mixture X ι) (a₀ a₁ : Table X) : hybrid B P m a₀ a₁ =
    (unif (Guesses B ι × B.mark × B.Coins 0)).bind fun q =>
      (law fun p : B.mark × B.Coins 1 => B.blk 1 (p.1 + a₁) p.2).map
        (mixedBody B P m q.2.1 q.1 + B.blk 0 (q.2.1 + a₀) q.2.2 + ·) :=
  (law_equiv (Equiv.prodAssoc ..) _).symm.trans (law_prod _)

/-- The first mark occurs only in its noise if c₁ = 0. -/
theorem hybrid_eq_first (v : TwoInputs X ι) (c a : Table X) : hybrid B P (v, c, 0) a 0 =
    (unif (Guesses B ι × B.mark × B.Coins 1)).bind fun q =>
      (law fun p : B.mark × B.Coins 0 => B.blk 0 (p.1 + a) p.2).map
        (mixedBody B P (v, c, 0) 0 q.1 + B.blk 1 q.2.1 q.2.2 + ·) := by
  let regroup : (Guesses B ι × B.mark × B.Coins 1) × B.mark × B.Coins 0 ≃ B.TextCoins ι :=
    ⟨fun p => (p.1.1, p.2, p.1.2), fun ω => ((ω.1, ω.2.2), ω.2.1), fun _ => rfl, fun _ => rfl⟩
  refine ((law_equiv regroup _).symm.trans (law_prod _)).trans (Law.bind_congr _ fun _ => law_congr fun _ => ?_)
  simp only [mixedBody, mul_zero, add_zero]
  exact add_right_comm ..

/-! ## Neighbouring hybrids are equal once they are flooded -/

/-- Flooding hides a change of the guesses by a permutation, and multiples of the arguments. -/
theorem flooded_eq {m m' : Mixture X ι} {a₀ a₁ : Table X}
    (h : ∀ l₀ l₁ : B.mark, ∃ Φ : Equiv.Perm (Guesses B ι), ∀ g, ∃ η : B.cof 0 × B.cof 1,
      mixedBody B P m l₀ (Φ g) = mixedBody B P m' l₀ g + ((l₀ + a₀) * η.1 + (l₁ + a₁) * η.2)) :
    flooded B P m a₀ a₁ = flooded B P m' a₀ a₁ := by
  have marks_first (m) : flooded B P m a₀ a₁ = (unif (B.mark × B.mark)).bind fun l => (unif (Guesses B ι)).bind fun g =>
      (law (flood B (l.1 + a₀, l.2 + a₁))).map (mixedBody B P m l.1 g + ·) := by
    rw [flooded, unif_prod]
    rfl
  rw [marks_first, marks_first]
  refine Law.bind_congr _ fun l => ?_
  obtain ⟨Φ, hΦ⟩ := h l.1 l.2
  conv_lhs => rw [← law_bijective Φ.bijective, law_bind]
  refine Law.bind_congr _ fun g => ?_
  obtain ⟨η, eq⟩ := hΦ g
  rw [eq, law_map, law_map]
  conv_rhs => rw [← law_comp_fst fun _ => law_add_left η]
  exact law_congr fun ω => by simp only [flood, Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring

/-- One point, in the row z₀ and the column z₁, passes from the first input to the second. -/
theorem flooded_point (sp : B.Spaces) {v} (same : SameOutput B P v) {U₀ : Finset (B.C → F2)}
    {U₁ : Finset (↥B.Cᶜ → F2)} {z₀ z₁} (h₀ : z₀ ∉ U₀) (h₁ : z₁ ∉ U₁) :
    flooded B P (v, among B.C U₀, among B.Cᶜ (insert z₁ U₁)) (among B.C {z₀}) (among B.Cᶜ {z₁}) =
      flooded B P (v, among B.C U₀, among B.Cᶜ U₁) (among B.C {z₀}) (among B.Cᶜ {z₁}) := by
  obtain ⟨hv, hv', t, t', run, run', same⟩ := same
  obtain ⟨y, rfl, rfl⟩ := exists_restrict_eq z₀ z₁
  rw [among_insert h₁, among_single, among_single]
  refine flooded_eq fun l₀ l₁ => (sp.exists_equiv l₀.2 l₁.2 hv hv' run run' same (among_mem _ U₀)
    (by simpa using among_mem B.Cᶜ U₁) (among_eq_zero h₀) (among_eq_zero h₁)).imp fun Φ hΦ g => ?_
  obtain ⟨_, ⟨η₀, mem₀, rfl⟩, _, ⟨η₁, mem₁, rfl⟩, eq⟩ := Submodule.mem_sup.1 (hΦ g)
  have solve {S T D : Table X} (h : D = S + T) : S = T + D := by linear_combination -h - Table.add_self T
  exact ⟨(⟨η₀, mem₀⟩, ⟨η₁, mem₁⟩), solve eq⟩

/-- At the end of a row, its indicator a takes the place of the mark. -/
theorem flooded_row (sp : B.Spaces) {v} (same : SameOutput B P v) (c a : Table X) :
    flooded B P (v, c + a, 0) a 0 = flooded B P (v, c, 1) a 0 := by
  have cofactor (g : Guesses B ι) := sp.mem_cof_zero sp.one_mark (NoiseSystem.mul_word_le
    (sum_mem (t := .univ) fun w _ => Submodule.mul_mem_mul (g.2 w).2 (add_mem (same.1 w) (same.2.1 w)))) one_mem_Bl
  refine flooded_eq fun l _ => ⟨.refl _, fun g => ⟨(⟨_, cofactor g⟩, 0), ?_⟩⟩
  simp only [mixedBody, W.Shape.body, Equiv.refl_apply, Submodule.coe_zero, mul_zero, add_zero, one_mul, mul_one,
    Finset.mul_sum]
  rw [add_assoc _ (Finset.sum ..), ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  linear_combination -Table.add_self ((l : Table X) * ((g.2 w : Table X) * (v.1 w + v.2 w)))

end NoAdvice.Compression
