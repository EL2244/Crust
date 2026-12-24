import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.Compression.Noise.AbsorptionAndTranslation
import ThreeXors.Compression.NoiseSystem.NoiseFromBitStrings
import ThreeXors.Compression.NoiseSystem.SystemWithCoins

/-! # From noise specifications to a noise system

Proposition 13.16. Its hypotheses on the spaces are collected in `Layout`. With samplers (`Drawn`), aggregates and coin
maps, they give a noise system with the parameters (p, 2^(n − 8ℓ), 2^(2ℓ), Z). It is secure if both pairs of
specifications are invariant under shifts in both orders and the coins are pseudorandom (`Layout.exists_system`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Pke.Keys Chart

/-- The spaces of a noise system and a pair of specifications for each of its two noises, with the conditions (Spaces),
(Thin pair), (Shiftable) and (Spanned) of Proposition 13.16. The number `p` bounds the number of frames and noise
products of each noise. -/
structure Layout (X G : Type) [Fintype X] [DecidableEq X] [Fintype G] (g₀ : G) (l p : ℕ) : Type 1 where
  /-- The first part C₁ of the cut. -/
  C : Finset X
  /-- The spaces Σ, Γ, V and U. -/
  (mark guess word thin : Keys.Sub X)
  /-- The pair of specifications of each noise. -/
  (A B : Fin 2 → Chart X G)
  /-- (Shiftable): the argument of each noise comes from Σ. -/
  S_eq : ∀ j, (B j).S = mark
  /-- (Closure), with the next four fields. -/
  one_guess : 1 ∈ guess
  one_word : 1 ∈ word
  mark_mul : mark * mark ≤ guess
  subst_guess : ∀ f ∈ guess, ∀ y, (fun x => f (C.piecewise y x)) ∈ guess
  subst_word : ∀ f ∈ word, ∀ y, (fun x => f (C.piecewise y x)) ∈ word
  /-- (Cofactors), with the space P of the first specification as Π_j. -/
  cof : ∀ j, mark * guess * (word ⊔ guess) * W.onPart C j ≤ (A j).P
  /-- (Range) for the guesses and their checks. -/
  thin_mul : guess * (word ⊔ guess * guess) ≤ thin
  /-- (Thin pair), with the next four fields. -/
  thinA : ∀ j, (A j).Thin (B j) thin
  thinB : ∀ j, (B j).Thin (A j) thin
  pointedA : ∀ j, (A j).Pointed g₀
  pointedB : ∀ j, (B j).Pointed g₀
  disjoint : ∀ j g, (A j).H g = ⊥ ∨ (B j).H g = ⊥
  /-- (Shiftable): D_j lies in the space P of the second specification. -/
  onPart_le : ∀ j, W.onPart C j ≤ (B j).P
  /-- (Shiftable): the noise factors with the frame `g₀` absorb their main cofactors times D_j. -/
  leg : ∀ j i, (A j).frame i = g₀ → W.onPart C j * (A j).L i ≤ (A j).C i
  /-- (Spanned), with the next two fields. -/
  wideA : ∀ j i, Spanned ((A j).space (B j) i) l (10 * l ≤ ·.card)
  wideB : ∀ j i, Spanned ((B j).space (A j) i) l (10 * l ≤ ·.card)
  wide_guess : Spanned guess l (10 * l ≤ ·.card)
  /-- (Counts), for the frames and noise products. -/
  card_le : ∀ j, Fintype.card G + Fintype.card (A j).Plane + Fintype.card (B j).Plane ≤ p
  dim_le : Module.finrank F2 thin * 2 ^ (9 * l) ≤ 2 ^ Fintype.card X

/-- A length that is at most 2^(n + 2ℓ − 10ℓ) is at most the parameter d = 2^(n − 8ℓ). -/
theorem le_two_pow_sub {x n l : ℕ} (h : x * 2 ^ (10 * l) ≤ 2 ^ (n + 2 * l)) (hl : 8 * l ≤ n) : x ≤ 2 ^ (n - 8 * l) := by
  refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (Nat.two_pow_pos (10 * l))
  rw [← pow_add]
  congr 1
  omega

variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] {g₀ : G} {l p : ℕ}

namespace Layout
variable (Λ : Layout X G g₀ l p)

/-- Σ is the space of the frame `g₀`, so (Spanned) holds for it too. -/
theorem mark_eq : Λ.mark = (Λ.A 0).space (Λ.B 0) (.inl g₀) := by
  simp only [space, M, (Λ.pointedA 0).H_eq, sup_bot_eq, Λ.S_eq]

/-- The noise system with these spaces and the functions `val` as its noises. -/
def blocks {r : Fin 2 → ℕ} (val : ∀ j, (X → F2) → V (r j) → F2 → F2) : W.NoiseSystem X :=
  { C := Λ.C, mark := Λ.mark, guess := Λ.guess, word := Λ.word, thin := Λ.thin, cof j := (Λ.A j).P
    Coins j := Fin (r j) → F2, val := val }

/-- Samplers for the two noises and for Σ and Γ. Each reads at most 2^(n − 8ℓ) bits and has a circuit of size 2^(2ℓ) for
each entry. -/
structure Drawn : Type where
  /-- The number of random bits of each noise. -/
  r : Fin 2 → ℕ
  /-- The entry of each noise at a point, from these bits and the entry of its argument. -/
  val : ∀ j, (X → F2) → V (r j) → F2 → F2
  isBlock : ∀ j, SamplesNoise (Λ.A j) (Λ.B j) g₀ p (val j)
  /-- The samplers of Σ and Γ. -/
  samplers : (Λ.blocks val).Samplers (2 ^ (2 * l)) (2 ^ (2 * l))
  coins_le : ∀ j, r j * 2 ^ (10 * l) ≤ 2 ^ (Fintype.card X + 2 * l)
  mark_le : samplers.nm * 2 ^ (10 * l) ≤ 2 ^ (Fintype.card X + 2 * l)
  guess_le : samplers.ng * 2 ^ (10 * l) ≤ 2 ^ (Fintype.card X + 2 * l)

/-- The bounds that a noise system needs of the aggregates, which are indexed by `ι`, and of the coin maps `Γ`. -/
structure Fits (ι : Type) [Fintype ι] {J : Type} [Fintype J] {r : ℕ}
    (Γ : CoinMaps Λ.word (J → Table X) (Fin r → F2)) (Z : ℕ) : Prop where
  /-- The number of aggregates. -/
  seeds : Fintype.card ι ≤ p
  room : 8 * l ≤ Fintype.card X
  /-- The number of products in the coins. -/
  products : Fintype.card Γ.Pr ≤ p
  selected : ∀ x, 1 / 2 ^ p ≤ (unifOn Γ.seeds).pr fun k => Γ.sel k x = 1
  /-- The cost of one entry of a coin map. -/
  circ : ∀ a x, HasCirc (Γ.part a · x) (2 ^ (2 * l))
  sel : HasCirc Γ.sel Z
  /-- The number of tables in the second seed. -/
  few : Fintype.card J ≤ p
  /-- The strings of all rows together are short. -/
  rows : 2 ^ Γ.rows.card * (r + 1) * 2 ^ (10 * l) ≤ 2 ^ (Fintype.card X + 2 * l)
  /-- The set H is large, so there are few columns. -/
  cols : 10 * l ≤ Γ.rows.card
  /-- `Z` bounds the length of `p` tables, and the cost of finding their common zeros. -/
  work : 2 ^ Fintype.card X * p ≤ Z

variable {Λ} (D : Λ.Drawn) {J : Type} [Fintype J] {r Z : ℕ} {Γ : CoinMaps Λ.word (J → Table X) (Fin r → F2)}

/-- (Closure), (Cofactors) and (Range) hold. The noise lies in U by Lemma 13.11(a). -/
theorem Drawn.spaces : (Λ.blocks D.val).Spaces :=
  ⟨(Λ.S_eq 0).le (Λ.pointedB 0).one_S, Λ.one_guess, Λ.one_word, Λ.mark_mul, Λ.subst_guess, Λ.subst_word,
    Λ.cof 0, (mul_le_mul_left (mul_le_mul_right le_sup_left _) _).trans (Λ.cof 1), Λ.thin_mul, fun j m hm ξ =>
      let ⟨ω, e⟩ := (D.isBlock j).value m ξ
      (show (Λ.blocks D.val).blk j m ξ = _ from e) ▸
        block_mem (Λ.thinA j) (Λ.thinB j) (Λ.disjoint j) (Λ.S_eq j ▸ hm) ω⟩

/-- A seed of at most `p` tables has at most `Z` bits. -/
private theorem len_tables_le {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ p) (hZ : 2 ^ Fintype.card X * p ≤ Z) :
    len (ι → Table X) ≤ Z := by
  rw [len_fun, len_fun, len_F2, show Fintype.card (X → F2) = 2 ^ Fintype.card X by simp, mul_one, mul_comm]
  exact le_trans (by gcongr) hZ

/-- The noise system, whose public set consists of the common zeros of aggregates from the spaces `V`. -/
noncomputable def Drawn.system {ι : Type} [Fintype ι] (V : ι → Keys.Sub X) (h : Λ.Fits ι Γ Z) :
    BlockSystem X p (2 ^ (Fintype.card X - 8 * l)) (2 ^ (2 * l)) Z where
  blocks := Λ.blocks D.val
  coinsGroup j := inferInstanceAs (AddCommGroup (Fin (D.r j) → F2))
  coinsLinear j := inferInstanceAs (LinearBits (Fin (D.r j) → F2))
  spaces := D.spaces
  biased := ⟨fun j => (D.isBlock j).one, fun j => (D.isBlock j).zero⟩
  samplers := D.samplers
  M := ι → Table X
  seeds := .pi Set.univ V
  ind := zeros
  dense x := le_trans (by have := h.seeds; gcongr; exact one_le_two) (le_pr_zeros _ x)
  M' := J → Table X
  Ω := Fin r → F2
  coins := Γ
  products_le := h.products
  selected := h.selected
  part_circ := h.circ
  sel_circ := h.sel
  ind_circ := hasCirc_zeros.mono ((Nat.mul_le_mul_left _ h.seeds).trans h.work)
  len_le := by exact len_tables_le h.seeds h.work
  len_le' := by exact len_tables_le h.few h.work
  dim_le := by
    refine le_two_pow_sub ?_ h.room
    calc _ = Module.finrank F2 Λ.thin * 2 ^ (9 * l) * 2 ^ l := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ Fintype.card X * 2 ^ (2 * l) := Nat.mul_le_mul Λ.dim_le (Nat.pow_le_pow_right two_pos (by omega))
      _ = _ := (pow_add ..).symm
  mark_le := le_two_pow_sub D.mark_le h.room
  guess_le := le_two_pow_sub D.guess_le h.room
  coins_le j := (by simp : len (Fin (D.r j) → F2) = D.r j).trans_le (le_two_pow_sub (D.coins_le j) h.room)
  rows_le := le_two_pow_sub (by simpa using h.rows) h.room
  cols_le := Nat.pow_le_pow_right two_pos (by have := h.cols; rw [Finset.card_compl]; omega)

/-- The noise system is secure, by Proposition 13.13. For the noise `j`, the aggregates `V (j, true)` give (Absorption),
and the aggregates `V (j, false)` give (Translation). -/
theorem Drawn.secure {ι : Fin 2 × Bool → Type} [∀ i, Fintype (ι i)] {V : ∀ i, ι i → Keys.Sub X}
    (h : Λ.Fits (Σ i, ι i) Γ Z) {s s' : ℕ} {ε : ℝ} (hA : ∀ j, Shifts (V (j, true)) (Λ.A j) (Λ.B j) g₀ s ε)
    (hB : ∀ j, Shifts (V (j, false)) (Λ.B j) (Λ.A j) g₀ s ε) (coins : Γ.Secure s' (2 * ε))
    (hs : s' + 2 ^ Fintype.card X * (8 * p + 3) ≤ s) : (D.system (fun q => V q.1 q.2) h).Secure s' (2 * ε) := by
  let B := Λ.blocks D.val
  have law_blk (j m) : law (B.blk j m) = law (block (Λ.A j) (Λ.B j) g₀ m) := (D.isBlock j).law_eq m
  have seeds := h.seeds
  refine ⟨show B.Secure (seedAtom fun q : Σ i, ι i => V q.1 q.2) s' (2 * ε) from ⟨?_, ?_⟩, coins⟩
  all_goals
    have size (i : Fin 2 × Bool) {k : ℕ} (hk : k ≤ p) :
        s' + 2 ^ Fintype.card X * (2 * Fintype.card (ι i) + 6 * k + 3) ≤ s := by
      have := (Fintype.card_le_of_injective _ (sigma_mk_injective (β := ι) (i := i))).trans seeds
      exact le_trans (by gcongr; omega) hs
  -- (Absorption) holds on the public set of the pair of the noise `j`, and so on that of all aggregates.
  · intro j m _ η hη
    have := indist_seedAtom_sigma V _ ((hA j).absorption (size _ (by have := Λ.card_le j; omega)) m hη)
    rwa [← law_blk, ← law_comp_congr (law_blk j m) (· + m * η)] at this
  -- (Translation) follows in the same way from the exchanged pair and (Shiftable).
  · intro j ξ hξ
    have := indist_seedAtom_sigma V _ ((hB j).translation (Λ.pointedA j) (size _ (by have := Λ.card_le j; omega))
      (Λ.onPart_le j hξ) fun i hi _ hq => Λ.leg j i hi (Submodule.mul_mem_mul hξ hq))
    rw [Λ.S_eq j] at this
    -- The sampled noise has the distribution of the polynomial.
    have e (η : Table X) : (law fun q : Λ.mark × B.Coins j => B.blk j (q.1 + η) q.2) =
        law fun q : Λ.mark × _ => block (Λ.A j) (Λ.B j) g₀ (q.1 + η) q.2 :=
      law_prod_congr fun m => law_blk j (m + η)
    have e₀ := e 0
    simp only [add_zero] at e₀
    rwa [← e, ← e₀] at this

end Layout

/-- **Proposition 13.16**, with given coin maps `Γ` in place of the quadratic generator. The samplers come from
(Spanned). -/
theorem Layout.exists_system (Λ : Layout X G g₀ l p) {ι : Fin 2 × Bool → Type} [∀ i, Fintype (ι i)]
    (V : ∀ i, ι i → Keys.Sub X) {J : Type} [Fintype J] {r a Z : ℕ} (Γ : CoinMaps Λ.word (J → Table X) (Fin r → F2))
    (seeds : Fintype.card (Σ i, ι i) ≤ p) (hp : p ≤ 2 ^ a) (ha : a + 6 ≤ l) (hl : 8 * l ≤ Fintype.card X)
    (products : Fintype.card Γ.Pr ≤ p) (selected : ∀ x, 1 / 2 ^ p ≤ (unifOn Γ.seeds).pr fun k => Γ.sel k x = 1)
    (circ : ∀ a x, HasCirc (Γ.part a · x) (2 ^ (2 * l))) (sel : HasCirc Γ.sel Z) (few : Fintype.card J ≤ p)
    (rows : 2 ^ Γ.rows.card * (r + 1) * 2 ^ (10 * l) ≤ 2 ^ (Fintype.card X + 2 * l)) (cols : 10 * l ≤ Γ.rows.card)
    (hZ : 2 ^ Fintype.card X * p ≤ Z) :
    ∃ C : BlockSystem X p (2 ^ (Fintype.card X - 8 * l)) (2 ^ (2 * l)) Z, ∀ s s' ε,
      (∀ j, Shifts (V (j, true)) (Λ.A j) (Λ.B j) g₀ s ε) → (∀ j, Shifts (V (j, false)) (Λ.B j) (Λ.A j) g₀ s ε) →
      Γ.Secure s' (2 * ε) → s' + 2 ^ Fintype.card X * (8 * p + 3) ≤ s → C.Secure s' (2 * ε) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- By (Spanned), the two noises, Σ and Γ have samplers.
  choose r' val short law_val value small one zero using fun j =>
    exists_noise_sampler (Λ.pointedA j) (Λ.pointedB j) (Λ.wideA j) (Λ.wideB j) (Λ.card_le j) hp
  obtain ⟨nm, sm, short_m, onto_m, circ_m⟩ := (Λ.mark_eq ▸ Λ.wideA 0 (.inl g₀) : Spanned Λ.mark _ _).exists_sampler
  obtain ⟨ng, sg, short_g, onto_g, circ_g⟩ := Λ.wide_guess.exists_sampler
  -- They have the required sizes, since `p` is at most 2^(ℓ − 6).
  let D : Λ.Drawn := ⟨r', val, fun j => ⟨law_val j, value j, one j, zero j⟩,
    ⟨nm, ng, sm, sg, onto_m, onto_g, fun x => (circ_m x).mono (pow (by omega)),
      fun x => (circ_g x).mono (pow (by omega)), fun j x => (small j x).mono (pow (by omega))⟩,
    fun j => (short j).trans (pow (by omega)), short_m.trans (pow (by omega)), short_g.trans (pow (by omega))⟩
  exact ⟨_, fun _ _ _ => D.secure ⟨seeds, hl, products, selected, circ, sel, few, rows, cols, hZ⟩⟩

end Pke.BiasedNoise
