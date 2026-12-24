import ThreeXors.Compression.NoiseSystem.SystemFromNoisePolynomials
import ThreeXors.Compression.RunningTime.CircuitsForNoiseEntries
import ThreeXors.Compression.RunningTime.ComputedNoiseSystem
import ThreeXors.Compression.RunningTime.ComputedPseudorandomCoins

/-! # Assembling a computable noise system

Proposition 13.16 with its last paragraph. If the specifications, the windows of their spaces, the spaces of the
aggregates and the coin maps are computable in polynomial time, then so is the noise system. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif BiasedNoise Chart

variable {α : Type} {e : α → Unif.Tree} {X : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (X a)]
  {G : Type} [Fintype G] [Coded G] {g₀ : G} {l p : α → ℕ}

/-- The data of Proposition 13.16 are computed from the input `e a` in polynomial time: the four specifications, lists
of windows that witness (Spanned), and generators of U. The tables have polynomial length. -/
structure ULayout (e : α → Unif.Tree) (Λ : ∀ a, Layout (X a) G g₀ (l a) (p a)) [∀ a j, Coded ((Λ a).A j).Plane]
    [∀ a j, Coded ((Λ a).B j).Plane] : Prop where
  coords : Listed e X
  points : PBound e fun a => 2 ^ Fintype.card (X a)
  chartA : ∀ j, UChart e fun a => (Λ a).A j
  chartB : ∀ j, UChart e fun a => (Λ a).B j
  /-- The windows of the spaces of the given tables. -/
  wideA : ∀ j, USpanned (ext e fun a => Draw ((Λ a).A j) ((Λ a).B j))
    (fun q => ((Λ q.1).A j).space ((Λ q.1).B j) q.2) (fun q => l q.1) fun q W => 10 * l q.1 ≤ W.card
  /-- The windows of the spaces of the hidden tables. -/
  wideB : ∀ j, USpanned (ext e fun a => Draw ((Λ a).B j) ((Λ a).A j))
    (fun q => ((Λ q.1).B j).space ((Λ q.1).A j) q.2) (fun q => l q.1) fun q W => 10 * l q.1 ≤ W.card
  /-- The windows of Γ. -/
  guess : USpanned e (fun a => (Λ a).guess) l fun a W => 10 * l a ≤ W.card
  /-- Generators of U. -/
  thin : USpan e fun a => (Λ a).thin

variable {Λ : ∀ a, Layout (X a) G g₀ (l a) (p a)} [∀ a j, Coded ((Λ a).A j).Plane] [∀ a j, Coded ((Λ a).B j).Plane]

/-- There are samplers for the two noises, Σ and Γ whose numbers of bits are computed, and whose circuits are written,
in polynomial time. -/
theorem ULayout.exists_drawn (h : ULayout e Λ) {k : α → ℕ} (hp : ∀ a, p a ≤ 2 ^ k a) (hk : ∀ a, k a + 6 ≤ l a) :
    ∃ D : ∀ a, (Λ a).Drawn, (∀ j, PTime e fun a => (D a).r j) ∧ (PTime e fun a => (D a).samplers.nm) ∧
      (PTime e fun a => (D a).samplers.ng) ∧
      (∀ j, UCirc (ext e fun a => X a → F2) (fun q (z : V ((D q.1).r j) × F2) => (D q.1).val j q.2 z.1 z.2)
        fun q => 2 ^ (2 * l q.1)) ∧
      UCirc (ext e fun a => X a → F2) (fun q b => ((D q.1).samplers.sm b : Table (X q.1)) q.2)
        (fun q => 2 ^ (2 * l q.1)) ∧
      UCirc (ext e fun a => X a → F2) (fun q b => ((D q.1).samplers.sg b : Table (X q.1)) q.2)
        fun q => 2 ^ (2 * l q.1) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The samplers of the two noises.
  choose r val hr circ spec using fun j =>
    exists_ptime_noise_sampler (c := l) (d := fun a => 10 * l a) h.coords h.points
      (h.chartA j) (h.chartB j) (fun a => (Λ a).pointedA j) (fun a => (Λ a).pointedB j) (h.wideA j) (h.wideB j)
      (fun a => (Λ a).card_le j) hp
  -- Those of Σ, which is the space of the frame `g₀`, and of Γ.
  have mark : USpanned e (fun a => (Λ a).mark) l fun a W => 10 * l a ≤ W.card :=
    ((h.wideA 0).pull (fun a => ⟨a, .inl g₀⟩) (PTime.const g₀).inl.ptree_ext).congr fun a => (Λ a).mark_eq
  obtain ⟨nm, sm, hm, circ_m, spec_m⟩ := mark.exists_sampler h.coords h.points
  obtain ⟨ng, sg, hg, circ_g, spec_g⟩ := h.guess.exists_sampler h.coords h.points
  -- All their circuits have size at most 2^(2ℓ).
  replace circ j := (circ j).mono (t := fun q => 2 ^ (2 * l q.1)) fun q => pow (by have := hk q.1; omega)
  replace circ_m := circ_m.mono (t := fun q => 2 ^ (2 * l q.1)) fun q => pow (by omega)
  replace circ_g := circ_g.mono (t := fun q => 2 ^ (2 * l q.1)) fun q => pow (by omega)
  exact ⟨fun a => ⟨(r · a), (val · a), fun j => (spec j a).2,
    ⟨nm a, ng a, sm a, sg a, (spec_m a).2, (spec_g a).2, fun x => circ_m.hasCirc ⟨a, x⟩, fun x => circ_g.hasCirc ⟨a, x⟩,
      fun j x => (circ j).hasCirc ⟨a, x⟩⟩, fun j => (spec j a).1.trans (pow (by have := hk a; omega)),
    (spec_m a).1.trans (pow (by omega)), (spec_g a).1.trans (pow (by omega))⟩, hr, hm, hg, circ, circ_m, circ_g⟩

/-- `Layout.exists_system` for computed data: the noise systems are then computable in polynomial time. -/
theorem ULayout.exists_system (h : ULayout e Λ) {ι : α → Fin 2 × Bool → Type} [∀ a i, Fintype (ι a i)]
    [∀ a i, Coded (ι a i)] {V : ∀ a i, ι a i → Keys.Sub (X a)} (hι : ∀ i, Listed e fun a => ι a i)
    (hV : ∀ i, USpan (ext e fun a => ι a i) fun q => V q.1 i q.2) {J : α → Type} [∀ a, Fintype (J a)]
    [∀ a, Coded (J a)] {r k σ Z : α → ℕ} {Γ : ∀ a, CoinMaps (Λ a).word (J a → Table (X a)) (Fin (r a) → F2)}
    [∀ a, Coded (Γ a).Pr] (hΓ : UCoinMaps e Γ σ) (hσ : ∀ a, σ a ≤ 2 ^ (2 * l a))
    (seeds : ∀ a, Fintype.card (Σ i, ι a i) ≤ p a) (hp : ∀ a, p a ≤ 2 ^ k a) (hk : ∀ a, k a + 6 ≤ l a)
    (hl : ∀ a, 8 * l a ≤ Fintype.card (X a)) (products : ∀ a, Fintype.card (Γ a).Pr ≤ p a)
    (selected : ∀ a x, 1 / 2 ^ p a ≤ (unifOn (Γ a).seeds).pr fun k => (Γ a).sel k x = 1)
    (sel : ∀ a, HasCirc (Γ a).sel (Z a)) (few : ∀ a, Fintype.card (J a) ≤ p a)
    (rows : ∀ a, 2 ^ (Γ a).rows.card * (r a + 1) * 2 ^ (10 * l a) ≤ 2 ^ (Fintype.card (X a) + 2 * l a))
    (cols : ∀ a, 10 * l a ≤ (Γ a).rows.card) (hZ : ∀ a, 2 ^ Fintype.card (X a) * p a ≤ Z a) :
    ∃ (C : ∀ a, BlockSystem (X a) (p a) (2 ^ (Fintype.card (X a) - 8 * l a)) (2 ^ (2 * l a)) (Z a))
      (_ : ∀ a, BlockCodes (C a)), UBlockSystem e C ∧ ∀ a s s' ε,
      (∀ j, Shifts (V a (j, true)) ((Λ a).A j) ((Λ a).B j) g₀ s ε) →
      (∀ j, Shifts (V a (j, false)) ((Λ a).B j) ((Λ a).A j) g₀ s ε) → (Γ a).Secure s' (2 * ε) →
      s' + 2 ^ Fintype.card (X a) * (8 * p a + 3) ≤ s → (C a).Secure s' (2 * ε) := by
  -- Build the noise systems from computed samplers.
  obtain ⟨D, hr, hm, hg, val, sm, sg⟩ := h.exists_drawn hp hk
  have part := hΓ.part.mono (t := fun q => 2 ^ (2 * l q.1)) fun q => hσ q.1
  have fits (a) : (Λ a).Fits (Σ i, ι a i) (Γ a) (Z a) := ⟨seeds a, hl a, products a, selected a,
    fun o x => part.hasCirc ⟨a, o, x⟩, sel a, few a, rows a, cols a, hZ a⟩
  let C (a) := (D a).system (fun q : Σ i, ι a i => V a q.1 q.2) (fits a)
  -- Their strings are tuples of bits or of tables, which are represented as data in the usual way.
  let _ (a) : BlockCodes (C a) :=
    { products := (inferInstance : Coded (Γ a).Pr)
      coins j := (inferInstance : Coded (Fin ((D a).r j) → F2))
      coinsIdx j := (inferInstance : Coded (Idx (Fin ((D a).r j) → F2)))
      first := (inferInstance : Coded ((Σ i, ι a i) → Table (X a)))
      firstIdx := (inferInstance : Coded (Idx ((Σ i, ι a i) → Table (X a))))
      second := (inferInstance : Coded (J a → Table (X a)))
      secondIdx := (inferInstance : Coded (Idx (J a → Table (X a))))
      short := (inferInstance : Coded (Fin (r a) → F2))
      shortIdx := (inferInstance : Coded (Idx (Fin (r a) → F2))) }
  have cube : Listed e fun a => X a → F2 := .tables h.coords h.points
  have tables : PSpace e fun a => Table (X a) := .arrow cube (.const F2)
  -- The public set is computed from the aggregates. The rest is among the hypotheses.
  have index : Listed e fun a => Σ i, ι a i := .sigma_const hι
  -- Join the generators for the four families of aggregates.
  have each : USpan (ext e fun a => Σ i, ι a i) fun q => V q.1 q.2.1 q.2.2 := by
    choose gen hgen eq using hV
    exact ⟨fun q => gen q.2.1 ⟨q.1, q.2.2⟩, PTree.of_cover PTime.var.sigmaFst
      (fun i (q : Σ a, ι a i) => (⟨q.1, i, q.2⟩ : Σ a, Σ i, ι a i)) (fun q => ⟨⟨q.1, q.2.2⟩, rfl⟩) fun i =>
        (hgen i).pull id (PTree.self.fst.node PTree.self.snd.snd), fun q => eq q.2.1 ⟨q.1, q.2.2⟩⟩
  have ind : PTime (ext e fun a => (Σ i, ι a i) → Table (X a)) fun q => zeros q.2 := by
    unfold zeros
    ptime
  exact ⟨C, inferInstance, ⟨h.coords, h.points, hm, hg, hΓ.rows, hΓ.products, fun j => .cube (hr j),
    .arrow index tables, .arrow hΓ.tables tables, .cube hΓ.length, .pi index tables.pAdd each, hΓ.seeds,
    ⟨_, h.thin, fun a => ⟨le_rfl, (C a).dim_le⟩⟩, ind, hΓ.sel, sm, sg, val, part⟩,
    fun a _ _ _ => (D a).secure (fits a)⟩

end Pke.IndependentFactors
