import NoAdvice.Compression.Encoding
import NoAdvice.Compression.RowCoins
import ThreeXors.Compression.RunningTime.AssemblingComputedNoiseSystems

/-! # A noise system from two noise polynomials

Each of the two noises needs invariance under shifts twice: for itself, which gives absorption, and for its mirror
image, which gives translation. The seed holds the tables for all four. This is the last part of Proposition 20.1. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif BiasedNoise Chart

variable {α : Type} {e : α → Unif.Tree} {X : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (X a)]

/-- A noise system is secure against algorithms if its two noises and its coins are. -/
structure SecureSystem {p d σ Z : α → ℕ} [HasInput α] (e : α → Unif.Tree)
    (C : ∀ a, BlockSystem (X a) (p a) (d a) (σ a) (Z a)) [∀ a, BlockCodes (C a)] : Prop where
  noise : SecureNoise e (fun a => (C a).blocks) fun a => ⟨unifOn (C a).seeds, (C a).ind⟩
  coins : SecureCoins e fun a => (C a).coins

namespace Compression
variable {G : Type} [Fintype G] [Coded G] {g₀ : G} {l p : α → ℕ} {Λ : ∀ a, Layout (X a) G g₀ (l a) (p a)}
  [∀ a j, Coded ((Λ a).A j).Plane] [∀ a j, Coded ((Λ a).B j).Plane] {ι : α → Fin 2 × Bool → Type}
  [∀ a i, Fintype (ι a i)] [∀ a i, Coded (ι a i)] {V : ∀ a i, ι a i → Keys.Sub (X a)}

/-- The spaces of the four families of seed tables, as one family. -/
theorem span_allSeeds (hV : ∀ i, USpan (ext e fun a => ι a i) fun q => V q.1 i q.2) :
    USpan (ext e fun a => Σ i, ι a i) fun q => V q.1 q.2.1 q.2.2 := by
  choose gen hgen eq using hV
  exact ⟨fun q => gen q.2.1 ⟨q.1, q.2.2⟩, PTree.of_cover PTime.var.sigmaFst
    (fun i (q : Σ a, ι a i) => (⟨q.1, i, q.2⟩ : Σ a, Σ i, ι a i)) (fun q => ⟨⟨q.1, q.2.2⟩, rfl⟩) fun i =>
      (hgen i).pull id (PTree.self.fst.node PTree.self.snd.snd), fun q => eq q.2.1 ⟨q.1, q.2.2⟩⟩

/-- Translation for noise number j of a layout, however its coins are drawn. -/
theorem translation_of_layout [HasInput α] {I Ω : α → Type} [∀ a, Fintype (I a)] [∀ a, Coded (I a)] [∀ a, Finite (Ω a)]
    [∀ a, Nonempty (Ω a)] {U : ∀ a, I a → Keys.Sub (X a)} {j : Fin 2}
    (h : SecureShifts e U (fun a => (Λ a).B j) (fun a => (Λ a).A j) g₀) (points : Listed e fun a => X a → F2)
    (hI : Listed e I) (planes : Listed e fun a => ((Λ a).A j).Plane) (frame : PTime e fun a => ((Λ a).A j).frame)
    (marks : NoAdvice.Coins e fun a => ((Λ a).B j).M ((Λ a).A j) g₀) (noise : ∀ a, Table (X a) → Ω a → Table (X a))
    (same : ∀ a m, law (noise a m) = law (block ((Λ a).A j) ((Λ a).B j) g₀ m)) :
    AlikeOn e (fun a => seedAtom (U a)) (fun a t => t ∈ W.onPart (Λ a).C j)
      (fun a t => law fun q : (Λ a).mark × Ω a => noise a (q.1 + t) q.2)
      fun a _ => law fun q : (Λ a).mark × Ω a => noise a q.1 q.2 := by
  refine (h.translation points hI planes (fun a => (Λ a).pointedA j) frame marks).special (fun _ t => t)
    fun a t ok => ?_
  have marked (t) : (law fun q : (Λ a).mark × Ω a => noise a (q.1 + t) q.2) =
      law fun q : ((Λ a).B j).S × _ => block ((Λ a).A j) ((Λ a).B j) g₀ (q.1 + t) q.2 := by
    rw [(Λ a).S_eq j]
    exact law_prod_congr fun m => same a (m + t)
  exact ⟨⟨(Λ a).onPart_le j ok, fun i hi _ hq => (Λ a).leg j i hi (Submodule.mul_mem_mul ok hq)⟩, marked t,
    by simpa only [add_zero] using marked 0⟩

/-- **Proposition 20.1.** A computed layout Λ, seed spaces V and coins Γ of the right sizes make a computed noise
system. It is secure against algorithms wherever the coins are secure and the four noises are invariant under shifts. -/
theorem exists_system (h : ULayout e Λ) (cut : PTime e fun a => (Λ a).C)
    (cofactors : ∀ j, USpan e fun a => ((Λ a).A j).P) (hι : ∀ i, Listed e fun a => ι a i)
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
      (_ : ∀ a, BlockCodes (C a)), UBlockSystem e C ∧
      ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (∀ j, SecureShifts e' (fun x => V (ψ x) (j, true)) (fun x => (Λ (ψ x)).A j) (fun x => (Λ (ψ x)).B j) g₀) →
        (∀ j, SecureShifts e' (fun x => V (ψ x) (j, false)) (fun x => (Λ (ψ x)).B j) (fun x => (Λ (ψ x)).A j) g₀) →
        (SecureCoins e' fun x => Γ (ψ x)) → SecureSystem e' fun x => C (ψ x) := by
  -- The system is that of Three XORs. D draws the two noises from strings of bits.
  obtain ⟨D, hr, hm, hg, val, sm, sg⟩ := h.exists_drawn hp hk
  have part := hΓ.part.mono (t := fun q => 2 ^ (2 * l q.1)) fun q => hσ q.1
  have fits (a) : (Λ a).Fits (Σ i, ι a i) (Γ a) (Z a) := ⟨seeds a, hl a, products a, selected a,
    fun o x => part.hasCirc ⟨a, o, x⟩, sel a, few a, rows a, cols a, hZ a⟩
  let C (a) := (D a).system (fun q : Σ i, ι a i => V a q.1 q.2) (fits a)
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
  have index : Listed e fun a => Σ i, ι a i := .sigma_const hι
  have span : USpan e fun a => .pi Set.univ fun q : Σ i, ι a i => V a q.1 q.2 :=
    .pi index tables.pAdd (span_allSeeds hV)
  have ind : PTime (ext e fun a => (Σ i, ι a i) → Table (X a)) fun q => zeros q.2 := by unfold zeros; ptime
  refine ⟨C, inferInstance, ⟨h.coords, h.points, hm, hg, hΓ.rows, hΓ.products, fun j => .cube (hr j),
    .arrow index tables, .arrow hΓ.tables tables, .cube hΓ.length, span, hΓ.seeds,
    ⟨_, h.thin, fun a => ⟨le_rfl, (C a).dim_le⟩⟩, ind, hΓ.sel, sm, sg, val, part⟩,
    fun γ _ e' ψ hψ hA hB coins => ⟨?_, coins⟩⟩
  -- The reduction draws from the spaces, and computes a noise by running its circuit at every point.
  have points := cube.pull ψ hψ
  have drawn {U : ∀ a, Keys.Sub (X a)} (hU : USpan e U) := (NoAdvice.Coins.subspace hU tables.pAdd).pull ψ hψ
  have marksA (j) := ((h.wideA j).pull (fun a => ⟨a, .inl g₀⟩) (PTime.const g₀).inl.ptree_ext).uSpan h.coords h.points
  have marksB (j) := ((h.wideB j).pull (fun a => ⟨a, .inl g₀⟩) (PTime.const g₀).inl.ptree_ext).uSpan h.coords h.points
  have bits (j) : NoAdvice.Coins e fun a => Pke.V ((D a).r j) := by have := hr j; ptime
  have time (j) : PTime (ext e fun a => Table (X a) × Pke.V ((D a).r j)) fun q x => (D q.1).val j x q.2.2 (q.2.1 x) :=
    have := hr j
    .lam (cube.pull _ ptree_ext) (((val j).ptime (by ptime) (.const F2)).pull
      (fun q : Σ q : Σ a, Table (X a) × Pke.V ((D a).r j), X q.1 → F2 => ⟨⟨q.1.1, q.2⟩, q.1.2.2, q.1.2.1 q.2⟩)
      (by ptree))
  -- What holds on the public set of one family of tables holds on that of all four.
  have all := (NoAdvice.Coins.subspace span (PSpace.arrow index tables).pAdd).pull ψ hψ
  have together {κ : γ → Type} [∀ x, Coded (κ x)] {c : ∀ x, κ x → Prop} {μ ν} (i)
      (one : AlikeOn e' (fun x => seedAtom (V (ψ x) i)) c μ ν) :
      AlikeOn e' (fun x => seedAtom fun q : Σ i, ι (ψ x) i => V (ψ x) q.1 q.2) c μ ν :=
    .more_seeds (U := fun x (q : Σ i, ι (ψ x) i) => V (ψ x) q.1 q.2) (fun _ k => ⟨i, k⟩) one
      (fun _ => sigma_mk_injective) points (.lam ((hι i).pull ψ hψ) (PTree.node (PTime.const i) PTime.var)) all
  have same (a j m) : law (((Λ a).blocks (D a).val).blk j m) = law (block ((Λ a).A j) ((Λ a).B j) g₀ m) :=
    ((D a).isBlock j).law_eq m
  exact {
    coords := h.coords.pull ψ hψ
    few := h.points.pull ψ hψ
    cut := cut.pull ψ hψ
    marks := drawn ((marksA 0).congr fun a => (Λ a).mark_eq)
    guesses := drawn (h.guess.uSpan h.coords h.points)
    cofactors j := drawn (cofactors j)
    coins j := (bits j).pull ψ hψ
    time j := (time j).pull _ (hψ.ext_map _)
    absorbs j := (together _ ((hA j).absorption points ((hι _).pull ψ hψ) ((h.chartB j).planes.pull ψ hψ))).special
      (fun _ k => k) fun x k ok => ⟨ok, same .., law_comp_congr (same _ j k.1) (· + k.1 * k.2)⟩
    translates j := together _ (translation_of_layout (Λ := fun x => Λ (ψ x)) (hB j) points ((hι _).pull ψ hψ)
      ((h.chartA j).planes.pull ψ hψ) ((h.chartA j).frame.pull ψ hψ) (drawn (marksB j)) _ fun x => same (ψ x) j) }

end Compression
end NoAdvice
