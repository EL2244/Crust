import ThreeXors.Compression.NoiseSystem.SpacesOfNoiseSystem
import ThreeXors.Compression.RunningTime.StatesAndMoves
import ThreeXors.ThinTables.RunningTime.SamplersFromWindowLists

/-! # Computing the base data of the noise system

Part of Proposition 29.9(b), for the objects of Steps 1 and 2 in the proof of Theorem 28.1. The set H, the input terms,
the base data of the two noises and of the coins, and the spaces Γ and U_κ are computable in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Pke.IndependentFactors.Noise Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X A : α → Type} {C : α → Codes}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)]

section Ground
variable [∀ a, Coded (A a)] {w : ∀ a, Ground (Nd a) (C a) (X a) (A a)}

namespace UGround
variable (h : UGround e w) {c : α → ℕ} {P : ∀ a, Finset (X a) → Prop}
include h

/-- The windows of Sp S can be listed if the family `S` can. -/
theorem spanOf {S : ∀ a, Set (Finset (A a))} (hS : UFew e fun a θ => θ ∈ S a) (few : ∀ a, Nat.card (S a) ≤ 2 ^ c a)
    (all : ∀ a, ∀ θ ∈ S a, P a ((w a).meet θ)) : USpanned e (fun a => (w a).spanOf (S a)) c P :=
  have := hS.finite
  .biSup (W := fun a => (w a).meet) hS.listed (by ptime) few all

/-- The windows of the space spanned by the sets of at most `r` output grids can be listed. For r = 2 this space is
Γ. -/
theorem markSpace (r : ℕ) (few : ∀ a, Nat.card {θ // (w a).Terminals true r θ} ≤ 2 ^ c a)
    (all : ∀ a θ, (w a).Terminals true r θ → P a ((w a).meet θ)) : USpanned e (fun a => (w a).gridSpan r) c P :=
  h.spanOf (h.few_sets_of_outputGrids (.const _) r) few all

/-- Generators of the space U_κ can be listed, if κ is a constant. -/
theorem U (points : PBound e fun a => 2 ^ Fintype.card (X a)) {k : ℕ} (hk : ∀ a, (w a).κ = k) :
    USpan e fun a => (w a).U := (h.sys.space points k).congr fun a => congrArg (w a).sys.space (hk a)
end UGround

/-- The bipartitions of the two cuts are computed from the input `e a` in polynomial time, and the sources of the coins
are recognized. -/
structure UExtras (e : α → Unif.Tree) (t : ∀ a, Extras (w a)) : Prop where
  ground : UGround e w
  row : PTime e fun a => (t a).row
  fst : PTime e fun a => (t a).fst
  co : PDec (ext e fun a => Src (C a)) fun p => (t p.1).Co p.2

namespace UExtras
variable {t : ∀ a, Extras (w a)} (h : UExtras e t)
include h

attribute [ptime] row fst

/-- The set H is computable. -/
@[ptime] theorem rows : PTime e fun a => (t a).rows := h.ground.sys.real.app _ _ (by ptime)
@[ptime] theorem ptime_blindLit {j : α → Fin 2} (hj : PTime e j) : PTime e fun a => (t a).blindLit (j a) := by
  unfold Extras.blindLit
  ptime

/-- The terms of the coins can be listed. -/
theorem few_coinTerms : UFew e fun a => (t a).IsCoinTerm :=
  let ⟨k, eq⟩ := h.ground.n₀
  have := h.co
  few_fresh h.ground.sys.lit ((UFew.ofOption (ptime_source .var)).bex (by ptime)) ((PTime.const k).congr eq)
    fun a => (eq a).le

/-- The input terms can be listed. -/
theorem few_inputTerms : UFew e fun a => (t a).IsInputTerm :=
  (UFew.eq .empty).or ((UFew.eq (by ptime)).or (h.few_coinTerms.image (by ptime)))

variable [∀ a, DecidableEq (A a)]

/-- The family 𝔚_r can be listed. -/
theorem words (r : ℕ) : UFew e fun a θ => θ ∈ (t a).words r :=
  have := h.ground
  (((h.ground.few_sets_of_outputGrids (.const true) r).prod h.few_inputTerms).image
    (f := fun a q => q.1 ∪ q.2.image (w a).lit) (by ptime)).congr fun _ _ =>
      ⟨fun ⟨F, L, hF, hL, eq⟩ => ⟨(F, L), ⟨hF, hL⟩, eq⟩, fun ⟨q, hq, eq⟩ => ⟨q.1, q.2, hq.1, hq.2, eq⟩⟩
variable {j : α → Fin 2} (hj : PTime e j)
include hj

/-- The base datum of the first specification of a noise is computable. -/
theorem baseA : UBase e fun a => (t a).baseA (j a) :=
  have := h.ground
  ⟨h.ground, .const false, .eq (by ptime), ((h.words 5).image (f := fun a θ => θ ∪ {(w a).lit ((t a).blindLit (j a))})
    (by ptime)).congr fun _ _ => exists_congr fun _ => and_congr_right' eq_comm⟩

/-- So is that of the second. -/
theorem baseB : UBase e fun a => (t a).baseB (j a) :=
  have := h.ground
  ⟨h.ground, .const true, .empty, .eq (by ptime)⟩
end UExtras

end Ground

variable {w : ∀ a, World (Nd a) (C a) (X a)}

/-- The four base data of the two noises are computable. -/
theorem UExtras.base {t : ∀ a, Extras (w a).ground} (h : UExtras e t) {j : α → Fin 2} (hj : PTime e j) (c : Bool) :
    UBase e fun a => (t a).base (j a) c := by
  cases c
  exacts [h.baseA hj, h.baseB hj]

/-- The base data of the coins are computable. -/
theorem UGround.coinBase (h : UGround e fun a => (w a).ground) {row : ∀ a, (C a).Plain} (hrow : PTime e row)
    (free : ∀ a, (w a).ground.NeutralSource (.inr (.inl (row a)))) (le : ∀ a, 1 ≤ (w a).nP) {c : α → Bool}
    (hc : PTime e c) : UBase e fun a => (w a).coinBase (free a) (le a) (c a) :=
  ⟨h, hc, .empty, .eq (h.ptime_litAtom (l := fun a => .plain true (row a)) (by ptime)).singleton⟩

end Pke.IndependentFactors.Time
