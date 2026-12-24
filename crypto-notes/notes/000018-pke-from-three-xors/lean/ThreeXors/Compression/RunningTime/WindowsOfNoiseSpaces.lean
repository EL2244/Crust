import ThreeXors.Compression.NoiseSystem.WindowsOfCoins
import ThreeXors.Compression.RunningTime.ComputedNoiseIndices
import ThreeXors.Compression.RunningTime.ListingNoiseIndices
import ThreeXors.ThinTables.RunningTime.SamplersFromWindowLists
import Foundations.PolyTime.Calculus.Tactic

/-! # Listing the windows of a noise design

The part of Proposition 29.9(b) on the noise designs. A computable base datum extends to a computable noise design
(`UBase.exists_sys`). The windows in Construction 24.46 are then computed from their indices, which gives the lists that
witness (Spanned) in Proposition 13.16 (`USys.spanned_chart`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Pke.BiasedNoise Pke.IndependentFactors.Noise Pke.IndependentFactors.Pass Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {w : ∀ a, World (Nd a) (C a) (X a)}

/-- The noise design `N a` is computed from the input `e a` in polynomial time, with its maps enc₂ and enc₃ from names
and helper names to strings of chunks. -/
structure USys (e : α → Unif.Tree) (N : ∀ a, Sys (w a)) : Prop where
  sized : USized e fun a => (N a).toSized
  enc₂ : PTime (ext e fun a => Name (w a).p (Nd a) (C a)) fun p => (N p.1).enc₂ p.2
  enc₃ : PTime (ext e fun a => HName (w a).p (Nd a) (C a)) fun p => (N p.1).enc₃ p.2

attribute [ptime] USys.sized

noncomputable instance {Nd X : Type} {C : Codes} [Fintype X] [DecidableEq X] {w : World Nd C X}
    (N : Sys w) : Coded N.chart.Plane := inferInstanceAs (Coded N.Planes)

namespace USys
variable {N : ∀ a, Sys (w a)} (h : USys e N) {s s' : α → Bool} {y : ∀ a, Name (w a).p (Nd a) (C a)}
  {d d' : ∀ a, Leg (w a).p (Nd a) (C a)} {c : ∀ a, LCont (w a).p (Nd a) (C a)}
  {v : ∀ a, HName (w a).p (Nd a) (C a)} {u : ∀ a, HelperIndex (w a).p (Nd a) (C a)}
  {o : ∀ a, Noise.WIdx (w a).p (Nd a) (C a)} {l : ∀ a, Lane (w a).p} {t : ∀ a, HTag (C a) (w a).At}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USys e' fun a => N (φ a) :=
  ⟨h.sized.pull φ hφ, h.enc₂.pull _ (hφ.ext_map _), h.enc₃.pull _ (hφ.ext_map _)⟩
theorem world : UWorld e w := h.sized.world

/-- The sheet of the design is computable. -/
theorem me : PTime e fun a => (N a).me := h.sized.me

@[ptime] theorem ptime_enc₂ (hy : PTime e y) : PTime e fun a => (N a).enc₂ (y a) :=
  PTime.subst (f := fun a => (N a).enc₂) h.enc₂ hy
@[ptime] theorem ptime_enc₃ (hv : PTime e v) : PTime e fun a => (N a).enc₃ (v a) :=
  PTime.subst (f := fun a => (N a).enc₃) h.enc₃ hv

/-- The facts about the configuration that the tactic `ptime` needs in the rules below. -/
private theorem parts : UWorld e w ∧ (UGround e fun a => (w a).ground) ∧ UMarks e C :=
  ⟨h.world, h.world.ground, h.world.marks⟩

/-- The half H(d) of a cofactor index is computable. -/
@[ptime] theorem half (hd : PTime e d) : PTime e fun a => (N a).half (d a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.half
  ptime

/-- The set w(d) of a cofactor index is computable. -/
@[ptime] theorem ptime_untaggedWindow (hd : PTime e d) : PTime e fun a => (N a).untaggedWindow (d a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.untaggedWindow
  ptime

/-- The window of a cofactor index is computable. -/
@[ptime] theorem ptime_cofactorWindow (hd : PTime e d) : PTime e fun a => (N a).cofactorWindow (d a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.cofactorWindow
  ptime

/-- The window of a factor content is computable. -/
@[ptime] theorem ptime_contentWindow (hc : PTime e c) : PTime e fun a => (N a).contentWindow (c a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.contentWindow
  ptime

/-- The set S(v) of a helper name is computable. -/
@[ptime] theorem ptime_helperSet (hv : PTime e v) : PTime e fun a => (N a).helperSet (v a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.helperSet
  ptime

/-- The halves H₀ and H₁ of a helper index are computable. -/
@[ptime] theorem ptime_helperHalf (hu : PTime e u) (hs : PTime e s) :
    PTime e fun a => (N a).helperHalf (u a) (s a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.helperHalf
  ptime

/-- The set of a helper tag is computable. -/
@[ptime] theorem tagSet (hl : PTime e l) (hs : PTime e s) (ht : PTime e t) :
    PTime e fun a => (N a).tagSet (l a) (s a) (t a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.tagSet
  ptime

/-- The windows w₀ and w₁ of a helper index are computable. -/
@[ptime] theorem ptime_helperWindow (hu : PTime e u) (hs : PTime e s) :
    PTime e fun a => (N a).helperWindow (u a) (s a) :=
  hs.constCases (f := fun s a => (N a).helperWindow (u a) s) fun s => by cases s <;> unfold Sys.helperWindow <;> ptime

/-- The option of a helper index is computable. -/
@[ptime] theorem optOf (hu : PTime e u) : PTime e fun a => (N a).optOf (u a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.optOf
  ptime

/-- The coarse window of a helper index, as a helper tag, is computable. -/
@[ptime] theorem coarseOf (hu : PTime e u) : PTime e fun a => (N a).coarseOf (u a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.coarseOf
  ptime

/-- The two signed helper tags of a helper index are computable. -/
@[ptime] theorem halfOf (hu : PTime e u) (hs : PTime e s) : PTime e fun a => (N a).halfOf (u a) (s a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.halfOf
  ptime

/-- The window of any window index is computable. -/
@[ptime] theorem ptime_indexWindow (ho : PTime e o) : PTime e fun a => (N a).indexWindow (o a) := by
  have ⟨_, _, _⟩ := h.parts
  unfold Sys.indexWindow
  pcases <;> ptime

/-- The noise products, frames and helper frames of the specification are computable. -/
theorem chart : UChart e fun a => (N a).chart :=
  have planes := h.sized.planes
  ⟨planes, show PTime e fun a (l : (N a).Planes × Bool) => Lane.frame (l.1.1, l.2) by ptime,
    show PTime e fun a (l : (N a).Planes × Bool) b => some ((N a).me, Lane.helper (N a).me (l.1.1, l.2) b) by ptime⟩

variable {r n i j k m : α → ℕ} (small : ∀ a, (w a).Small (N a).L₀ (r a) (n a)) (hi : ∀ a, (N a).nLeg ≤ (2 ^ n a) ^ i a)
  (hj : ∀ a b, (N a).nH b ≤ (2 ^ n a) ^ j a) (hk : ∀ a, (2 ^ n a) ^ (17 * (w a).Q (r a) + i a + j a) ≤ 2 ^ k a)
  {z : ∀ a, Spc (w a).p} (hz : PTime e z)
include small hi hj hk hz

/-- The windows of each space can be listed. In a small configuration there are at most 2^k of them. -/
theorem spanned : USpanned e (fun a => (N a).space (z a)) k fun a => (N a).IsWindow (z a) :=
  .biSup (W := fun a => (N a).indexWindow) (h.sized.fewIdx hz).listed (by ptime)
    (fun a => (((small a).indices (hi a) (hj a)).of_imp fun _ ho => ⟨z a, ho⟩).le.trans (hk a))
    fun _ o ho => ⟨o, ho, Subset.rfl⟩

/-- These windows are thick, so they have at least `m` coordinates if the set system is κ-wise `m`-intersecting. -/
theorem spanned_card (meets : ∀ a, (w a).σ.Meets (w a).ground.κ (m a)) :
    USpanned e (fun a => (N a).space (z a)) k fun a W => m a ≤ #W :=
  (h.spanned small hi hj hk hz).mono (fun _ => le_rfl) fun a _ ⟨_, ho, sub⟩ =>
    (ho.thick.le_card (meets a)).trans (card_le_card sub)

end USys

/-- (Spanned), with computed lists: for two designs of different sheets, the space of each given table is spanned by at
most 2^k windows of at least `m` coordinates. -/
theorem USys.spanned_chart {N N' : ∀ a, Sys (w a)} (h : USys e N) (h' : USys e N')
    (other : ∀ a, (N' a).me = !(N a).me) {r n i j k m : α → ℕ} (small : ∀ a, (w a).Small (N a).L₀ (r a) (n a))
    (hi : ∀ a, (N a).nLeg ≤ (2 ^ n a) ^ i a) (hj : ∀ a b, (N a).nH b ≤ (2 ^ n a) ^ j a)
    (small' : ∀ a, (w a).Small (N' a).L₀ (r a) (n a)) (hi' : ∀ a, (N' a).nLeg ≤ (2 ^ n a) ^ i a)
    (hj' : ∀ a b, (N' a).nH b ≤ (2 ^ n a) ^ j a) (hk : ∀ a, (2 ^ n a) ^ (17 * (w a).Q (r a) + i a + j a) ≤ 2 ^ k a)
    (meets : ∀ a, (w a).σ.Meets (w a).ground.κ (m a)) :
    USpanned (ext e fun a => Chart.Draw (N a).chart (N' a).chart)
      (fun q => (N q.1).chart.space (N' q.1).chart q.2) (fun q => k q.1) fun q W => m q.1 ≤ #W := by
  -- For either design, the windows of a computed family of its spaces can be listed.
  have one {N : ∀ a, Sys (w a)} (h : USys e N) (small : ∀ a, (w a).Small (N a).L₀ (r a) (n a))
      (hi : ∀ a, (N a).nLeg ≤ (2 ^ n a) ^ i a) (hj : ∀ a b, (N a).nH b ≤ (2 ^ n a) ^ j a)
      {ι : α → Type} [∀ a, Coded (ι a)] {z : ∀ q : Σ a, ι a, Spc (w q.1).p} (hz : PTime (ext e ι) z) :=
    (h.pull _ ptree_ext).spanned_card (fun q => small q.1) (fun q => hi q.1) (fun q => hj q.1) (fun q => hk q.1) hz
      fun q => meets q.1
  have lane {N : ∀ a, Sys (w a)} : PTime (ext e fun a => (N a).chart.Lane) fun q => (q.2.1.1, q.2.2) :=
    .pair PTime.var.fst.subtypeVal PTime.var.snd
  -- Apply this to the spaces M, B and Q of the first design and L of the second, and join the four families.
  have M := (one h small hi hj (ι := fun _ => Frame) (Spc.ptime_M .var)).congr
    (S' := fun q : Σ _, Frame => (N q.1).chart.M (N' q.1).chart q.2) fun q => Sys.chart_M (other q.1) q.2
  have B := one h small hi hj (Spc.ptime_B (lane (N := N)))
  have Q := one h small hi hj (ι := fun a => (N a).chart.Lane × Bool)
    (Spc.ptime_Q ((lane (N := N)).pull (fun q : Σ a, (N a).chart.Lane × Bool => ⟨q.1, q.2.1⟩)
      (ptree_ext.node PTime.var.fst)) PTime.var.snd)
  have L := one h' small' hi' hj' (Spc.ptime_L (lane (N := N')))
  have QL := USpanned.sumCases (c := k) (P := fun a W => m a ≤ #W)
    (S := fun a d => (N a).chart.space (N' a).chart (.inr (.inr d))) Q L
  have BQL := USpanned.sumCases (c := k) (P := fun a W => m a ≤ #W)
    (S := fun a d => (N a).chart.space (N' a).chart (.inr d)) B QL
  exact .sumCases (c := k) (P := fun a W => m a ≤ #W) (S := fun a => (N a).chart.space (N' a).chart) M BQL

/-- A computable base datum extends to a computable noise design, if there are enough strings of chunks. The injective
maps enc₁, enc₂ and enc₃ are found in turn by matching lists. -/
theorem UBase.exists_sys {p : ∀ a, Base (w a).ground} (hp : UBase e p) (hw : UWorld e w) {L₀ nLeg r n i j : α → ℕ}
    {nH : α → Bool → ℕ} (hL : PTime e L₀) (hLeg : PTime e nLeg) (hH : PTime e nH)
    (words : Listed e fun a => (C a).Area → (C a).Chunk) (h : ∀ a, (w a).Small (L₀ a) (r a) (n a))
    (hi : ∀ a, nLeg a ≤ (2 ^ n a) ^ i a) (hj : ∀ a b, nH a b ≤ (2 ^ n a) ^ j a)
    (hC : ∀ a, (2 ^ n a) ^ (17 * (w a).Q (r a) + i a + j a) ≤ Nat.card ((C a).Area → (C a).Chunk)) :
    ∃ N : ∀ a, Sys (w a), USys e N ∧
      ∀ a, (N a).toBase = p a ∧ (N a).L₀ = L₀ a ∧ (N a).nLeg = nLeg a ∧ (N a).nH = nH a := by
  have big (a) : 60 ≤ (w a).Q (r a) := le_expQ ..
  -- Give names to the feasible zone terms. The states, and so the other indices, are defined from these.
  obtain ⟨enc₁, c₁, h₁⟩ := hw.ground.few_zoneTerms.exists_injOn words
    (fun a => (h a).terms.mono (by have := big a; omega)) hC
  let G (a) : Sized (w a) := ⟨⟨p a, enc₁ a, h₁ a⟩, L₀ a, nLeg a, nH a⟩
  have hG : USized e G := ⟨hw, ⟨hp, c₁⟩, hL, hLeg, hH⟩
  -- The map enc₂ may depend only on the carrier and the index of a name.
  obtain ⟨enc₂, c₂, h₂⟩ := (hG.few_productNames.image (f := fun _ y => (y.x, y.j)) (by ptime)).exists_injOn words
    (fun a => (((h a).names (G := G a) (hi a)).of_range (fun y => (y.1.x, y.1.j)) fun _ ⟨y, hy, eq⟩ =>
      ⟨⟨y, hy⟩, eq.symm⟩).mono) hC
  obtain ⟨enc₃, c₃, h₃⟩ :=
    hG.few_helperNames.exists_injOn words (fun a => ((h a).helperNames (G := G a) (hi a) (hj a)).mono) hC
  refine ⟨fun a => ⟨G a, fun y => enc₂ a (y.x, y.j), ?_, fun _ _ e e' => by rw [e, e'], enc₃ a, h₃ a⟩,
    ⟨hG, by ptime, c₃⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  rintro ⟨π, x, j⟩ ⟨π', x', j'⟩ v v' rfl eq
  cases h₂ a ⟨_, v, rfl⟩ ⟨_, v', rfl⟩ eq
  rfl

end Pke.IndependentFactors.Time
