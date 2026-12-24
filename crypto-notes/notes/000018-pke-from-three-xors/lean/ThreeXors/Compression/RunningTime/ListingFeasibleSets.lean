import ThreeXors.Compression.NoiseSpaces.FeasibleSets
import ThreeXors.Compression.RunningTime.ComputingMarks
import ThreeXors.Compression.RunningTime.GridsAndAtoms
import ThreeXors.IndependentFactors.RunningTime.TargetsOfCodes

/-! # Listing the feasible sets

Part of Proposition 29.9(b), for the objects of Section 24.5. A feasible set (Definition 24.22) lies in the union of a
short term and two sheet-feasible sets. All three have constant size, so the feasible sets can be listed in polynomial
time by trying every candidate (`few_feasible`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Pke.IndependentFactors.Noise Pke.IndependentFactors.Pass Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X A : α → Type} {C : α → Codes}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (A a)]

/-- What the noise spaces use of a configuration is computed from the input `e a` in polynomial time: the set system,
the sets of the atoms, the helper codes, and lists of the output grids and of the sheet-feasible sets. The bounds on the
sizes of terms are at most a constant. -/
structure UGround (e : α → Unif.Tree) (w : ∀ a, Ground (Nd a) (C a) (X a) (A a)) : Prop where
  sys : USystem e fun a => (w a).sys
  /-- A literal as an atom. -/
  lit : PTime (ext e fun a => Lit (Nd a) (C a)) fun p => (w p.1).lit p.2
  /-- The set of an atom. -/
  set : PTime (ext e A) fun p => (w p.1).set p.2
  /-- Whether a source has a color of a given sheet. -/
  chain : PDec (ext e fun a => Bool × Src (C a)) fun p => (w p.1).Chain p.2.1 p.2.2
  /-- The flags of the sources. This and the next four fields are the helper codes. -/
  own : PTime e fun a => (w a).codes.own
  lowCode : PTime e fun a => (w a).codes.low
  high : PTime e fun a => (w a).codes.high
  part : PTime e fun a => (w a).codes.part
  cell : PTime e fun a => (w a).codes.cell
  /-- The orders of the regions and the chunks. -/
  marks : UMarks e C
  /-- The sheet-feasible sets can be listed. -/
  real (c : Bool) : UFew e fun a => (w a).Real c
  /-- The output grids can be listed. -/
  terminal (c : Bool) : UFew e fun a => (w a).Terminal c
  nP : PTime e fun a => (w a).nP
  nB : PTime e fun a => (w a).nB
  bound : ∃ k, ∀ a, (w a).nP ≤ k ∧ (w a).nB ≤ k ∧ ∀ c θ, (w a).Real c θ → #θ ≤ k
  n₀ : ∃ k, ∀ a, (w a).n₀ = k

namespace UGround

variable {w : ∀ a, Ground (Nd a) (C a) (X a) (A a)} (h : UGround e w) {c z : α → Bool} {n : α → ℕ}
  {θ : ∀ a, Finset (A a)} {l : ∀ a, Lit (Nd a) (C a)}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UGround e' fun a => w (φ a) :=
  ⟨h.sys.pull φ hφ, h.lit.pull _ (hφ.ext_map _), h.set.pull _ (hφ.ext_map _), h.chain.pull _ (hφ.ext_map _),
    h.own.pull φ hφ, h.lowCode.pull φ hφ, h.high.pull φ hφ, h.part.pull φ hφ, h.cell.pull φ hφ, h.marks.pull φ hφ,
    fun c => (h.real c).pull φ hφ, fun c => (h.terminal c).pull φ hφ, h.nP.pull φ hφ, h.nB.pull φ hφ,
    h.bound.imp fun _ le a => le (φ a), h.n₀.imp fun _ eq a => eq (φ a)⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UGround (ext e ι) fun p => w p.1 := h.pull _ ptree_ext
attribute [ptime] sys own lowCode high part cell nP nB

/-! ## The sets -/

@[ptime] theorem ptime_litAtom (hl : PTime e l) : PTime e fun a => (w a).lit (l a) :=
  PTime.subst (f := fun a => (w a).lit) h.lit hl
@[ptime] theorem ptime_setOfAtom {x : ∀ a, A a} (hx : PTime e x) : PTime e fun a => (w a).set (x a) :=
  PTime.subst (f := fun a => (w a).set) h.set hx
@[ptime] theorem pdec_sourceColored {r : ∀ a, Src (C a)} (hc : PTime e c) (hr : PTime e r) :
    PDec e fun a => (w a).Chain (c a) (r a) := h.chain.pull (fun a => ⟨a, c a, r a⟩) (hc.pair hr).ptree_ext
@[ptime] theorem low : PTime e fun a => (w a).sys.low := h.sys.low

/-- The set of a set of atoms is computable. -/
@[ptime] theorem meet (hθ : PTime e θ) : PTime e fun a => (w a).meet (θ a) := ptime_inf h.sys.points hθ h.set
@[ptime] theorem zone (hz : PTime e z) : PTime e fun a => (w a).zone (z a) := h.sys.zone.app _ _ (by ptime)
@[ptime] theorem ptime_ztermSet {t : ∀ a, ZTerm (A a)} (ht : PTime e t) : PTime e fun a => (w a).ztermSet (t a) := by
  unfold Ground.ztermSet
  ptime
@[ptime] theorem ptime_winPairSet {W : ∀ a, WindowPair (A a)} (hW : PTime e W) :
    PTime e fun a => (w a).winPairSet (W a) := by
  unfold Ground.winPairSet
  ptime
@[ptime] theorem node {ν : ∀ a, Nd a} (hν : PTime e ν) : PTime e fun a => (w a).node (ν a) := h.ptime_litAtom hν.litNode

/-! ## Literals -/

@[ptime] theorem pdec_hasColor (hc : PTime e c) (hl : PTime e l) : PDec e fun a => (w a).HasColor (c a) (l a) :=
  (UFew.ofOption (ptime_source hl)).bex (by ptime)
@[ptime] theorem ptime_flagOf (hl : PTime e l) : PTime e fun a => (w a).flagOf (l a) := by
  unfold Ground.flagOf
  ptime
/-! ## Short terms and feasible sets -/
section Term
variable {P : ∀ a, Lit (Nd a) (C a) → Prop} (hP : PDec (ext e fun a => Lit (Nd a) (C a)) fun p => P p.1 p.2)
include hP

/-- It can be decided whether a set of atoms is a consistent term of at most `n` literals with the property `P`. -/
@[ptime] theorem term (hn : PTime e n) (hθ : PTime e θ) : PDec e fun a => (w a).Term (P a) (n a) (θ a) :=
  have := h.sys.lit
  PDec.congr (p := fun a => (∀ x ∈ θ a, ∃ l, x = (w a).lit l ∧ P a l) ∧
    (∀ l l', (w a).lit l ∈ θ a → (w a).lit l' ∈ θ a → ¬l.Clash l') ∧ #(θ a) ≤ n a) (by ptime)
    fun _ => ⟨fun t => ⟨t.1, t.2, t.3⟩, fun t => ⟨t.1, t.2.1, t.2.2⟩⟩

/-- If `n` is bounded by a constant, then these terms can be listed. -/
theorem few_consistentTerms (hn : PTime e n) {k : ℕ} (le : ∀ a, n a ≤ k) : UFew e fun a => (w a).Term (P a) (n a) :=
  (((UFew.univ h.sys.lit).image h.lit).finsets_const k).of_imp (by ptime) fun a _ t =>
    ⟨t.card_le.trans (le a), fun x hx => (t.of x hx).imp fun _ h => ⟨trivial, h.1⟩⟩
end Term

/-- The output grids of a sheet can be listed. -/
theorem few_outputGrids (hc : PTime e c) : UFew e fun a => (w a).Terminal (c a) := .constCases h.terminal hc
@[ptime] theorem pdec_isOutputGrid {x : ∀ a, A a} (hc : PTime e c) (hx : PTime e x) :
    PDec e fun a => (w a).Terminal (c a) (x a) := (h.few_outputGrids hc).dec hx

/-- So can the sets of at most `k` of them. -/
theorem few_sets_of_outputGrids (hc : PTime e c) (k : ℕ) : UFew e fun a => (w a).Terminals (c a) k :=
  ((h.few_outputGrids hc).finsets_const k).congr fun _ _ => ⟨fun t => ⟨t.2, t.1⟩, fun t => ⟨t.2, t.1⟩⟩

/-- The sets of at most `k` nodes of depth below d₁ can be listed. -/
theorem few_upperNodes (k : ℕ) : UFew e fun a => (w a).UpperNodes k := by
  have := h.sys.depth
  have := h.sys.mid
  refine ((UFew.any (R := fun a ν x => (w a).sys.depth ν < (w a).sys.mid ∧ x = (w a).node ν) h.sys.nodes
    (.cond (by ptime) (.eq (by ptime)))).finsets_const k).congr fun _ _ => ?_
  exact ⟨fun t => ⟨t.2, fun x hx => (t.1 x hx).imp fun _ => And.symm⟩,
    fun t => ⟨fun x hx => (t.2 x hx).imp fun _ => And.symm, t.1⟩⟩
variable [∀ a, DecidableEq (A a)]

/-- The feasible sets can be listed. Go through the triples of a term without colors and a sheet-feasible set for each
sheet, and take all subsets of their union. -/
theorem few_feasible : UFew e fun a => (w a).Feasible := by
  obtain ⟨k, le⟩ := h.bound
  have le₀ (a) : (w a).κ₀ ≤ k + 2 * k + 24 := by
    have := le a
    unfold Ground.κ₀
    omega
  have parts := (h.few_consistentTerms (P := fun a l => ∀ c, ¬(w a).HasColor c l) (by ptime)
    (by unfold Ground.κ₀; ptime) le₀).prod (.piConst h.real)
  refine (parts.ex' (R := fun _ q θ => θ ⊆ q.1 ∪ q.2 false ∪ q.2 true)
    (.subsets_const (k := k + 2 * k + 24 + k + k) (by ptime) ?_)).congr fun _ _ =>
      ⟨fun ⟨T, ρ, sub, good⟩ => ⟨(T, ρ), good, sub⟩, fun ⟨q, good, sub⟩ => ⟨q.1, q.2, sub, good⟩⟩
  rintro ⟨⟨a, T, ρ⟩, hT, hρ⟩
  exact (card_union_le ..).trans (add_le_add ((card_union_le ..).trans (add_le_add
    (hT.card_le.trans (le₀ a)) ((le a).2.2 _ _ (hρ _)))) ((le a).2.2 _ _ (hρ _)))
@[ptime] theorem feasible (hθ : PTime e θ) : PDec e fun a => (w a).Feasible (θ a) := h.few_feasible.dec hθ

/-- The feasible zone terms can be listed. -/
theorem few_zoneTerms : UFew e fun a (t : ZTerm (A a)) => (w a).Feasible t.2 :=
  ((UFew.univ (.const Bool)).prod h.few_feasible).congr fun _ _ => by simp

end UGround

@[ptime] theorem ptime_ztermCut [∀ a, DecidableEq (A a)] {t : ∀ a, ZTerm (A a)} {W : ∀ a, WindowPair (A a)}
    (ht : PTime e t) (hW : PTime e W) : PTime e fun a => (t a).cut (W a) := by
  unfold ZTerm.cut
  ptime

end Pke.IndependentFactors.Time
