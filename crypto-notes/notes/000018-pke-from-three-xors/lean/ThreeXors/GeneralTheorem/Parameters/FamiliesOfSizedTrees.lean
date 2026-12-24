import ThreeXors.Compression.NoiseSpaces.TermsFollowingAssignment
import ThreeXors.Compression.RunningTime.StatesAndMoves
import ThreeXors.GeneralTheorem.Parameters.BoundsForTreeParameters
import ThreeXors.IndependentFactors.Shifts.Reduction.CountingWiresAndTargets
import ThreeXors.ThinTables.RunningTime.ComputingRecursiveTotal
import ThreeXors.ThinTables.RunningTime.DrawingTreeSetSystems
import ThreeXors.ThinTables.Windows.DimensionByCountingTerms
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses

/-! # Computing the tree and drawing its set system

`Base` holds the numbers of a tree that fits on n coordinates. The tree can be computed from them in time polynomial in
2^n, and a set system with large intersections can be drawn on it (`UBase.exists_drawn`), as in Propositions 29.9(a) and
29.10. `Base.Laws` says what the later reductions need to be pseudorandom on this tree. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Schemes
open Finset Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Pke.WeakPrfs.Lin

/-- The numbers of a tree that fits on n coordinates, and in which a node leaves six segments of each tier unused. The
scale z and the ratio ω are as in Definition 29.3, g is the number of Theorem 18.17, and `ka` is the paper's κ. The
constant m bounds the numbers of regions and parts in the signature. -/
structure Base (ka m : ℕ) : Type where
  (ω g z n : ℕ)
  gp : 0 < g
  zp : 0 < z
  g2 : 2 ≤ g
  le : m ≤ ω
  /-- The segments have enough columns and coordinates, and there are few nodes. -/
  fit : (sizedShape ka ω m 3 ω gp zp).Fits (n := n) (sizedFloor ka ω m 3 ω gp zp) ka ω m 0 g (ω * z)

variable {ka m : ℕ}

/-- The shape of the tree: its tiers, segments and columns. -/
abbrev Base.τ (B : Base ka m) : Shape := sizedShape ka B.ω m 3 B.ω B.gp B.zp

/-- The segment of each coordinate. -/
abbrev Base.floor (B : Base ka m) : Fin B.n → B.τ.Floor := sizedFloor ka B.ω m 3 B.ω B.gp B.zp

/-- The paper's u = ω z. There are at most 2^u nodes. -/
abbrev Base.u (B : Base ka m) : ℕ := B.ω * B.z

/-- The index set of the products that one node contributes to a pad, as in Theorem 18.17. -/
abbrev Base.Index (B : Base ka m) : Type := Node.Index B.g B.τ.h
instance (B : Base ka m) : Nonempty B.Index := ⟨(⟨0, show 0 < 2 * 3 by omega⟩, ⟨∅, by simpa using B.g2⟩)⟩

/-- The constant factor in the number of columns of a segment is at most n, and so it is small enough to compute. -/
theorem Base.column_factor_le (B : Base ka m) : 4 * B.g ^ ((B.g + 1) * (2 * 3) + 2) * B.g ≤ B.n :=
  le_trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ B.zp))
    (B.fit.cols (⟨0, show 0 < 2 * (ka + 1) by omega⟩, ⟨0, show 0 < ka * (2 * 3 + ka) + 1 + 2 * 3 by omega⟩))

/-- The ratio ω is positive. -/
theorem Base.ωp (B : Base ka m) : 0 < B.ω := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by decide) B.fit.chunk)
theorem Base.u_le (B : Base ka m) : B.u ≤ B.n := by
  have := B.fit.short
  have : B.u ≤ B.ω * B.u := Nat.le_mul_of_pos_left _ B.ωp
  unfold Base.u at *
  omega

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {B : α → Base ka m}

/-- The numbers of the tree, and the length 2^n of a table, are computable in polynomial time. -/
structure UBase (e : α → Unif.Tree) (B : α → Base ka m) : Prop where
  ω : PTime e fun a => (B a).ω
  g : PTime e fun a => (B a).g
  z : PTime e fun a => (B a).z
  /-- The number of points of a table. -/
  points : PTime e fun a => 2 ^ (B a).n

namespace UBase
variable (h : UBase e B)
include h

/-- The same holds along any map of indices that can be computed on their codes. -/
theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UBase e' fun a => B (φ a) :=
  ⟨h.ω.pull φ hφ, h.g.pull φ hφ, h.z.pull φ hφ, h.points.pull φ hφ⟩
theorem n : PTime e fun a => (B a).n := h.points.log2.congr fun _ => Nat.log2_two_pow.symm
theorem u : PTime e fun a => (B a).u := h.ω.mulNat h.z

/-- Powers of two up to the length of a table are computable. -/
theorem two_pow {f : α → ℕ} (hf : PTime e f) (le : ∀ a, f a ≤ (B a).n) : PTime e fun a => 2 ^ f a :=
  .powNat (.const 2) hf (h.points.pbound.two_pow_of_le le)

/-- The bound 2^u on the numbers of nodes and chunks is computable. -/
theorem chunks : PTime e fun a => 2 ^ (B a).u := h.two_pow h.u fun a => (B a).u_le

/-- The number 2^(u/2), from which the signature is listed, is computable. -/
theorem halves : PTime e fun a => 2 ^ ((B a).u / 2) :=
  h.two_pow (h.u.divNat (.const 2)) fun a => (Nat.div_le_self ..).trans (B a).u_le

/-- The power of g in the number of columns of a segment is computable. -/
theorem pow_g : PTime e fun a => (B a).g ^ (((B a).g + 1) * (2 * 3) + 2) :=
  have := h.g
  .powNat h.g (by ptime) (h.n.pbound.of_le fun a =>
    le_trans ((Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_mul_of_pos_right _ (B a).gp)) (B a).column_factor_le)

/-- The combined size of the first r segments is computable, since the recursion for it has constant depth. -/
theorem units {r : α → ℕ} (hr : PTime e r) (le : ∀ a, r a ≤ 2 * (ka + 1) * (ka * (2 * 3 + ka) + 1 + 2 * 3)) :
    PTime e fun a => units ka (B a).ω m (2 * 3) (B a).g (B a).ω (r a) :=
  have := h.ω
  ptime_total (.mulNat (.mulNat (.const 4) h.pow_g) h.g) (by ptime) (by ptime) _ hr le

/-- The indices of the products at a node can be listed. -/
theorem index : Unif.Listed e fun a => (B a).Index :=
  have := h.g
  .prod (.const (Fin (2 * 3))) (.subtype (.finset (.fin this) (h.points.pbound.of_le fun a => by
    rw [Nat.card_fin]
    have := (B a).gp
    exact Nat.pow_le_pow_right two_pos (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (B a).column_factor_le)))
    (by ptime))

/-- The shape of the tree is computable, and there are only polynomially many sets of columns and lists of steps to
try. -/
theorem shape : VShape e fun a => (B a).τ := by
  have bd := h.points.pbound
  refine ⟨.const _, .const _, .const _, h.z, .lam (.const (sizedShape ka 0 m 3 0 one_pos one_pos).Floor) ?_,
    (bd.pull _ ptree_ext).of_le fun q => Nat.pow_le_pow_right two_pos ((B q.1).fit.cols _),
    (((bd.mul bd).add (.const 1)).pow (2 * (ka + 1) * (ka * (2 * 3 + ka) + 1))).of_le fun a =>
      Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _⟩
  -- The number of columns of a segment.
  · have h' := h.pull _ (ptree_ext (ι := fun a => (B a).τ.Floor))
    exact h'.z.mulNat (.mulNat (.mulNat (.mulNat (.const 4) h'.pow_g) h'.g)
      (.addNat (.addNat (h'.ω.mulNat (((PTime.const 8).mulNat h'.ω).addNat (.const 1))) (.const 3))
        (h'.units (by ptime) fun q => ((Shape.rank_eq q.2).trans_lt (Fin.is_lt _)).le)))
  -- There are at most 2^n segments, each with at most 2^n sets of columns.
  · rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ (2 ^ (B a).n) fun φ _ => ?_).trans ?_
    · rw [Fintype.card_finset_len, Fintype.card_fin]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos ((B a).fit.cols φ))
    · rw [smul_eq_mul, card_univ]
      exact Nat.mul_le_mul_right _ ((B a).fit.card_floor.trans (Nat.pow_le_pow_right two_pos (B a).u_le))

/-- The segment of each coordinate is computable. -/
theorem floor : PTime e fun a => (B a).floor := by
  have up := ptree_ext (e := e) (ι := fun a => Fin (B a).n)
  have h' := h.pull _ up
  refine .lam (.fin h.n) ((h.shape.pull _ up).floorOf (fun _ => ka.succ_pos) ?_ .var)
  exact h'.z.weaken.mulNat ((h'.pull _ ptree_ext).units .var fun q => q.2.2.le)

/-- Labels and columns can be drawn from b random bits in polynomial time so that, for a small signature, the set system
is κ-wise 10ωu-intersecting except with probability 2^-J. This is rejection sampling (Lemma 29.1) applied to a form of
Theorem 18.14(c). -/
theorem exists_drawn {C : α → Codes} [∀ a, (C a).IsCoded] (hC : UCodes e C) {J : α → ℕ} (hJ : PTime e J)
    (hk : ka * 5 < m) :
    ∃ (b : α → ℕ) (label : ∀ a, V (b a) → Fin (B a).n → (C a).Label)
      (col : ∀ a, V (b a) → Fin (B a).n → (B a).τ.Node → ∀ φ, Fin ((B a).τ.cols φ)), PTime e b ∧
      (USystem (ext e fun a => V (b a)) fun q => Shape.system (B q.1).floor (label q.1 q.2) (col q.1 q.2)) ∧
      ∀ a, (C a).Small m 1 (B a).u →
        Rare (J a) fun y => ¬(Shape.system (B a).floor (label a y) (col a y)).Meets ka (10 * ((B a).ω * (B a).u)) := by
  obtain ⟨b, label, col, hb, system, rare⟩ := h.shape.exists_drawn_system hC h.floor ka
    (w := fun a => 10 * ((B a).ω * (B a).u)) ((PTime.const 10).mulNat (h.ω.mulNat h.u)) hJ
  exact ⟨b, label, col, hb, system, fun a small => have f := (B a).fit
    rare a _ _ f.blocks f.floors small.area small.cell ((Nat.mul_le_mul_right _ f.card_floor).trans
      (Shape.two_pow_mul_card_lit_le (N := 1) (hk.trans_le (B a).le) small f.chunk f.parts f.card_node)) f.big⟩

end UBase

/-- A small signature stays small when the bound on the numbers of its regions and parts grows. -/
theorem small_mono {C : Codes} {k m u : ℕ} (h : C.Small k 1 u) (le : k ≤ m) : C.Small m 1 u :=
  { h with area := h.area.trans le, cell := h.cell.trans_le le }

/-- For every choice of labels and columns, at level L: the truncated trees have pads, their row schemes are secure, and
so is the quadratic generator at every cut. These are the first two conditions for hard data in Definition 27.19. Here k
stands for the paper's k₀, and `lam` is the length of a pad's key at one node. -/
def Base.Laws (B : Base ka m) (k lam L : ℕ) : Prop :=
  ∀ {C : Codes} (label : Fin B.n → C.Label) (col : Fin B.n → B.τ.Node → ∀ φ, Fin (B.τ.cols φ)),
  PadsAndRows (Shape.system B.floor label col) B.Index (Fin (2 ^ B.u)) (Fin (2 ^ (8 * B.u))) lam (4 * (k * B.u))
    (2 ^ L) (lv L) ∧
  ∀ {Src : Type} {b : ℕ} (top : (shapeLevels B.floor label col).B = b + 1)
    (Φ : Quad.Frame B.τ.Node B.Index (Fin (2 ^ B.u)) (Fin (2 ^ (8 * B.u))) C b) (Sr : Sources C b Src),
    Φ.len ≤ k → Fintype.card C.Chunk ≤ 2 ^ B.u →
      (Sr.cutLaw Φ lam (shapeLevels B.floor label col) top).Holds (2 ^ L) (lv L)

end Pke.Schemes
