import ThreeXors.GeneralTheorem.ExplicitTree.LargeIntersections

/-! # Computing the tree and drawing its set system

The tree of Construction 18.13 can be computed from its numbers in time polynomial in 2^n, and a set system with large
intersections can be drawn on it (`UBase.exists_drawn`), as in Propositions 29.9(a) and 29.10. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Pke.WeakPrfs.Lin
open Pke.Schemes (VShape)

variable {ka m : ℕ}

/-! ## The numbers of the tree -/

theorem Base.ω_le (B : Base ka m) : B.ω ≤ B.u := Nat.le_mul_of_pos_right _ B.zp
theorem Base.u_le (B : Base ka m) : B.u ≤ B.n := by
  have := B.fit.short
  have : B.u ≤ B.ω * B.u := Nat.le_mul_of_pos_left _ B.ωp
  unfold Base.u at *
  omega
theorem Base.three_le_u (B : Base ka m) : 3 ≤ B.u :=
  le_trans (le_trans
    (le_trans (by omega) (Nat.le_mul_of_pos_left (Generic.steps ka + 5) (show 0 < 2 * (ka + 1) by omega)))
    B.fit.segments) B.ω_le
theorem Base.ω_le_two_pow (B : Base ka m) : B.ω ≤ 2 ^ B.u := B.ω_le.trans Nat.lt_two_pow_self.le

/-- The signature has at most 2^u regions and parts. -/
theorem Base.parts_le (B : Base ka m) : m ≤ 2 ^ B.u := B.le.trans B.ω_le_two_pow

/-- A node contributes at most 2^u products to a pad. -/
theorem Base.card_index (B : Base ka m) : Fintype.card (Fin B.ω) ≤ 2 ^ B.u :=
  (Fintype.card_fin _).trans_le B.ω_le_two_pow

/-- There are at most 2^u segments. -/
theorem Base.card_floor (B : Base ka m) : Fintype.card B.τ.Floor ≤ 2 ^ B.u := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact B.fit.segments.trans B.ω_le_two_pow

/-- Theorem 18.14(c) for this tree: with probability at least 1/2, the set system is κ-wise 10ωu-intersecting. -/
theorem Base.rare_not_intersecting (B : Base ka m) {C : Codes} (small : C.Small m 1 B.u) (hk : ka * 5 < m) :
    Rare 1 fun ω : Fin B.n → B.τ.Coins C =>
      ¬(Shape.system B.floor (fun x => (ω x).1.label) fun x => (ω x).2).Meets ka (10 * (B.ω * B.u)) := by
  refine rare_not_meets' (T := B.ω * B.u) B.floor ka.lt_succ_self ?_ small.area small.cell
    ((Nat.mul_le_mul_right _ B.card_floor).trans
      (Shape.two_pow_mul_card_lit_le (N := 1) (hk.trans_le B.le) small B.three_le_u B.parts_le B.fit.card_node))
    fun φ => ⟨_, rfl, ?_, ?_⟩
  -- A tier has enough segments for one to be compatible with any κ nodes.
  · show ka * 5 + ka ^ 2 < ka * (ka + 5) + 1 + 5
    rw [mul_add, sq]
    omega
  -- A condition on a label is no less likely than one on a column.
  · have := Nat.pow_le_pow_left B.le 2
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ B.ωp)
  -- Every segment has enough coordinates.
  · have big := B.fit.big φ
    have pos : 0 < B.ω * B.u := Nat.mul_pos B.ωp (Nat.mul_pos B.ωp B.zp)
    refine Nat.le_of_mul_le_mul_right (le_trans ?_ big) (Nat.pow_pos B.zp)
    show _ ≤ 24 * (B.ω * B.u) * (B.z * _) ^ ka
    rw [mul_pow B.z]
    generalize B.ω * B.u = l at *
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show _ ≤ 12 * l by omega))).trans (le_of_eq ?_)
    generalize (B.ω * (10 * B.ω ^ 2 + _)) ^ ka = q
    ring

/-! ## Running time -/

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {B : α → Base ka m}

namespace UBase
variable (h : UBase e B)
include h

/-- The same holds along any map of indices that can be computed on their codes. -/
theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UBase e' fun a => B (φ a) :=
  ⟨h.ω.pull φ hφ, h.z.pull φ hφ, h.points.pull φ hφ⟩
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

/-- The indices of the products at a node can be listed. -/
theorem index : Unif.Listed e fun a => Fin (B a).ω := .fin h.ω

/-- The start of segment number r is computable, since the recursion for it has constant depth. -/
theorem start {r : α → ℕ} (hr : PTime e r) (le : ∀ a, r a ≤ 2 * (ka + 1) * (Generic.steps ka + 5)) :
    PTime e fun a => Generic.start ka (B a).ω (r a) := by
  have := h.ω
  have fixed (i : ℕ) : PTime e fun a => Generic.start ka (B a).ω i := by
    induction i with
    | zero => exact .const 0
    | succ i ih =>
      unfold Generic.start
      ptime
  exact .constCases (I := Fin (_ + 1)) (i := fun a => ⟨r a, Nat.lt_succ_of_le (le a)⟩) (fun i => fixed i) hr

/-- The shape of the tree is computable, and there are only polynomially many sets of columns and lists of steps to
try. -/
theorem shape : VShape e fun a => (B a).τ := by
  have bd := h.points.pbound
  refine ⟨.const _, .const _, .const _, h.z, .lam (.const (GeneralProof.shape ka one_pos one_pos).Floor) ?_,
    (bd.pull _ ptree_ext).of_le fun q => Nat.pow_le_pow_right two_pos ((B q.1).fit.cols _),
    (((bd.mul bd).add (.const 1)).pow (2 * (ka + 1) * Generic.steps ka)).of_le fun a =>
      Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _⟩
  -- The number of columns of a segment.
  · have h' := h.pull _ (ptree_ext (ι := fun a => (B a).τ.Floor))
    exact h'.z.mulNat (h'.ω.mulNat (.addNat ((PTime.const 10).mulNat (h'.ω.powConst 2))
      (h'.start (by ptime) fun q => ((Shape.rank_eq q.2).trans_lt (Fin.is_lt _)).le)))
  -- There are at most 2^n segments, each with at most 2^n sets of columns.
  · rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ (2 ^ (B a).n) fun φ _ => ?_).trans ?_
    · rw [Fintype.card_finset_len, Fintype.card_fin]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos ((B a).fit.cols φ))
    · rw [smul_eq_mul, card_univ]
      exact Nat.mul_le_mul_right _ ((B a).card_floor.trans (Nat.pow_le_pow_right two_pos (B a).u_le))

/-- The segment of each coordinate is computable. -/
theorem floor : PTime e fun a => (B a).floor := by
  have up := ptree_ext (e := e) (ι := fun a => Fin (B a).n)
  have h' := h.pull _ up
  refine .lam (.fin h.n) ((h.shape.pull _ up).floorOf (fun _ => ka.succ_pos) ?_ .var)
  exact h'.z.weaken.mulNat ((h'.pull _ ptree_ext).start .var fun q => q.2.2.le)

/-- Labels and columns can be drawn from b random bits in polynomial time so that, for a small signature, the set system
is κ-wise 10ωu-intersecting except with probability 2^-J. -/
theorem exists_drawn {C : α → Codes} [∀ a, (C a).IsCoded] (hC : UCodes e C) {J : α → ℕ} (hJ : PTime e J)
    (hk : ka * 5 < m) :
    ∃ (b : α → ℕ) (label : ∀ a, V (b a) → Fin (B a).n → (C a).Label)
      (col : ∀ a, V (b a) → Fin (B a).n → (B a).τ.Node → ∀ φ, Fin ((B a).τ.cols φ)), PTime e b ∧
      (USystem (ext e fun a => V (b a)) fun q => Shape.system (B q.1).floor (label q.1 q.2) (col q.1 q.2)) ∧
      ∀ a, (C a).Small m 1 (B a).u →
        Rare (J a) fun y => ¬(Shape.system (B a).floor (label a y) (col a y)).Meets ka (10 * ((B a).ω * (B a).u)) := by
  obtain ⟨b, label, col, hb, system, rare⟩ := drawn_system h.shape hC h.floor ka
    (w := fun a => 10 * ((B a).ω * (B a).u)) ((PTime.const 10).mulNat (h.ω.mulNat h.u)) hJ
  exact ⟨b, label, col, hb, system, fun a small => rare a ((B a).rare_not_intersecting small hk)⟩

end UBase

end Pke.GeneralProof
