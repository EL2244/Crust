import LearningDnf.ManyKeys.Instances
import LearningDnf.ManyKeys.Spaces
import LearningDnf.ManyKeys.SplitGenerator

/-! # The garbled circuit as a function of a point

A point X lists a value and a label for every node, and the hidden point lists the true values and the active labels. For
each column the reduction adds up two kinds of functions that vanish at the hidden point, up to cylinder intersections.

* It encrypts zeros under each label, and decrypts them with the label in X if X has the matching value.
* It takes random multiples of the equations that compute the active labels from the values.

This replaces Steps 1 and 2 of the paper. The rows of the paper's garbled gates appear when the two kinds are added. -/

noncomputable section
namespace LearningDnf.ManyKeys
open Pke Finset

/-- The coordinates of a point: for each node its value, and the bits of its label. -/
abbrev Coordinate (Node κ : Type) : Type := Node × Option κ

/-- The products of at most d variables. -/
abbrev Monomial (d : ℕ) (Var : Type) : Type := Fin d → Option Var

variable {T f μ C L nodes : ℕ} {Piece κ Rest : Type} [Fintype Piece] [Fintype κ] [Fintype Rest]

variable (H : HardInstances κ nodes L)

def hiddenPoint (σ : H.Secret) : Coordinate H.Node κ → F2 := fun k => k.2.elim (H.value σ k.1) (H.label σ k.1)

/-- The equation for bit β of the label of node w, given the known bits and the two labels of w. -/
def equation (w : H.Node) (β : κ) (data : (H.Known → F2) × (F2 → κ → F2)) (X : Coordinate H.Node κ → F2) : F2 :=
  X (w, some β) + H.rule w β (X (H.left w β, none)) (X (H.right w β, none)) data

/-- The equations of node w, multiplied by the polynomials r. -/
def equations {Col : Type} (w : H.Node) (r : κ → low Col (Coordinate H.Node κ) T) (data : (H.Known → F2) × (F2 → κ → F2)) :
    Tables Col (Coordinate H.Node κ) := fun α X => ∑ β, (r β).1 α X * equation H w β data X

variable {H} (G : SplitGenerator T f μ C Piece κ (Rest × Monomial (T + 1) (Coordinate H.Node κ)) L)

/-- Encryptions of zero under label b of node w, one for each monomial. The header is the sum of this label and the key of a
sample of the generator, whose table and pads are D. -/
def cipher (w : H.Node) (b : F2) (header : κ → F2)
    (D : (Rest × Monomial (T + 1) (Coordinate H.Node κ) → Blocks T f → Piece → V μ → F2) ×
      (Rest × Monomial (T + 1) (Coordinate H.Node κ) → Blocks T f → F2)) :
    Tables (Blocks T f × Rest) (Coordinate H.Node κ) := fun α X =>
  ∑ J, (X (w, none) + b + 1) * monVal J X *
    (D.2 (α.2, J) α.1 + ∑ i, D.1 (α.2, J) α.1 i (G.digest α.1 i ((fun β => X (w, some β)) + header)))

/-- The encryptions under the two labels Y of node w, with the samples ω. -/
def ciphers (w : H.Node) (Y : F2 → κ → F2) (ω : F2 → G.Ω) : Tables (Blocks T f × Rest) (Coordinate H.Node κ) :=
  ∑ b, cipher G w b (Y b + G.key (ω b)) (G.table (ω b), G.pad (ω b))

abbrev GarblingCoins : Type := (H.Node → F2 → G.Ω) × (H.Node → κ → low (Blocks T f × Rest) (Coordinate H.Node κ) T)

/-- **The reduction.** -/
def garble (ξ : GarblingCoins G) (inst : (H.Known → F2) × (H.Node → F2 → κ → F2)) :
    Tables (Blocks T f × Rest) (Coordinate H.Node κ) :=
  ∑ w, (ciphers G w (inst.2 w) (ξ.1 w) + equations H w (ξ.2 w) (inst.1, inst.2 w))

/-- The output of the reduction for the secret σ, as a function of the inactive labels and the coins. -/
def garbled (σ : H.Secret) (p : (H.Node → F2 → κ → F2) × GarblingCoins G) :
    Tables (Blocks T f × Rest) (Coordinate H.Node κ) :=
  garble G p.2 (H.known σ, plant₂ (H.label σ) (H.value σ) p.1)

/-- At the hidden point the equations hold, and only the remainders of the active samples are left. -/
theorem garbled_at_hiddenPoint [NeZero T] (σ : H.Secret) (p) (m : Rest) :
    IsCylinderSum (Fintype.card H.Node * (2 * (Fintype.card (Monomial (T + 1) (Coordinate H.Node κ)) * C)))
      fun y => garbled G σ p (y, m) (hiddenPoint H σ) := by
  let Y := plant₂ (H.label σ) (H.value σ) p.1
  have holds (w β) : equation H w β (H.known σ, Y w) (hiddenPoint H σ) = 0 :=
    (congrArg (H.label σ w β + ·) (H.follows σ w β (Y w) (ite_eq_left rfl))).trans (ZModModule.add_self _)
  have each (w b) (ω : G.Ω) : IsCylinderSum (Fintype.card (Monomial (T + 1) (Coordinate H.Node κ)) * C)
      fun y => cipher G w b (Y w b + G.key ω) (G.table ω, G.pad ω) (y, m) (hiddenPoint H σ) := by
    refine IsCylinderSum.sum univ fun J _ => ?_
    by_cases active : b = H.value σ w
    · have key : (fun β => hiddenPoint H σ (w, some β)) + (Y w b + G.key ω) = G.key ω := by
        rw [show Y w b = H.label σ w from ite_eq_left active]; exact add_add_cancel_left (H.label σ w) _
      rw [key]
      exact (G.remainder ω (m, J)).const_mul _
    · have off : hiddenPoint H σ (w, none) + b + 1 = 0 := (by decide : ∀ a b : F2, b ≠ a → a + b + 1 = 0) _ _ active
      exact IsCylinderSum.zero.congr fun y => by rw [off, zero_mul, zero_mul]
  have all := IsCylinderSum.sum univ fun w _ => IsCylinderSum.sum (univ : Finset F2) fun b _ => each w b (p.2.1 w b)
  rw [card_univ, card_univ, ZMod.card] at all
  refine all.congr fun y => ?_
  simp only [Y] at holds
  simp only [garbled, garble, ciphers, equations, Finset.sum_apply, Pi.add_apply, holds, mul_zero, sum_const_zero, add_zero, Y]

/-- A view of the point consists of T + 2 of its coordinates and one digest of one label. -/
def viewOf (y : Blocks T f) (v : Monomial (T + 2) (Coordinate H.Node κ) × H.Node × Piece) (X : Coordinate H.Node κ → F2) :
    V (T + 2 + μ) :=
  Fin.append (fun j => (v.1 j).elim 1 X) (G.digest y v.2.2 fun β => X (v.2.1, some β))

theorem isAffine_viewOf (y v) : IsAffine (viewOf G y v) :=
  IsAffine.comp (g := fun p : V (T + 2) × V μ => Fin.append p.1 p.2)
    (f := fun X : Coordinate H.Node κ → F2 => (fun j => (v.1 j).elim 1 X, G.digest y v.2.2 fun β => X (v.2.1, some β)))
    (IsProj.isAffine (by fun_prop)) (by fun_prop)

/-- The garbled circuit is a sum of lookups at such views. -/
theorem garble_mem [Nonempty Piece] (ξ inst) :
    garble G ξ inst ∈ lookups (fun α : Blocks T f × Rest => viewOf G α.1) 0 0 := by
  classical
  let 𝒲 := lookups (fun α : Blocks T f × Rest => viewOf G α.1) 0 0
  have one (v : Monomial (T + 2) (Coordinate H.Node κ) × H.Node × Piece) (g : Blocks T f × Rest → V (T + 2) → V μ → F2) :
      (fun α X => g α (fun j => (v.1 j).elim 1 X) (G.digest α.1 v.2.2 fun β => X (v.2.1, some β))) ∈ 𝒲 :=
    mem_lookups_zero (fun α v' c => if v' = v then g α (left c) (right c) else 0) fun α X => by simp [viewOf]
  have of_degree {Q : Tables (Blocks T f × Rest) (Coordinate H.Node κ)} (h : ∀ α, DegLE (Q α) (T + 2)) : Q ∈ 𝒲 := by
    choose c eq using fun α => (h α).exists_tuple
    convert 𝒲.sum_mem (t := univ) fun J _ => one (J, H.first, Classical.arbitrary _) fun α x _ => c α J * ∏ j, x j
    exact funext₂ fun α X => by simp only [Finset.sum_apply, eq, monVal]
  refine 𝒲.sum_mem fun w _ => 𝒲.add_mem (𝒲.sum_mem fun b _ => ?_) (of_degree fun α => DegLE.sum _ fun β _ => ?_)
  · generalize inst.2 w b + G.key (ξ.1 w b) = header
    convert 𝒲.sum_mem (t := univ) fun (J : Monomial (T + 1) _) _ => 𝒲.add_mem
      (one (Fin.cons (some (w, none)) J, w, Classical.arbitrary _) fun α x _ =>
        (x 0 + b + 1) * (∏ j : Fin (T + 1), x j.succ) * G.pad (ξ.1 w b) (α.2, J) α.1)
      (𝒲.sum_mem (t := univ) fun i _ => one (Fin.cons (some (w, none)) J, w, i) fun α x q =>
        (x 0 + b + 1) * (∏ j : Fin (T + 1), x j.succ) * G.table (ξ.1 w b) (α.2, J) α.1 i (q + G.digest α.1 i header))
    exact funext₂ fun α X => by
      simp only [cipher, Finset.sum_apply, Pi.add_apply, Fin.cons_zero, Fin.cons_succ, Option.elim_some, monVal, map_add,
        mul_add, mul_sum]
  · have value (w : H.Node) := DegLE.apply ((w, none) : Coordinate H.Node κ)
    have rule := (value (H.left w β)).select fun d₀ => (value (H.right w β)).select fun d₁ =>
      DegLE.const (d := 0) (H.rule w β d₀ d₁ (inst.1, inst.2 w))
    exact ((ξ.2 w β).2 α).mul (((DegLE.apply (w, some β)).mono one_le_two).add rule)

/-- For fixed coins, each entry of the garbled circuit is a small circuit in the instance. -/
theorem garble_circuit {B : ℕ} (two : 2 ≤ B) (digests : 2 ^ μ ≤ B) (keys : Fintype.card κ ≤ B)
    (pieces : Fintype.card Piece ≤ B)
    (few : Fintype.card H.Node ≤ B) (monomials : Fintype.card (Monomial (T + 1) (Coordinate H.Node κ)) ≤ B) (ξ α X) :
    HasCirc (fun inst => garble G ξ inst α X) (B ^ 16) := by
  have const {γ : Type} [Bits γ] (c : F2) : HasCirc (fun _ : γ => c) 0 := (IsProj.const c).hasCirc
  have short : μ ≤ B := Nat.lt_two_pow_self.le.trans digests
  have lookup (t : V μ → F2) {g : (κ → F2) → V μ} (hg : IsAffine g) : HasCirc (fun Y => t (g Y)) (B ^ 5) := by
    refine ((HasCirc.table t).comp hg.hasCirc).mono ?_
    have : Fintype.card (V μ) ≤ B := by simpa using digests
    simp only [len_fun, len_F2, Fintype.card_fin, mul_one]
    monomial_bound two
  have one (w b key D) : HasCirc (fun Y => cipher G w b (Y + key) D α X) (B ^ 10) := by
    refine (HasCirc.sum univ fun J _ => (const _).mul ((const _).add (HasCirc.sum univ fun i _ =>
      lookup (D.1 (α.2, J) α.1 i) (g := fun Y => G.digest α.1 i ((fun β => X (w, some β)) + (Y + key)))
        (by fun_prop)))).mono ?_
    simp only [card_univ, len_F2, zero_add]
    monomial_bound two
  simp only [garble, ciphers, equations, equation, Finset.sum_apply, Pi.add_apply]
  refine (HasCirc.sum univ fun w _ => HasCirc.add
    (HasCirc.sum univ fun b _ => (one w b _ _).comp_proj (f := fun inst : _ × (H.Node → F2 → κ → F2) => inst.2 w b)
      (by fun_prop))
    (HasCirc.sum univ fun β _ => (const _).mul ((const _).add ((H.circuit w β _ _).comp_proj
      (f := fun inst : _ × (H.Node → F2 → κ → F2) => (inst.1, inst.2 w)) (by fun_prop))))).mono ?_
  simp only [card_univ, len_F2, zero_add, ZMod.card]
  monomial_bound two

end LearningDnf.ManyKeys
