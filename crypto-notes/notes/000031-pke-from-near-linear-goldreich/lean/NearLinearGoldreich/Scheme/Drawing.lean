import NearLinearGoldreich.Scheme.Tree
import ThreeXors.GeneralTheorem.ExplicitTree.LargeIntersections

/-! # Drawing the set system (Lemma 12.3)

With probability 1/2, random labels and columns make any κ consistent sets meet in 10 ℓ coordinates. A good choice
is found in polynomial time, as in Three XORs, by drawing and testing repeatedly (proof of Corollary 12.6).

`PTime e f` says that `f a` is computed from the code `e a` in time polynomial in its length. Our codes are at least as
long as a table. -/
noncomputable section
namespace NearLinearGoldreich.Scheme
open Finset Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.Unif Pke.WeakPrfs.Lin
open Pke.Schemes (VShape)
open Pke.GeneralProof (rare_not_meets' drawn_system)

variable {κ c g m : ℕ}

namespace Scale
variable (B : Scale κ c g m)

theorem three_le : 3 ≤ B.z ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ((Nat.le_add_left 2 m).trans B.large) 4)

theorem le_two_pow : m ≤ 2 ^ B.z ^ 4 := le_trans (by have := B.le_pow (i := 4) (by decide); omega) Nat.lt_two_pow_self.le

theorem pow_four_le : B.z ^ 4 ≤ B.z ^ g := (B.pow_le (show 4 ≤ 6 by decide)).trans (by have := B.short; omega)

/-- **Lemma 12.3,** first part. At least half of all labels and columns give large intersections. -/
theorem often_intersecting {C : Codes} (small : C.Small m 1 (B.z ^ 4)) (hk : κ * 5 < m) :
    Rare 1 fun ω : Fin (B.z ^ g) → B.tree.Coins C =>
      ¬(Shape.system B.segment (fun x => (ω x).1.label) fun x => (ω x).2).Meets κ (10 * B.z ^ 6) := by
  have large := B.le_pow two_ne_zero
  have terms := Shape.two_pow_mul_card_lit_le (N := 1) (ka := κ) (k := B.z ^ 2) (by omega) small B.three_le B.le_two_pow B.card_node
  rw [← pow_add] at terms
  refine rare_not_meets' (T := B.z ^ 6) B.segment κ.lt_succ_self ?_ small.area small.cell
    ((Nat.mul_le_mul_right _ (B.card_floor.trans_le B.segments_le)).trans terms) fun φ => ⟨B.tree.cols φ, (one_mul _).symm, ?_, ?_⟩
  · show κ * 7 + κ ^ 2 < κ * (κ + 7) + 1 + 7
    rw [mul_add, sq]
    omega
  · have two : 2 ≤ B.z := (Nat.le_add_left ..).trans B.large
    have : m ≤ B.z := (Nat.le_add_right ..).trans B.large
    exact le_trans (by monomial_bound two) (B.le_cols φ)
  · have : 0 < B.z ^ 6 := Nat.pow_pos B.pos
    refine le_trans ((Nat.mul_le_mul_left _ (show _ ≤ 12 * B.z ^ 6 by omega)).trans_eq ?_) (B.big φ)
    generalize B.tree.cols φ ^ κ = q
    ring

/-- **Lemma 12.3,** second part. Large intersections make the space of thin tables small. -/
theorem small_dimension {C : Codes} (small : C.Small m 1 (B.z ^ 4)) (hk : κ * 5 < m) {σ : System B.tree.Node C (Fin (B.z ^ g))}
    (meets : σ.Meets κ (10 * B.z ^ 6)) : Module.finrank F2 (σ.space κ) * 2 ^ (9 * B.z ^ 6) ≤ 2 ^ B.z ^ g := by
  have large := B.le_pow two_ne_zero
  rw [show B.z ^ 6 = B.z ^ 2 * B.z ^ 4 from pow_add B.z 2 4] at meets ⊢
  exact Shape.finrank_le_of_meets (by omega) small B.three_le B.le_two_pow B.card_node meets

end Scale

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {B : α → Scale κ c g m}

/-- The code gives the scale, and time for a whole table. -/
structure Computed (e : α → Unif.Tree) (B : α → Scale κ c g m) : Prop where
  z : PTime e fun a => (B a).z
  points : PTime e fun a => 2 ^ (B a).z ^ g

namespace Computed
variable (h : Computed e B)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Computed e' fun a => B (φ a) := ⟨h.z.pull φ hφ, h.points.pull φ hφ⟩

theorem two_pow {f : α → ℕ} (hf : PTime e f) (le : ∀ a, f a ≤ (B a).z ^ g) : PTime e fun a => 2 ^ f a :=
  .powNat (.const 2) hf (h.points.pbound.two_pow_of_le le)

theorem chunks : PTime e fun a => 2 ^ (B a).z ^ 4 := h.two_pow (h.z.powConst 4) fun a => (B a).pow_four_le

theorem halves : PTime e fun a => 2 ^ ((B a).z ^ 4 / 2) :=
  h.two_pow ((h.z.powConst 4).divNat (.const 2)) fun a => (Nat.div_le_self ..).trans (B a).pow_four_le

theorem start {r : α → ℕ} (hr : PTime e r) (le : ∀ a, r a ≤ segments κ) : PTime e fun a => Scheme.start κ c ((B a).z ^ 6) (r a) := by
  have ℓ := h.z.powConst 6
  have fixed (i : ℕ) : PTime e fun a => Scheme.start κ c ((B a).z ^ 6) i := by
    induction i with
    | zero => exact .const 0
    | succ i ih => exact ih.addNat (((PTime.const 24).mulNat ℓ).mulNat (((ℓ.addNat ih).powConst (c + 1)).powConst κ))
  exact .constCases (I := Fin (_ + 1)) (i := fun a => ⟨r a, Nat.lt_succ_of_le (le a)⟩) (fun i => fixed i) hr

theorem tree : VShape e fun a => (B a).tree := by
  refine ⟨.const (κ + 1), .const 7, .const (steps κ), .const 1, .lam (.const (Fin (2 * (κ + 1)) × Fin (steps κ + 7))) ?_,
    (h.points.pbound.pull _ ptree_ext).of_le fun q => Nat.pow_le_pow_right two_pos ((B q.1).cols_le _),
    h.chunks.pbound.of_le fun a => (B a).card_paths⟩
  have h' := h.pull _ (ptree_ext (ι := fun a => (B a).tree.Floor))
  exact ((h'.z.powConst 6).addNat (h'.start (r := fun q => q.2.1 * (steps κ + 7) + q.2.2) (by ptime)
    fun q => ((Shape.rank_eq q.2).trans_lt (Fin.is_lt _)).le)).powConst (c + 1)

theorem segment : PTime e fun a => (B a).segment := by
  have up := ptree_ext (e := e) (ι := fun a => Fin ((B a).z ^ g))
  refine .lam (.fin (h.z.powConst g)) ((h.tree.pull _ up).floorOf (fun _ => κ.succ_pos) ?_ .var)
  exact ((h.pull _ up).pull _ ptree_ext).start .var fun q => q.2.2.le

/-- Labels and columns are computed from a random string. They give large intersections except with probability 2^-J. -/
theorem exists_drawn {C : α → Codes} [∀ a, (C a).IsCoded] (hC : UCodes e C) {J : α → ℕ} (hJ : PTime e J) (hk : κ * 5 < m) :
    ∃ (b : α → ℕ) (label : ∀ a, V (b a) → Fin ((B a).z ^ g) → (C a).Label)
      (col : ∀ a, V (b a) → Fin ((B a).z ^ g) → (B a).tree.Node → ∀ φ, Fin ((B a).tree.cols φ)), PTime e b ∧
      (USystem (ext e fun a => V (b a)) fun q => Shape.system (B q.1).segment (label q.1 q.2) (col q.1 q.2)) ∧
      ∀ a, (C a).Small m 1 ((B a).z ^ 4) →
        Rare (J a) fun y => ¬(Shape.system (B a).segment (label a y) (col a y)).Meets κ (10 * (B a).z ^ 6) := by
  obtain ⟨b, label, col, hb, system, rare⟩ := drawn_system h.tree hC h.segment κ
    (w := fun a => 10 * (B a).z ^ 6) ((PTime.const 10).mulNat (h.z.powConst 6)) hJ
  exact ⟨b, label, col, hb, system, fun a small => rare a ((B a).often_intersecting small hk)⟩

end Computed
end NearLinearGoldreich.Scheme
