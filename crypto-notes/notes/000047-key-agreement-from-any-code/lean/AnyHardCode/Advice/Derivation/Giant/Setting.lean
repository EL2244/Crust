import AnyHardCode.Advice.Scale
import AnyHardCode.Tactic.Efficient
import Shared.Complexity.PermGroups

/-! # The points of a giant, a few at a time

In Step 1 some masks permute a large set `Ω` of points. The parties cannot list its permutations, but they can list all that can
happen to polylogarithmically many of its points. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

/-- The setting of Step 1: an object `x`, and a group of its masks that also permutes `Ω`. -/
structure Giant : Type 1 where
  (V X Ω : Type)
  [fintypeV : Fintype V] [decidableEqV : DecidableEq V] [codedV : Coded V]
  [action : MulAction (Perm V) X] [finiteX : Finite X] [codedX : Coded X]
  [fintypeΩ : Fintype Ω] [decidableEqΩ : DecidableEq Ω] [codedΩ : Coded Ω]
  scale : Scale V
  card_le : Fintype.card Ω ≤ 2 ^ scale.ω
  x : X
  /-- The masks, each paired with the permutation that it induces. -/
  graph : Subgroup (Perm V × Perm Ω)

namespace Giant

attribute [instance] fintypeV decidableEqV codedV action finiteX codedX fintypeΩ decidableEqΩ codedΩ

section
variable (G : Giant)

/-- The masks that move the points of `W` as `g` does. -/
def agreeing (g : Perm G.Ω) (W : Finset G.Ω) : Set (Perm G.V) := {l | ∃ σ, (l, σ) ∈ G.graph ∧ ∀ p ∈ W, σ p = g p}

/-- The paper's `t`: the premises move this many points at will. -/
def degree : ℕ := G.scale.ω ^ 8

/-- No claim speaks of more points than this. -/
def room : ℕ := G.scale.ω ^ 9

/-- The sets of at most `n` points, as far as there is room. -/
def upTo (n : ℕ) : Finset (Finset G.Ω) := {W | #W ≤ n ∧ #W ≤ G.room}

/-- The identity and the transpositions. -/
def swaps : Finset (Perm G.Ω) := insert 1 (univ.image fun p : G.Ω × G.Ω => swap p.1 p.2)

/-- The products of few transpositions. -/
def perms : Finset (Perm G.Ω) := G.swaps ^ G.room

theorem two_mul_degree_le : 2 * G.degree ≤ G.room := by
  rw [room, degree, pow_succ' _ 8]
  exact Nat.mul_le_mul_right _ (by linarith [G.scale.large])

@[simp] theorem mem_upTo {W : Finset G.Ω} {n : ℕ} : W ∈ G.upTo n ↔ #W ≤ n ∧ #W ≤ G.room := by simp [upTo]

/-- On a few points, they imitate any permutation, without moving a point that it fixes. -/
theorem exists_mem_perms (g : Perm G.Ω) {W : Finset G.Ω} (few : #W ≤ G.room) :
    ∃ φ ∈ G.perms, ∀ p, p ∈ W ∨ g p = p → φ p = g p := by
  suffices ∃ φ ∈ G.swaps ^ #W, ∀ p, p ∈ W ∨ g p = p → φ p = g p from
    this.imp fun _ => .imp_left (pow_subset_pow_right (mem_insert_self ..) few ·)
  clear few
  induction W using Finset.induction with
  | empty => exact ⟨1, by simp, by simp +contextual⟩
  | insert q W new ih =>
    obtain ⟨φ, mem, agrees⟩ := ih
    rw [card_insert_of_notMem new, pow_succ']
    refine ⟨swap (φ q) (g q) * φ, mul_mem_mul (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (φ q, g q)))) mem, fun p => ?_⟩
    grind [Perm.mul_apply, φ.injective.eq_iff, g.injective.eq_iff]

theorem pow_room_le {n : ℕ} (le : n ≤ Fintype.card G.Ω ^ 2 + 1) : n ^ G.room ≤ G.scale.bound 12 := by
  have points : Fintype.card G.Ω ^ 2 ≤ G.scale.bound 2 := by
    grw [G.card_le, sq, ← Scale.bound_one, G.scale.bound_mul_le one_lt_two one_lt_two]
  have : G.scale.bound 2 < G.scale.bound 3 :=
    Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right (by linarith [G.scale.large]) (by norm_num))
  exact (Nat.pow_le_pow_left (by omega) _).trans_eq (G.scale.bound_pow (j := 3))

theorem card_swaps_pow_le {k : ℕ} (le : k ≤ G.room) : #(G.swaps ^ k) ≤ G.scale.bound 12 :=
  (card_le_card (pow_subset_pow_right (mem_insert_self ..) le)).trans <| card_pow_le.trans <| G.pow_room_le <| by
    grw [card_insert_le, card_image_le, card_univ, Fintype.card_prod, sq]

end

/-! ## Polynomial time -/

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {G : α → Giant}

/-- All of the setting is computed in polynomial time. -/
structure Efficient (e : α → Tree) (G : α → Giant) : Prop where
  masks : Listed e fun a => (G a).V
  objects : Bounded e fun a => (G a).X
  points : Listed e fun a => (G a).Ω
  action : PAction e (fun a => Perm (G a).V) fun a => (G a).X
  scale : PTime e fun a => (G a).scale
  object : PTime e fun a => (G a).x
  agreeing : PTime (ext e fun a => Perm (G a).Ω × Finset (G a).Ω) fun p => (G p.1).agreeing p.2.1 p.2.2

attribute [ptime] Efficient.masks Efficient.objects Efficient.points Efficient.action Efficient.scale Efficient.object

theorem Efficient.pull (h : Efficient e G) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Efficient e' fun a => G (φ a) :=
  ⟨h.masks.pull φ hφ, h.objects.pull φ hφ, h.points.pull φ hφ, h.action.pull φ hφ, h.scale.pull φ hφ, h.object.pull φ hφ,
    h.agreeing.pull (fun p : Σ a, Perm (G (φ a)).Ω × Finset (G (φ a)).Ω => ⟨φ p.1, p.2⟩)
      ((hφ.pull Sigma.fst ptree_ext).node PTime.var)⟩

@[ptime] theorem ptime_agreeing {g : ∀ a, Perm (G a).Ω} {W : ∀ a, Finset (G a).Ω} (h : Efficient e G) (hg : PTime e g)
    (hW : PTime e W) : PTime e fun a => (G a).agreeing (g a) (W a) :=
  h.agreeing.pull (fun a => ⟨a, g a, W a⟩) (PTree.self.node (hg.node hW))

attribute [efficient] degree room swaps

efficient upTo by
  have listed : Listed e fun a => {W : Finset (G a).Ω // #W ≤ (G a).room} := .card_le hG.points (by by_parts)
    (Scale.pbound hG.scale 12 fun a => (G a).pow_room_le (by grw [← Nat.le_self_pow two_ne_zero]))
  exact .congr (f := fun a => image (·.1) {W : {W : Finset (G a).Ω // #W ≤ (G a).room} | #W.1 ≤ n a}) (by by_parts)
    fun a => by ext; simp

efficient perms by
  exact PTime.recursion (σ := fun a k => (G a).swaps ^ k) (fun a _ T => (T ×ˢ (G a).swaps).image fun g => g.1 * g.2)
    (fun _ _ => pow_succ ..) (.finset_card_le (Scale.pbound hG.scale 12 fun _ => le_rfl) (by by_parts))
    (fun a _ => (G a).card_swaps_pow_le) (by by_parts) (show PTime e fun a => ({1} : Finset (Perm (G a).Ω)) by by_parts)
    (by by_parts)

attribute [irreducible] upTo perms

end Giant

end AnyHardCode.Advice
