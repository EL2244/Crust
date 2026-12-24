import SemiHonest.Examples.CycleNoCut
import SemiHonest.Deterministic.Trees

/-!
# A nearly private protocol for the cycle

This is the second half of Example 8.18. The cycle is cut into four equal arcs at a random place, and the parties tell each
other which arcs contain their inputs. The arcs show which of the two inputs might have to stay hidden. The other party sends
its input, and is told the result. Adjacent cells are separated only if a cut falls between them.
-/

noncomputable section
namespace SemiHonest
namespace Cycle
open Classical Deterministic Communication.Protocol

/-! ## Sending a value -/

section
variable {X Y α : Type} [Fintype α] [Nonempty α] {m : ℕ}

/-- Send an element of a finite type by its number, in `m` bits. -/
def spell (α : Type) [Fintype α] [Nonempty α] (m : ℕ) : Tree α Unit α :=
  let number (a : α) := (Fintype.equivFin α a).val
  (announce number m).bind fun i => .output (Function.invFun number i)

theorem run_spell (small : Fintype.card α ≤ 2 ^ m) (a : α) : (spell α m).run a () = a := by
  simp only [spell, run_bind, run_announce, run, Nat.mod_eq_of_lt ((Fintype.equivFin α a).2.trans_le small)]
  exact Function.leftInverse_invFun (Fin.val_injective.comp (Fintype.equivFin α).injective) a

theorem cost_spell : (spell α m).cost ≤ m := (cost_bind_le _ (c := 0) fun _ => le_rfl).trans (cost_announce_le ..)

def aliceTells (m : ℕ) (g : X → α) : Tree X Y α := (spell α m).comap g fun _ => ()

def bobTells (m : ℕ) (g : Y → α) : Tree X Y α := (aliceTells m g).swap

theorem cost_aliceTells (g : X → α) : (aliceTells (Y := Y) m g).cost ≤ m := by simpa [aliceTells] using cost_spell

theorem cost_bobTells (g : Y → α) : (bobTells (X := X) m g).cost ≤ m := by simpa [bobTells] using cost_aliceTells g

end

/-! ## The arcs -/

variable {N : ℕ}

/-- The quarter of the cycle that contains `x`, counting from `c`. -/
def arc (c x : Fin N) : Fin 4 :=
  if (x - c).val < N / 4 then 0 else if (x - c).val < 2 * (N / 4) then 1 else if (x - c).val < 3 * (N / 4) then 2 else 3

theorem arc_cases (c x : Fin N) : let p := (x - c).val; let a := (arc c x).val; let q := N / 4
    a = 0 ∧ p < q ∨ a = 1 ∧ q ≤ p ∧ p < 2 * q ∨ a = 2 ∧ 2 * q ≤ p ∧ p < 3 * q ∨ a = 3 ∧ 3 * q ≤ p := by
  unfold arc
  generalize (x - c).val = p
  split_ifs <;> simp <;> omega

/-- The way from `c` to `y` may be taken through `x`. -/
theorem sub_add_sub (c x y : Fin N) :
    (x - c).val + (y - x).val = (y - c).val ∨ (x - c).val + (y - x).val = (y - c).val + N := by
  simp only [val_sub]
  split_ifs <;> omega

/-- Bob's arc is two or three places after Alice's. -/
def Across (a b : Fin 4) : Prop := 2 ≤ (b.val + 4 - a.val) % 4

variable (large : 8 ≤ N) (four : 4 ∣ N)
include large four

/-- If the result hides Bob's input then the arcs lie across from each other, and if it hides Alice's then they do not. -/
theorem across (c x y : Fin N) : let d := (y - x).val
    (d = N / 2 ∨ d = N / 2 + 1 → Across (arc c x) (arc c y)) ∧ (d = 0 ∨ d = 1 → ¬Across (arc c x) (arc c y)) := by
  have := arc_cases c x
  have := arc_cases c y
  have := sub_add_sub c x y
  have := (x - c).2
  have := (y - c).2
  simp only [Across] at *
  generalize (x - c).val = p, (y - c).val = p', (y - x).val = d at *
  omega

/-- Only four of the `N` places for the first cut put a cut between two neighbours. -/
theorem pr_cut_le {x x' : Fin N} (next : (x' - x).val = 1) [NeZero N] :
    ((unif (Fin N)).pr fun c => arc c x ≠ arc c x') ≤ 4 / N := by
  have one (v : ℕ) : ((unif (Fin N)).pr fun c => (x' - c).val = v) ≤ 1 / N := by
    by_cases h : ∃ c₀, (x' - c₀).val = v
    · obtain ⟨c₀, rfl⟩ := h
      refine (Law.pr_mono _ (E' := (· = c₀)) fun c e => ?_).trans (by simp [pr_unif_eq])
      simp only [val_sub] at e
      split_ifs at e <;> omega
    · rw [Law.pr_eq_zero _ (not_exists.1 h)]
      positivity
  refine (Law.pr_mono _ fun c ne => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ fun j : Fin 4 => one (j.val * (N / 4))).trans (by simp [div_eq_mul_inv]))
  refine ⟨arc c x', ?_⟩
  have ne := Fin.val_ne_of_ne ne
  have before := arc_cases c x
  have after := arc_cases c x'
  have step := sub_add_sub c x x'
  have := (x - c).2
  simp only [next] at before after step ⊢
  generalize (x - c).val = p, (x' - c).val = p' at *
  rcases after with h | h | h | h <;> rw [h.1] <;> omega

/-! ## The protocol -/

omit large four

def tree [NeZero N] (n : ℕ) (c : Fin N) : Tree (Fin N) (Fin N) (Option (Fin N) × Option (Fin N)) :=
  (aliceTells 2 (arc c)).bind fun a => (bobTells 2 (arc c)).bind fun b =>
    if Across a b then (aliceTells n id).bind fun x => bobTells (n + 1 + (n + 1)) (cycle x)
    else (bobTells n id).bind fun y => aliceTells (n + 1 + (n + 1)) (cycle · y)

variable [NeZero N] {n : ℕ}

theorem cost_tree (c : Fin N) : (tree n c).cost ≤ 2 + (2 + (n + (n + 1 + (n + 1)))) := by
  refine (cost_bind_le _ fun a => ?_).trans (Nat.add_le_add_right (cost_aliceTells _) _)
  refine (cost_bind_le _ fun b => ?_).trans (Nat.add_le_add_right (cost_bobTells _) _)
  split_ifs
  · exact (cost_bind_le _ fun _ => cost_bobTells _).trans (Nat.add_le_add_right (cost_aliceTells _) _)
  · exact (cost_bind_le _ fun _ => cost_aliceTells _).trans (Nat.add_le_add_right (cost_bobTells _) _)

theorem run_tree (bits : N ≤ 2 ^ n) (c x y : Fin N) : (tree n c).run x y = cycle x y := by
  have input := run_spell (α := Fin N) (m := n) (by simpa)
  have result := run_spell (α := Option (Fin N) × Option (Fin N)) (m := n + 1 + (n + 1)) (by
    have : N + 1 ≤ 2 ^ (n + 1) := by have := n.two_pow_pos; omega
    rw [pow_add]
    simpa using Nat.mul_le_mul this this)
  simp only [tree, run_bind]
  split_ifs <;> simp [aliceTells, bobTells, input, result]

include large four in
theorem pr_separates_le (bits : N ≤ 2 ^ n) {i : Bool} {e e' : Fin N × Fin N} (adjacent : Adjacent .univ cycle i e e') :
    ((unif (Fin N)).pr fun c => Separates (tree n c) e e') ≤ 4 / N := by
  by_cases equal : e = e'
  · rw [Law.pr_eq_zero _ fun c (h : Separates _ e e') => h (by rw [equal])]
    positivity
  have cut {x x' : Fin N} (next : (x' - x).val = 1 ∨ (x - x').val = 1)
      (together : ∀ c, arc c x' = arc c x → ¬Separates (tree n c) e e') :
      ((unif (Fin N)).pr fun c => Separates (tree n c) e e') ≤ 4 / N := by
    rcases next with next | next
    · exact (Law.pr_mono _ fun c h same => together c (Eq.symm same) h).trans (pr_cut_le large four next)
    · exact (Law.pr_mono _ fun c h same => together c same h).trans (pr_cut_le large four next)
  have input := run_spell (α := Fin N) (m := n) (by simpa)
  have quarter := run_spell (α := Fin 4) (m := 2) (by simp)
  obtain ⟨x, y⟩ := e
  obtain ⟨x', y'⟩ := e'
  have value : cycle x y = cycle x' y' := adjacent.value
  cases i
  · obtain rfl : x = x' := adjacent.input
    have ne : y ≠ y' := by simpa using equal
    have hidden : ((y - x).val = N / 2 ∨ (y - x).val = N / 2 + 1) ∧ ((y' - x).val = N / 2 ∨ (y' - x).val = N / 2 + 1) := by
      simp only [cycle] at value
      split_ifs at value <;> first | exact ⟨‹_›, ‹_›⟩ | simp [ne] at value
    refine cut (x := y) (x' := y') ?_ fun c same => ?_
    · simp only [val_sub] at hidden ⊢
      split_ifs at hidden ⊢ <;> omega
    · simp [Separates, tree, aliceTells, bobTells, input, quarter, same, (across large four c x y).1 hidden.1, value]
  · obtain rfl : y = y' := adjacent.input
    have ne : x ≠ x' := by simpa using equal
    have hidden : ((y - x).val = 0 ∨ (y - x).val = 1) ∧ ((y - x').val = 0 ∨ (y - x').val = 1) := by
      simp only [cycle] at value
      split_ifs at value <;> first | exact ⟨‹_›, ‹_›⟩ | simp [ne] at value
    refine cut (x := x) (x' := x') ?_ fun c same => ?_
    · simp only [val_sub] at hidden ⊢
      split_ifs at hidden ⊢ <;> omega
    · simp [Separates, tree, aliceTells, bobTells, input, quarter, same, (across large four c x y).2 hidden.1, value]

end Cycle

/-- **Example 8.18.** -/
theorem cycle_nearly_private : CycleNearlyPrivate := by
  refine ⟨13, fun n three => ?_⟩
  have large : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) (by decide) three
  have four : 4 ∣ 2 ^ n := Nat.pow_dvd_pow (m := 2) 2 (by omega)
  have : NeZero (2 ^ n) := ⟨by omega⟩
  obtain ⟨Q, no, correct, priv, bits, few⟩ := Deterministic.exists_of_trees (dom := .univ) (f := cycle) (Cycle.tree (N := 2 ^ n) n)
    Cycle.cost_tree (fun c e _ => Cycle.run_tree le_rfl c e.1 e.2) fun _ _ _ => Cycle.pr_separates_le large four le_rfl
  exact ⟨Cycle.not_decomposable (by omega), Q, no, correct, by simpa using priv, bits,
    few.trans (by norm_cast; omega)⟩

end SemiHonest
