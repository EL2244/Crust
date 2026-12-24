import SubgroupMembership.Background.Drawings
import SubgroupMembership.OneRelator.Groups
import SubgroupMembership.OneRelator.Networks

/-!
# Every network is part of an action (Section 5.2)

On each line `a` adds the number of out-ports and `b` the number of in-ports, and `t` follows the wires. To make `t` a
bijection, an infinite chain of lines is attached to every free port.
-/

namespace SubgroupMembership.OneRelator

open Equiv (Perm)
open MulOpposite (op)

/-- The partial injection `R` at the level 0. A point without a successor goes on upwards for ever, and a point without a
predecessor has come up from below. The points of the other levels that are not needed for this stay where they are. -/
def WithChains {X : Type} (R : X → X → Prop) (u v : X × ℤ) : Prop :=
  u.2 = 0 ∧ v.2 = 0 ∧ R u.1 v.1 ∨
  v.1 = u.1 ∧ v.2 = u.2 + 1 ∧ (0 ≤ u.2 ∧ (∀ y, ¬R u.1 y) ∨ u.2 < 0 ∧ ∀ y, ¬R y u.1) ∨
  v.1 = u.1 ∧ v.2 = u.2 ∧ (0 < u.2 ∧ (∃ y, R u.1 y) ∨ u.2 < 0 ∧ ∃ y, R y u.1)

/-- With the chains, a partial injection becomes a permutation. -/
theorem exists_perm_withChains {X : Type} {R : X → X → Prop} (unique : ∀ x y x' y', R x y → R x' y' → (x = x' ↔ y = y')) :
    ∃ θ : Perm (X × ℤ), ∀ u v, θ u = v ↔ WithChains R u v := by
  have one_one {u v u' v'} : WithChains R u v → WithChains R u' v' → (u = u' ↔ v = v') := by
    simp only [WithChains, Prod.ext_iff]
    grind (splits := 40)
  have total : ∀ u, ∃ v, WithChains R u v := fun (x, n) => by
    by_contra! no
    have := fun y => no (y, 0); have := no (x, n); have := no (x, n + 1)
    clear no one_one unique
    simp only [WithChains] at *
    grind
  have onto : ∀ v, ∃ u, WithChains R u v := fun (x, n) => by
    by_contra! no
    have := fun y => no (y, 0); have := no (x, n); have := no (x, n - 1)
    clear no one_one unique total
    simp only [WithChains] at *
    grind
  choose θ hθ using total
  have graph (u v) : θ u = v ↔ WithChains R u v := ⟨(· ▸ hθ u), fun h => (one_one (hθ u) h).1 rfl⟩
  exact ⟨.ofBijective θ ⟨fun u u' => (one_one (hθ u) (hθ u')).2, fun v => (onto v).imp fun u => (graph u v).2⟩, graph⟩

variable {net : Network}

/-- Adding 1 to the value at both ends of a wire turns steps into steps. This is the relation `at = tb`. -/
theorem step_shift {l l' : net.Line} {N N' : ℤ} :
    net.Step (l, N + net.outs l) (l', N' + net.ins l') ↔ net.Step (l, N) (l', N') := by
  have next (N : ℤ) {m : ℕ} (pos : 0 < m) : (N + m) / m = N / m + 1 := by
    simpa using Int.add_mul_ediv_left N 1 (show (m : ℤ) ≠ 0 by omega)
  simp [Network.Step, Network.inValue, Network.outValue, next _ (net.outs_pos l), next _ (net.ins_pos l')]

/-- Moves every point along its line, at a speed that depends on the line and on the level. -/
def advance (speed : net.Line → ℤ → ℕ) : Perm (net.Point × ℤ) where
  toFun u := ((u.1.1, u.1.2 + speed u.1.1 u.2), u.2)
  invFun u := ((u.1.1, u.1.2 - speed u.1.1 u.2), u.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- The speeds of `a` and `b`. On the chains they are equal. -/
def speedA (l : net.Line) (level : ℤ) : ℕ := if 0 ≤ level then net.outs l else net.ins l

@[inherit_doc speedA]
def speedB (l : net.Line) (level : ℤ) : ℕ := if 0 < level then net.outs l else net.ins l

theorem withChains_advance {u v : net.Point × ℤ} (h : WithChains net.Step u v) :
    WithChains net.Step (advance speedA u) (advance speedB v) := by
  obtain ⟨⟨l, N⟩, n⟩ := u
  obtain ⟨⟨l', N'⟩, n'⟩ := v
  have next : (∃ y, net.Step (l, N + net.outs l) y) ↔ ∃ y, net.Step (l, N) y := by
    simp only [Prod.exists]
    exact exists_congr fun l' => (add_right_surjective (net.ins l' : ℤ)).exists.trans (exists_congr fun _ => step_shift)
  have previous : (∃ y, net.Step y (l, N + net.ins l)) ↔ ∃ y, net.Step y (l, N) := by
    simp only [Prod.exists]
    exact exists_congr fun l' => (add_right_surjective (net.outs l' : ℤ)).exists.trans (exists_congr fun _ => step_shift)
  simp only [WithChains, advance, speedA, speedB, Equiv.coe_fn_mk, ← not_exists] at h ⊢
  obtain ⟨rfl, rfl, step⟩ | ⟨⟨⟩, rfl, ⟨up, free⟩ | ⟨down, free⟩⟩ | ⟨⟨⟩, rfl, ⟨up, wired⟩ | ⟨down, wired⟩⟩ := h
  · exact .inl ⟨rfl, rfl, step_shift.2 step⟩
  · rw [ite_eq_left up, ite_eq_left (by omega), next]; exact .inr (.inl ⟨rfl, rfl, .inl ⟨up, free⟩⟩)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), previous]; exact .inr (.inl ⟨rfl, rfl, .inr ⟨down, free⟩⟩)
  · rw [ite_eq_left up.le, ite_eq_left up, next]; exact .inr (.inr ⟨rfl, rfl, .inl ⟨up, wired⟩⟩)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), previous]; exact .inr (.inr ⟨rfl, rfl, .inr ⟨down, wired⟩⟩)

variable (net) in
/-- An action that has the network at its level 0, and in which `t` changes the point only by following a wire. -/
structure Completes (ρ : RightAction BKS (net.Point × ℤ)) : Prop where
  act_a : ∀ l N, act ρ ((l, N), 0) a = ((l, N + net.outs l), 0)
  act_b : ∀ l N, act ρ ((l, N), 0) b = ((l, N + net.ins l), 0)
  act_t : ∀ {x y}, net.Step x y → act ρ (x, 0) t = (y, 0)
  step_or_stay : ∀ u, net.Step u.1 (act ρ u t).1 ∨ (act ρ u t).1 = u.1

variable (net) in
/-- **The action.** -/
theorem exists_action : ∃ ρ, Completes net ρ := by
  obtain ⟨θ, graph⟩ := exists_perm_withChains (R := net.Step) fun _ _ _ _ => Network.Step.unique
  obtain ⟨ρ, ha, hb, ht⟩ := exists_hom_of_relations (a' := op (advance speedA)) (b' := op (advance speedB)) (t' := op θ)
    (.op (Equiv.ext fun u => by simp [advance, add_right_comm]))
    (congrArg op (Equiv.ext fun u => (graph _ _).2 (withChains_advance ((graph u _).1 rfl))))
  refine ⟨ρ, ?_, ?_, fun step => ?_, fun u => ?_⟩
  · simp [act, ha, advance, speedA]
  · simp [act, hb, advance, speedB]
  · rw [act, ht]
    exact (graph _ _).2 (.inl ⟨rfl, rfl, step⟩)
  · rw [act, ht]
    exact ((graph u _).1 rfl).imp (·.2.2) (·.elim (·.1) (·.1))

end SubgroupMembership.OneRelator
