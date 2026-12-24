import Mathlib
import Foundations.PolyTime.Calculus.Finset

/-! Reachability for a decided relation along which a computed rank decreases. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

theorem PDec.reflTransGen {r : ∀ a, ι a → ι a → Prop} {rk : ∀ a, ι a → ℕ} {x y : ∀ a, ι a} (hι : Listed e ι)
    (hr : PDec (ext e fun a => ι a × ι a) fun p => r p.1 p.2.1 p.2.2) (lt : ∀ a x y, r a x y → rk a y < rk a x)
    (hrk : PTime e fun a => rk a (x a)) (hx : PTime e x) (hy : PTime e y) :
    PDec e fun a => Relation.ReflTransGen (r a) (x a) (y a) := by
  classical
  have := fun a => Fintype.ofFinite (ι a)
  let step (a) (s : Finset (ι a)) : Finset (ι a) := Finset.univ.filter fun y => y ∈ s ∨ ∃ x ∈ s, r a x y
  have mem (a n) (x y : ι a) :
      y ∈ (step a)^[n + 1] {x} ↔ y ∈ (step a)^[n] {x} ∨ ∃ z ∈ (step a)^[n] {x}, r a z y := by
    rw [Function.iterate_succ_apply', Finset.mem_filter_univ]
  refine (PDec.mem hy (.iterate (f := step) (.finset hι) (by unfold step; ptime) hrk hx.singleton)).congr fun a =>
    ⟨fun h => ?_, ?_⟩
  · generalize y a = y at h
    suffices rk a y ≤ rk a (x a) ∧ ∀ n, rk a (x a) ≤ rk a y + n → y ∈ (step a)^[n] {x a} from
      this.2 _ (Nat.le_add_left ..)
    induction h with
    | refl =>
      refine ⟨le_rfl, fun n _ => ?_⟩
      induction n with
      | zero => exact Finset.mem_singleton_self _
      | succ n ih => exact (mem ..).2 (.inl (ih (Nat.le_add_right ..)))
    | tail _ h ih =>
      have := lt _ _ _ h
      refine ⟨by omega, ?_⟩
      rintro (_ | n) le
      exacts [by omega, (mem ..).2 (.inr ⟨_, ih.2 n (by omega), h⟩)]
  · generalize y a = y, rk a (x a) = n
    induction n generalizing y with
    | zero => exact fun h => Finset.mem_singleton.1 h ▸ .refl
    | succ n ih => exact fun h => ((mem ..).1 h).elim (ih _) fun ⟨_, hz, h⟩ => (ih _ hz).tail h

end Pke.Unif
