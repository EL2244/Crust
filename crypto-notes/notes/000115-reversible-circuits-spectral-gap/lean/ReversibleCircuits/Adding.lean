import ReversibleCircuits.Definitions
/-!
# Adding a function to a wire

The paper computes with the maps `xᵤ ↦ xᵤ + g x`. Here `CanAdd K u g` says that this map lies in the group `K`, and the
commutator identity (2.3) becomes a rule of inference.
-/
namespace ReversibleCircuits
open Equiv

variable {n : ℕ} {K L : Subgroup (Perm (Str n))} {u v : Fin n} {g g' : Str n → ZMod 2}

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The group `K` contains the map `xᵤ ↦ xᵤ + g x`. -/
def CanAdd (K : Subgroup (Perm (Str n))) (u : Fin n) (g : Str n → ZMod 2) : Prop :=
  ∃ π ∈ K, ∀ x, π x = x + Pi.single u (g x)

/-- `g` does not depend on the wire `u`. -/
abbrev Ignores (g : Str n → ZMod 2) (u : Fin n) : Prop := DependsOn g {u}ᶜ

theorem Ignores.add_single (h : Ignores g u) (x : Str n) (c : ZMod 2) : g (x + Pi.single u c) = g x :=
  h fun v (ne : v ≠ u) => by simp [ne]

theorem ignores_bit (h : v ≠ u) : Ignores (· v) u := fun _ _ same => same v h

namespace CanAdd

theorem mono (h : CanAdd K u g) (le : K ≤ L) : CanAdd L u g := h.imp fun _ => And.imp_left (@le _)

theorem congr (h : CanAdd K u g) (e : ∀ x, g x = g' x) : CanAdd K u g' := funext e ▸ h

/-- A function that can be added to `u` does not depend on `u`, or the map would not be a permutation. -/
theorem ignores (h : CanAdd K u g) : Ignores g u := fun x y same => by
  obtain ⟨π, -, hπ⟩ := h
  by_contra ne
  have differ : x u ≠ y u := fun e => ne (congrArg g (funext fun v => by by_cases h : v = u; exacts [h ▸ e, same v h]))
  have collide := (by decide : ∀ a b c d : ZMod 2, a ≠ b → c ≠ d → a + c = b + d) _ _ _ _ differ ne
  exact ne (congrArg g (π.injective (funext fun v => by by_cases h : v = u <;> simp [hπ, h, collide, same v])))

theorem zero : CanAdd K u fun _ => 0 := ⟨1, K.one_mem, by simp⟩

theorem add (h : CanAdd K u g) (h' : CanAdd K u g') : CanAdd K u fun x => g x + g' x := by
  have ignores := h'.ignores.add_single
  obtain ⟨⟨π, mem, hπ⟩, σ, mem', hσ⟩ := h, h'
  exact ⟨σ * π, K.mul_mem mem' mem, fun x => by rw [Perm.mul_apply, hσ, hπ, ignores, add_assoc, Pi.single_add]⟩

theorem mul_const (h : CanAdd K u g) (c : ZMod 2) : CanAdd K u fun x => g x * c := by
  rcases bit_cases c with rfl | rfl
  exacts [zero.congr (by simp), h.congr (by simp)]

theorem sum {ι : Type} {s : Finset ι} {g : ι → Str n → ZMod 2} (h : ∀ i ∈ s, CanAdd K u (g i)) :
    CanAdd K u fun x => ∑ i ∈ s, g i x :=
  (Finset.sum_induction g (CanAdd K u) (fun _ _ => add) zero h).congr fun _ => Finset.sum_apply ..

/-- Conjugating by `xᵥ ↦ xᵥ + g' x` substitutes this into the function. -/
theorem subst (h : CanAdd K u g) (h' : CanAdd K v g') (ignores : Ignores g' u) :
    CanAdd K u fun x => g (x + Pi.single v (g' x)) := by
  have ignores' := h'.ignores.add_single
  obtain ⟨⟨π, mem, hπ⟩, σ, mem', hσ⟩ := h, h'
  refine ⟨σ * π * σ, K.mul_mem (K.mul_mem mem' mem) mem', fun x => ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, hσ x, hπ, hσ, ignores.add_single, ignores', add_right_comm, add_assoc x,
    ZModModule.add_self, add_zero]

/-- **The commutator identity (2.3).** -/
theorem commutator (h : CanAdd K u fun x => g x * x v) (h' : CanAdd K v g') (hg : Ignores g v) (hg' : Ignores g' u) :
    CanAdd K u fun x => g x * g' x :=
  (h.add (h.subst h' hg')).congr fun x => by
    simp only [hg.add_single, Pi.add_apply, Pi.single_eq_same, mul_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- What can be added to `v` can be passed on to `u`. -/
theorem trans (h : CanAdd K u (· v)) (h' : CanAdd K v g) (ignores : Ignores g u) : CanAdd K u g := by
  simpa using commutator (g := fun _ => 1) (by simpa using h) h' (fun _ _ _ => rfl) ignores

/-- Functions that ignore a set of wires can be added to all those wires at once. -/
theorem at_once {S : Finset (Fin n)} {g : Fin n → Str n → ZMod 2} (h : ∀ u ∈ S, CanAdd K u (g u))
    (ignores : ∀ u, ∀ v ∈ S, Ignores (g u) v) : ∃ π ∈ K, ∀ x, π x = x + ∑ u ∈ S, Pi.single u (g u x) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, K.one_mem, by simp⟩
  | cons v S _ ih =>
    obtain ⟨π, mem, hπ⟩ := ih (fun u hu => h u (by simp [hu])) fun u v hv => ignores u v (by simp [hv])
    obtain ⟨σ, mem', hσ⟩ := h v (by simp)
    refine ⟨π * σ, K.mul_mem mem mem', fun x => ?_⟩
    simp only [Perm.mul_apply, hπ, hσ, (ignores _ v (by simp)).add_single, Finset.sum_cons, add_assoc]

end CanAdd
end ReversibleCircuits
