import Superlinear.Gates.Strings
import Shared.Complexity.Circuit.Benes

/-! # A permutation network (Lemma 8.5)

A layer of switches moves some points in one fixed direction and leaves the others where they are. Beneš's network
computes any permutation of the strings of `b` bits with `2b` layers, and `k` more layers add any offset of `k` bits.
The directions are the same for all permutations. Only the control bits differ, and the universal sum will read them
from its input. -/

noncomputable section
namespace Superlinear.Universal
open Complexity Finset
variable {V B C Ω : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup Ω]

/-! ## Layers of switches -/

/-- Where a point ends up after `T` layers. In layer `i` it moves by `direction i` if control bit `i` is set at the
place where it then is. -/
def route : {T : ℕ} → (direction : Fin T → V) → (control : V → Word T) → V → V
  | 0, _, _, q => q
  | _ + 1, direction, control, q =>
    route (fun i => direction i.succ) (fun q i => control q i.succ) (if control q 0 = 1 then q + direction 0 else q)

/-- With some control bits, layers in the listed directions compute the given map. Whether a point moves may depend only
on its `view`. -/
inductive Layers (view : V → C) : List V → (V → V) → Prop
  | nil : Layers view [] fun q => q
  | cons (δ : V) (control : C → F2) {ds : List V} {f : V → V} : Layers view ds f →
    Layers view (δ :: ds) fun q => f (if control (view q) = 1 then q + δ else q)

section
variable {view : V → C} {ds es : List V} {f g : V → V}

theorem Layers.exists_control (h : Layers view ds f) :
    ∃ control : C → Word ds.length, route ds.get (fun q => control (view q)) = f := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | @cons δ first ds f _ ih =>
    obtain ⟨rest, rfl⟩ := ih
    exact ⟨fun c => (Fin.cons (first c) (rest c) : Word (ds.length + 1)), rfl⟩

theorem Layers.congr (h : Layers view ds f) (eq : ∀ q, g q = f q) : Layers view ds g := (funext eq : g = f) ▸ h

theorem Layers.append (hf : Layers view ds f) (hg : Layers view es g) : Layers view (ds ++ es) fun q => g (f q) := by
  induction hf with
  | nil => exact hg
  | cons δ control _ ih => exact .cons δ control ih

end

/-! ## Beneš's network -/

variable [Bits V] [LinearBits V] [Bits B] [LinearBits B]

open Classical in
/-- The string with a single 1, at the place `i`. -/
def unitAt (i : Idx V) : V := (bitsEquiv V).symm (Pi.single i 1)

theorem bit_add_unitAt [DecidableEq (Idx V)] (x : V) (i j : Idx V) :
    bit j (x + unitAt i) = bit j x + if j = i then 1 else 0 := by
  simp [LinearBits.bit_add, unitAt, bit_bitsEquiv_symm, Pi.single_apply]

/-- The layer that sets bit `i` of each point to the color of that point. -/
def setBit (i : Idx V) (color : V → F2) (x : V) : V := if bit i x + color x = 1 then x + unitAt i else x

section
variable [DecidableEq (Idx V)]

theorem bit_setBit (i : Idx V) (color : V → F2) (x : V) (j : Idx V) :
    bit j (setBit i color x) = if j = i then color x else bit j x := by
  simp only [setBit, apply_ite (bit j), bit_add_unitAt]
  by_cases h : j = i
  · subst h
    simp only [ite_true]
    exact (by decide : ∀ a b : F2, (if a + b = 1 then a + 1 else a) = b) _ _
  · simp [h]

/-- If neighbors in the direction `i` have different colors, this layer exchanges some pairs of neighbors. -/
theorem setBit_involutive {i : Idx V} {color : V → F2} (proper : ∀ x, color (x + unitAt i) ≠ color x) :
    Function.Involutive (setBit i color) := fun x => by
  by_cases h : bit i x + color x = 1
  · have back : bit i (x + unitAt i) + color (x + unitAt i) = 1 := by
      rw [bit_add_unitAt, ite_eq_left rfl]
      exact (by decide : ∀ a b b' : F2, a + b = 1 → b' ≠ b → a + 1 + b' = 1) _ _ _ h (proper x)
    simp only [setBit, ite_eq_left h, ite_eq_left back, LinearBits.add_add_cancel_right]
  · simp only [setBit, ite_eq_right h]

/-- A permutation that changes only the bit `i` and the bits in `S` consists of two layers in the direction `i` and,
between them, a permutation that changes only the bits in `S`. -/
theorem exists_outer_layers {π : Equiv.Perm V} {i : Idx V} {S : Finset (Idx V)}
    (keeps : ∀ j ∉ insert i S, ∀ x, bit j (π x) = bit j x) :
    ∃ (before after : V → F2) (inner : Equiv.Perm V), (∀ j ∉ S, ∀ x, bit j (inner x) = bit j x) ∧
      ∀ x, π x = setBit i after (inner (setBit i before x)) := by
  -- Two points get different colors if they start as neighbors, and also if they end as neighbors. This is possible
  -- because the union of two perfect matchings is bipartite.
  have : Finite V := .of_equiv _ (bitsEquiv V).symm.toEquiv
  have moves (x : V) : x + unitAt i ≠ x := fun same => by simpa [bit_add_unitAt] using congrArg (bit i) same
  obtain ⟨side, proper⟩ := Benes.exists_coloring (u := (· + unitAt i)) (v := fun x => π.symm (π x + unitAt i))
    (fun x => LinearBits.add_add_cancel_right _ _) (fun x => by simp [LinearBits.add_add_cancel_right]) moves
    fun x same => moves (π x) (π.symm_apply_eq.1 same)
  have asBit : Bool ≃ F2 := Fintype.equivOfCardEq rfl
  let color (x : V) : F2 := asBit (side x)
  let after (y : V) : F2 := color (π.symm y)
  have first : Function.Involutive (setBit i color) := setBit_involutive fun x => asBit.injective.ne (proper x).1
  have last : Function.Involutive (setBit i after) :=
    setBit_involutive fun y => by simpa [after, color] using (proper (π.symm y)).2
  -- Between the two layers, bit `i` of a point is its color.
  refine ⟨color, after, ((first.toPerm _).trans π).trans (last.toPerm _), fun j hj x => ?_, fun x => ?_⟩
  · show bit j (setBit i after (π (setBit i color x))) = bit j x
    rw [bit_setBit]
    split_ifs with h
    · show color (π.symm (π _)) = _
      rw [π.symm_apply_apply, ← (bit_setBit i color (setBit i color x) j).trans (ite_eq_left h), first x]
    · rw [keeps j (by simp [h, hj]), bit_setBit, ite_eq_right h]
  · show π x = setBit i after (setBit i after (π (setBit i color (setBit i color x))))
    rw [first x, last _]

/-- **Beneš's network.** Two layers for each bit in `S` compute every permutation that changes only these bits. -/
theorem benes (S : Finset (Idx V)) : ∃ ds : List V, ds.length = 2 * S.card ∧
    ∀ π : Equiv.Perm V, (∀ j ∉ S, ∀ x, bit j (π x) = bit j x) → Layers id ds π := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], rfl, fun π keeps => Layers.nil.congr fun x => ext_bits fun j => keeps j (by simp) x⟩
  | insert i S new ih =>
    obtain ⟨ds, length, middle⟩ := ih
    refine ⟨[unitAt i] ++ ds ++ [unitAt i], by rw [card_insert_of_notMem new]; simp; omega, fun π keeps => ?_⟩
    obtain ⟨before, after, inner, keeps, value⟩ := exists_outer_layers keeps
    have layer (color : V → F2) : Layers id [unitAt i] (setBit i color) := .cons _ (fun x => bit i x + color x) .nil
    exact (((layer before).append (middle inner keeps)).append (layer after)).congr value

end

/-! ## The same network at every site

Now a point consists of a slot in `V` and a site in `B`, as given by `ψ`. The switches see only the slot. -/

/-- Layers on the slots leave the site alone. -/
theorem Layers.on_slots (ψ : Ω ≃+ V × B) {ds : List V} {f : V → V} (h : Layers id ds f) :
    Layers (fun q => (ψ q).1) (ds.map fun δ => ψ.symm (δ, 0)) fun q => ψ.symm (f (ψ q).1, (ψ q).2) := by
  induction h with
  | nil => exact Layers.nil.congr (by simp)
  | cons δ control _ ih =>
    exact (Layers.cons _ control ih).congr fun q => by by_cases h : control (ψ q).1 = 1 <;> simp [h]

/-- An offset that depends on the slot is added to the site one bit at a time. Here `l` lists the bits still to add. -/
theorem layers_jump (ψ : Ω ≃+ V × B) (l : List (Idx B)) (jump : V → B) (zero : ∀ j ∉ l, ∀ p, bit j (jump p) = 0) :
    Layers (fun q => (ψ q).1) (l.map fun i => ψ.symm (0, unitAt i))
      fun q => ψ.symm ((ψ q).1, (ψ q).2 + jump (ψ q).1) := by
  have : DecidableEq (Idx B) := Classical.decEq _
  induction l generalizing jump with
  | nil =>
    refine Layers.nil.congr fun q => ?_
    simp [show jump (ψ q).1 = 0 from ext_bits fun j => (zero j (by simp) _).trans (bit_zero j).symm]
  | cons i l ih =>
    have later := ih (fun p => if bit i (jump p) = 1 then jump p + unitAt i else jump p) fun j hj p => by
      rw [apply_ite (bit j), bit_add_unitAt]
      by_cases h : j = i
      · rw [ite_eq_left h, h]
        exact (by decide : ∀ a : F2, (if a = 1 then a + 1 else a) = 0) _
      · simp [h, zero j (by simp [h, hj]) p]
    refine (Layers.cons _ (fun p => bit i (jump p)) later).congr fun q => ?_
    by_cases h : bit i (jump (ψ q).1) = 1 <;> simp [h, add_comm (jump _), add_assoc, LinearBits.add_add_cancel_left]

/-- **Lemma 8.5.** One fixed network can apply any permutation `next` to the slot and add to the site any offset `jump`
that depends on the slot. Its control bits are the same at all sites. -/
theorem permutation_network (ψ : Ω ≃+ V × B) {T : ℕ} (layers : T = len B + 2 * len V) :
    ∃ direction : Fin T → Ω, ∀ (next : Equiv.Perm V) (jump : V → B), ∃ control : V → Word T,
      route direction (fun q => control (ψ q).1) = fun q => ψ.symm (next (ψ q).1, (ψ q).2 + jump (ψ q).1) := by
  have : DecidableEq (Idx V) := Classical.decEq _
  obtain ⟨ds, length, permutes⟩ := benes (univ : Finset (Idx V))
  let all : List Ω := (univ.toList.map fun i => ψ.symm (0, unitAt i)) ++ ds.map fun δ => ψ.symm (δ, 0)
  obtain rfl : T = all.length := by simp [all, layers, length, card_idx]
  refine ⟨all.get, fun next jump => Layers.exists_control ?_⟩
  exact ((layers_jump ψ univ.toList jump (by simp)).append ((permutes next (by simp)).on_slots ψ)).congr (by simp)

end Superlinear.Universal
