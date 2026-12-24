import SpnFromLpn.Keyed.Circuit

/-!
# Circuits on some of the wires

A permutation of a few wires extends to all of them. When the wires are divided into an address and the rest, and no gate
writes to the address what it read elsewhere, the circuit merely permutes the values of the address.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv

variable {U V W A A' Q : Type}

/-- Two states are equal if they agree inside and outside the range of `e`. -/
theorem funext_inside_outside (e : V ↪ W) {x y : W → F2} (inside : ∀ v, x (e v) = y (e v))
    (outside : ∀ w, (∀ v, e v ≠ w) → x w = y w) : x = y := by
  funext w
  by_cases h : ∃ v, e v = w
  · obtain ⟨v, rfl⟩ := h
    exact inside v
  · exact outside w fun v hv => h ⟨v, hv⟩

/-- Apply a permutation to the wires in the range of `e`, and leave the others alone. -/
def onWires (e : V ↪ W) : Perm (V → F2) →* Perm (W → F2) where
  toFun π :=
    { toFun x := Function.extend e (π fun v => x (e v)) x
      invFun x := Function.extend e (π.symm fun v => x (e v)) x
      left_inv x := funext_inside_outside e (by simp [e.injective]) fun w h => by simp [h]
      right_inv x := funext_inside_outside e (by simp [e.injective]) fun w h => by simp [h] }
  map_one' := Equiv.ext fun x => funext_inside_outside e (by simp [e.injective]) fun w h => by simp [h]
  map_mul' π σ := Equiv.ext fun x => funext_inside_outside e (by simp [e.injective]) fun w h => by simp [h]

@[simp] theorem onWires_apply (e : V ↪ W) (π : Perm (V → F2)) (x : W → F2) (v : V) :
    onWires e π x (e v) = π (fun v => x (e v)) v := e.injective.extend_apply ..

theorem onWires_of_ne {e : V ↪ W} {w : W} (h : ∀ v, e v ≠ w) (π : Perm (V → F2)) (x : W → F2) :
    onWires e π x w = x w := Function.extend_apply' _ _ _ (not_exists.2 h)

theorem onWires_onWires (e : V ↪ W) (f : U ↪ V) (π : Perm (U → F2)) :
    onWires e (onWires f π) = onWires (f.trans e) π :=
  Equiv.ext fun x => funext_inside_outside e
    (congrFun <| funext_inside_outside f
      (fun u => by rw [onWires_apply, onWires_apply]; exact (onWires_apply (f.trans e) π x u).symm)
      fun v h => by rw [onWires_apply, onWires_of_ne h, onWires_of_ne fun u hu => h u (e.injective hu)])
    fun w h => by rw [onWires_of_ne h, onWires_of_ne fun u => h (f u)]

theorem KeyedGate.perm_map (e : V ↪ W) (g : KeyedGate V) (k : F2 × F2) : (g.map e).perm k = onWires e (g.perm k) := by
  classical
  exact Equiv.ext fun x => funext_inside_outside e
    (fun v => by simp [KeyedGate.perm_apply, KeyedGate.valid_map e.injective])
    fun w h => by rw [onWires_of_ne h, KeyedGate.perm_apply_of_ne (h g.target).symm]

theorem run_relabel (e : V ↪ W) (c : KeyedCircuit V) : run (relabel e c) = (run c).map (onWires e) := by
  induction c with
  | nil => exact (one_map _).symm
  | cons g c ih => rw [run_cons, mul_map, ← ih, law_map, ← law_congr (g.perm_map e)]; rfl

/-! ## Addresses -/

/-- A gate that writes to the address `A` reads only the address. -/
def KeepsAddress (c : KeyedCircuit (A ⊕ Q)) : Prop := ∀ g ∈ c, g.target.isLeft → g.fst.isLeft ∧ g.snd.isLeft

theorem KeepsAddress.relabel {c : KeyedCircuit (A ⊕ Q)} (h : KeepsAddress c) (f : A → A') :
    KeepsAddress (relabel (Sum.map f id) c) := by
  intro _ mem
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 mem
  simpa using h g hg

/-- The permutations under which the new address is a permutation of the old one, whatever the other wires hold. -/
def permutesAddress (A Q : Type) : Subgroup (Perm (A ⊕ Q → F2)) where
  carrier := {f | ∃ π : Perm (A → F2), ∀ x, (fun a => f x (.inl a)) = π fun a => x (.inl a)}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := fun ⟨π, hπ⟩ ⟨σ, hσ⟩ => ⟨π * σ, fun x => (hπ _).trans (congrArg π (hσ x))⟩
  inv_mem' := fun {f} ⟨π, hπ⟩ => ⟨π.symm, fun x => π.eq_symm_apply.2 <| by
    rw [← hπ]
    exact funext fun a => congrFun (f.apply_symm_apply x) _⟩

theorem KeepsAddress.permutes {c : KeyedCircuit (A ⊕ Q)} (h : KeepsAddress c) :
    ∀ f ∈ (run c).support, f ∈ permutesAddress A Q := by
  refine run_mem_valuesIn (H := (permutesAddress A Q).toSubmonoid) fun g hg k => ?_
  obtain ⟨u, v, t | t⟩ := g
  · obtain ⟨hu, hv⟩ := h _ hg rfl
    obtain ⟨u, rfl⟩ := Sum.isLeft_iff.1 hu
    obtain ⟨v, rfl⟩ := Sum.isLeft_iff.1 hv
    let e : A ↪ A ⊕ Q := .inl
    refine ⟨KeyedGate.perm ⟨u, v, t⟩ k, fun x => funext fun a => ?_⟩
    exact (congrArg (fun f : Perm _ => f x (e a)) (KeyedGate.perm_map e ⟨u, v, t⟩ k)).trans (onWires_apply ..)
  · exact ⟨1, fun x => funext fun a => KeyedGate.perm_apply_of_ne (by simp) ..⟩

end SpnFromLpn
