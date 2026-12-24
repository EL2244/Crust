import LogDepthKeys.Puzzle.Statement
import LogDepthKeys.Circuits.Bridge

/-!
# A chain is made in parallel and solved in series (Section 2.3)

The maker knows all the strings, so her depth does not grow with the number of links. The solver uses each output to
unmask the next string.
-/

noncomputable section

namespace LogDepthKeys.Chain

open Complexity

variable {ℓ m u : ℕ} {C : Chain m}

theorem secret_link (C : Chain ℓ) (d : Str ℓ → Str m) (old : Str C.length) (x : Str ℓ) :
    (link ℓ C d).secret (Fin.append old x) = d x := by
  simp only [secret, Function.comp_def, Fin.append_right]

theorem publish_link (C : Chain ℓ) (d : Str ℓ → Str m) (old : Str C.length) (x : Str ℓ) :
    (link ℓ C d).publish (Fin.append old x) = Fin.append (C.publish old) (x + C.secret old) := by
  simp only [publish, Function.comp_def, Fin.append_left, Fin.append_right]

theorem publish_castAdd (C : Chain ℓ) (d : Str ℓ → Str m) (x : Str (C.length + ℓ)) (i : Fin C.length) :
    (link ℓ C d).publish x (i.castAdd ℓ) = C.publish (x ∘ Fin.castAdd ℓ) i := Fin.append_left ..

theorem publish_natAdd (C : Chain ℓ) (d : Str ℓ → Str m) (x : Str (C.length + ℓ)) (j : Fin ℓ) :
    (link ℓ C d).publish x (j.natAdd C.length) = x (j.natAdd C.length) + C.secret (x ∘ Fin.castAdd ℓ) j :=
  Fin.append_right ..

theorem publish_injective (C : Chain m) : Function.Injective C.publish := by
  induction C with
  | first => exact Function.injective_id
  | link ℓ C d ih =>
    intro x x' h
    have earlier : x ∘ Fin.castAdd ℓ = x' ∘ Fin.castAdd ℓ :=
      ih (funext fun i => by rw [← publish_castAdd C d, h, publish_castAdd])
    refine funext (Fin.addCases (congrFun earlier) fun j => ?_)
    have last := congrFun h (j.natAdd C.length)
    rwa [publish_natAdd, publish_natAdd, earlier, add_left_inj] at last

/-- All the decoders have depth `u`. -/
def Shallow (u : ℕ) {m : ℕ} : Chain m → Prop
  | first _ d => ∀ j, HasDepth (coords _) u (d · j)
  | link _ before d => before.Shallow u ∧ ∀ j, HasDepth (coords _) u (d · j)

theorem Shallow.hasDepth_secret (h : C.Shallow u) (j : Fin m) : HasDepth (coords _) u (C.secret · j) := by
  cases C with
  | first => exact h j
  | link ℓ C d => exact (h.2 j).comap _ (Set.forall_mem_range.2 fun i => ⟨i.natAdd C.length, rfl⟩)

/-- The maker evaluates the links side by side. -/
theorem Shallow.hasDepth_publish (h : C.Shallow u) : ∀ i, HasDepth (coords _) (u + 1) (C.publish · i) := by
  induction C with
  | first => exact .coord
  | link ℓ C d ih =>
    have earlier {k g} (h : HasDepth (coords _) k g) :
        HasDepth (coords (Fin (C.length + ℓ))) k fun x => g (x ∘ Fin.castAdd ℓ) :=
      h.comap _ (Set.forall_mem_range.2 fun i => ⟨i.castAdd ℓ, rfl⟩)
    exact Fin.addCases (fun i => (earlier (ih h.1 i)).congr (publish_castAdd C d · i))
      fun j => ((HasDepth.coord _).add (earlier (h.1.hasDepth_secret j))).congr (publish_natAdd C d · j)

/-- The solver takes one layer of decoders for each link. -/
theorem Shallow.computes_secret (h : C.Shallow u) :
    Computes (formula (1 + u)) (bitsOf C.publish) (C.length + m) C.links (bitsOf C.secret) := by
  induction C with
  | first => exact (Computes.layer (kind := formula _) fun j => (h j).mono (by omega)).mono (by simp) le_rfl
  | link ℓ C d ih =>
    have masks := ((ih h.1).comap_bits fun x : Str (C.length + ℓ) => x ∘ Fin.castAdd ℓ).mono_inputs
      (S' := bitsOf (link ℓ C d).publish)
      (Set.range_subset_iff.2 fun i => ⟨i.castAdd ℓ, funext (publish_castAdd C d · i)⟩)
    refine (masks.trans (Computes.layer fun j => (h.2 j).apply fun i => ?_)).mono (by simp) le_rfl
    refine ((HasDepth.input (.inl (mem_bitsOf _ (i.natAdd C.length)))).add (.input (.inr (mem_bitsOf _ i)))).congr ?_
    intro x
    rw [publish_natAdd, add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.comp_apply]

theorem Shallow.exists_solver (h : C.Shallow u) (j : Fin m) :
    ∃ E, HasCircuit E (C.length + (C.length + m) * 2 ^ (1 + u)) (C.links * (1 + u) : ℕ) ∧
      ∀ x, E (C.publish x) = C.secret x j := by
  simpa only [Fintype.card_fin] using (h.computes_secret.circ fun _ _ => id).exists_hasCircuit (mem_bitsOf _ j)

end LogDepthKeys.Chain
