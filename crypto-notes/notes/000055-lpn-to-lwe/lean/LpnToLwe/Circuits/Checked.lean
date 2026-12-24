import LpnToLwe.Basic.Affine

/-!
# Checked circuits

Definition 8.3. A *wire* is a condition on the input `y`, and has the value 1 or 0 in the ring `R = ℤ_Q`. The values of
the *forms* in some wires make up a module `V` of functions of `y`, and this module is all that later gates need to
know of the earlier ones.

A circuit may also depend on public bits, such as ciphertexts. We count these as part of the input, and allow the
coefficients of a form to be affine in them. That makes the garbled matrix an affine function of the public bits.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {R Y K K' ι : Type} [CommRing R]

open Classical in
/-- The indicator `[p]` of a condition. -/
def ind (p : Prop) : R := if p then 1 else 0

@[inherit_doc] scoped notation "𝟙[" p "]" => ind p

theorem ind_eq (p : Prop) [Decidable p] : (𝟙[p] : R) = if p then 1 else 0 := by unfold ind; congr
@[simp] theorem ind_true : (𝟙[True] : R) = 1 := by simp [ind]
@[simp] theorem ind_false : (𝟙[False] : R) = 0 := by simp [ind]
theorem ind_and (p q : Prop) : (𝟙[p ∧ q] : R) = 𝟙[p] * 𝟙[q] := by by_cases h : p <;> simp [h]

/-- A gate has a wire `w` and checks `uᵢ - w` for `i < checks`. A check is 0 or 1, and *fails* when it is 1. -/
structure Gate (Y : Type) where
  wire : Y → Prop
  checks : ℕ
  fails : Y → Finset ℕ

namespace Gate

/-- Each `uᵢ`, which is the wire plus its `i`-th check, is a form in `V`. -/
def IsChecked (g : Gate Y) (V : Submodule R (Y → R)) : Prop :=
  ∀ i < g.checks, (fun y => 𝟙[g.wire y] + 𝟙[i ∈ g.fails y]) ∈ V

/-- The gate has at least `h` checks and order `j`, so an `(h, j)`-shared instance fits it. -/
def Fits (g : Gate Y) (h j : ℕ) : Prop := h ≤ g.checks ∧ ∀ y, #(g.fails y) ≤ j

/-- The gate or one of its checks is not zero at `y`. -/
def Active (g : Gate Y) (y : Y) : Prop := g.wire y ∨ (g.fails y).Nonempty

theorem Fits.mono {g : Gate Y} {h h' j j' : ℕ} (H : g.Fits h j) (hh : h' ≤ h) (hj : j ≤ j') : g.Fits h' j' :=
  ⟨hh.trans H.1, fun y => (H.2 y).trans hj⟩

end Gate

variable (R) in
/-- The values of the forms in the wires `W`. -/
def forms (W : Set (Y → Prop)) : Submodule R (Y → R) := .span R ((fun w y => 𝟙[w y]) '' W)

theorem mem_forms {W : Set (Y → Prop)} {w : Y → Prop} (h : w ∈ W) : (fun y => 𝟙[w y]) ∈ forms R W :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem forms_le {W : Set (Y → Prop)} {V : Submodule R (Y → R)} : forms R W ≤ V ↔ ∀ w ∈ W, (fun y => 𝟙[w y]) ∈ V :=
  Submodule.span_le.trans Set.image_subset_iff

/-- The forms in `V` and in the wires of the gates `gs`. -/
def extend (V : Submodule R (Y → R)) (gs : List (Gate Y)) : Submodule R (Y → R) :=
  V ⊔ forms R {w | ∃ g ∈ gs, g.wire = w}

open Pointwise in
/-- The forms whose coefficients are affine in the public bits. -/
def withPublic (pub : Set (Y → F2)) (V : Submodule R (Y → R)) : Submodule R (Y → R) :=
  .span R ((affineIn pub R : Set (Y → R)) * V)

/-- A checked circuit on top of the forms `V`: the checks of each gate are forms in the wires before it. -/
def IsCircuit (pub : Set (Y → F2)) : Submodule R (Y → R) → List (Gate Y) → Prop
  | _, [] => True
  | V, g :: gs => g.IsChecked (withPublic pub V) ∧ IsCircuit pub (extend V [g]) gs

variable {pub pub' : Set (Y → F2)} {V V' V'' : Submodule R (Y → R)} {gs gs' : List (Gate Y)}

theorem extend_le : extend V gs ≤ V' ↔ V ≤ V' ∧ ∀ g ∈ gs, (fun y => 𝟙[g.wire y]) ∈ V' := by
  simp [extend, forms_le]

theorem le_extend : V ≤ extend V gs := le_sup_left

theorem wire_mem_extend {g : Gate Y} (h : g ∈ gs) : (fun y => 𝟙[g.wire y]) ∈ extend V gs :=
  (extend_le.1 le_rfl).2 g h

theorem extend_mono (h : V ≤ V') : extend V gs ≤ extend V' gs := sup_le_sup_right h _

@[simp] theorem extend_nil : extend V [] = V := eq_of_forall_ge_iff fun _ => by simp [extend_le]

theorem extend_append : extend V (gs ++ gs') = extend (extend V gs) gs' :=
  eq_of_forall_ge_iff fun _ => by simp only [extend_le, List.forall_mem_append, and_assoc]

theorem mul_mem_withPublic {a v : Y → R} (ha : a ∈ affineIn pub R) (hv : v ∈ V) : a * v ∈ withPublic pub V :=
  Submodule.subset_span (Set.mul_mem_mul ha hv)

theorem le_withPublic : V ≤ withPublic pub V := fun v hv =>
  Submodule.subset_span ⟨1, affineIn.const 1, v, hv, one_mul v⟩

theorem withPublic_mono (hp : pub ⊆ pub') (h : V ≤ V') : withPublic pub V ≤ withPublic pub' V' :=
  Submodule.span_mono (Set.mul_subset_mul (fun _ ha => affineIn.mono ha hp) h)

@[simp] theorem withPublic_empty : withPublic ∅ V = V := by
  refine le_antisymm (Submodule.span_le.2 ?_) le_withPublic
  rintro _ ⟨a, ha, v, hv, rfl⟩
  exact affineIn.induction (P := fun a => a * v ∈ V) ha (fun c => V.smul_mem c hv) (fun _ h => h.elim)
    fun a b ha hb => add_mul a b v ▸ add_mem ha hb

theorem IsCircuit.mono (h : IsCircuit pub V gs) (hp : pub ⊆ pub') (hV : V ≤ V') : IsCircuit pub' V' gs := by
  induction gs generalizing V V' with
  | nil => trivial
  | cons g gs ih => exact ⟨fun i hi => withPublic_mono hp hV (h.1 i hi), ih h.2 (extend_mono hV)⟩

theorem isCircuit_append : IsCircuit pub V (gs ++ gs') ↔ IsCircuit pub V gs ∧ IsCircuit pub (extend V gs) gs' := by
  induction gs generalizing V with
  | nil => simp [IsCircuit]
  | cons g gs ih => simp only [List.cons_append, IsCircuit, ih, ← extend_append, List.nil_append, and_assoc]

/-- Gates that do not use each other. -/
theorem isCircuit_of_isChecked (h : ∀ g ∈ gs, g.IsChecked (withPublic pub V)) : IsCircuit pub V gs := by
  induction gs with
  | nil => trivial
  | cons g gs ih => exact ⟨h g (by simp), (ih fun g hg => h g (by simp [hg])).mono subset_rfl le_extend⟩

/-! ## Balance -/

/-- The non-empty sets of failing checks at `y`, with their multiplicities. -/
def failures (gs : List (Gate Y)) (y : Y) : Multiset (Finset ℕ) :=
  Multiset.filter Finset.Nonempty (gs.map (·.fails y))

@[simp] theorem failures_nil (y : Y) : failures [] y = 0 := rfl

@[simp] theorem failures_append (y : Y) : failures (gs ++ gs') y = failures gs y + failures gs' y := by
  simp [failures]

/-- **Definition 10.1.** Each non-empty set of checks fails at the same number of gates for all inputs. -/
def Balanced (gs : List (Gate Y)) : Prop := ∀ y y', failures gs y = failures gs y'

theorem Balanced.append (h : Balanced gs) (h' : Balanced gs') : Balanced (gs ++ gs') := fun y y' => by
  rw [failures_append, failures_append, h y y', h' y y']

/-! ## Known functions -/

/-- **Definition 12.2.** A function of the input is *known* if the indicator of each of its values is a form. -/
def Known (V : Submodule R (Y → R)) (f : Y → K) : Prop := ∀ k, (fun y => 𝟙[f y = k]) ∈ V

theorem Known.mono {f : Y → K} (h : Known V f) (le : V ≤ V') : Known V' f := fun k => le (h k)

theorem Known.mem [Finite Y] {f : Y → K} (h : Known V f) (u : K → R) : (fun y => u (f y)) ∈ V := by
  classical
  have := Fintype.ofFinite Y
  convert V.sum_mem (t := univ.image f) fun k _ => V.smul_mem (u k) (h k) with y
  simp [ind_eq]

/-- A function of a known function is known. -/
theorem Known.comp [Finite Y] {f : Y → K} (h : Known V f) (u : K → K') : Known V fun y => u (f y) :=
  fun k => h.mem fun a => 𝟙[u a = k]

end LpnToLwe
