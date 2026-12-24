import DenseCNF.Definitions
import DenseCNF.Spaces
import Shared.ProofSystems.ParityResolution.Basic
/-!
# Lines as spaces of forms (Section 7)

A linear clause `C` that is false somewhere is false exactly at the points that extend one linear assignment to
`span C`.
-/
noncomputable section
namespace DenseCNF
open ProofSystems

/-- A linear form in the variables `V`, as its vector of coefficients. -/
abbrev Form (V : Type) := V → 𝔽₂

variable {V : Type} [DecidableEq V] {C : LinearClause V} {x y : Point (Form V)} {X : Space (Form V)}

/-- A truth value as a number modulo 2. -/
def bit (b : Bool) : 𝔽₂ := if b then 1 else 0

theorem bit_injective : Function.Injective bit := by decide

@[simp] theorem form_nil : form ([] : List V) = 0 := by ext; simp [form]

@[simp] theorem form_cons (v : V) (vs : List V) : form (v :: vs) = Pi.single v 1 + form vs := by
  ext u; by_cases h : v = u <;> simp [form, h, add_comm]

/-- The truth values that a point gives to the variables. -/
def values (x : Point (Form V)) (v : V) : Bool := x (Pi.single v 1) = 1

theorem bit_values (x : Point (Form V)) (v : V) : bit (values x v) = x (Pi.single v 1) :=
  (by decide : ∀ a : 𝔽₂, bit (decide (a = 1)) = a) _

theorem apply_form (x : Point (Form V)) (vs : List V) : x (form vs) = bit (parity (values x) vs) := by
  induction vs with
  | nil => simp [parity, bit]
  | cons v vs ih =>
    rw [form_cons, map_add, ih, ← bit_values]
    exact (by decide : ∀ a b, bit a + bit b = bit (a ^^ b)) _ _

/-- The linear clause `C` is true at the point `x`. -/
def TrueAt (x : Point (Form V)) (C : LinearClause V) : Prop := C.Holds (values x)

theorem trueAt_iff : TrueAt x C ↔ ∃ e ∈ C, x (form e.1) = bit e.2 := by
  simp only [TrueAt, LinearClause.Holds, apply_form, bit_injective.eq_iff]

theorem span_le_iff : span C ≤ X ↔ ∀ e ∈ C, form e.1 ∈ X :=
  Submodule.span_le.trans ⟨fun h e he => h ⟨e, he, rfl⟩, fun h _ ⟨e, he, hf⟩ => hf ▸ h e he⟩

theorem form_mem_span {e : LinearEquation V} (he : e ∈ C) : form e.1 ∈ span C := span_le_iff.1 le_rfl e he

@[simp] theorem span_nil : span ([] : LinearClause V) = ⊥ := bot_unique (span_le_iff.2 (by simp))

theorem span_toLinear_le_iff {C : Clause V} : span C.toLinear ≤ X ↔ ∀ l ∈ C, Pi.single l.1 1 ∈ X := by
  rw [span_le_iff, Clause.toLinear, List.forall_mem_map]; simp

/-- If `C` is false at `x`, then it is false exactly at the points that agree with `x` on its span. -/
theorem not_trueAt_iff_agree (hx : ¬TrueAt x C) : ¬TrueAt y C ↔ Agree (span C) x y := by
  simp only [trueAt_iff, not_exists, not_and] at hx ⊢
  refine ⟨fun hy => LinearMap.eqOn_span' ?_, fun h e he => h (form_mem_span he) ▸ hx e he⟩
  rintro _ ⟨e, he, rfl⟩
  exact (by decide : ∀ a b c : 𝔽₂, a ≠ c → b ≠ c → a = b) _ _ _ (hx e he) (hy e he)

/-! ## The forms in some of the variables -/

section
open Finset
variable {V : Type} [Finite V] {S S' : Finset V}

/-- The forms that use only the variables in `S`. -/
def formsOn (S : Finset V) : Space (Form V) := Pi.spanSubset 𝔽₂ (S : Set V)

@[simp] theorem mem_formsOn {f : Form V} : f ∈ formsOn S ↔ ∀ v ∉ S, f v = 0 := Pi.mem_spanSubset_iff

theorem dim_formsOn (S : Finset V) : dim (formsOn S) = #S := Pi.dim_spanSubset.trans (Set.ncard_coe_finset S)

theorem formsOn_mono (h : S ⊆ S') : formsOn S ≤ formsOn S' := Submodule.span_mono (Set.image_mono h)

@[simp] theorem formsOn_empty : formsOn (∅ : Finset V) = ⊥ := by ext; simp [funext_iff]

variable [DecidableEq V]

theorem single_mem_formsOn {v : V} (h : v ∈ S) : Pi.single v 1 ∈ formsOn S :=
  mem_formsOn.2 fun _ hu => Pi.single_eq_of_ne (ne_of_mem_of_not_mem h hu).symm _

theorem formsOn_union : formsOn (S ∪ S') = formsOn S ⊔ formsOn S' := by
  simp only [formsOn, Pi.spanSubset, coe_union, Set.image_union, Submodule.span_union]

theorem formsOn_inter : formsOn (S ∩ S') = formsOn S ⊓ formsOn S' :=
  Submodule.ext fun f => by simp only [Submodule.mem_inf, mem_formsOn, mem_inter]; grind

theorem formsOn_singleton (v : V) : formsOn {v} = Submodule.span 𝔽₂ {Pi.single v 1} := by simp [formsOn, Pi.spanSubset]

theorem dimOver_formsOn : dimOver (formsOn S') (formsOn S) = #(S' \ S) := by
  rw [dimOver, ← formsOn_union, dim_formsOn, dim_formsOn, card_sdiff, card_union, inter_comm]
  have := card_le_card (inter_subset_right : S ∩ S' ⊆ S')
  omega

theorem agree_formsOn {x y : Point (Form V)} : Agree (formsOn S) x y ↔ ∀ v ∈ S, values x v = values y v := by
  simp [formsOn, Pi.spanSubset, LinearMap.eqOn_span_iff, Set.EqOn, ← bit_values, bit_injective.eq_iff]

variable (V) in
/-- The spaces spanned by variables. -/
def variableSpaces : Sublattice (Space (Form V)) where
  carrier := Set.range formsOn
  supClosed' := by rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩; exact ⟨_, formsOn_union⟩
  infClosed' := by rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩; exact ⟨_, formsOn_inter⟩

end

/-! ## Lower bounds on size -/

omit [DecidableEq V]

theorem NeedsSize.mono {Φ : List (LinearClause V)} {S S' : ℝ} (h : NeedsSize Φ S) (hS : S' ≤ S) : NeedsSize Φ S' :=
  fun lines refutes => hS.trans (h lines refutes)

/-- A lower bound for Res(⊕) is also one for resolution. -/
theorem NeedsSize.resolution {Φ : CNF V} {S : ℝ} (h : NeedsSize Φ.toLinear S) : NeedsResolutionSize Φ S := by
  intro lines refutes
  obtain ⟨linear, refutes', same_size⟩ := refutes.toLinear
  exact same_size ▸ h linear refutes'

end DenseCNF
