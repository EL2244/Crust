import PlainMinRank.Garbling.Parts

/-!
# The circuit that is garbled

The hinting circuit gets one more gate for each bit of each label. That gate carries the bit if the label is active, and zero if
it is not.
-/

noncomputable section
namespace PlainMinRank.Garbling
open Complexity Cryptography

/-- The wires: the constant `1`, which is `none`, the inputs, and the gates. An affine form is a function on the wires. -/
abbrev Wire (M G : ℕ) : Type := Option (Fin M ⊕ Fin G)

/-- The forms of a circuit: the two arguments of each gate, the hidden output, and the bits of each selected label. -/
abbrev Wiring (M G k : ℕ) : Type :=
  (Fin G → Wire M G → F2) × (Fin G → Wire M G → F2) × (Wire M G → F2) × (Fin M × F2 → Fin k → Wire M G → F2)

/-- A circuit together with the values of its wires, on an input for which the hidden output is `τ`. -/
structure Evaluated (M G k : ℕ) (τ : F2) where
  (left right : Fin G → Wire M G → F2)
  hidden : Wire M G → F2
  select : Fin M × F2 → Fin k → Wire M G → F2
  value : Wire M G → F2
  level : Fin G → ℕ
  one : value none = 1
  earlier : ∀ v w, level v ≤ level w → left v (some (.inr w)) = 0 ∧ right v (some (.inr w)) = 0
  product : ∀ v, value (some (.inr v)) = (left v ⬝ᵥ value) * (right v ⬝ᵥ value)
  hides : hidden ⬝ᵥ value = τ
  inactive : ∀ p e, p.2 ≠ value (some (.inl p.1)) → select p e ⬝ᵥ value = 0

variable {M G g k : ℕ} {τ : F2}

namespace Evaluated
variable (C : Evaluated M G k τ)

def input (i : Fin M) : F2 := C.value (some (.inl i))

def wiring : Wiring M G k := (C.left, C.right, C.hidden, C.select)

/-- The table of labels, with the inactive ones taken from `fresh`. -/
def labels (fresh : Fin M × F2 → Str k) (p : Fin M × F2) : Str k :=
  if p.2 = C.input p.1 then fun e => C.select p e ⬝ᵥ C.value else fresh p

def view : Law (Wiring M G k × (Fin M × F2 → Str k)) := law fun fresh => (C.wiring, C.labels fresh)

end Evaluated

section Extension
variable {n : ℕ} (e : Fin G ≃ Fin g ⊕ (Fin M × F2) × Fin k ⊕ Fin n)

/-- A form in the inputs and the first `v` gates of the hinting circuit, as a form on all wires. -/
def extend {v : ℕ} (φ : Form M v) : Wire M G → F2
  | none => φ.1
  | some (.inl i) => φ.2.1 i
  | some (.inr w) => (e w).elim (fun w : Fin g => if h : w.1 < v then φ.2.2 ⟨w, h⟩ else 0) 0

theorem extend_add {v : ℕ} (φ φ' : Form M v) : extend e (φ + φ') = extend e φ + extend e φ' := by
  funext w
  rcases w with _ | i | w <;> try rfl
  simp only [extend, Pi.add_apply]
  rcases e w with w | _
  · by_cases h : w.1 < v <;> simp [h]
  · simp

theorem extend_dotProduct {v : ℕ} (le : v ≤ g) (φ : Form M v) (u : Str M) (x : Str g) (y) :
    extend e φ ⬝ᵥ (fun w : Wire M G => w.elim 1 (Sum.elim u fun w => Sum.elim x y (e w))) =
      φ.eval u fun w => x (w.castLE le) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [dotProduct, Fintype.sum_option, Fintype.sum_sum_type, extend, Form.eval, Option.elim, Sum.elim_inl, Sum.elim_inr]
  rw [Equiv.sum_comp e fun w => w.elim (fun w : Fin (v + d) => if h : w.1 < v then φ.2.2 ⟨w, h⟩ else 0) 0 * Sum.elim x y w]
  simp [Fintype.sum_sum_type, Fin.sum_univ_add, add_assoc]
  rfl

/-- The form whose value is 1 exactly if input `p.1` has the value `p.2`. -/
def literal (p : Fin M × F2) : Wire M G → F2 := Pi.single none (p.2 + 1) + Pi.single (some (.inl p.1)) 1

theorem literal_dotProduct (p : Fin M × F2) {x : Wire M G → F2} (one : x none = 1) :
    literal p ⬝ᵥ x = if p.2 = x (some (.inl p.1)) then 1 else 0 := by
  rw [literal, add_dotProduct, single_dotProduct, single_dotProduct, one, F2.ite_eq]
  ring

/-- The forms of the extended circuit. -/
def extendWiring (gate : ∀ v : Fin g, Form M v × Form M v) (hidden : Form M g) (label : Fin M → Fin k → Form M g) :
    Wiring M G k :=
  (fun w => Sum.elim (fun v => extend e (gate v).1) (Sum.elim (fun c => literal c.1) 0) (e w),
    fun w => Sum.elim (fun v => extend e (gate v).2) (Sum.elim (fun c => extend e (label c.1.1 c.2)) 0) (e w),
    extend e hidden, fun p j => Pi.single (some (.inr (e.symm (.inr (.inl (p, j)))))) 1)

theorem exists_evaluated (C : XorAndCircuit M g k) (u : Str M) (hides : C.hidden.eval u (C.value u) = τ) :
    ∃ D : Evaluated M G k τ, D.view = (C.view u).map fun x => (extendWiring e x.1.1 x.1.2.1 x.1.2.2, fun p => x.2 p.1 p.2) := by
  let selected (c : (Fin M × F2) × Fin k) : F2 := if c.1.2 = u c.1.1 then (C.label c.1.1 c.2).eval u (C.value u) else 0
  let value (w : Wire M G) : F2 := w.elim 1 (Sum.elim u fun w => Sum.elim (C.value u) (Sum.elim selected 0) (e w))
  have form {v} (le : v ≤ g) (φ : Form M v) : extend e φ ⬝ᵥ value = _ := extend_dotProduct e le φ u _ _
  let W := extendWiring e C.gate C.hidden C.label
  have select (p j) : W.2.2.2 p j ⬝ᵥ value = selected (p, j) := by simp [W, extendWiring, value]
  refine ⟨⟨W.1, W.2.1, W.2.2.1, W.2.2.2, value, fun w => (e w).elim Fin.val fun _ => g, rfl, fun v w => ?_, fun v => ?_,
    (form le_rfl _).trans hides, fun p j ne => (select p j).trans (ite_eq_right ne)⟩, ?_⟩
  · simp only [W, extendWiring]
    rcases e v with v | c | _ <;> rcases hw : e w with w | _ <;> simp +contextual [extend, literal, hw, Nat.not_lt.2]
  · change Sum.elim _ _ (e v) = _
    simp only [W, extendWiring]
    rcases e v with v | c | _
    · rw [Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, form v.2.le, form v.2.le, XorAndCircuit.value]
      rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, form le_rfl, literal_dotProduct c.1 (x := value) rfl, ite_mul, one_mul, zero_mul]
      rfl
    · simp
  · have other : law (AddMonoidHom.mk' (fun (fresh : Fin M × F2 → Str k) i => fresh (i, u i + 1)) fun _ _ => rfl) = unif _ :=
      law_of_surjective _ fun L => ⟨fun p => L p.1, rfl⟩
    simp only [XorAndCircuit.view, XorAndCircuit.withLabels, law_map]
    conv_rhs => rw [← law_comp other]
    refine law_congr fun fresh => ?_
    refine Prod.ext (by rfl) (funext fun p => funext fun j => ?_)
    change (if p.2 = u p.1 then fun j => W.2.2.2 p j ⬝ᵥ value else fresh p) j =
      if p.2 = u p.1 then (C.label p.1 j).eval u (C.value u) else fresh (p.1, u p.1 + 1) j
    split_ifs with active
    · exact (select p j).trans (ite_eq_left active)
    · rw [F2.add_one_eq_of_ne active]

end Extension

/-- A hinting circuit, in the form that is garbled. -/
theorem exists_wirings {𝒟 : Tests} {ε : ℝ} (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G) :
    ∃ P : ∀ τ, Law (Evaluated M G k τ), 𝒟.Near ε ((P 0).bind Evaluated.view) ((P 1).bind Evaluated.view) := by
  obtain ⟨P, hides, near⟩ := hint
  let e : Fin G ≃ Fin g ⊕ (Fin M × F2) × Fin k ⊕ Fin (G - (g + 2 * M * k)) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm M 2]; omega)
  have (τ : F2) : ∃ Q : Law (Evaluated M G k τ), ((P τ).bind fun x => x.2.view x.1).map
      (fun x => (extendWiring e x.1.1 x.1.2.1 x.1.2.2, fun p => x.2 p.1 p.2)) = Q.bind Evaluated.view := by
    classical
    choose D view using fun x hx => exists_evaluated e x.2 x.1 (hides τ x hx)
    obtain ⟨x₀, h₀⟩ := (P τ).support_nonempty
    refine ⟨(P τ).map fun x => if h : x ∈ (P τ).support then D x h else D x₀ h₀, ?_⟩
    rw [Law.bind_map, Law.map_bind]
    exact (P τ).bind_congr_support fun x hx => by rw [dite_eq_left hx, view]
  choose Q eq using this
  have (v : ℕ) : Affine fun φ : Form M v => extend e φ := (AffineIn.refl _).additive _ (extend_add e)
  exact ⟨Q, (near.map _ (by unfold extendWiring; affine)).congr (eq 0) (eq 1)⟩

end PlainMinRank.Garbling
