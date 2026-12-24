import RandomizedEncodings.Garbling.Local

/-! # Formulas have local encodings

This is the theorem of Applebaum, Ishai and Kushilevitz that the paper cites. We prove it gate by gate, from one move:
to encode `op a b + β`, reveal `a` and `b` under fresh masks, and send the correction that the decoder needs after it
has applied `op` to the masked values. The decoder has constant depth per gate. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

variable {ℓ : ℕ} {σ : Type} {t t' : ℕ} {a b : Str ℓ → (σ → F2) → F2}

/-- For every wire `β`, also after more coins have been drawn, `a + β` has a local encoding of size `8 ^ t`. -/
def Maskable (t : ℕ) (a : Str ℓ → (σ → F2) → F2) : Prop :=
  ∀ (σ' : Type) (π : (σ' → F2) → σ → F2) (β : (σ' → F2) → F2), IsWiring π → IsWire β →
    HasLocalEncoding (fun z x (_ : Unit) => a z (π x) + β x) (8 ^ t) (2 * t)

/-- The same for the label `α a + β`, for all wires `α` and `β`. -/
def Labelable (t : ℕ) (a : Str ℓ → (σ → F2) → F2) : Prop :=
  ∀ (σ' : Type) (π : (σ' → F2) → σ → F2) (α : (σ' → F2) → F2), IsWiring π → IsWire α →
    Maskable t fun z x => α x * a z (π x)

theorem isWiring_id : IsWiring fun x : σ → F2 => x := fun i => .coord i

namespace Maskable

theorem mono (h : Maskable t a) (ht : t ≤ t') : Maskable t' a := fun σ' π β hπ hβ =>
  (h σ' π β hπ hβ).mono (Nat.pow_le_pow_right (by omega) ht) (by omega)

theorem congr (h : Maskable t a) (e : ∀ z x, b z x = a z x) : Maskable t b :=
  (funext fun z => funext (e z) : b = a) ▸ h

/-- The basic move. -/
theorem gate (op : F2 → F2 → F2) (ha : Maskable t a) (hb : Maskable t b)
    (correction : ∀ (σ' : Type) (π : (σ' → F2) → σ → F2) (μ ν : (σ' → F2) → F2), IsWiring π → IsWire μ → IsWire ν →
      Maskable t fun z x => op (a z (π x) + μ x) (b z (π x) + ν x) + op (a z (π x)) (b z (π x))) :
    Maskable (t + 1) fun z x => op (a z x) (b z x) := by
  intro σ' π β hπ hβ
  let masked (p : Str ℓ × (σ' → F2)) (r : Bool → F2) (i : Bool) := (bif i then a else b) p.1 (π p.2) + r i
  let simulate (value : Unit → F2) (m : Bool → F2) (j : Option Bool) := j.elim (op (m true) (m false) + value ()) m
  let value z x (_ : Unit) := op (a z (π x)) (b z (π x)) + β x
  let g z (x : σ' ⊕ Bool → F2) := simulate (value z (old x)) (masked (z, old x) fun c => x (.inr c))
  let decode (w : Option Bool → F2) (_ : Unit) := op (w (some true)) (w (some false)) + w none
  have perfect : Randomizes value g decode :=
    .of_masked masked simulate (fun _ _ _ e => funext fun i => add_left_cancel (congrFun e i)) (fun _ _ => rfl)
      fun _ _ => funext fun _ => add_add_cancel_left _ _
  have shallow : HasMapDepth decode 2 := fun _ =>
    (HasDepth.gate op (.coord (d := 0) (some true)) (.coord (some false))).add (.coord none)
  have hπ' : IsWiring fun x : σ' ⊕ Bool → F2 => π (old x) := hπ.comp isWiring_old
  have parts : ∀ j, HasLocalEncoding (fun z x (_ : Unit) => g z x j) (8 ^ t) (2 * t)
    | some true => ha _ _ _ hπ' (isWire_coin true)
    | some false => hb _ _ _ hπ' (isWire_coin false)
    | none => (correction _ _ _ _ hπ' (isWire_coin true) (isWire_coin false) _ _ _ isWiring_id
        (hβ.comp isWiring_old)).congr fun _ _ _ => (add_assoc _ _ _).symm
  have : 1 ≤ 8 ^ t := Nat.one_le_pow _ _ (by omega)
  exact (HasLocalEncoding.of_randomizes perfect (by simp) shallow.hasCircuit (.each parts)).mono
    (by simp; omega) (by omega)

theorem add (ha : Maskable t a) (hb : Maskable t b) : Maskable (t + 1) fun z x => a z x + b z x :=
  gate (· + ·) ha hb fun _ _ μ ν _ hμ hν =>
    have masks : Maskable 0 fun (_ : Str ℓ) x => μ x + ν x := fun _ _ _ hπ hβ =>
      .of_simple (.sum (hμ.comp hπ) (hν.comp hπ) hβ)
    (masks.mono t.zero_le).congr fun _ _ => (by decide : ∀ a b μ ν : F2, a + μ + (b + ν) + (a + b) = μ + ν) _ _ _ _

end Maskable

namespace Labelable

theorem mono (h : Labelable t a) (ht : t ≤ t') : Labelable t' a := fun σ' π α hπ hα => (h σ' π α hπ hα).mono ht

theorem congr (h : Labelable t a) (e : ∀ z x, b z x = a z x) : Labelable t b :=
  (funext fun z => funext (e z) : b = a) ▸ h

theorem maskable (h : Labelable t a) : Maskable t a :=
  (h σ _ _ isWiring_id (.const 1)).congr fun _ _ => (one_mul _).symm

theorem input (i : Fin ℓ) : Labelable 0 fun (z : Str ℓ) (_ : σ → F2) => F2.ofBool (z i) :=
  fun _ _ _ _ hα _ _ _ hπ hβ => .of_simple (.label i (hα.comp hπ) hβ)

/-- This is where the degree 3 comes from. -/
theorem two_wires {v w : (σ → F2) → F2} (hv : IsWire v) (hw : IsWire w) :
    Labelable t fun (_ : Str ℓ) x => v x * w x :=
  mono (t := 0) (fun _ _ _ hπ hα _ _ _ hπ' hβ =>
    .of_simple (.product (hα.comp hπ') ((hv.comp hπ).comp hπ') ((hw.comp hπ).comp hπ') hβ)) t.zero_le

theorem wire {w : (σ → F2) → F2} (hw : IsWire w) : Labelable t fun (_ : Str ℓ) x => w x :=
  (two_wires hw (.const 1)).congr fun _ _ => (mul_one _).symm

/-- The correction for a product consists of labels of the two factors. -/
theorem maskable_mul (ha : Labelable t a) (hb : Labelable t b) : Maskable (t + 3) fun z x => a z x * b z x :=
  Maskable.gate (t := t + 2) (· * ·) (ha.maskable.mono (by omega)) (hb.maskable.mono (by omega))
    fun σ' π μ ν hπ hμ hν =>
      (((ha σ' π ν hπ hν).add (hb σ' π μ hπ hμ)).add (two_wires hμ hν).maskable).congr fun _ _ =>
        (by decide : ∀ a b μ ν : F2, (a + μ) * (b + ν) + a * b = ν * a + μ * b + μ * ν) _ _ _ _

theorem add (ha : Labelable t a) (hb : Labelable t b) : Labelable (t + 1) fun z x => a z x + b z x :=
  fun σ' π α hπ hα => ((ha σ' π α hπ hα).add (hb σ' π α hπ hα)).congr fun _ _ => mul_add _ _ _

theorem comp (h : Labelable t a) {σ' : Type} {π : (σ' → F2) → σ → F2} (hπ : IsWiring π) :
    Labelable t fun z x => a z (π x) := fun σ'' π' α hπ' hα => h σ'' (fun x => π (π' x)) α (hπ.comp hπ') hα

theorem wire_mul {w : (σ → F2) → F2} (hw : IsWire w) (ha : Labelable t a) : Labelable (t + 3) fun z x => w x * a z x :=
  fun _ _ _ hπ hα => ((two_wires hα (hw.comp hπ)).maskable_mul (ha.comp hπ)).congr fun _ _ => (mul_assoc _ _ _).symm

theorem mul (ha : Labelable t a) (hb : Labelable t b) : Labelable (t + 6) fun z x => a z x * b z x :=
  fun _ _ _ hπ hα => (((ha.comp hπ).wire_mul hα).maskable_mul ((hb.comp hπ).mono (Nat.le_add_right t 3))).congr
    fun _ _ => (mul_assoc _ _ _).symm

/-- Every gate has the form `(c₃ a + c₂) b + (c₁ a + c₀)`. -/
theorem gate (op : F2 → F2 → F2) (ha : Labelable t a) (hb : Labelable t b) :
    Labelable (t + 11) fun z x => op (a z x) (b z x) := by
  have affine (c c' : F2) : Labelable (t + 4) fun z x => c * a z x + c' :=
    (ha.wire_mul (.const c)).add (wire (.const c'))
  refine (((affine (op 0 0 + op 0 1 + (op 1 0 + op 1 1)) (op 0 0 + op 0 1)).mul (hb.mono (by omega))).add
    ((affine (op 0 0 + op 1 0) (op 0 0)).mono (by omega))).congr fun z x => ?_
  rw [F2.apply_eq (op (a z x)) (b z x), F2.apply_eq (op · 0) (a z x), F2.apply_eq (op · 1) (a z x)]
  ring

/-- The labels of a formula of depth `d` have local encodings of size `2 ^ O(d)`. -/
theorem of_hasDepth {X : Type} {S : Set (X → F2)} {d : ℕ} {f : X → F2} (h : HasDepth S d f)
    (read : Str ℓ → (σ → F2) → X) (hS : ∀ w ∈ S, Labelable 0 fun z x => w (read z x)) :
    Labelable (11 * d) fun z x => f (read z x) := by
  induction h with
  | input hf => exact (hS _ hf).mono (Nat.zero_le _)
  | const c => exact wire (.const c)
  | gate op _ _ hf hg => exact hf.gate op hg

end Labelable

/-- In particular, so has a formula in the coins. -/
theorem HasDepth.hasLocalEncoding {d : ℕ} {f : (σ → F2) → F2}
    (h : HasDepth (Set.range fun i (x : σ → F2) => x i) d f) :
    HasLocalEncoding (fun (_ : Str ℓ) x (_ : Unit) => f x) (8 ^ (11 * d)) (2 * (11 * d)) :=
  ((Labelable.of_hasDepth h (fun (_ : Str ℓ) x => x) fun _ hw => .wire (.input hw)).maskable σ _ _ isWiring_id
    (.const 0)).congr fun _ _ _ => (add_zero _).symm

end RandomizedEncodings
