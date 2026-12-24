import FiveNGates.Definitions
import FiveNGates.Drawing.Basic

/-!
# The values on the wires

Two facts about evaluation carry the whole paper. What happens outside a region depends on the region only through the
wires that leave it. And the effects of two changes of the input add up, unless an AND gate multiplies one by the other.
-/

noncomputable section

namespace FiveNGates

/-- Eight of the sixteen functions of two bits are affine. The others are AND, up to negations. -/
def IsAffine (op : F2 → F2 → F2) : Prop := op 0 0 + op 0 1 + op 1 0 + op 1 1 = 0

instance (op : F2 → F2 → F2) : Decidable (IsAffine op) := inferInstanceAs (Decidable (_ = _))

/-- Every function of two bits is a polynomial. -/
theorem op_eq_polynomial (op : F2 → F2 → F2) (a b : F2) : op a b =
    op 0 0 + (op 0 0 + op 1 0) * a + (op 0 0 + op 0 1) * b + (op 0 0 + op 0 1 + op 1 0 + op 1 1) * (a * b) := by
  decide +kernel +revert

/-- A gate respects the sum of three evaluations, unless it multiplies the first change by the second. -/
theorem op_superpose {op : F2 → F2 → F2} {a a₁ a₂ b b₁ b₂ : F2}
    (h : ¬IsAffine op → (a₁ = a ∨ b₂ = b) ∧ (b₁ = b ∨ a₂ = a)) :
    op (a + a₁ + a₂) (b + b₁ + b₂) = op a b + op a₁ b₁ + op a₂ b₂ := by
  rw [op_eq_polynomial op (_ + _), op_eq_polynomial op a, op_eq_polynomial op a₁, op_eq_polynomial op a₂]
  unfold IsAffine at h
  generalize op 0 0 + op 0 1 + op 1 0 + op 1 1 = c₃ at h ⊢
  generalize op 0 0 + op 0 1 = c₂, op 0 0 + op 1 0 = c₁
  generalize op 0 0 = c₀
  decide +kernel +revert

variable {n : ℕ}

/-- A circuit on a drawing gives each gate a function of two bits. -/
structure Circuit (D : Drawing n) where
  op : D.Gate → F2 → F2 → F2

namespace Circuit

variable {D : Drawing n} (C : Circuit D)

/-- The bit on a wire, for the input `t`. -/
def val (t : BitString n) : D.Wire → F2
  | .input x => t x
  | .gate g => C.op g (val t (D.arg g false)) (val t (D.arg g true))
  | .branch k _ => val t (D.stem k)
termination_by w => D.time w
decreasing_by all_goals exact Drawing.time_lt (by simp)

@[simp] theorem val_input (t : BitString n) (x : Fin n) : C.val t (.input x) = t x := by rw [val]

theorem val_gate (t : BitString n) (g : D.Gate) :
    C.val t (.gate g) = C.op g (C.val t (D.arg g false)) (C.val t (D.arg g true)) := by rw [val]

theorem val_branch (t : BitString n) (k : D.Fork) (b : Bool) : C.val t (.branch k b) = C.val t (D.stem k) := by rw [val]

/-- The value of `f` can be read off the output wire. -/
def Computes (f : BitString n → F2) : Prop := ∃ read : F2 → F2, ∀ t, f t = read (C.val t D.output)

/-- A wire that ends outside a region is determined by the inputs outside it and by what the region has sent so far. -/
theorem val_eq_outside {R : Set D.Vertex} {t t' : BitString n} (inputs : ∀ x, .input x ∉ R → t' x = t x) {w : D.Wire}
    (outside : D.head w ∉ R) (sent : ∀ e, D.Leaves R e → D.time e ≤ D.time w → C.val t' e = C.val t e) :
    C.val t' w = C.val t w := by
  have earlier {w w' : D.Wire} (h : D.head w' = D.tail w) {P : D.Wire → Prop}
      (sent : ∀ e, D.Leaves R e → D.time e ≤ D.time w → P e) : ∀ e, D.Leaves R e → D.time e ≤ D.time w' → P e :=
    fun e he le => sent e he (le.trans (Drawing.time_lt h).le)
  induction w using D.induction with
  | input x =>
    by_cases inside : .input x ∈ R
    · exact sent _ ⟨inside, outside⟩ le_rfl
    · simpa using inputs x inside
  | gate g ih =>
    by_cases inside : .gate g ∈ R
    · exact sent _ ⟨inside, outside⟩ le_rfl
    · simp only [val_gate, fun i => ih i (by simpa using inside) (earlier (by simp) sent)]
  | branch k b ih =>
    by_cases inside : .fork k ∈ R
    · exact sent _ ⟨inside, outside⟩ le_rfl
    · simp only [val_branch, ih (by simpa using inside) (earlier (by simp) sent)]

/-- **Superposition.** The changes from `t` to `t₁` and from `t` to `t₂` add up on the wire `w`, if no AND gate before
it has one argument that feels the first change and another that feels the second. -/
theorem val_superpose {t t₁ t₂ : BitString n} {w : D.Wire}
    (h : ∀ g, ¬IsAffine (C.op g) → D.place (.gate g) < D.place (D.head w) → ∀ i,
      C.val t₁ (D.arg g i) = C.val t (D.arg g i) ∨ C.val t₂ (D.arg g (!i)) = C.val t (D.arg g (!i))) :
    C.val (t + t₁ + t₂) w = C.val t w + C.val t₁ w + C.val t₂ w := by
  induction w using D.induction with
  | input x => simp
  | gate g ih =>
    have lt := D.place_lt (.gate g)
    simp only [val_gate, fun i => ih i fun g' and before => h g' and (lt_trans (by simpa using before) lt)]
    exact op_superpose fun and => ⟨h g and lt false, h g and lt true⟩
  | branch k b ih =>
    simp only [val_branch]
    exact ih fun g and before => h g and (lt_trans (by simpa using before) (D.place_lt (.branch k b)))

end Circuit

end FiveNGates
