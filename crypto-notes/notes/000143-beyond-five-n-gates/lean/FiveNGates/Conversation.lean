import FiveNGates.Decompositions
import FiveNGates.Drawing.Values

/-!
# Hidden bits give sumsets (Section 2; Lemma 8.2 and Step 3 of Theorem 8.1)

A party gives away the bits on some of the wires. If no AND gate multiplies a bit that one party keeps to itself by a
bit that the other keeps to itself, then the two views are combinable, by superposition. And a party that sends fewer
bits than it holds leaves many possibilities open.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

variable {n : ℕ} {D : Drawing n} {f : BitString n → F2} {ε : ℝ}

/-- A party gives away the output, and the wires that end outside its region. -/
def Drawing.exposed (D : Drawing n) (R : Set D.Vertex) : Set D.Wire := {w | w = D.output ∨ D.head w ∉ R}

/-- At a gate that is not in both regions, one party has no secrets. -/
theorem Drawing.arg_exposed {R : Bool → Set D.Vertex} {g : D.Gate} (h : ∃ ς, .gate g ∉ R ς) (ς i : Bool) :
    D.arg g i ∈ D.exposed (R ς) ∨ D.arg g (!i) ∈ D.exposed (R (!ς)) := by
  obtain ⟨τ, h⟩ := h
  cases ς <;> cases τ <;> simp [exposed, h]

namespace Circuit

variable (C : Circuit D)

/-- The bits on the wires in `P`. -/
def view (P : Set D.Wire) (t : BitString n) : D.Wire → F2 := P.indicator (C.val t)

theorem view_eq_iff {P : Set D.Wire} {t t' : BitString n} :
    C.view P t' = C.view P t ↔ ∀ w ∈ P, C.val t' w = C.val t w :=
  funext_iff.trans (forall_congr' fun w => by by_cases h : w ∈ P <;> simp [view, h])

/-- What a party gives away is determined by the inputs outside its region, the wires that leave it, and the output. -/
theorem view_exposed_eq {R : Set D.Vertex} {t t' : BitString n} (inputs : ∀ x, .input x ∉ R → t' x = t x)
    (sent : ∀ e, D.Leaves R e → C.val t' e = C.val t e) (output : C.val t' D.output = C.val t D.output) :
    C.view (D.exposed R) t' = C.view (D.exposed R) t :=
  C.view_eq_iff.2 fun _ h => h.elim (· ▸ output) fun outside => C.val_eq_outside inputs outside fun e he _ => sent e he

variable {C} in
/-- Party `ς` gives away the wires in `P ς`. This yields a sumset decomposition, if no AND gate multiplies a secret of
one party by a secret of the other, and each party hides `ε n` bits. -/
theorem Computes.isSumsetDecomposition (h : C.Computes f) (P : Bool → Set D.Wire) (output : ∀ ς, D.output ∈ P ς)
    (ands : ∀ g, ¬IsAffine (C.op g) → ∀ ς i, D.arg g i ∈ P ς ∨ D.arg g (!i) ∈ P (!ς))
    (hides : ∀ ς, Hides (C.view (P ς)) (ε * n)) :
    IsSumsetDecomposition f ε (law (alternatives fun ς => C.view (P ς))) := by
  obtain ⟨read, h⟩ := h
  refine Combinable.isSumsetDecomposition (fun ς t t₁ t₂ h₁ h₂ => ?_)
    (fun ς t t' same => by rw [h, h, C.view_eq_iff.1 same _ (output ς)]) hides
  rw [view_eq_iff] at h₁ h₂ ⊢
  intro w hw
  rw [C.val_superpose fun g and _ i => (ands g and ς i).imp (h₁ _) (h₂ _), h₁ w hw,
    ZModModule.add_self, zero_add]

/-! ## Two halves -/

/-- In a cut into two halves, the other party also knows the inputs that it holds itself. -/
def _root_.FiveNGates.Drawing.known (D : Drawing n) (R : Set D.Vertex) : Set D.Wire :=
  D.exposed R ∪ {w | ∃ x, .input x ∉ R ∧ w = .input x}

/-- A party with `k + √n + 2` hidden bits hides `k` bits of almost every input. -/
theorem hides_of_hiddenBits {R : Set D.Vertex} {k : ℝ} (h : k + √n + 2 ≤ D.hiddenBits R 1) :
    Hides (C.view (D.known R)) k := by
  -- We record the other party's inputs, the bits that are sent, and the output.
  let Record := ({x // .input x ∉ R} → F2) × ({e // D.Leaves R e} → F2) × F2
  let record (t : BitString n) : Record := (fun x => t x, fun e => C.val t e, C.val t D.output)
  have determines (t t') (same : record t' = record t) : C.view (D.known R) t' = C.view (D.known R) t := by
    simp only [record, Record, Prod.mk.injEq, funext_iff, Subtype.forall] at same
    refine C.view_eq_iff.2 ?_
    rintro w (exposed | ⟨x, outside, rfl⟩)
    · exact C.view_eq_iff.1 (C.view_exposed_eq same.1 same.2.1 same.2.2) w exposed
    · simpa using same.1 x outside
  -- There are far fewer records than inputs.
  have count : (#(univ : Finset Record) : ℝ) = 2 ^ (n - D.hiddenBits R 1 + 1) := by
    have : n - D.hiddenBits R 1 = ∑ x, ind (.input x ∉ R) + ∑ e, ind (D.Leaves R e) := by
      simp [Drawing.hiddenBits, ind_not, sub_add]
    rw [this, sum_ind, sum_ind]
    simp [Record, Real.rpow_add, Fintype.card_subtype, mul_assoc, -Fintype.card_subtype_compl]
  have few := pr_small_part_le (T := fun _ => True) record count.le (fun _ _ => mem_univ _)
    (fun t t' _ _ => determines t t') k
  simp only [true_and] at few
  rw [Hides, ← Real.rpow_sub_one two_ne_zero]
  exact few.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))

variable {C} in
/-- **Two halves with too few wires.** If a circuit can be cut into two halves, each of which holds `ε n + √n + 2` more
inputs than it has wires to the other, then its function has a decomposition into rectangles of rate `ε`. -/
theorem Computes.hasRectangleDecomposition (h : C.Computes f) (R : Bool → Set D.Vertex) (disjoint : ∀ v, ∃ ς, v ∉ R ς)
    (hidden : ∀ ς, ε * n + √n + 2 ≤ D.hiddenBits (R ς) 1) : HasRectangleDecomposition f ε := by
  have decomposition := h.isSumsetDecomposition (fun ς => D.known (R ς)) (fun _ => .inl (.inl rfl))
    (fun _ _ ς i => (D.arg_exposed (disjoint _) ς i).imp .inl .inl) fun ς => C.hides_of_hiddenBits (hidden ς)
  have inputs (ς t t') (same : C.view (D.known (R ς)) t' = C.view (D.known (R ς)) t) (x) (outside : .input x ∉ R ς) :
      t' x = t x := by simpa using C.view_eq_iff.1 same _ (.inr ⟨x, outside, rfl⟩)
  refine decomposition.hasRectangleDecomposition {x | Vertex.input x ∈ R true} (inputs true)
    fun t t' same x red => ?_
  obtain ⟨_ | _, outside⟩ := disjoint (.input x)
  exacts [inputs false t t' same x outside, (outside red).elim]

end Circuit

end FiveNGates
