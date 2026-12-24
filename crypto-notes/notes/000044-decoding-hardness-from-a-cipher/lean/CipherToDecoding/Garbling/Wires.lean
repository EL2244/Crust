import CipherToDecoding.Cipher.Polynomials
import CipherToDecoding.Programs.Defs

/-!
# The wires of the garbled program

Steps 1 to 3 of Proposition 13.1. A program runs on the key `k` and a public text `c`. There is an *input wire* for each
monomial of degree at most `t` in the key, and a *gate* for the product of each node with each such monomial. A *form*
is a sum of wires whose coefficients can be computed from the text.

For each gate we find `2 ^ t` forms that consist of the gate and earlier wires, and of which at most one has the value
1. If the monomial has the full degree `t`, they test the `2 ^ t` values of its variables. Otherwise the step of the
program expresses the gate through earlier wires, and all the forms are this relation, with the value 0.
-/

namespace CipherToDecoding.Garbling
open Complexity Matrix

variable {n cost width : ℕ} [NeZero n] {T : Type} [Bits T] (P : Program (Block n × T) cost width) (t : ℕ)

abbrev Gate : Type := P.Node × {S : Finset (ZMod n) // S.card ≤ t}

abbrev Wire : Type := Monomial n t ⊕ Gate P t

/-- The values of the wires on a key and a text. -/
def wires (z : Block n × T) : Wire P t → F2 := Sum.elim (mon t z.1) fun j => P.value z j.1 * ∏ i ∈ j.2.val, z.1 i

/-- The gates are ordered by the depth of the node, and then by the degree of the monomial. -/
def rank (j : Gate P t) : ℕ := (t + 1) * P.depth j.1 + j.2.val.card

/-- `f` is the value of a form in the input wires and the gates of rank below `r`. -/
def IsForm (r : ℕ) (f : Block n × T → F2) : Prop :=
  ∃ (a : T → Wire P t → F2) (a₀ : T → F2), IsAffine a ∧ IsAffine a₀ ∧ (∀ c j, r ≤ rank P t j → a c (.inr j) = 0) ∧
    ∀ z, f z = a z.2 ⬝ᵥ wires P t z + a₀ z.2

variable {P t} {r : ℕ} {f g : Block n × T → F2}

namespace IsForm

theorem congr (h : IsForm P t r f) (e : ∀ z, g z = f z) : IsForm P t r g := funext e ▸ h

theorem text {γ : T → F2} (h : IsAffine γ) : IsForm P t r fun z => γ z.2 :=
  ⟨fun _ => 0, γ, .const _, h, fun _ _ _ => rfl, fun _ => by simp⟩

theorem wire {γ : T → F2} (h : IsAffine γ) (w : Wire P t) (early : ∀ j, w = .inr j → rank P t j < r) :
    IsForm P t r fun z => γ z.2 * wires P t z w := by
  classical
  refine ⟨fun c l => γ c * if l = w then 1 else 0, fun _ => 0, .pi fun _ => h.mul_const _, .const _, fun c j hj => ?_,
    fun z => by simp only [dotProduct, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_zero]⟩
  exact mul_eq_zero_of_right _ (ite_eq_right fun e => (early j e.symm).not_ge hj)

theorem add (hf : IsForm P t r f) (hg : IsForm P t r g) : IsForm P t r fun z => f z + g z := by
  obtain ⟨a, a₀, ha, ha₀, la, ea⟩ := hf
  obtain ⟨b, b₀, hb, hb₀, lb, eb⟩ := hg
  refine ⟨fun c => a c + b c, fun c => a₀ c + b₀ c, ha.add hb, ha₀.add hb₀,
    fun c j hj => by simp [la c j hj, lb c j hj],
    fun z => ?_⟩
  simp only [ea, eb, add_dotProduct]
  ring

theorem sum {ι : Type} (s : Finset ι) {f : ι → Block n × T → F2} (h : ∀ i, IsForm P t r (f i)) :
    IsForm P t r fun z => ∑ i ∈ s, f i z := by
  induction s using Finset.cons_induction with
  | empty => exact text (.const 0)
  | cons i s _ ih => exact ((h i).add ih).congr fun z => Finset.sum_cons _

/-- The product of a node, or of the source, with a polynomial of degree at most `t` in the key is a form. -/
theorem poly {γ : T → F2} (h : IsAffine γ) (u : Option P.Node) {p : Block n → F2} {d : ℕ} (degree : DegLE p d)
    (le : d ≤ t) (early : ∀ v, u = some v → (t + 1) * P.depth v + d < r) :
    IsForm P t r fun z => γ z.2 * (u.elim 1 (P.value z) * p z.1) := by
  obtain ⟨coeff, high, expand⟩ := degree.exists_coeff
  have term (S : Finset (ZMod n)) : IsForm P t r fun z => γ z.2 * (u.elim 1 (P.value z) * (coeff S * monom S z.1)) := by
    rcases Nat.lt_or_ge d S.card with large | low
    · exact (text (.const 0)).congr fun z => by simp [high S large]
    cases u with
    | some v =>
      refine (wire (h.mul_const (coeff S)) (.inr (v, ⟨S, low.trans le⟩)) fun j hj => ?_).congr fun z => ?_
      · cases hj
        exact lt_of_le_of_lt (Nat.add_le_add_left low _) (early v rfl)
      · simp only [wires, monom, Sum.elim_inr, Option.elim]
        ring
    | none =>
      rcases S.eq_empty_or_nonempty with rfl | ne
      · exact (text (h.mul_const (coeff ∅))).congr fun z => by simp [monom]
      · refine (wire (h.mul_const (coeff S)) (.inl ⟨S, ne.card_pos, low.trans le⟩) nofun).congr fun z => ?_
        simp only [wires, mon, monom, Sum.elim_inl, Option.elim]
        ring
  simp only [expand, Finset.mul_sum]
  exact sum _ term

end IsForm

/-- The forms of one gate. Their values are zero, except that the form `pick k` may have the value of the node. -/
theorem exists_forms (pos : 0 < t) (j : Gate P t) : ∃ (pick : Block n → Fin t → F2) (full : F2), ∀ b,
    IsForm P t (rank P t j) fun z => wires P t z (.inr j) + if pick z.1 = b then full * P.value z j.1 else 0 := by
  obtain ⟨v, S, le⟩ := j
  rcases le.eq_or_lt with full | low
  · obtain ⟨d, rfl⟩ : ∃ d, t = d + 1 := ⟨t - 1, by omega⟩
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans full)).symm
    have lower (b : Fin (d + 1) → F2) := LowDegree.prod_add_const (fun l => DegLE.apply (e l).val) fun l => b l + 1
    refine ⟨fun k l => k (e l), 1, fun b =>
      (IsForm.poly (.const 1) (some v) (lower b) d.le_succ fun _ h => ?_).congr fun z => ?_⟩
    · cases h
      simp [rank, full]
    · have listed : ∏ l, z.1 (e l) = ∏ i ∈ S, z.1 i := (e.prod_comp fun i => z.1 i).trans (S.prod_coe_sort z.1)
      simp only [← add_assoc, F2.prod_add_add_one, listed, wires, Sum.elim_inr, Option.elim]
      split_ifs <;> ring
  · have edge (u : Option P.Node) :
        IsForm P t (rank P t (v, ⟨S, le⟩)) fun z => P.label v u z * (u.elim 1 (P.value z) * monom S z.1) := by
      by_cases late : ∃ w, u = some w ∧ P.depth v ≤ P.depth w
      · obtain ⟨w, rfl, hw⟩ := late
        exact (IsForm.text (.const 0)).congr fun z => by rw [P.acyclic v w z hw, zero_mul]
      have early (w) (hw : u = some w) : (t + 1) * P.depth w + t < rank P t (v, ⟨S, le⟩) := by
        have := Nat.mul_le_mul_left (t + 1) (show P.depth w + 1 ≤ P.depth v from not_le.1 fun h => late ⟨w, hw, h⟩)
        rw [Nat.mul_succ] at this
        simp only [rank]
        omega
      obtain ⟨onKey, onText, key, text, split⟩ := (P.affine v u).exists_add
      refine ((IsForm.poly (.const 1) u (((degLE_one_iff.2 key).mul (degLE_monom (S := S) le_rfl)).mono (by omega))
        le_rfl early).add (.poly text u (degLE_monom le) le_rfl early)).congr fun ⟨k, c⟩ => ?_
      rw [split]
      ring
    refine ⟨0, 0, fun b => ((edge none).add (.sum Finset.univ fun u => edge (some u))).congr fun z => ?_⟩
    simp only [wires, Sum.elim_inr, zero_mul, ite_self, add_zero, Option.elim, one_mul]
    rw [P.value_eq z v, add_mul, Finset.sum_mul]
    simp only [mul_assoc, monom]

variable (P t)

/-- The forms of all the gates. -/
structure Forms where
  coeff : Gate P t → (Fin t → F2) → T → Wire P t → F2
  const : Gate P t → (Fin t → F2) → T → F2
  pick : Gate P t → Block n → Fin t → F2
  full : Gate P t → F2
  affine_coeff : ∀ j b, IsAffine (coeff j b)
  affine_const : ∀ j b, IsAffine (const j b)
  triangular : ∀ j b c l, rank P t j ≤ rank P t l → (coeff j b c (.inr l) = 1 ↔ l = j)
  value : ∀ j b z, coeff j b z.2 ⬝ᵥ wires P t z = const j b z.2 + if pick j z.1 = b then full j * P.value z j.1 else 0

theorem nonempty_forms (pos : 0 < t) : Nonempty (Forms P t) := by
  classical
  choose pick full a a₀ affine affine₀ early value using exists_forms (P := P) pos
  refine ⟨⟨fun j b c => a j b c + Pi.single (.inr j) 1, a₀, pick, full, fun j b => (affine j b).add (.const _), affine₀,
    fun j b c l hl => ?_, fun j b z => ?_⟩⟩
  · by_cases same : l = j
    · subst same
      simp [early l b c l hl]
    · simp [early j b c l hl, same]
  · have value := value j b z
    rw [add_dotProduct, single_dotProduct, one_mul]
    linear_combination -value + (wires P t z (.inr j) - a₀ j b z.2) * CharTwo.two_eq_zero (R := F2)

end CipherToDecoding.Garbling
