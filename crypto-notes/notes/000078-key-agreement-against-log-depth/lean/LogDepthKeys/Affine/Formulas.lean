import LogDepthKeys.Affine.Decoders

/-!
# Labels of formulas

A label of a gate is replaced by one label of each argument, as in the table of Lemma 11.4. So a label of a formula is
replaced by one label of each leaf. It is a weighted sum of these. The weights depend only on the state, and we call
them hints: the decoder can work them out without waiting for any label.
-/

noncomputable section

namespace LogDepthKeys

open Complexity

variable {Y ι κ : Type} {A : Set (Y → F2)} {t w : ℕ} {f : Y → F2}

/-- A label of a gate is a combination of a label of `g` with any mask `r`, and a label of `f`. For a product this is
`α f g + β = f (α g + r) + (r f + β)`. -/
theorem exists_gate_labels {op : F2 → F2 → F2} {g a : Y → F2} (ha : a ∈ label fun y => op (f y) (g y)) :
    ∃ α, ∀ r, ∃ b : Bool → Y → F2, (∀ side, b side ∈ label (cond side g f)) ∧
      (∀ y, a y = (op (f y) 0 + op (f y) 1) * b true y + b false y) ∧ ∀ y, b true y = α * g y + r := by
  obtain ⟨α, β, ha⟩ := mem_label.1 ha
  refine ⟨α, fun r => ?_⟩
  let rest (x : F2) := α * op x 0 + β - (op x 0 + op x 1) * r
  refine ⟨fun side y => cond side (α * g y + r) (rest (f y)), ?_, fun y => ?_, fun _ => rfl⟩
  · rintro (_ | _)
    · exact mem_label.2 ⟨_, _, fun y => (F2.apply_eq rest (f y)).trans (add_comm _ _)⟩
    · exact mem_label.2 ⟨α, r, fun _ => rfl⟩
  · simp only [ha, F2.apply_eq (op (f y)) (g y), Bool.cond_true, Bool.cond_false, rest]
    ring

/-- A label of a gate is replaced by a label of each argument. The label of `g` is uniform, and the other is then
determined by the old label. -/
def Replacement.gate (op : F2 → F2 → F2) (f g : Y → F2) :
    Replacement (fun _ : Unit => label fun y => op (f y) (g y)) fun side => label (cond side g f) where
  rel a b := (a () ∈ label fun y => op (f y) (g y)) ∧ (∀ side, b side ∈ label (cond side g f)) ∧
    ∀ y, a () y = (op (f y) 0 + op (f y) 1) * b true y + b false y
  mem_old h _ := h.1
  mem_new h := h.2.1
  total _ ha :=
    let ⟨_, labels⟩ := exists_gate_labels (ha ())
    let ⟨b, mem, sum, _⟩ := labels 0
    ⟨b, ha (), mem, sum⟩
  add h h' := ⟨add_mem h.1 h'.1, fun side => add_mem (h.2.1 side) (h'.2.1 side), fun y => by
    simp only [Pi.add_apply, h.2.2, h'.2.2]
    ring⟩
  correct h y zero _ := (h.2.2 y).trans (by simp [zero])
  hides {a b} h y a' ha' same := by
    obtain ⟨α, labels⟩ := exists_gate_labels (ha' ())
    obtain ⟨b', mem, sum, masked⟩ := labels (b true y - α * g y)
    have first : b' true y = b true y := by rw [masked, add_sub_cancel]
    have second := (sum y).symm.trans ((same ()).trans (h.2.2 y))
    rw [first] at second
    exact ⟨b', ⟨ha' (), mem, sum⟩, Bool.rec (add_left_cancel second) first⟩

/-- Any weight times `old` is a formula of depth `t + 1` in the new labels and some hints, whose depth in `A` exceeds
that of the weight by at most `t`. The weight is there for the induction. -/
def DecodesWithWeight (A : Set (Y → F2)) (t : ℕ) (new : Set (Y → F2)) (old : Y → F2) : Prop :=
  ∀ e ≥ t, ∀ W, HasDepth A e W → HasDepth (new ∪ formulas A (e + t)) (t + 1) fun y => W y * old y

/-- A label of a formula is replaced by labels of its leaves. -/
theorem HasDepth.replacedBy (h : HasDepth A t f) :
    ReplacedBy (fun _ : Unit => label f) (formulas A 0) (2 ^ t) fun new old =>
      DecodesWithWeight A t new fun y => old y () := by
  have leaf {t f} (hf : HasDepth A 0 f) : ReplacedBy (fun _ : Unit => label f) (formulas A 0) (2 ^ t) fun new old =>
      DecodesWithWeight A t new fun y => old y () :=
    (ReplacedBy.refl (S := formulas A 0) fun _ : Unit => hf).mono subset_rfl (by simpa using Nat.one_le_two_pow)
      fun _ _ hnew _ _ _ hW => .mul (.input (.inr (hW.mono (by omega)))) (.input (.inl (hnew ())))
  induction h with
  | input hf => exact leaf (.input hf)
  | const c => exact leaf (.const c)
  | @gate t f g op hf _ ihf ihg =>
    have sides := ReplacedBy.each (A := fun side => label (cond side g f)) (decodes := fun _ => DecodesWithWeight A t)
      (Bool.forall_bool.2 ⟨ihf, ihg⟩)
    refine sides.after (.gate op f g) (by simp [pow_succ']) fun a b new hab decoded e he W hW => ?_
    -- The label of `f` keeps the weight. For the label of `g`, it is multiplied by the slope of the gate.
    have slope := HasDepth.gate (fun W x => W * (op x 0 + op x 1)) hW (hf.mono (by omega))
    have sum := (decoded true (e + 1) (by omega) _ slope).add (decoded false (e + 1) (by omega) W (hW.mono e.le_succ))
    rw [show e + (t + 1) = e + 1 + t by omega]
    refine sum.congr fun y => ?_
    simp only [sent, (hab y).2.2]
    ring

/-- An affine form in `2 ^ w` formulas is sent term by term, and each term leaf by leaf. -/
theorem ReplacedBy.of_formulas [Fintype ι] [Fintype κ] [Nonempty κ] {φ : ι → κ → Y → F2}
    (h : ∀ i j, HasDepth A t (φ i j)) (hκ : Fintype.card κ ≤ 2 ^ w) :
    ReplacedBy (fun i => affineForms (φ i)) (formulas A 0) (Fintype.card ι * 2 ^ (w + t)) fun new old =>
      ∀ i, HasDepth (new ∪ formulas A (t + t)) (t + 1 + w) fun y => old y i := by
  have each := ReplacedBy.each (decodes := fun _ new => HasDepth (new ∪ formulas A (t + t)) (t + 1)) fun p : ι × κ =>
    (h p.1 p.2).replacedBy.mono subset_rfl le_rfl fun _ _ weighted => (weighted t le_rfl _ (.const 1)).congr (by simp)
  refine each.after (.terms φ) ?_ fun a b _ hab hb i =>
    (HasDepth.sum_univ hκ fun j => hb (i, j)).congr fun y => (hab y).2 i y
  rw [Fintype.card_prod, pow_add, mul_assoc]
  gcongr

end LogDepthKeys
