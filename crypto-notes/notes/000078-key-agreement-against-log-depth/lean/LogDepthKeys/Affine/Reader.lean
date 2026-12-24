import LogDepthKeys.Affine.Decoders
import LogDepthKeys.Circuits.Computes

/-!
# Labels of the wires of a circuit (Lemma 11.4)

Labels of the wires of a decoding circuit are replaced, layer by layer, by labels of its inputs. The decoder undoes this
with one layer of gates for each layer. These gates also read hints, which are computed from the old wires. The hints of
all layers are computed side by side, so they add to the depth only once.

The paper has several kinds of gates and follows four parameters. Here a layer is decoded by a single layer of slightly
stronger gates, so the depth is the only parameter. The gates themselves are in `Affine.Gates`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {Y ι Q : Type} [Fintype ι] [Fintype Q] {kind kind' : GateKind Y} {S : Set (Y → F2)} {r h Δ k p : ℕ}

/-- `f` is one gate over `new` and some hints, which `2 ^ h` gates in `Δ` layers compute from `A`. -/
def Hinted (kind : GateKind Y) (h Δ : ℕ) (A new : Set (Y → F2)) (f : Y → F2) : Prop :=
  ∃ hints, Computes kind A (2 ^ h) Δ hints ∧ kind (new ∪ hints) f

/-- A batch of labels of a gate of the first kind is replaced, at the rate `2 ^ r`, by labels of its arguments, and each
label is decoded by one gate of the second kind. That kind includes the first, and can copy a wire. -/
structure DecodedBy (kind kind' : GateKind Y) (Q : Type) [Fintype Q] (r h Δ : ℕ) : Prop where
  batch : ∀ A f, kind A f → ReplacedBy (fun _ : Q => label f) (formulas A 0) (Fintype.card Q * 2 ^ r) fun new old =>
    ∀ o, Hinted kind' h Δ A new fun y => old y o
  stronger : ∀ A f, kind A f → kind' A f
  copy : ∀ A, ∀ f ∈ A, kind' A f

theorem Wire.of_formulas {V A : Set (Y → F2)} (hA : ∀ g ∈ A, Wire kind S V k g) {f : Y → F2} (hf : f ∈ formulas A 0) :
    Wire kind S V k f := by
  cases hf with
  | input hf => exact hA f hf
  | const c => exact .const c

theorem Wire.mem_formulas {V : Set (Y → F2)} {f : Y → F2} (hf : Wire kind S V 0 f) : f ∈ formulas S 0 := by
  cases hf with
  | input hf => exact .input hf
  | const c => exact .const c

namespace DecodedBy

variable [Nonempty Q] (gates : DecodedBy kind kind' Q r h Δ) {ψ : ι → Y → F2}
include gates

/-- The sender crosses one layer. The labels are sorted by gate, and those of lower wires are passed on. -/
theorem layer {V : Finset (Y → F2)} (hψ : ∀ i, Wire kind S ↑V (k + 1) (ψ i)) :
    ReplacedBy (fun i => label (ψ i)) {g | Wire kind S ↑V k g} ((Fintype.card ι + (#V + 1) * Fintype.card Q) * 2 ^ r)
      fun new old => ∀ i, Hinted kind' h Δ {g | Wire kind S ↑V k g} new fun y => old y i := by
  classical
  let lower := {g | Wire kind S ↑V k g}
  let top := {f ∈ V | ∃ A, kind A f ∧ A ⊆ lower}
  refine (ReplacedBy.of_batches (Q := Q) (rate := 2 ^ r) (decodes := Hinted kind' h Δ lower)
    (fun v : Option top => v.elim lower fun f => {f.1}) ?nonempty (fun i => ?sorted) ?batch).mono subset_rfl ?few
      fun _ _ => id
  case nonempty =>
    rintro (_ | f)
    exacts [⟨_, .const 0⟩, ⟨f, rfl⟩]
  case sorted =>
    have wire := hψ i
    generalize ψ i = f at wire
    cases wire with
    | input hf => exact ⟨none, .input hf⟩
    | const c => exact ⟨none, .const c⟩
    | gate hf hA args => exact ⟨some ⟨f, mem_filter.2 ⟨hf, _, hA, args⟩⟩, rfl⟩
  case batch =>
    rintro (_ | f) φ hφ
    · exact (ReplacedBy.refl hφ).mono subset_rfl (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r)) fun _ _ hnew o =>
        ⟨∅, .of_subset (Set.empty_subset _), gates.copy _ _ (.inl (hnew o))⟩
    · obtain rfl : φ = fun _ => f.1 := funext hφ
      obtain ⟨A, hA, args⟩ := (mem_filter.1 f.2).2
      exact (gates.batch A f hA).mono (fun _ => Wire.of_formulas args) le_rfl fun _ _ decoded o =>
        (decoded o).imp fun _ => And.imp_left (·.mono_inputs args)
  case few =>
    rw [Fintype.card_option, Fintype.card_coe]
    have : #top ≤ #V := card_filter_le _ _
    gcongr

omit [Nonempty Q] in
/-- The decoder crosses one layer. It computes the hints from the old wires while it is still decoding the labels of the
layer below. -/
theorem decode_layer {A middle : Set (Y → F2)} {old : Y → ι → F2} {m n : ℕ} (wires : Computes kind S m k A)
    (below : Computes kind' S n (k + Δ) middle) (decoded : ∀ i, Hinted kind' h Δ A middle fun y => old y i) :
    Computes kind' S (n + (m + Fintype.card ι * 2 ^ h) + Fintype.card ι) (k + Δ + 1) (bitsOf old) := by
  choose hints circuits decoded using decoded
  have allHints := (Computes.iUnion circuits).comp (wires.mono_kind gates.stronger)
  have top : Computes kind' (middle ∪ ⋃ i, hints i) _ 1 (bitsOf old) := .range fun i =>
    (Computes.gate (decoded i)).mono_inputs (Set.union_subset_union_right _ (Set.subset_iUnion hints i))
  exact (top.comp (below.union allHints)).mono (by omega) le_rfl

/-- **Lemma 11.4.** Labels of wires of depth `k` are replaced by labels of the inputs, at the rate `2 ^ O(k r)`. A
circuit of depth `k + Δ` computes the old labels from the inputs and the new labels. -/
theorem wires {V : Finset (Y → F2)} (hψ : ∀ i, Wire kind S ↑V k (ψ i)) (hι : Fintype.card ι ≤ 2 ^ p)
    (hV : (#V + 1) * Fintype.card Q ≤ 2 ^ p) :
    ReplacedBy (fun i => label (ψ i)) (formulas S 0) (2 ^ (p + k * (r + 2))) fun new old =>
      Computes kind' (S ∪ new) (4 * 2 ^ (p + k * (r + 2) + h)) (k + Δ) (bitsOf old) := by
  induction k generalizing ι p with
  | zero =>
    exact (ReplacedBy.refl fun i => (hψ i).mem_formulas).mono subset_rfl (by simpa using hι) fun _ _ hnew =>
      .of_subset (Set.range_subset_iff.2 fun i => .inr (hnew i))
  | succ k ih =>
    have room : 2 ^ p ≤ 2 ^ (p + 1 + r) := Nat.pow_le_pow_right two_pos (by omega)
    have next : (Fintype.card ι + (#V + 1) * Fintype.card Q) * 2 ^ r ≤ 2 ^ (p + 1 + r) := by
      rw [pow_add, pow_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    refine ((gates.layer hψ).trans (yields := fun new => Computes kind' (S ∪ new) _ _) fun _ _ _ few hφ =>
      ih hφ (few.trans next) (hV.trans room)).mono subset_rfl (Nat.pow_le_pow_right two_pos (by linarith)) ?_
    rintro new old ⟨middle, below, decoded⟩
    have lower : Computes kind S #V k {g | Wire kind S ↑V k g} := ⟨V, le_rfl, fun _ => id⟩
    refine (gates.decode_layer (lower.mono_inputs Set.subset_union_left) below decoded).mono ?_ (by omega)
    -- The wires, the hints and the new layer each add at most `2 ^ (p + h)` gates.
    have : #V ≤ 2 ^ p := (Nat.le_of_succ_le (Nat.le_mul_of_pos_right _ Fintype.card_pos)).trans hV
    have : Fintype.card ι * 2 ^ h ≤ 2 ^ (p + h) := (Nat.mul_le_mul_right _ hι).trans (pow_add 2 p h).ge
    have : 2 ^ p ≤ 2 ^ (p + h) := Nat.pow_le_pow_right two_pos (by omega)
    have : 2 ^ (p + h) ≤ 2 ^ (p + 1 + r + k * (r + 2) + h) := Nat.pow_le_pow_right two_pos (by omega)
    have : 2 ^ (p + (k + 1) * (r + 2) + h) = 2 * 2 ^ (p + 1 + r + k * (r + 2) + h) := by ring
    omega

/-- If something is replaced by labels of the outputs of a circuit, it can be replaced by labels of its inputs. The two
decoding circuits are put in series. -/
theorem through_circuit {κ : Type} {A : κ → Submodule F2 (Y → F2)} {O : Set (Y → F2)} {s s' q a : ℕ}
    {goal : (Y → κ → F2) → Set (Y → F2)} (circuit : Computes kind S (2 ^ s) k O)
    (replaced : ReplacedBy A (formulas O 0) (2 ^ s) fun new old =>
      Computes kind' (new ∪ formulas O 0) (2 ^ s) a (goal old))
    (hQ : Fintype.card Q ≤ 2 ^ q) (hs : s + q + k * (r + 2) + h + 4 ≤ s') :
    ReplacedBy A (formulas S 0) (2 ^ s') fun new old => Computes kind' (S ∪ new) (2 ^ s') (k + Δ + a) (goal old) := by
  obtain ⟨V, hV, outputs⟩ := circuit
  have padding : (#V + 1) * Fintype.card Q ≤ 2 ^ (s + 1 + q) := by
    have := Nat.two_pow_pos s
    rw [pow_add, pow_succ]
    exact Nat.mul_le_mul (by omega) hQ
  refine (replaced.trans (yields := fun new => Computes kind' (S ∪ new) _ _) fun _ _ _ few hφ =>
    gates.wires (fun j => .of_formulas outputs (hφ j)) (few.trans (Nat.pow_le_pow_right two_pos (by omega)))
      padding).mono subset_rfl (Nat.pow_le_pow_right two_pos (by omega)) ?_
  rintro new old ⟨middle, labels, rest⟩
  have oldWires : Computes kind' (S ∪ new) (2 ^ s) k (formulas O 0) :=
    (Computes.mono_kind ⟨V, hV, fun _ => .of_formulas outputs⟩ gates.stronger).mono_inputs Set.subset_union_left
  refine (rest.comp (labels.union (oldWires.mono le_rfl (by omega)))).mono ?_ le_rfl
  have : 2 ^ s ≤ 2 ^ (s + 1 + q + k * (r + 2) + h) := Nat.pow_le_pow_right two_pos (by omega)
  calc _ ≤ 8 * 2 ^ (s + 1 + q + k * (r + 2) + h) := by omega
    _ = 2 ^ (s + q + k * (r + 2) + h + 4) := by ring
    _ ≤ 2 ^ s' := Nat.pow_le_pow_right two_pos hs

end DecodedBy

end LogDepthKeys
