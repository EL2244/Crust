import Shared.Quantum.Circuits.Wires
import Shared.Quantum.Programs.Wiring
import Shared.Complexity.Circuit.Bool

/-! # A register on some of the qubits, and zeros on the others -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
open scoped Kronecker
variable {ι κ μ ν α β γ : Type}

/-- Writes `v` on the qubits `w`, and zeros on the others. -/
def pad (w : κ ↪ ι) (v : κ → Bool) : ι → Bool := overwrite w v fun _ => false

@[simp] theorem pad_apply (w : κ ↪ ι) (v : κ → Bool) (k : κ) : pad w v (w k) = v k := overwrite_apply ..

theorem pad_of_notMem (w : κ ↪ ι) (v : κ → Bool) {i : ι} (h : i ∉ Set.range w) : pad w v i = false :=
  overwrite_of_notMem _ _ _ h

theorem pad_eq {w : κ ↪ ι} {v : κ → Bool} {x : ι → Bool} (h : ∀ k, x (w k) = v k) (h' : ∀ i ∉ Set.range w, x i = false) :
    pad w v = x := ((eq_overwrite_iff ..).2 ⟨h', funext h⟩).symm

theorem pad_injective (w : κ ↪ ι) : Injective (pad w) := fun _ _ h => funext fun k => by simpa using congrFun h (w k)

@[simp] theorem pad_refl (v : ι → Bool) : pad (.refl ι) v = v := pad_eq (fun _ => rfl) fun i h => (h ⟨i, rfl⟩).elim

theorem pad_trans (u : μ ↪ κ) (w : κ ↪ ι) (v : μ → Bool) : pad (u.trans w) v = pad w (pad u v) := by
  refine pad_eq (fun k => (pad_apply w _ _).trans (pad_apply u _ _)) fun i hi => ?_
  by_cases h : i ∈ Set.range w
  · obtain ⟨k, rfl⟩ := h
    exact (pad_apply ..).trans (pad_of_notMem _ _ fun ⟨m, hm⟩ => hi ⟨m, congrArg w hm⟩)
  · exact pad_of_notMem _ _ h

theorem pad_sumMap (u : κ ↪ ι) (v : κ → Bool) (t : μ → Bool) :
    pad (u.sumMap (.refl μ)) (Sum.elim v t) = Sum.elim (pad u v) t :=
  pad_eq (fun | .inl k => pad_apply u v k | .inr _ => rfl) fun
    | .inl _, h => pad_of_notMem u v fun ⟨k, e⟩ => h ⟨.inl k, congrArg Sum.inl e⟩
    | .inr m, h => (h ⟨.inr m, rfl⟩).elim

/-- Two sets of qubits can be joined along a common part. -/
theorem exists_glue (u : κ ↪ ι) (v : κ ↪ μ) : ∃ g : μ ↪ ι ⊕ μ, v.trans g = u.trans .inl := by
  have hit := v.injective.extend_apply (fun k => Sum.inl (u k)) Sum.inr
  have off := extend_apply' (f := v) (fun k => Sum.inl (u k)) Sum.inr
  refine ⟨⟨extend v (fun k => .inl (u k)) .inr, fun a b => ?_⟩, Embedding.ext hit⟩
  rcases em (∃ k, v k = a) with ⟨k, rfl⟩ | ha <;> rcases em (∃ k, v k = b) with ⟨l, rfl⟩ | hb
  · simp [hit]
  · simp [hit, off b hb]
  · simp [hit, off a ha]
  · simp [off a ha, off b hb]

theorem onWires_mul_pad [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w : κ ↪ ι) (U : Op (κ → Bool)) :
    onWires w U * basisMap (pad w) = basisMap (pad w) * U := by
  ext y v
  rw [mul_basisMap, submatrix_apply, id, mul_apply]
  by_cases h : ∀ i, i ∉ Set.range w → y i = false
  · rw [onWires_of_agree _ _ fun i hi => by rw [h i hi, pad_of_notMem _ _ hi]]
    have this (v) : y = pad w v ↔ y ∘ w = v := (eq_overwrite_iff ..).trans (and_iff_right h)
    simp [basisMap_apply, this, show pad w v ∘ w = v from overwrite_comp ..]
  · rw [onWires_of_not_agree _ _ fun e => h fun i hi => (e i hi).trans (pad_of_notMem _ _ hi)]
    have this (v) : y ≠ pad w v := fun e => h ((eq_overwrite_iff ..).1 e).1
    simp [basisMap_apply, this]

theorem onWires_inl_apply [Fintype μ] (U : Op (ι → Bool)) (y x : ι ⊕ μ → Bool) :
    onWires .inl U y x = U (y ∘ .inl) (x ∘ .inl) * (1 : Op (μ → Bool)) (y ∘ .inr) (x ∘ .inr) := by
  by_cases h : y ∘ .inr = x ∘ .inr
  · rw [h, one_apply_eq, mul_one]
    exact onWires_of_agree _ _ fun | .inl i, hi => (hi ⟨i, rfl⟩).elim | .inr m, _ => congrFun h m
  · rw [one_apply_ne h, mul_zero]
    exact onWires_of_not_agree _ _ fun e => h (funext fun m => e _ fun ⟨_, e⟩ => Sum.inl_ne_inr e)

section
variable [Bits α] [Bits β]

/-- The basis state that stands for a value. -/
def qubits (a : α) : Idx α → Bool := fun j => F2.toBool (bit j a)

theorem qubits_pair (a : α) (b : β) : qubits (a, b) = Sum.elim (qubits a) (qubits b) :=
  funext (by rintro (_ | _) <;> rfl)

@[simp] theorem qubits_bool (b : Bool) (j : Idx Bool) : qubits b j = b := F2.toBool_ofBool b

theorem qubits_injective [Faithful α] : Injective (qubits (α := α)) := fun a b h =>
  Faithful.inj (funext fun j => by simpa [qubits, bits] using congrArg F2.ofBool (congrFun h j))

/-- The value is written with zeros only, so that fresh qubits hold it. -/
def Blank (a : α) : Prop := ∀ j, qubits a j = false

theorem Blank.unit : Blank () := fun j => Empty.elim j

theorem Blank.pair {a : α} {b : β} (ha : Blank a) (hb : Blank b) : Blank (a, b) := fun | .inl j => ha j | .inr j => hb j

/-- The map only renames the bits and adds zeros. -/
def IsPadding (p : α → β) : Prop := ∃ w : Idx α ↪ Idx β, ∀ a, pad w (qubits a) = qubits (p a)

theorem IsWiring.isPadding {e : α ≃ β} : IsWiring e → IsPadding e
  | ⟨w, h⟩ => ⟨w.toEmbedding, fun a => pad_eq (fun j => congrArg F2.toBool (h j a)) fun i hi => (hi (w.surjective i)).elim⟩

theorem Blank.isPadding {b : β} (h : Blank b) : IsPadding fun a : α => (a, b) :=
  ⟨.inl, fun _ => pad_eq (fun _ => rfl) fun | .inl j, hj => (hj ⟨j, rfl⟩).elim | .inr j, _ => h j⟩

/-- The positions of a string of truth values. -/
def positions (ι : Type) [Finite ι] : Idx (ι → Bool) ≃ ι := ⟨Sigma.fst, fun i => ⟨i, ()⟩, fun _ => rfl, fun _ => rfl⟩

theorem pad_positions [Finite ι] (x : ι → Bool) : pad (positions ι).toEmbedding (qubits x) = x :=
  pad_eq (fun j => (F2.toBool_ofBool (x j.1)).symm) fun i h => (h ⟨⟨i, ()⟩, rfl⟩).elim

theorem isPadding_pad [Finite ι] (w : Idx α ↪ ι) : IsPadding fun a : α => pad w (qubits a) :=
  ⟨w.trans (positions ι).symm.toEmbedding, fun _ => (pad_trans ..).trans <|
    pad_eq (fun _ => F2.toBool_ofBool _) fun j h => (h ⟨j.1, rfl⟩).elim⟩

end

variable [Register α] [Register β] [Fintype ι] [Fintype κ]

/-- Puts a register on the qubits `w`, with zeros on the others. -/
def place (w : Idx α ↪ ι) : Matrix (ι → Bool) α ℂ := basisMap fun a => pad w (qubits a)

theorem isIsometry_place [DecidableEq ι] (w : Idx α ↪ ι) : IsIsometry (place w) :=
  isIsometry_basisMap ((pad_injective w).comp qubits_injective)

theorem place_trans [DecidableEq κ] (u : Idx α ↪ κ) (w : κ ↪ ι) : place (u.trans w) = basisMap (pad w) * place u := by
  simp only [place, basisMap_mul_basisMap, pad_trans]; rfl

theorem IsPadding.place {p : α → β} : IsPadding p → ∀ v : Idx β ↪ ι, ∃ u, place u = place v * basisMap p
  | ⟨w, h⟩, v => ⟨w.trans v, by simp only [Quantum.place, basisMap_mul_basisMap, pad_trans, h]; rfl⟩

end Shared.Quantum
