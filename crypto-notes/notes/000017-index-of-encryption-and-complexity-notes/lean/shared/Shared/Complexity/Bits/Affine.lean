import Shared.Complexity.Bits.Projection

/-! Affine maps, in which each output bit is an XOR of input bits and a constant. Affineness is proved by
`fun_prop`. -/

noncomputable section

namespace Complexity

variable {α β γ : Type}

/-- All XORs of wires from the set `S`, together with their negations. -/
def affSpan {X : Type} (S : Set (X → F2)) : Submodule F2 (X → F2) := Submodule.span F2 (insert 1 S)

/-- Each bit of the output is affine in the bits of the input. -/
@[fun_prop] def IsAffine [Bits α] [Bits β] (f : α → β) : Prop := ∀ j, (fun x => bit j (f x)) ∈ affSpan (inputs α)

/-- The value at `z` of the affine form whose coefficients are `c`, with constant term `c none`. -/
def affForm {I : Type} [Fintype I] (c : Option I → F2) (z : I → F2) : F2 := ∑ i, c i * i.elim 1 z

section Form
variable {I : Type} [Fintype I] (z : I → F2)
theorem affForm_eq (c : Option I → F2) : affForm c z = c none + ∑ i, c (some i) * z i := by simp [affForm]
@[simp] theorem affForm_zero : affForm 0 z = 0 := by simp [affForm]
theorem affForm_add (c d : Option I → F2) : affForm (c + d) z = affForm c z + affForm d z := by
  simp only [affForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem affForm_smul (r : F2) (c : Option I → F2) : affForm (r • c) z = r * affForm c z := by
  simp only [affForm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
theorem affForm_sum {ι : Type} (s : Finset ι) (c : ι → Option I → F2) :
    affForm (∑ i ∈ s, c i) z = ∑ i ∈ s, affForm (c i) z := by
  simp only [affForm, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm
theorem affForm_single [DecidableEq I] (i : Option I) (r : F2) : affForm (Pi.single i r) z = r * i.elim 1 z := by
  simp [affForm, Pi.single_apply, -Fintype.sum_option]
end Form

section Affine
variable [Bits α] [Bits β] [Bits γ]
theorem subset_affSpan {X : Type} {S : Set (X → F2)} : S ⊆ affSpan S :=
  (Set.subset_insert _ _).trans Submodule.subset_span
theorem const_mem_affSpan {X : Type} {S : Set (X → F2)} (c : F2) : (fun _ => c) ∈ affSpan S := by
  have h1 : (1 : X → F2) ∈ affSpan S := Submodule.subset_span (Set.mem_insert _ _)
  convert (affSpan S).smul_mem c h1 using 1
  funext x
  simp
theorem affSpan_mono {X : Type} {S T : Set (X → F2)} (h : S ⊆ T) : affSpan S ≤ affSpan T :=
  Submodule.span_mono (Set.insert_subset_insert h)
/-- Substituting into an XOR of wires: if each wire of `S` composed with `f` lies in `affSpan T`, so does each
member of `affSpan S` composed with `f`. -/
theorem comp_mem_affSpan {X Y : Type} {S : Set (Y → F2)} {T : Set (X → F2)} {f : X → Y}
    (h : ∀ v ∈ S, (fun x => v (f x)) ∈ affSpan T) {w : Y → F2} (hw : w ∈ affSpan S) :
    (fun x => w (f x)) ∈ affSpan T := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    rcases hv with rfl | hv
    exacts [const_mem_affSpan 1, h v hv]
  | zero => exact (affSpan T).zero_mem
  | add _ _ _ _ hu hv => exact (affSpan T).add_mem hu hv
  | smul c _ _ hv => exact (affSpan T).smul_mem c hv

@[fun_prop] theorem IsProj.isAffine {f : α → β} (h : IsProj f) : IsAffine f := fun j => subset_affSpan (h j)

theorem isAffine_iff {f : α → F2} : IsAffine f ↔ ∃ (c : F2) (a : Idx α → F2), ∀ x, f x = c + ∑ i, a i * bit i x := by
  constructor
  · intro h
    have hf : f ∈ affSpan (inputs α) := h ()
    clear h
    induction hf using Submodule.span_induction with
    | mem v hv =>
      classical
      rcases hv with rfl | ⟨i, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, Pi.single i 1, by simp [Pi.single_apply]⟩
      · exact ⟨c, 0, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨c, a, ha⟩ := hu
      obtain ⟨c', a', ha'⟩ := hv
      refine ⟨c + c', a + a', fun x => ?_⟩
      simp only [Pi.add_apply, ha, ha', add_mul, Finset.sum_add_distrib]
      abel
    | smul r v _ hv =>
      obtain ⟨c, a, ha⟩ := hv
      exact ⟨r * c, r • a, fun x => by simp [ha, mul_add, Finset.mul_sum, mul_assoc]⟩
  · rintro ⟨c, a, h⟩ _
    have hf : f = (fun _ => c) + ∑ i, a i • (bit i : α → F2) := by
      funext x
      simp [h]
    exact hf ▸ (affSpan _).add_mem (const_mem_affSpan c)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_affSpan (bit_mem_inputs i)))

theorem IsAffine.exists_affForm {f : α → F2} (h : IsAffine f) : ∃ c, ∀ x, f x = affForm c (bits x) :=
  let ⟨c, a, e⟩ := isAffine_iff.1 h
  ⟨fun o => o.elim c a, fun x => by rw [affForm_eq, e]; rfl⟩

@[fun_prop] theorem IsAffine.id : IsAffine fun x : α => x := IsProj.id.isAffine
@[fun_prop] theorem IsAffine.const (c : β) : IsAffine fun _ : α => c := (IsProj.const c).isAffine
@[fun_prop] theorem IsAffine.comp {g : β → γ} {f : α → β} (hg : IsAffine g) (hf : IsAffine f) :
    IsAffine fun x => g (f x) :=
  fun j => comp_mem_affSpan (fun _ => comp_mem_of_mem_inputs hf const_mem_affSpan) (hg j)

@[fun_prop] theorem IsAffine.apply {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] (i : ι) :
    IsAffine fun x : ∀ i, δ i => x i := (IsProj.apply i).isAffine
@[fun_prop] theorem IsAffine.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, IsAffine fun x => f x i) : IsAffine fun x i => f x i := fun p => h p.1 p.2
@[fun_prop] theorem IsAffine.fst {f : α → β × γ} (h : IsAffine f) : IsAffine fun x => (f x).1 := fun j => h (.inl j)
@[fun_prop] theorem IsAffine.snd {f : α → β × γ} (h : IsAffine f) : IsAffine fun x => (f x).2 := fun j => h (.inr j)
@[fun_prop] theorem IsAffine.prodMk {f : α → β} {g : α → γ} (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine fun x => (f x, g x) := by
  rintro (j | j)
  exacts [hf j, hg j]

@[fun_prop] theorem IsAffine.add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine fun x => f x + g x := fun j => by
  simp only [LinearBits.bit_add]
  exact (affSpan _).add_mem (hf j) (hg j)

@[fun_prop] theorem IsAffine.sum [AddCommGroup β] [LinearBits β] {ι : Type} (s : Finset ι) {f : ι → α → β}
    (h : ∀ i, IsAffine (f i)) : IsAffine fun x => ∑ i ∈ s, f i x := fun j => by
  have e : (fun x => bit j (∑ i ∈ s, f i x)) = ∑ i ∈ s, fun x => bit j (f i x) := by
    funext x
    rw [bit_sum, Finset.sum_apply]
  exact e ▸ Submodule.sum_mem _ fun i _ => h i j

@[fun_prop] theorem IsAffine.const_mul (c : F2) {f : α → F2} (h : IsAffine f) : IsAffine fun x => c * f x :=
  fun j => (affSpan _).smul_mem c (h j)

@[fun_prop] theorem IsAffine.mul_const (c : F2) {f : α → F2} (h : IsAffine f) : IsAffine fun x => f x * c := by
  simpa only [mul_comm] using h.const_mul c

/-- An additive map from one space of bit strings to another is affine. -/
theorem IsAffine.of_additive [AddCommGroup α] [LinearBits α] [AddCommGroup β] [LinearBits β] {f : α → β}
    (h : ∀ x y, f (x + y) = f x + f y) : IsAffine f := fun j => by
  classical
  -- output bit `j` of `f`, written as a linear form in the coordinates
  let φ : (Idx α → F2) →+ F2 := AddMonoidHom.mk' (fun v => bit j (f ((bitsEquiv α).symm v))) fun u v => by
    rw [map_add, h, LinearBits.bit_add]
  refine (isAffine_iff (f := fun x => bit j (f x))).2 ⟨0, fun i => φ (Pi.single i 1), fun x => ?_⟩ ()
  have hx : bit j (f x) = F2.linearMap φ (bits x) :=
    congrArg (fun y => bit j (f y)) ((bitsEquiv α).symm_apply_apply x).symm
  rw [hx, LinearMap.pi_apply_eq_sum_univ, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun k => if i = k then (1 : F2) else 0) = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [e, smul_eq_mul, mul_comm]
  rfl

@[fun_prop] theorem IsAffine.linearMap [AddCommGroup β] [Module F2 β] [LinearBits β] [AddCommGroup γ] [Module F2 γ]
    [LinearBits γ] (L : β →ₗ[F2] γ) {f : α → β} (h : IsAffine f) : IsAffine fun x => L (f x) :=
  (IsAffine.of_additive L.map_add).comp h

@[fun_prop] theorem IsAffine.linearEquiv [AddCommGroup β] [Module F2 β] [LinearBits β] [AddCommGroup γ] [Module F2 γ]
    [LinearBits γ] (L : β ≃ₗ[F2] γ) {f : α → β} (h : IsAffine f) : IsAffine fun x => L (f x) :=
  h.linearMap L.toLinearMap

@[fun_prop] protected theorem IsAffine.dite (c : Prop) [Decidable c] {f : α → c → β} {g : α → ¬c → β}
    (hf : ∀ h, IsAffine fun x => f x h) (hg : ∀ h, IsAffine fun x => g x h) :
    IsAffine fun x => if h : c then f x h else g x h := by
  split_ifs with h
  exacts [hf h, hg h]

section Matrix
variable {I J : Type} [Fintype I] [Finite J]

@[fun_prop] theorem IsAffine.const_dotProduct (a : I → F2) {f : α → I → F2} (h : IsAffine f) :
    IsAffine fun x => a ⬝ᵥ f x := .sum _ fun i => ((IsAffine.apply i).comp h).const_mul _

@[fun_prop] theorem IsAffine.dotProduct_const (a : I → F2) {f : α → I → F2} (h : IsAffine f) :
    IsAffine fun x => f x ⬝ᵥ a := .sum _ fun i => ((IsAffine.apply i).comp h).mul_const _

@[fun_prop] theorem IsAffine.const_mulVec (A : Matrix J I F2) {f : α → I → F2} (h : IsAffine f) :
    IsAffine fun x => A.mulVec (f x) := .pi fun j => h.const_dotProduct (A j)

@[fun_prop] theorem IsAffine.vecMul_const (A : Matrix I J F2) {f : α → I → F2} (h : IsAffine f) :
    IsAffine fun x => A.vecMul (f x) := .pi fun j => h.dotProduct_const (A · j)

@[fun_prop] theorem IsAffine.mulVec_const (a : I → F2) {f : α → Matrix J I F2} (h : IsAffine f) :
    IsAffine fun x => (f x).mulVec a :=
  .pi fun j => IsAffine.dotProduct_const a (f := fun x i => f x j i) fun p => h ⟨j, p⟩

@[fun_prop] theorem IsAffine.const_vecMul (a : I → F2) {f : α → Matrix I J F2} (h : IsAffine f) :
    IsAffine fun x => (f x).vecMul a :=
  .pi fun j => IsAffine.const_dotProduct a (f := fun x i => f x i j) fun p => h ⟨p.1, j, p.2⟩

end Matrix

@[fun_prop] theorem IsAffine.const_smul [AddCommGroup β] [LinearBits β] [Module F2 β] (c : F2) {f : α → β}
    (h : IsAffine f) : IsAffine fun x => c • f x :=
  (IsAffine.of_additive (smul_add c)).comp h

/-- The choice, fixed by `o`, of a letter of the affine map `f` or of the value of the affine map `c` is affine. -/
@[fun_prop] theorem IsAffine.elim {ι : Type} [Finite ι] (o : Option ι) {c : α → β} {f : α → ι → β} (hc : IsAffine c)
    (hf : IsAffine f) : IsAffine fun x => o.elim (c x) (f x) := by
  cases o with
  | none => exact hc
  | some i => exact (IsAffine.apply i).comp hf

@[fun_prop] theorem IsAffine.affForm {I : Type} [Fintype I] (c : Option I → F2) {z : α → I → F2} (hz : IsAffine z) :
    IsAffine fun x => affForm c (z x) :=
  .sum _ fun i => .const_mul _ (.elim i (.const 1) hz)

/-- Any function whose argument is a one-hot value is affine. -/
theorem IsAffine.of_hot {ν : Type} [Finite ν] (f : Hot ν → β) : IsAffine f := fun j => by
  classical
  let _ : Fintype ν := inferInstanceAs (Fintype (Idx (Hot ν)))
  refine (isAffine_iff (f := fun x => Bits.bit j (f x))).2 ⟨0, fun i => Bits.bit j (f i), fun x => ?_⟩ ()
  change _ = 0 + ∑ i : Hot ν, bit j (f i) * if x = i then 1 else 0
  simp

/-- Any function whose input is a single bit is affine. -/
theorem IsAffine.of_F2 (f : F2 → β) : IsAffine f := fun j =>
  (isAffine_iff (f := fun x => Bits.bit j (f x))).2 ⟨Bits.bit j (f 0), fun _ => Bits.bit j (f 0) + Bits.bit j (f 1),
    fun x => by simpa [card_idx] using F2.apply_eq (fun x => Bits.bit j (f x)) x⟩ ()

/-- The value of an affine function at a point plus a finite sum of points. -/
theorem IsAffine.apply_add_sum [AddCommGroup α] [LinearBits α] {P : Type} [Fintype P] {f : α → F2}
    (h : IsAffine f) (x : α) (z : P → α) : f (x + ∑ p, z p) = f x + ∑ p, (f (z p) + f 0) := by
  obtain ⟨c, a, e⟩ := isAffine_iff.1 h
  have linear (y : α) : f y + f 0 = ∑ i, a i * bit i y := by
    simp [e, bit_zero, add_right_comm c _ c, CharTwo.add_self_eq_zero]
  simp only [linear]
  simp only [e, LinearBits.bit_add, bit_sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  rw [Finset.sum_comm]

/-- An affine function on pairs splits as an affine function of the first component plus one of the second. -/
theorem IsAffine.exists_add {f : α × β → F2} (h : IsAffine f) :
    ∃ (f₁ : α → F2) (f₂ : β → F2), IsAffine f₁ ∧ IsAffine f₂ ∧ ∀ a c, f (a, c) = f₁ a + f₂ c := by
  obtain ⟨b, w, hw⟩ := isAffine_iff.1 h
  refine ⟨_, _, isAffine_iff.2 ⟨b, fun i => w (.inl i), fun _ => rfl⟩,
    isAffine_iff.2 ⟨0, fun j => w (.inr j), fun _ => rfl⟩, fun a c => ?_⟩
  rw [hw, zero_add, add_assoc]
  congr 1
  convert Fintype.sum_sum_type fun i : Idx α ⊕ Idx β => w i * bit (α := α × β) i (a, c) <;> rfl

end Affine

end Complexity
