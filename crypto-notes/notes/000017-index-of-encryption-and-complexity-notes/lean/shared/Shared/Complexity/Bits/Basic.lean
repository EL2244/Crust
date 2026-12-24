import Shared.Complexity.Math.F2

/-! Encodings of types by bits, the lengths of these encodings, and spaces of bit strings. -/

noncomputable section

namespace Complexity

variable {α β γ : Type}

noncomputable instance [Bits α] : Fintype (Idx α) := Fintype.ofFinite _

/-- The vector of all bits of `x`. -/
def bits [Bits α] (x : α) : Idx α → F2 := fun i => bit i x

/-- The pullback of an encoding along a map (a definition, meant for local instances). -/
@[reducible] def Bits.comap [Bits β] (e : α → β) : Bits α := ⟨Idx β, fun i x => bit i (e x)⟩

/-- An element is determined by its bits. -/
class Faithful (α : Type) [Bits α] : Prop where
  inj : Function.Injective (bits : α → Idx α → F2)

@[simp] theorem len_comap [Bits β] (e : α → β) : @len α (Bits.comap e) = len β := rfl

/-- A space of bit strings: a type whose bits are additive and serve as coordinates. -/
class LinearBits (α : Type) [AddCommGroup α] [Bits α] : Prop extends Faithful α where
  bit_add : ∀ (i : Idx α) (x y : α), bit i (x + y) = bit i x + bit i y
  surj : Function.Surjective (bits : α → Idx α → F2)

instance : LinearBits F2 :=
  { inj := fun _ _ h => congrFun h (), bit_add := fun _ _ _ => rfl, surj := fun v => ⟨v (), rfl⟩ }

instance : Faithful Unit := ⟨fun _ _ _ => rfl⟩
instance : Faithful Bool := ⟨fun a b h => by
  have h : (if a then (1 : F2) else 0) = if b then 1 else 0 := congrFun h ()
  revert h
  cases a <;> cases b <;> decide⟩
instance [Bits α] [Bits β] [Faithful α] [Faithful β] : Faithful (α × β) :=
  ⟨fun _ _ h => Prod.ext (Faithful.inj (funext fun i => congrFun h (.inl i)))
    (Faithful.inj (funext fun i => congrFun h (.inr i)))⟩

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i, Bits (α i)] [∀ i, Faithful (α i)] : Faithful (∀ i, α i) :=
  ⟨fun _ _ h => funext fun i => Faithful.inj (funext fun j => congrFun h ⟨i, j⟩)⟩

instance [AddCommGroup α] [AddCommGroup β] [Bits α] [Bits β] [LinearBits α] [LinearBits β] :
    LinearBits (α × β) :=
  { bit_add := by
      rintro (i | i) x y
      · exact LinearBits.bit_add i x.1 y.1
      · exact LinearBits.bit_add i x.2 y.2
    surj := fun v => by
      obtain ⟨a, ha⟩ := LinearBits.surj (α := α) fun i => v (.inl i)
      obtain ⟨b, hb⟩ := LinearBits.surj (α := β) fun i => v (.inr i)
      refine ⟨(a, b), funext ?_⟩
      rintro (i | i)
      · exact congrFun ha i
      · exact congrFun hb i }

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i, AddCommGroup (α i)] [∀ i, Bits (α i)] [∀ i, LinearBits (α i)] :
    LinearBits (∀ i, α i) :=
  { bit_add := fun p x y => LinearBits.bit_add p.2 (x p.1) (y p.1)
    surj := fun v => by
      choose a ha using fun i => LinearBits.surj (α := α i) fun j => v ⟨i, j⟩
      exact ⟨a, funext fun p => congrFun (ha p.1) p.2⟩ }

instance {m n : Type} [Finite m] [Finite n] [Bits α] [Faithful α] : Faithful (Matrix m n α) :=
  inferInstanceAs (Faithful (m → n → α))
instance {m n : Type} [Finite m] [Finite n] [AddCommGroup α] [Bits α] [LinearBits α] : LinearBits (Matrix m n α) :=
  inferInstanceAs (LinearBits (m → n → α))

/-- The one-hot encoding of a finite type, with one bit per element. -/
def Hot (ν : Type) : Type := ν
instance {ν : Type} [h : Fintype ν] : Fintype (Hot ν) := h
instance {ν : Type} [h : DecidableEq ν] : DecidableEq (Hot ν) := h
instance {ν : Type} [h : Nonempty ν] : Nonempty (Hot ν) := h

theorem exists_code (ν : Type) [Finite ν] {k : ℕ} (h : Nat.card ν ≤ 2 ^ k) :
    ∃ e : ν → Fin k → F2, Function.Injective e := by
  have := Fintype.ofFinite ν
  have hcard : Fintype.card ν ≤ Fintype.card (Fin k → F2) := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

open Classical in
noncomputable instance {ν : Type} [Finite ν] : Bits (Hot ν) := ⟨ν, fun i x => if x = i then 1 else 0⟩

instance {ν : Type} [Finite ν] : Faithful (Hot ν) :=
  ⟨fun x y h => by
    classical
    have hy : (if x = y then (1 : F2) else 0) = if y = y then 1 else 0 := congrFun h y
    by_contra hne
    simp [hne] at hy⟩

@[simp] theorem bit_F2 (i : Idx F2) (b : F2) : bit i b = b := rfl
@[simp] theorem len_F2 : len F2 = 1 := Nat.card_unique (α := Unit)
@[simp] theorem bit_bool (i : Idx Bool) (b : Bool) : bit i b = if b then 1 else 0 := rfl
@[simp] theorem len_bool : len Bool = 1 := Nat.card_unique (α := Unit)
@[simp] theorem len_unit : len Unit = 0 := Nat.card_of_isEmpty (α := Empty)
@[simp] theorem len_prod [Bits α] [Bits β] : len (α × β) = len α + len β := Nat.card_sum (α := Idx α) (β := Idx β)
@[simp] theorem len_fun {ι : Type} [Fintype ι] [Bits α] : len (ι → α) = Fintype.card ι * len α := by
  have : len (ι → α) = ∑ _ : ι, len α := Nat.card_sigma (β := fun _ : ι => Idx α)
  simpa using this

@[simp] theorem len_matrix {m n β : Type} [Fintype m] [Fintype n] [Bits β] :
    len (Matrix m n β) = Fintype.card m * (Fintype.card n * len β) := (len_fun (α := n → β)).trans (by rw [len_fun])

theorem len_pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Bits (α i)] : len (∀ i, α i) = ∑ i, len (α i) :=
  Nat.card_sigma (β := fun i => Idx (α i))

@[simp] theorem len_hot {ν : Type} [Fintype ν] : len (Hot ν) = Fintype.card ν := Nat.card_eq_fintype_card (α := ν)
theorem card_idx [Bits α] : Fintype.card (Idx α) = len α := Nat.card_eq_fintype_card.symm
theorem card_le_two_pow_len [Bits α] [Faithful α] [Fintype α] : Fintype.card α ≤ 2 ^ len α := by
  classical
  simpa [card_idx] using Fintype.card_le_of_injective _ (Faithful.inj (α := α))

theorem card_eq_two_pow_len [AddCommGroup α] [Bits α] [LinearBits α] [Fintype α] :
    Fintype.card α = 2 ^ len α := by
  classical
  simpa [card_idx] using Fintype.card_of_bijective (f := bits (α := α)) ⟨Faithful.inj, LinearBits.surj⟩

/-- The coordinate isomorphism of a space of bit strings. -/
noncomputable def bitsEquiv (α : Type) [AddCommGroup α] [Bits α] [LinearBits α] : α ≃+ (Idx α → F2) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' bits fun x y => funext fun i => LinearBits.bit_add i x y)
    ⟨Faithful.inj, LinearBits.surj⟩

section Linear
variable [Bits β]

theorem bit_zero [AddCommGroup β] [LinearBits β] (j : Idx β) : bit j (0 : β) = 0 :=
  congrFun (map_zero (bitsEquiv β)) j

theorem LinearBits.add_self [AddCommGroup β] [LinearBits β] (x : β) : x + x = 0 :=
  Faithful.inj (funext fun j => by simp [bits, LinearBits.bit_add, CharTwo.add_self_eq_zero, bit_zero])

theorem LinearBits.add_add_cancel_right [AddCommGroup β] [LinearBits β] (x y : β) : x + y + y = x := by
  rw [add_assoc, add_self, add_zero]

theorem LinearBits.add_add_cancel_left [AddCommGroup β] [LinearBits β] (x y : β) : x + (x + y) = y := by
  rw [← add_assoc, add_self, zero_add]

theorem LinearBits.add_add_cancel_middle [AddCommGroup β] [LinearBits β] (x y : β) : x + y + x = y := by
  rw [add_comm x, add_add_cancel_right]

theorem LinearBits.add_eq_zero [AddCommGroup β] [LinearBits β] {x y : β} : x + y = 0 ↔ x = y := by
  rw [← LinearBits.add_self y, add_left_inj]

theorem bit_sum [AddCommGroup β] [LinearBits β] {ι : Type} (s : Finset ι) (f : ι → β) (j : Idx β) :
    bit j (∑ i ∈ s, f i) = ∑ i ∈ s, bit j (f i) :=
  (congrFun (map_sum (bitsEquiv β) f s) j).trans (Finset.sum_apply j s _)

theorem bit_smul [AddCommGroup β] [LinearBits β] [Module F2 β] (j : Idx β) (c : F2) (y : β) :
    bit j (c • y) = c * bit j y := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · rw [zero_smul, zero_mul, bit_zero]
  · rw [one_smul, one_mul]

theorem bit_bitsEquiv_symm [AddCommGroup β] [LinearBits β] (j : Idx β) (v : Idx β → F2) :
    bit j ((bitsEquiv β).symm v) = v j :=
  congrFun ((bitsEquiv β).apply_symm_apply v) j

end Linear

/-- Testing equality one bit at a time. -/
theorem ite_eq_prod_bits [Bits β] [Faithful β] [DecidableEq β] (a b : β) :
    (if a = b then (1 : F2) else 0) = ∏ j, (bit j a + bit j b + 1) := by
  classical
  exact (if_congr Faithful.inj.eq_iff.symm rfl rfl).trans (F2.prod_add_add_one (bits a) (bits b)).symm

end Complexity
