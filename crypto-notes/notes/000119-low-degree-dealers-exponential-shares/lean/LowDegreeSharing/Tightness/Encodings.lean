import Shared.Algebra.MvPolynomial.Functions

/-!
# Putting schemes together

The schemes that meet the lower bound are built from small ones, each of which lets the coalitions of one family
recover a bit, hides it from those of another family, and promises nothing about the rest. There is one way to combine
them: encode the secret as several bits, and share each of those with a scheme of its own. Sizes add and degrees multiply.
-/

namespace LowDegreeSharing

open Finset Function

abbrev Bit := ZMod 2

/-- A randomized encoding of one bit. Each wire carries a polynomial of degree `d` in the secret and the random bits. -/
structure Encoding (Wire : Type) (d : ℕ) where
  Var : Type
  [finiteVar : Finite Var]
  wire : Wire → Bit → (Var → Bit) → Bit
  degree : ∀ w, HasDegreeLE (fun x : Option Var → Bit => wire w (x none) fun k => x (some k)) d

attribute [instance] Encoding.finiteVar

variable {ι W J : Type} {d e size size' : ℕ}

/-- The wires in `T` determine the secret. -/
def Encoding.Determines (E : Encoding W d) (T : Set W) : Prop :=
  ∀ s r s' r', (∀ w ∈ T, E.wire w s r = E.wire w s' r') → s = s'

/-- On the wires in `T`, a change of the secret can be undone by permuting the randomness. -/
def Encoding.Masks (E : Encoding W d) (T : Set W) : Prop :=
  ∀ s s', ∃ σ : (E.Var → Bit) → E.Var → Bit, Injective σ ∧ ∀ r, ∀ w ∈ T, E.wire w s' (σ r) = E.wire w s r

/-- The wires that a coalition sees: those of its members, and the public ones, which have no owner. -/
def seen (owner : W → Option ι) (A : Finset ι) : Set W := {w | ∀ i ∈ owner w, i ∈ A}

/-- A dealer of degree `d` can hand out `size` bits so that the coalitions in `Yes` recover the secret and those in `No`
learn nothing. -/
def Separable (d : ℕ) (Yes No : Set (Finset ι)) (size : ℕ) : Prop :=
  ∃ (W : Type) (_ : Finite W) (E : Encoding W d) (owner : W → Option ι), Nat.card W ≤ size ∧
    (∀ A ∈ Yes, E.Determines (seen owner A)) ∧ ∀ B ∈ No, E.Masks (seen owner B)

/-! ## Splitting a bit into a sum -/

section
variable [Fintype J] [DecidableEq J] (j₀ : J)

/-- Random bits whose sum is `s`. -/
def summand (s : Bit) (r : J → Bit) (j : J) : Bit := r j + if j = j₀ then s - ∑ k, r k else 0

theorem sum_summand (s : Bit) (r : J → Bit) : ∑ j, summand j₀ s r j = s := by simp [summand, sum_add_distrib]

theorem summand_add {s s' : Bit} (r t : J → Bit) (h : ∑ k, t k = s' - s) (j : J) :
    summand j₀ s' (r + t) j = summand j₀ s r j + t j := by
  simp only [summand, Pi.add_apply, sum_add_distrib, h]
  split_ifs <;> ring

theorem summand_degree {σ : Type} {s : (σ → Bit) → Bit} (hs : HasDegreeLE s 1) (r : J → σ) (j : J) :
    HasDegreeLE (fun x => summand j₀ (s x) (fun k => x (r k)) j) 1 := by
  refine (hasDegreeLE_apply _).add ?_
  split_ifs
  exacts [hs.sub (.sum fun k _ => hasDegreeLE_apply _), .const 0]

end

/-! ## The rules -/

namespace Separable

variable {Yes No Yes' No' : Set (Finset ι)}

theorem mono : Separable d Yes No size → Yes' ⊆ Yes → No' ⊆ No → Separable d Yes' No' size
  | ⟨W, finite, E, owner, short, yes, no⟩, hYes, hNo =>
    ⟨W, finite, E, owner, short, fun A h => yes A (hYes h), fun B h => no B (hNo h)⟩

theorem weaken : Separable d Yes No size → d ≤ e → size ≤ size' → Separable e Yes No size'
  | ⟨W, finite, E, owner, short, rest⟩, hd, hsize =>
    ⟨W, finite, ⟨E.Var, E.wire, fun w => (E.degree w).mono hd⟩, owner, short.trans hsize, rest⟩

/-- **Composition.** Encode the secret with `E`, and share each wire with fresh randomness. -/
theorem compose [Finite W] (E : Encoding W d) {Y N : W → Set (Finset ι)} (inner : ∀ w, Separable e (Y w) (N w) size)
    (hd : 1 ≤ d) (yes : ∀ A ∈ Yes, E.Determines {w | A ∈ Y w}) (no : ∀ B ∈ No, E.Masks {w | B ∉ N w}) :
    Separable (e * d) Yes No (Nat.card W * size) := by
  have := Fintype.ofFinite W
  choose V finite I owner short innerYes innerNo using inner
  let whole : Encoding (Σ w, V w) (e * d) :=
    { Var := E.Var ⊕ Σ w, (I w).Var
      wire v s r := (I v.1).wire v.2 (E.wire v.1 s fun k => r (.inl k)) fun k => r (.inr ⟨v.1, k⟩)
      degree v := ((I v.1).degree v.2).comp (w := fun x : Option (E.Var ⊕ Σ w, (I w).Var) → Bit => x)
        (g := fun x k => k.elim (E.wire v.1 (x none) fun k => x (some (.inl k))) fun k => x (some (.inr ⟨v.1, k⟩)))
        fun
        | none => (E.degree v.1).comp_affine (w := fun x : Option (E.Var ⊕ Σ w, (I w).Var) → Bit => x)
            (g := fun x k => x (k.map .inl)) fun _ => hasDegreeLE_apply _
        | some _ => (hasDegreeLE_apply _).mono hd }
  refine ⟨_, inferInstance, whole, fun v => owner v.1 v.2, ?_, fun A hA s r s' r' same => ?_, fun B hB s s' => ?_⟩
  · rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := W)]
    exact sum_le_card_nsmul _ _ _ fun w _ => short w
  · exact yes A hA s (r ∘ .inl) s' (r' ∘ .inl) fun w hw =>
      innerYes w A hw _ (fun k => r (.inr ⟨w, k⟩)) _ (fun k => r' (.inr ⟨w, k⟩)) fun v hv => same ⟨w, v⟩ hv
  · -- The outer permutation changes only wires that are hidden from `B`, and inner permutations undo these changes.
    obtain ⟨σ, injective, outer⟩ := no B hB s s'
    have undo (w : W) (a a' : Bit) : ∃ τ : ((I w).Var → Bit) → (I w).Var → Bit, Injective τ ∧
        ((B ∉ N w → a' = a) → ∀ r, ∀ v ∈ seen (owner w) B, (I w).wire v a' (τ r) = (I w).wire v a r) := by
      by_cases hidden : B ∈ N w
      · exact (innerNo w B hidden a a').imp fun τ h => ⟨h.1, fun _ => h.2⟩
      · exact ⟨id, injective_id, fun same _ _ _ => same hidden ▸ rfl⟩
    choose τ injective' undone using undo
    refine ⟨fun r => Sum.elim (σ (r ∘ .inl)) fun k =>
      τ k.1 (E.wire k.1 s (r ∘ .inl)) (E.wire k.1 s' (σ (r ∘ .inl))) (fun j => r (.inr ⟨k.1, j⟩)) k.2,
      fun r r' same => ?_, fun r v hv => undone v.1 _ _ (outer (r ∘ .inl) v.1) (fun j => r (.inr ⟨v.1, j⟩)) v.2 hv⟩
    have left : r ∘ .inl = r' ∘ .inl := injective (funext fun k => congrFun same (.inl k))
    ext (k | ⟨w, k⟩)
    · exact congrFun left k
    have right := fun j => congrFun same (.inr ⟨w, j⟩)
    simp only [Sum.elim_inr, left] at right
    exact congrFun (injective' _ _ _ (funext right)) k

/-- **Or.** Share the same secret several times. -/
theorem any [Finite J] (Y : J → Set (Finset ι)) (cover : ∀ A ∈ Yes, ∃ j, A ∈ Y j)
    (each : ∀ j, Separable d (Y j) No size) : Separable d Yes No (Nat.card J * size) := by
  refine (compose ⟨Empty, fun _ s _ => s, fun _ => hasDegreeLE_apply none⟩ each le_rfl ?_ ?_).weaken (mul_one d).le le_rfl
  · exact fun A hA s r s' r' same => (cover A hA).elim same
  · exact fun B hB s s' => ⟨id, injective_id, fun _ _ h => absurd hB h⟩

/-- **And.** Split the secret into a sum, and share the summands. -/
theorem all [Finite J] [Nonempty J] (N : J → Set (Finset ι)) (cover : ∀ B ∈ No, ∃ j, B ∈ N j)
    (each : ∀ j, Separable d Yes (N j) size) : Separable d Yes No (Nat.card J * size) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine (compose ⟨J, fun j s r => summand j₀ s r j, summand_degree j₀ (hasDegreeLE_apply none) some⟩ each le_rfl
    (fun A hA s r s' r' same => ?_) fun B hB s s' => ?_).weaken (mul_one d).le le_rfl
  · rw [← sum_summand j₀ s r, ← sum_summand j₀ s' r']
    exact sum_congr rfl fun j _ => same j hA
  · obtain ⟨j, missing⟩ := cover B hB
    refine ⟨(· + Pi.single j (s' - s)), add_left_injective _, fun r k hk => ?_⟩
    refine (summand_add j₀ (s := s) r _ (by simp) k).trans ?_
    rw [Pi.single_eq_of_ne (by rintro rfl; exact hk missing), add_zero]

/-- Give the secret to one party, or publish it. -/
theorem give (owner : Option ι) : Separable 1 {A | ∀ i ∈ owner, i ∈ A} {B | ¬∀ i ∈ owner, i ∈ B} 1 :=
  ⟨Unit, inferInstance, ⟨Empty, fun _ s _ => s, fun _ => hasDegreeLE_apply none⟩, fun _ => owner, by simp,
    fun _ hA _ _ _ _ same => same () hA, fun _ hB _ _ => ⟨id, injective_id, fun _ _ h => absurd h hB⟩⟩

/-- There is nothing to do if either family is empty. -/
theorem of_nonempty (hd : 1 ≤ d) (pos : 0 < size) (h : ∀ A ∈ Yes, ∀ B ∈ No, Separable d Yes No size) :
    Separable d Yes No size := by
  obtain rfl | ⟨A, hA⟩ := Yes.eq_empty_or_nonempty
  · exact (any (J := Empty) (d := d) (size := 0) Empty.elim (fun _ => False.elim) (·.elim)).weaken le_rfl (Nat.zero_le _)
  obtain rfl | ⟨B, hB⟩ := No.eq_empty_or_nonempty
  · exact ((give none).mono (by simp) (Set.empty_subset _)).weaken hd pos
  exact h A hA B hB

variable [Fintype ι]

/-- All the parties in `X` are needed. -/
theorem allOf (X : Finset ι) : Separable 1 {A | X ⊆ A} {B | ¬X ⊆ B} (Fintype.card ι + 1) := by
  refine (all (J := Option X) (fun j => {B | ¬∀ i ∈ j.map (·.1), i ∈ B}) (fun B hB => ?_)
    fun j => (give (j.map (·.1))).mono (fun A hA => ?_) subset_rfl).weaken le_rfl (by simpa using card_le_univ X)
  · obtain ⟨i, hX, hB⟩ := not_subset.1 hB
    exact ⟨some ⟨i, hX⟩, by simpa using hB⟩
  · cases j with
    | none => simp
    | some i => simpa using hA i.2

/-- Any party in `X` is enough. -/
theorem anyOf (X : Finset ι) : Separable 1 {A | ∃ i ∈ X, i ∈ A} {B | ∀ i ∈ X, i ∉ B} (Fintype.card ι + 1) := by
  refine (any (J := X) (fun i => {A | i.1 ∈ A}) ?_ fun i => (give (some i.1)).mono (by simp) fun B hB => ?_).weaken le_rfl
    (by simpa using Nat.le_succ_of_le (card_le_univ X))
  · exact fun A ⟨i, hX, hA⟩ => ⟨⟨i, hX⟩, hA⟩
  · simpa using hB i i.2

end Separable

end LowDegreeSharing
