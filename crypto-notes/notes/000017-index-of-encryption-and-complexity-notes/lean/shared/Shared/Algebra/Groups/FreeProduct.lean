import Shared.Algebra.Groups.FreeGroup

/-!
# The free product of two groups

Every element of `A ∗ B` is an alternating product of nontrivial elements of the two factors. The kernel of the map onto
`A × B` is free on the commutators `⁅a, b⁆` with `a ≠ 1` and `b ≠ 1`.
-/

open scoped commutatorElement

namespace Monoid.Coprod

variable {A B G : Type*} [Group A] [Group B] [Group G]

/-! ## Alternating words -/

/-- No letter is `1`, and neighbouring letters come from different factors. -/
def IsAlternating (w : List (A ⊕ B)) : Prop :=
  (∀ l ∈ w, l ≠ .inl 1 ∧ l ≠ .inr 1) ∧ w.IsChain fun l l' => l.isLeft ≠ l'.isLeft

@[simp] theorem isAlternating_nil : IsAlternating ([] : List (A ⊕ B)) := ⟨by simp, .nil⟩

theorem isAlternating_cons {l : A ⊕ B} {w : List (A ⊕ B)} : IsAlternating (l :: w) ↔
    (l ≠ .inl 1 ∧ l ≠ .inr 1) ∧ (∀ l' ∈ w.head?, l.isLeft ≠ l'.isLeft) ∧ IsAlternating w := by
  rw [IsAlternating, IsAlternating, List.forall_mem_cons, List.isChain_cons]; tauto

theorem exists_isAlternating (x : A ∗ B) : ∃ w, IsAlternating w ∧ (w.map (Sum.elim inl inr)).prod = x := by
  induction x using induction_on' with
  | one => exact ⟨[], by simp⟩
  | inl_mul a x ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    induction w generalizing a with
    | nil => by_cases h : a = 1; exacts [⟨[], by simp [h]⟩, ⟨[.inl a], by simp [isAlternating_cons, h]⟩]
    | cons l w ih =>
      obtain a' | b := l
      · simpa [mul_assoc] using ih (a * a') (isAlternating_cons.1 hw).2.2
      by_cases h : a = 1
      exacts [⟨_, hw, by simp [h]⟩, ⟨.inl a :: _, isAlternating_cons.2 ⟨by simpa using h, by simp, hw⟩, rfl⟩]
  | inr_mul b x ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    induction w generalizing b with
    | nil => by_cases h : b = 1; exacts [⟨[], by simp [h]⟩, ⟨[.inr b], by simp [isAlternating_cons, h]⟩]
    | cons l w ih =>
      obtain a | b' := l
      swap
      · simpa [mul_assoc] using ih (b * b') (isAlternating_cons.1 hw).2.2
      by_cases h : b = 1
      exacts [⟨_, hw, by simp [h]⟩, ⟨.inr b :: _, isAlternating_cons.2 ⟨by simpa using h, by simp, hw⟩, rfl⟩]

/-- Two subgroups generate their free product if no nonempty alternating word has the value `1`. -/
theorem lift_injective {f : A →* G} {g : B →* G}
    (h : ∀ w, IsAlternating w → (w.map (Sum.elim f g)).prod = 1 → w = []) : Function.Injective (lift f g) := by
  refine (injective_iff_map_eq_one _).2 fun x e => ?_
  obtain ⟨w, hw, rfl⟩ := exists_isAlternating x
  rw [map_list_prod, List.map_map, show ⇑(lift f g) ∘ Sum.elim inl inr = Sum.elim f g by ext (_ | _) <;> simp] at e
  rw [h w hw e]; rfl

/-! ## The kernel of the map onto the direct product -/

variable (A B) in
/-- Sends the free generator `(a, b)` to the commutator of `a` and `b`. -/
def ofCommutators : FreeGroup ({a : A // a ≠ 1} × {b : B // b ≠ 1}) →* A ∗ B :=
  FreeGroup.lift fun p => ⁅(inl p.1.1 : A ∗ B), (inr p.2.1 : A ∗ B)⁆

@[simp] theorem ofCommutators_of (p : {a : A // a ≠ 1} × {b : B // b ≠ 1}) :
    ofCommutators A B (.of p) = ⁅(inl p.1.1 : A ∗ B), (inr p.2.1 : A ∗ B)⁆ := FreeGroup.lift_apply_of

open Classical in
private noncomputable def gen (a : A) (b : B) : FreeGroup ({a : A // a ≠ 1} × {b : B // b ≠ 1}) :=
  if h : a ≠ 1 ∧ b ≠ 1 then .of (⟨a, h.1⟩, ⟨b, h.2⟩) else 1

private theorem ofCommutators_gen (a : A) (b : B) : ofCommutators A B (gen a b) = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆ := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [gen, ha, hb]

/-- A triple `(w, a, b)` stands for the product `w a b`, and `x` acts on triples as multiplication by `x⁻¹` on the right. -/
private theorem exists_action : ∃ ρ : A ∗ B →* Equiv.Perm (FreeGroup ({a : A // a ≠ 1} × {b : B // b ≠ 1}) × A × B),
    (∀ c w a b, ρ (inl c) (w, a, b) = (w * gen a b * (gen (a * c⁻¹) b)⁻¹, a * c⁻¹, b)) ∧
      ∀ c w a b, ρ (inr c) (w, a, b) = (w, a, b * c⁻¹) := by
  let f (c : A) (p : FreeGroup ({a : A // a ≠ 1} × {b : B // b ≠ 1}) × A × B) :=
    (p.1 * gen p.2.1 p.2.2 * (gen (p.2.1 * c⁻¹) p.2.2)⁻¹, p.2.1 * c⁻¹, p.2.2)
  let g (c : B) (p : FreeGroup ({a : A // a ≠ 1} × {b : B // b ≠ 1}) × A × B) := (p.1, p.2.1, p.2.2 * c⁻¹)
  refine ⟨lift (.mk' (fun c => ⟨f c, f c⁻¹, fun p => by simp [f], fun p => by simp [f]⟩) fun c d => Equiv.ext fun p => ?_)
    (.mk' (fun c => ⟨g c, g c⁻¹, fun p => by simp [g], fun p => by simp [g]⟩) fun c d => Equiv.ext fun p => ?_), ?_, ?_⟩
  · simp [f, mul_assoc]
  · simp [g, mul_assoc]
  · intros; rw [lift_apply_inl]; rfl
  · intros; rw [lift_apply_inr]; rfl

/-- The nontrivial commutators generate freely. -/
theorem ofCommutators_injective : Function.Injective (ofCommutators A B) := by
  obtain ⟨ρ, hl, hr⟩ := exists_action (A := A) (B := B)
  have key (w) : ∀ v, ρ (ofCommutators A B w) (v, 1, 1) = (v * w⁻¹, 1, 1) := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of p =>
      intro v
      rw [ofCommutators_of, commutatorElement_def, ← map_inv (inl : A →* A ∗ B), ← map_inv (inr : B →* A ∗ B)]
      simp only [map_mul, Equiv.Perm.mul_apply, hl, hr]
      simp [gen, p.1.2, p.2.2]
    | inv_of p h => intro v; rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, h]; simp
    | mul x y hx hy => intro v; rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_inv_rev, mul_assoc]
  exact (injective_iff_map_eq_one _).2 fun w e => by simpa [e] using congrArg Prod.fst (key w 1)

/-- The commutators generate the kernel of the map onto the direct product. -/
theorem range_ofCommutators : (ofCommutators A B).range = toProd.ker := by
  have le : (ofCommutators A B).range ≤ toProd.ker := by
    rw [ofCommutators, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    simp [commutatorElement_def]
  have form (x : A ∗ B) : ∀ w a b, ∃ w' a' b',
      ofCommutators A B w * inl a * inr b * x = ofCommutators A B w' * inl a' * inr b' := by
    induction x using induction_on with
    | inl c =>
      exact fun w a b => ⟨w * gen a b * (gen (a * c) b)⁻¹, a * c, b, by simp [ofCommutators_gen, commutatorElement_def, mul_assoc]⟩
    | inr c => exact fun w a b => ⟨w, a, b * c, by simp [mul_assoc]⟩
    | mul x y hx hy =>
      intro w a b
      obtain ⟨w', a', b', e⟩ := hx w a b
      rw [← mul_assoc, e]
      exact hy w' a' b'
  refine le.antisymm fun x hx => ?_
  obtain ⟨w, a, b, e⟩ := form x 1 1 1
  simp only [map_one, one_mul] at e
  have hw : toProd (ofCommutators A B w) = 1 := le ⟨w, rfl⟩
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by simpa [e, hw] using hx
  exact ⟨w, by simp [e]⟩

end Monoid.Coprod
