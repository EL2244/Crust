import Shared.Algebra.Groups.Permutations
import Shared.Algebra.Groups.Primitive

/-!
# The alternating group and 3-cycles

Any family of 3-cycles whose supports connect all points generates the alternating group, which sends any `n - 2` distinct
points to any others.
-/

open Finset Nat
open scoped commutatorElement

variable {α : Type*} [DecidableEq α]

namespace Equiv.Perm

variable {σ τ : Perm α} {a b c : α} {H : Subgroup (Perm α)}

/-! ## 3-cycles -/

/-- For distinct points, the cycle `a ↦ b ↦ c ↦ a`. -/
def threeCycle (a b c : α) : Perm α := swap a b * swap b c

theorem threeCycle_apply (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : α) :
    threeCycle a b c x = if x = a then b else if x = b then c else if x = c then a else x := by
  simp only [threeCycle, mul_apply, swap_apply_def]; grind

theorem threeCycle_inv (a b c : α) : (threeCycle a b c)⁻¹ = threeCycle c b a := by
  rw [threeCycle, threeCycle, mul_inv_rev, swap_inv, swap_inv, swap_comm b c, swap_comm a b]

theorem threeCycle_rotate (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : threeCycle a b c = threeCycle b c a := by
  ext x; rw [threeCycle_apply hab hac hbc, threeCycle_apply hbc hab.symm hac.symm]; grind

theorem conj_threeCycle (σ : Perm α) (a b c : α) : σ * threeCycle a b c * σ⁻¹ = threeCycle (σ a) (σ b) (σ c) := by
  simp only [threeCycle, swap_apply_apply, mul_assoc, inv_mul_cancel_left]

variable [Fintype α]

theorem support_threeCycle (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (threeCycle a b c).support = {a, b, c} := by
  ext x; simp only [mem_support, threeCycle_apply hab hac hbc, mem_insert, mem_singleton]; grind

theorem isThreeCycle_threeCycle (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (threeCycle a b c).IsThreeCycle := by
  simp [← card_support_eq_three_iff, support_threeCycle, hab, hac, hbc]

theorem isThreeCycle_iff : σ.IsThreeCycle ↔ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ = threeCycle a b c := by
  refine ⟨fun h => ?_, fun ⟨a, b, c, hab, hac, hbc, e⟩ => e ▸ isThreeCycle_threeCycle hab hac hbc⟩
  obtain ⟨a, b, c, hab, hac, hbc, e⟩ := card_eq_three.1 h.card_support
  have hs (x : α) : σ x ≠ x ↔ x = a ∨ x = b ∨ x = c := by rw [← mem_support, e]; simp
  clear e h
  wlog h : σ a = b generalizing b c
  · have ha := (hs a).2 (.inl rfl)
    exact this c b hac hab hbc.symm (fun x => by rw [hs, or_comm (a := x = b)])
      ((((hs _).1 (σ.injective.ne ha)).resolve_left ha).resolve_left h)
  have moved (x : α) (hx : x = a ∨ x = b ∨ x = c) : σ x ≠ x ∧ (σ x = a ∨ σ x = b ∨ σ x = c) :=
    ⟨(hs x).2 hx, (hs _).1 (σ.injective.ne ((hs x).2 hx))⟩
  have hc : σ c = a := by have := moved c (by simp); have := σ.injective.ne hac; clear hs moved; grind
  have hb : σ b = c := by have := moved b (by simp); have := σ.injective.ne hbc; clear hs moved; grind
  refine ⟨a, b, c, hab, hac, hbc, Equiv.ext fun x => ?_⟩
  have := hs x
  rw [threeCycle_apply hab hac hbc]
  clear hs moved
  grind

theorem IsThreeCycle.conj (h : σ.IsThreeCycle) (τ : Perm α) : (τ * σ * τ⁻¹).IsThreeCycle :=
  card_support_eq_three_iff.1 (card_support_conj.trans h.card_support)

/-- If the supports of two permutations have exactly one point in common, their commutator is a 3-cycle. -/
theorem isThreeCycle_commutatorElement (h : σ.support ∩ τ.support = {a}) : ⁅σ, τ⁆.IsThreeCycle := by
  have hs (x : α) : σ x ≠ x ∧ τ x ≠ x ↔ x = a := by simpa using Finset.ext_iff.1 h x
  obtain ⟨hσ, hτ⟩ := (hs a).2 rfl
  have h₁ : τ (σ a) = σ a := by by_contra e; exact hσ ((hs _).1 ⟨σ.injective.ne hσ, e⟩)
  have h₂ : σ (τ a) = τ a := by by_contra e; exact hτ ((hs _).1 ⟨e, τ.injective.ne hτ⟩)
  have hne : σ a ≠ τ a := fun e => hσ (τ.injective (h₁.trans e))
  suffices e : ⁅σ, τ⁆ = threeCycle a (σ a) (τ a) from e ▸ isThreeCycle_threeCycle hσ.symm hτ.symm hne
  show σ * τ * σ⁻¹ * τ⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  ext x
  simp only [mul_apply, threeCycle_apply hσ.symm hτ.symm hne]
  have := hs x
  have := hs (σ x)
  have := hs (τ x)
  have := σ.injective
  have := τ.injective
  clear hs h
  grind

/-! ## Generating the alternating group -/

/-- A subgroup that contains all 3-cycles contains the alternating group. -/
theorem alternatingGroup_le_of_threeCycle_mem (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → threeCycle a b c ∈ H) :
    alternatingGroup α ≤ H := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := isThreeCycle_iff.1 hσ
  exact h a b c hab hac hbc

/-- `a` and `b` are equal, or some 3-cycle in `H` moves both. -/
def ThreeCycleLinked (H : Subgroup (Perm α)) (a b : α) : Prop := a = b ∨ ∃ σ ∈ H, σ.IsThreeCycle ∧ σ a ≠ a ∧ σ b ≠ b

theorem ThreeCycleLinked.exists_threeCycle_mem (h : ThreeCycleLinked H a b) (hab : a ≠ b) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ threeCycle a b c ∈ H := by
  obtain ⟨σ, h₁, hσ, ha, hb⟩ := h.resolve_left hab
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := isThreeCycle_iff.1 hσ
  have h₂ := threeCycle_rotate hxy hxz hyz ▸ h₁
  have h₃ := threeCycle_rotate hyz hxy.symm hxz.symm ▸ h₂
  have rev {x y z : α} (h : threeCycle x y z ∈ H) : threeCycle z y x ∈ H := threeCycle_inv x y z ▸ H.inv_mem h
  rw [← mem_support, support_threeCycle hxy hxz hyz, mem_insert, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try exact (hab rfl).elim
  exacts [⟨_, hxz, hyz, h₁⟩, ⟨_, hxy, hyz.symm, rev h₂⟩, ⟨_, hyz, hxz, rev h₃⟩, ⟨_, hxy.symm, hxz.symm, h₂⟩,
    ⟨_, hyz.symm, hxy, h₃⟩, ⟨_, hxz.symm, hxy.symm, rev h₁⟩]

/-- If 3-cycles of `H` link `a` to `b` and to `c`, then `H` contains the 3-cycle on these three points. -/
theorem ThreeCycleLinked.threeCycle_mem (hb : ThreeCycleLinked H a b) (hc : ThreeCycleLinked H a c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : threeCycle a b c ∈ H := by
  have rev {x y z : α} (h : threeCycle x y z ∈ H) : threeCycle z y x ∈ H := threeCycle_inv x y z ▸ H.inv_mem h
  have conj {σ : Perm α} {x y z : α} (hσ : σ ∈ H) (h : threeCycle x y z ∈ H) : threeCycle (σ x) (σ y) (σ z) ∈ H :=
    conj_threeCycle σ x y z ▸ mul_mem (mul_mem hσ h) (inv_mem hσ)
  have shared {a b c x : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x)
      (h : threeCycle a b x ∈ H) (h' : threeCycle a c x ∈ H) : threeCycle a b c ∈ H := by
    simpa [threeCycle_apply hac hax hcx, hab.symm, hbc, hbx, hax.symm, hcx.symm] using rev (conj h' h)
  obtain ⟨x, hax, hbx, hx⟩ := hb.exists_threeCycle_mem hab
  obtain ⟨y, hay, hcy, hy⟩ := hc.exists_threeCycle_mem hac
  by_cases hcx : c = x
  · rwa [hcx]
  by_cases hby : b = y
  · subst hby; exact threeCycle_rotate hab hac hbc ▸ rev hy
  by_cases hxy : x = y
  · subst hxy; exact shared hab hac hbc hax hbx hcx hx hy
  have h : threeCycle c b x ∈ H := by
    simpa [threeCycle_apply hac hay hcy, hab.symm, hbc, hby, hax.symm, Ne.symm hcx, hxy] using conj hy hx
  rw [threeCycle_rotate hab hac hbc]
  exact shared hbc hab.symm hac.symm hbx hcx hax (threeCycle_rotate hbx.symm (Ne.symm hcx) hbc ▸ rev h)
    (threeCycle_rotate hbx.symm hax.symm hab.symm ▸ rev hx)

theorem equivalence_threeCycleLinked (H : Subgroup (Perm α)) : Equivalence (ThreeCycleLinked H) := by
  have symm {a b : α} (h : ThreeCycleLinked H a b) : ThreeCycleLinked H b a :=
    h.imp Eq.symm fun ⟨σ, hH, h, ha, hb⟩ => ⟨σ, hH, h, hb, ha⟩
  refine ⟨fun _ => .inl rfl, symm, fun {a b c} h h' => ?_⟩
  by_cases hba : b = a
  · rwa [← hba]
  by_cases hbc : b = c
  · rwa [← hbc]
  refine or_iff_not_imp_left.2 fun hac =>
    ⟨_, (symm h).threeCycle_mem h' hba hbc hac, isThreeCycle_threeCycle hba hbc hac, ?_⟩
  rw [← mem_support, ← mem_support, support_threeCycle hba hbc hac]
  simp

/-- 3-cycles whose supports connect all the points generate the alternating group. -/
theorem alternatingGroup_le_of_threeCycle_connected (h : ∀ a b, Relation.ReflTransGen (ThreeCycleLinked H) a b) :
    alternatingGroup α ≤ H := by
  have linked (a b : α) : ThreeCycleLinked H a b := by
    induction h a b with
    | refl => exact .inl rfl
    | tail _ h ih => exact (equivalence_threeCycleLinked H).trans ih h
  exact alternatingGroup_le_of_threeCycle_mem fun a b c => (linked a b).threeCycle_mem (linked a c)

end Equiv.Perm

/-! ## Transitivity -/

open Equiv Equiv.Perm

variable [Fintype α]

/-- On all but two points, any permutation agrees with an even one. -/
theorem alternatingGroup.exists_eqOn (σ : Perm α) {s : Finset α} (hs : #s + 2 ≤ Fintype.card α) :
    ∃ τ ∈ alternatingGroup α, ∀ x ∈ s, τ x = σ x := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < #sᶜ by rw [card_compl]; omega)
  rcases Int.units_eq_one_or (sign σ) with h | h
  · exact ⟨σ, mem_alternatingGroup.2 h, fun _ _ => rfl⟩
  · refine ⟨σ * swap a b, by simp [h, hab], fun x hx => congrArg σ (swap_apply_of_ne_of_ne ?_ ?_)⟩
    exacts [fun e => mem_compl.1 ha (e ▸ hx), fun e => mem_compl.1 hb (e ▸ hx)]

/-- The alternating group sends any `n - 2` distinct points to any others. -/
theorem alternatingGroup.exists_extending_pair {ι : Type*} [Fintype ι] (h : Fintype.card ι + 2 ≤ Fintype.card α)
    {x y : ι → α} (hx : x.Injective) (hy : y.Injective) : ∃ σ ∈ alternatingGroup α, ∀ i, σ (x i) = y i := by
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair x y hx hy
  obtain ⟨τ, hτ, e⟩ := exists_eqOn σ (s := univ.image x) (by rwa [card_image_of_injective _ hx])
  exact ⟨τ, hτ, fun i => (e _ (mem_image_of_mem x (mem_univ i))).trans (hσ i)⟩

theorem alternatingGroup.isPretransitive_embedding {ι : Type*} [Fintype ι] (h : Fintype.card ι + 2 ≤ Fintype.card α) :
    MulAction.IsPretransitive (alternatingGroup α) (ι ↪ α) :=
  ⟨fun x y => let ⟨σ, hσ, e⟩ := exists_extending_pair h x.injective y.injective; ⟨⟨σ, hσ⟩, Function.Embedding.ext e⟩⟩

theorem alternatingGroup.isMultiplyPretransitive_of_le {k : ℕ} (h : k + 2 ≤ Fintype.card α) :
    MulAction.IsMultiplyPretransitive (alternatingGroup α) α k := isPretransitive_embedding (by simpa using h)
