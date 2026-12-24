import GraphIsomorphism.Groups.Thickness
import Shared.Algebra.Groups.AlternatingSimple
import Shared.Complexity.PermGroups.Restriction

/-!
# Groups that induce all 3-cycles

The algorithm recognizes an alternating group by its 3-cycles, so the facts about alternating groups are put in that
form here. Two of them do all the work: a 3-cycle is a commutator, and the alternating group is simple.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Equiv Finset PermGroups
open Equiv.Perm (ofSubtype threeCycle threeCycle_apply)
open scoped commutatorElement

variable {A X : Type} [Group A] [MulAction A X] {Δ Δ' U U' : Finset X} {c : Perm X} {z : X} {M Y : Subgroup A}

/-- If the action on `S` determines the action on `U`, then at most `|S|!` permutations of `U` are induced. -/
theorem card_induced_le_factorial {X' : Type} [MulAction A X'] {S : Finset X'} (inv : Invariant M S)
    (determines : ∀ g ∈ fixing M S, ∀ z ∈ U, g • z = z) : Nat.card (induced M U) ≤ (#S).factorial :=
  (isSection_induced_induced le_rfl inv determines).card_le.trans (by simpa using card_le_factorial (induced M S))

variable [DecidableEq X]

/-- `c` is a 3-cycle of points of `Δ`. -/
def IsCycleIn (Δ : Finset X) (c : Perm X) : Prop :=
  ∃ a ∈ Δ, ∃ b ∈ Δ, ∃ d ∈ Δ, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c = threeCycle a b d

theorem forall_isCycleIn {P : Perm X → Prop} :
    (∀ c, IsCycleIn Δ c → P c) ↔ ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ d ∈ Δ, a ≠ b → a ≠ d → b ≠ d → P (threeCycle a b d) :=
  ⟨fun h a ha b hb d hd ab ad bd => h _ ⟨a, ha, b, hb, d, hd, ab, ad, bd, rfl⟩,
    fun h _ ⟨a, ha, b, hb, d, hd, ab, ad, bd, eq⟩ => eq ▸ h a ha b hb d hd ab ad bd⟩

theorem isCycleIn_iff : IsCycleIn Δ c ↔ ∃ σ : Perm {p // p ∈ Δ}, σ.IsThreeCycle ∧ c = ofSubtype σ := by
  simp only [Perm.isThreeCycle_iff]
  constructor
  · rintro ⟨a, ha, b, hb, d, hd, ab, ad, bd, rfl⟩
    exact ⟨_, ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩, by simpa, by simpa, by simpa, rfl⟩, by simp [threeCycle]⟩
  · rintro ⟨_, ⟨a, b, d, ab, ad, bd, rfl⟩, rfl⟩
    exact ⟨a, a.2, b, b.2, d, d.2, by simpa, by simpa, by simpa, by simp [threeCycle]⟩

namespace IsCycleIn

theorem mono (h : IsCycleIn Δ c) (sub : Δ ⊆ Δ') : IsCycleIn Δ' c :=
  let ⟨a, ha, b, hb, d, hd, rest⟩ := h
  ⟨a, sub ha, b, sub hb, d, sub hd, rest⟩

theorem apply_of_notMem (h : IsCycleIn Δ c) (hz : z ∉ Δ) : c z = z := by
  obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd, rfl⟩ := h
  rw [threeCycle_apply ab ad bd]
  grind

theorem apply_mem (h : IsCycleIn Δ c) (hz : z ∈ Δ) : c z ∈ Δ := by
  obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd, rfl⟩ := h
  rw [threeCycle_apply ab ad bd]
  grind

/-- A 3-cycle is the square of its inverse. -/
theorem exists_square (h : IsCycleIn Δ c) : ∃ c', IsCycleIn Δ c' ∧ ∀ z, c' (c' z) = c z := by
  obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd, rfl⟩ := h
  refine ⟨_, ⟨a, ha, d, hd, b, hb, ad, ab, bd.symm, rfl⟩, fun z => ?_⟩
  simp only [threeCycle_apply ab ad bd, threeCycle_apply ad ab bd.symm]
  grind

/-- With two more points, a 3-cycle is a commutator of even permutations. -/
theorem exists_commutator (h : IsCycleIn Δ c) (five : 5 ≤ #Δ) :
    ∃ σ τ : alternatingGroup {p // p ∈ Δ}, c = ⁅ofSubtype σ.1, ofSubtype τ.1⁆ := by
  obtain ⟨c, three, rfl⟩ := isCycleIn_iff.1 h
  obtain ⟨σ, τ, eq⟩ := Perm.IsThreeCycle.mem_commutatorSet_alternatingGroup (by simpa)
    (g := ⟨c, three.mem_alternatingGroup⟩) three
  obtain rfl : ⁅σ.1, τ.1⁆ = c := congrArg Subtype.val eq
  exact ⟨σ, τ, map_commutatorElement ofSubtype σ.1 τ.1⟩

end IsCycleIn

/-- Every 3-cycle of `Δ` agrees on `U` with an element of `M`. -/
def Induces (M : Subgroup A) (Δ U : Finset X) : Prop := ∀ c, IsCycleIn Δ c → ∃ g ∈ M, ∀ z ∈ U, g • z = c z

theorem Induces.mono (h : Induces M Δ U) (le : M ≤ Y) (sub : U' ⊆ U) : Induces Y Δ U' := fun c hc =>
  let ⟨g, hg, eq⟩ := h c hc
  ⟨g, le hg, fun z hz => eq z (sub hz)⟩

theorem induces_iff_alternatingGroup_le : Induces M Δ Δ ↔ alternatingGroup {p // p ∈ Δ} ≤ induced M Δ :=
  forall_isCycleIn.trans inducesAlt_iff.symm

/-- Since the 3-cycles generate the alternating group, every even permutation is induced. -/
theorem Induces.even (h : Induces M Δ U) (sub : Δ ⊆ U) {σ : Perm {p // p ∈ Δ}} (even : σ ∈ alternatingGroup _) :
    ∃ g ∈ M, ∀ z ∈ U, g • z = ofSubtype σ z := by
  rw [← Perm.closure_three_cycles_eq_alternating, ← Subgroup.mem_toSubmonoid,
    Subgroup.closure_toSubmonoid_of_finite] at even
  induction even using Submonoid.closure_induction with
  | mem c three => exact h _ (isCycleIn_iff.2 ⟨c, three, rfl⟩)
  | one => exact ⟨1, M.one_mem, by simp⟩
  | mul σ τ _ _ hσ hτ =>
    obtain ⟨⟨g, hg, eq⟩, k, hk, eq'⟩ := And.intro hσ hτ
    refine ⟨g * k, M.mul_mem hg hk, fun z hz => ?_⟩
    have stays : ofSubtype τ z ∈ U := by
      by_cases hΔ : z ∈ Δ
      exacts [sub ((τ.ofSubtype_apply_mem_iff_mem z).2 hΔ), by rwa [τ.ofSubtype_apply_of_not_mem hΔ]]
    rw [mul_smul, eq' z hz, eq _ stays, map_mul, Perm.mul_apply]

/-- A commutator is trivial wherever one of its two factors is. -/
theorem Induces.commutator {M₁ M₂ : Subgroup A} {U₁ U₂ : Finset X} (h₁ : Induces M₁ Δ U₁) (h₂ : Induces M₂ Δ U₂)
    (five : 5 ≤ #Δ) (sub₁ : Δ ⊆ U₁) (sub₂ : Δ ⊆ U₂) (inv₁ : Invariant M₁ U₂) (inv₂ : Invariant M₂ U₁)
    (mem : ∀ g ∈ M₁, ∀ h ∈ M₂, ⁅g, h⁆ ∈ M) : Induces M Δ (U₁ ∪ U₂) := by
  intro c hc
  obtain ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩, rfl⟩ := hc.exists_commutator five
  obtain ⟨g, hg, eq₁⟩ := h₁.even sub₁ hσ
  obtain ⟨h, hh, eq₂⟩ := h₂.even sub₂ hτ
  have stays (σ : Perm {p // p ∈ Δ}) {z} (hz : z ∈ Δ) := (σ.ofSubtype_apply_mem_iff_mem z).2 hz
  have keeps {σ : Perm {p // p ∈ Δ}} {g : A} {U} (sub : Δ ⊆ U) (eq : ∀ z ∈ U, g • z = ofSubtype σ z) :
      ∀ z, g • z ∈ Δ ↔ z ∈ Δ :=
    MulAction.mem_stabilizer_finset.1 (MulAction.mem_stabilizer_finset'.2 fun z hz => eq z (sub hz) ▸ stays σ hz)
  have keeps₁ := keeps sub₁ eq₁
  have keeps₂ := keeps sub₂ eq₂
  have fix₁ (z) (hz : z ∈ U₁) (out : z ∉ Δ) : g • z = z := (eq₁ z hz).trans (σ.ofSubtype_apply_of_not_mem out)
  have fix₂ (z) (hz : z ∈ U₂) (out : z ∉ Δ) : h • z = z := (eq₂ z hz).trans (τ.ofSubtype_apply_of_not_mem out)
  refine ⟨_, mem g hg h hh, fun z hz => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, h • g • w = z := ⟨g⁻¹ • h⁻¹ • z, by simp⟩
  simp only [commutatorElement_def g, mul_smul, inv_smul_smul]
  by_cases hw : w ∈ Δ
  · rw [eq₂ w (sub₂ hw), eq₁ w (sub₁ hw), eq₁ _ (sub₁ (stays τ hw)), eq₂ _ (sub₂ (stays σ hw))]
    simp [commutatorElement_def]
  have out : h • g • w ∉ Δ := by rwa [keeps₂, keeps₁]
  rw [← map_commutatorElement, Perm.ofSubtype_apply_of_not_mem (p := (· ∈ Δ)) _ out]
  rcases mem_union.1 hz with hz | hz
  · have : g • w = w := MulAction.injective g (fix₁ _ ((inv₂.smul_mem_iff hh).1 hz) (by rwa [keeps₁]))
    rw [this] at hz out ⊢
    exact fix₁ _ hz out
  · have : h • g • w = g • w := MulAction.injective h (fix₂ _ hz out)
    rw [this] at hz ⊢
    rw [fix₂ w ((inv₁.smul_mem_iff hg).1 hz) hw]

/-- A normal subgroup that moves a point induces all 3-cycles, because the alternating group is simple. -/
theorem Induces.normal (h : Induces Y Δ Δ) (five : 5 ≤ #Δ) (normal : ∀ g ∈ Y, ∀ m ∈ M, g * m * g⁻¹ ∈ M)
    (inv : Invariant M Δ) (moves : ¬∀ m ∈ M, ∀ z ∈ Δ, m • z = z) : Induces M Δ Δ := by
  refine induces_iff_alternatingGroup_le.2 (Perm.alternatingGroup_le_of_conj_mem ?_ (by simpa) fun trivial => moves ?_)
  · rintro σ ⟨m, hm, eqσ⟩ τ hτ
    obtain ⟨g, hg, eqτ⟩ := induces_iff_alternatingGroup_le.1 h hτ
    refine ⟨_, normal g hg m hm, τ.surjective.forall.2 fun z => ?_⟩
    simp [mul_smul, eqτ, eqσ]
  · intro m hm z hz
    have one : restrictTo Δ m = 1 := trivial.le ⟨m, hm, restrictTo_apply (inv m hm)⟩
    exact ((inv.restrictTo_eq_iff hm).1 one ⟨z, hz⟩).symm

/-- An alternating group survives in the kernel of the action on a smaller set. -/
theorem Induces.kernel {X' : Type} [MulAction A X'] {S : Finset X'} (h : Induces Y Δ Δ) (inv : Invariant Y Δ)
    (invS : Invariant Y S) (smaller : #S + 5 ≤ #Δ) : Induces (fixing Y S) Δ Δ := by
  refine h.normal (by omega) (fun g hg m hm => invS.conj_mem_fixing hg hm) (inv.mono fixing_le) fun fixes => ?_
  have : Nontrivial {p // p ∈ Δ} := Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_coe]; omega)
  have le := (Subgroup.card_le_of_le (induces_iff_alternatingGroup_le.1 h)).trans (card_induced_le_factorial invS fixes)
  have order := two_mul_nat_card_alternatingGroup (α := {p // p ∈ Δ})
  rw [Nat.card_perm, Nat.card_eq_finsetCard] at order
  have big : 3 * (#S).factorial ≤ (#Δ).factorial :=
    (Nat.mul_le_mul (by omega) (Nat.factorial_le (Nat.le_add_right _ 2))).trans
      (Nat.factorial_le (m := #S + 3) (by omega))
  have := Nat.factorial_pos #S
  omega

end GraphIsomorphism.Deduction
