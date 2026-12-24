import Shared.Algebra.Groups.ReducedWords
import TwoRelators.Encoding.TwoLetters

/-!
# Balanced presentations (Section 6)

In `P_w = ⟨p, t ∣ (tⁿ)^ℓ = tⁿ⁺¹, (p W)³ = ℓ⟩`, where `ℓ = p²`, the element `ℓ` is a power of both `p` and `p W`. So it
commutes with `W`, and `W` peels down to its middle `C_w`. If `w = 1` in `Q`, the middle vanishes too, and the whole group
with it. Otherwise both relations hold in an amalgam of the model with the trefoil group.
-/

namespace TwoRelators

open Function Subgroup Complexity
open FreeGroup hiding map_mul map_inv map_one

variable {G : Type} [Group G] {k n : ℕ} {R : List (Word k)} {w : Word k} {W : Word 2} {p t : G}

/-- The word `W(t, ℓ)` of Theorem 1.2: the long word with the middle `C_w`, freely reduced. -/
def balancedWord (R : List (Word k)) (w : Word k) : Word 2 :=
  (encodedWord R (middleWord w (of 0 ^ᶜ of 1) (of 0)) (of 0) (of 1)).toWord

/-- The group `P_w`. -/
abbrev TestGroup (R : List (Word k)) (w : Word k) : Type := BalancedGroup (expN k) (balancedWord R w)

theorem evalWord_balancedWord (t ℓ : G) :
    evalWord ![t, ℓ] (balancedWord R w) = encodedWord R (middleWord w (t ^ᶜ ℓ) t) t ℓ := by
  rw [balancedWord, ← lift_mk_eq_evalWord, mk_toWord]
  simp [map_encodedWord, map_middleWord]

/-- `p` and `t` satisfy the two relations of (1.1). -/
def BalancedRelations (n : ℕ) (W : Word 2) (p t : G) : Prop :=
  BaumslagSolitar n t (p ^ 2) ∧ (p * evalWord ![t, p ^ 2] W) ^ 3 = p ^ 2

theorem lift_balancedRelators (x : Fin 2 → G) :
    (∀ r ∈ Set.range (balancedRelators n W), lift x r = 1) ↔ BalancedRelations n W (x 0) (x 1) := by
  have : (fun i => lift x (![of 1, of 0 ^ 2] i)) = ![x 1, x 0 ^ 2] := funext (by simp [Fin.forall_fin_two])
  rw [Set.forall_mem_range, Fin.forall_fin_two]
  simp [balancedRelators, ↓lift_mk_eq_evalWord, BalancedRelations, BaumslagSolitar, conj, div_eq_one, map_evalWord, this]

/-- The relations hold in every image of the presented group. -/
theorem balancedRelations_image (φ : BalancedGroup n W →* G) : BalancedRelations n W (φ (.of 0)) (φ (.of 1)) :=
  (lift_balancedRelators fun i => φ (.of i)).1 fun r hr => by
    rw [← map_lift, ← PresentedGroup.mk_eq_lift, PresentedGroup.one_of_mem hr, map_one]

/-! ## The group vanishes with the test word -/

/-- `ℓ` commutes with `p` and with `p W`, hence with `W`. So the layers come off. -/
theorem BalancedRelations.satisfy (h : BalancedRelations n (balancedWord R w) p t) :
    (twoLetters k (t ^ᶜ (p ^ 2)) t).Satisfy R := by
  refine h.1.satisfy (middleWord_mem w _ _) ?_
  have : Commute (p * evalWord ![t, p ^ 2] (balancedWord R w)) (p ^ 2) := by
    conv_rhs => rw [← h.2]
    exact .self_pow _ 3
  simpa [evalWord_balancedWord] using (Commute.self_pow p 2).inv_left.mul_left this

/-- If `V_w = 1`, the second relation is left as `p³ = p²`, and then the first as `tⁿ = tⁿ⁺¹`. -/
theorem BalancedRelations.vanish (h : BalancedRelations n (balancedWord R w) p t)
    (test : testWord w (twoLetters k (t ^ᶜ (p ^ 2)) t).f = 1) : p = 1 ∧ t = 1 := by
  have second := h.2
  rw [evalWord_balancedWord, h.satisfy.encodedWord_eq, middleWord_eq_one test, mul_one, pow_succ] at second
  have hp : p = 1 := by simpa using second
  exact ⟨hp, h.1.eq_one_of_commute (by simp [hp])⟩

/-- **If `w = 1` in `Q`, then `P_w` is trivial.** -/
theorem testGroup_trivial (hw : w ∈ wordProblem R) : Subsingleton (TestGroup R w) :=
  have h := balancedRelations_image (.id (TestGroup R w))
  subsingleton_iff_generators.2 (Fin.forall_fin_two.2 (h.vanish (h.satisfy.testWord_eq_one hw)))

/-- **`P_w` is always perfect,** since the test word vanishes in its abelianization. -/
theorem testGroup_perfect (R : List (Word k)) (w : Word k) : Group.IsPerfect (TestGroup R w) := by
  have := (balancedRelations_image (Abelianization.of (G := TestGroup R w))).vanish
    (Letters.IsDegenerate.testWord_eq_one fun _ _ _ _ => .all _ _)
  rw [Group.isPerfect_def, ← Abelianization.ker_of, eq_top_iff']
  exact PresentedGroup.generated_by _ _ (Fin.forall_fin_two.2 this)

/-! ## Otherwise it is infinite -/

/-- In `ℤ/2 ∗ ℤ/3` the quotient of the two generators has infinite order. We see this in an action on the integers, where `β`
rotates each triple `3i, 3i + 1, 3i + 2` and `α` swaps `3i + 1` with `3i + 3`. -/
theorem exists_orders_two_three : ∃ α β : Equiv.Perm ℤ, α ^ 2 = 1 ∧ β ^ 3 = 1 ∧ ¬IsOfFinOrder (α⁻¹ * β) := by
  obtain ⟨α, square, hα⟩ : ∃ α : Equiv.Perm ℤ, α ^ 2 = 1 ∧ ∀ i, α⁻¹ (3 * i + 1) = 3 * (i + 1) := by
    let swap (x : ℤ) := if x % 3 = 1 then x + 2 else if x % 3 = 0 then x - 2 else x
    have twice (x) : swap (swap x) = x := by grind
    exact ⟨⟨swap, swap, twice, twice⟩, Equiv.ext twice, fun i => show swap (3 * i + 1) = _ by grind⟩
  obtain ⟨β, cube, hβ⟩ : ∃ β : Equiv.Perm ℤ, β ^ 3 = 1 ∧ ∀ i, β (3 * i) = 3 * i + 1 := by
    let turn (x : ℤ) := if x % 3 = 2 then x - 2 else x + 1
    have thrice (x) : turn (turn (turn x)) = x := by grind
    exact ⟨⟨turn, turn ∘ turn, thrice, thrice⟩, Equiv.ext thrice, fun i => show turn (3 * i) = _ by grind⟩
  have walks (i : ℕ) : ((α⁻¹ * β) ^ i) 0 = 3 * i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, hβ, hα, Nat.cast_succ]
  refine ⟨α, β, square, cube, fun finite => ?_⟩
  obtain ⟨i, pos, e⟩ := finite.exists_pow_eq_one
  have := walks i
  rw [e, Equiv.Perm.one_apply] at this
  omega

/-- In the trefoil group `⟨p, q ∣ p² = q³⟩`, the elements `p²` and `p⁻¹ q` generate a free abelian group of rank two.
Any image of it in which they still do will serve. -/
theorem exists_trefoil : ∃ (T : Type) (_ : Group T) (p q : T), q ^ 3 = p ^ 2 ∧ HasRankTwo (p ^ 2) (p⁻¹ * q) := by
  obtain ⟨α, β, hα, hβ, infinite⟩ := exists_orders_two_three
  have square : (α, Multiplicative.ofAdd (3 : ℤ)) ^ 2 = (1, .ofAdd 6) := Prod.ext hα rfl
  have cube : (β, Multiplicative.ofAdd (2 : ℤ)) ^ 3 = (1, .ofAdd 6) := Prod.ext hβ rfl
  refine ⟨_, _, _, _, cube.trans square.symm, .symm ?_⟩
  rw [square]
  exact .of_quotient (Prod.ext (by simp) (mul_comm _ _)) (not_isOfFinOrder_pair _ (by decide)) (.fst _ _) rfl infinite

/-- **If `w ≠ 1` in `Q`, then `p²` has infinite order in `P_w`.** Glue the trefoil group to the model by `p² = ℓ` and
`p⁻¹ q = C_w`. In the amalgam `W = C_w`, so `(p W)³ = q³ = p²`. -/
theorem testGroup_infiniteOrder (hw : w ∉ wordProblem R) : ¬IsOfFinOrder (.of 0 ^ 2 : TestGroup R w) := by
  obtain ⟨E, _, t, ℓ, bs, model, rankTwo⟩ := exists_model_baumslagSolitar hw
  obtain ⟨T, _, p, q, trefoil, rankTwo'⟩ := exists_trefoil
  obtain ⟨A, _, φ, ψ, hφ, hℓ, hC, -⟩ := rankTwo.exists_amalgam rankTwo'
  have relations : BalancedRelations (expN k) (balancedWord R w) (ψ p) (φ t) := by
    rw [BalancedRelations, ← map_pow, ← hℓ]
    refine ⟨bs.map φ, ?_⟩
    rw [evalWord_balancedWord, ← map_conj, ← map_middleWord, ← map_encodedWord, model.satisfy.encodedWord_eq, hC,
      ← map_mul, mul_inv_cancel_left, ← map_pow, trefoil, hℓ]
  refine mt (PresentedGroup.toGroup ((lift_balancedRelators ![ψ p, φ t]).2 relations)).isOfFinOrder ?_
  simpa [hℓ] using (rankTwo.map hφ).left

theorem testGroup_infinite (hw : w ∉ wordProblem R) : Infinite (TestGroup R w) :=
  ⟨fun _ => testGroup_infiniteOrder hw (isOfFinOrder_of_finite _)⟩

theorem testGroup_trivial_iff : Subsingleton (TestGroup R w) ↔ w ∈ wordProblem R :=
  ⟨fun _ => by_contra fun hw => testGroup_infiniteOrder hw (isOfFinOrder_of_finite _), testGroup_trivial⟩

end TwoRelators
