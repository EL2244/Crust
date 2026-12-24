import Shared.Algebra.Groups.FreeProduct
import TwoRelators.Groups.Conjugation

/-! # Elements of infinite order, and free abelian subgroups of rank two -/

namespace TwoRelators

open Function Monoid Monoid.Coprod

variable {G H : Type} [Group G] [Group H] {x y : G}

theorem eq_zero_of_zpow_eq_one (h : ¬IsOfFinOrder x) {n : ℤ} (e : x ^ n = 1) : n = 0 :=
  by_contra fun hn => h (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, e⟩)

theorem not_isOfFinOrder_ofAdd {m : ℤ} (h : m ≠ 0) : ¬IsOfFinOrder (Multiplicative.ofAdd m) :=
  not_isOfFinOrder_of_isMulTorsionFree h

theorem not_isOfFinOrder_pair (x : G) {m : ℤ} (h : m ≠ 0) : ¬IsOfFinOrder (x, Multiplicative.ofAdd m) :=
  mt IsOfFinOrder.snd (not_isOfFinOrder_ofAdd h)

/-- In a free product, the commutator of nontrivial elements of the two factors has infinite order. -/
theorem not_isOfFinOrder_comm {a : G} {b : H} (ha : a ≠ 1) (hb : b ≠ 1) : ¬IsOfFinOrder (comm (inl a : G ∗ H) (inr b)) := by
  have := (ofCommutators_injective (A := G) (B := H)).isOfFinOrder_iff.not.2 <|
    not_isOfFinOrder_of_isMulTorsionFree (FreeGroup.of_ne_one (⟨a⁻¹, inv_ne_one.2 ha⟩, ⟨b⁻¹, inv_ne_one.2 hb⟩))
  simpa [comm, conj, commutatorElement_def, mul_assoc] using this

/-- `x` and `y` are a basis of a free abelian subgroup. -/
structure HasRankTwo (x y : G) : Prop where
  commute : Commute x y
  independent : ∀ m n : ℤ, x ^ m * y ^ n = 1 → m = 0 ∧ n = 0

namespace HasRankTwo

/-- It is enough that `y` has infinite order, and that `x` has infinite order in a quotient that kills `y`. -/
theorem of_quotient (h : Commute x y) (hy : ¬IsOfFinOrder y) (φ : G →* H) (kills : φ y = 1)
    (hx : ¬IsOfFinOrder (φ x)) : HasRankTwo x y := by
  refine ⟨h, fun m n e => ?_⟩
  obtain rfl : m = 0 := eq_zero_of_zpow_eq_one hx (by simpa [kills] using congrArg φ e)
  exact ⟨rfl, eq_zero_of_zpow_eq_one hy (by simpa using e)⟩

theorem prod {y : H} (hx : ¬IsOfFinOrder x) (hy : ¬IsOfFinOrder y) : HasRankTwo (x, (1 : H)) (1, y) :=
  of_quotient (by simp [commute_iff_eq]) (mt IsOfFinOrder.snd hy) (.fst G H) rfl hx

theorem symm (h : HasRankTwo x y) : HasRankTwo y x :=
  ⟨h.commute.symm, fun m n e => (h.independent n m ((h.commute.zpow_zpow n m).eq.trans e)).symm⟩

theorem map (h : HasRankTwo x y) {φ : G →* H} (hφ : Injective φ) : HasRankTwo (φ x) (φ y) :=
  ⟨h.commute.map φ, fun m n e => h.independent m n (hφ (by simpa using e))⟩

theorem left (h : HasRankTwo x y) : ¬IsOfFinOrder x := fun finite =>
  have ⟨n, hn, e⟩ := isOfFinOrder_iff_zpow_eq_one.1 finite
  hn (h.independent n 0 (by simp [e])).1

theorem exists_embedding (h : HasRankTwo x y) :
    ∃ e : Multiplicative ℤ × Multiplicative ℤ →* G, Injective e ∧ e (.ofAdd 1, 1) = x ∧ e (1, .ofAdd 1) = y := by
  have commute (m n) : Commute (zpowersHom G x m) (zpowersHom G y n) := h.commute.zpow_zpow _ _
  refine ⟨.noncommCoprod _ _ commute, ?_, by simp, by simp⟩
  exact (injective_iff_map_eq_one _).2 fun p e => Prod.ext (h.independent _ _ e).1 (h.independent _ _ e).2

end HasRankTwo

end TwoRelators
