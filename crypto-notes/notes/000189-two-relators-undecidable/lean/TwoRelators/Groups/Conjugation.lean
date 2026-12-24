import Shared.Algebra.Groups.FreeGroup

/-!
# Conjugates and commutators

We follow the paper in writing `x^y = y⁻¹ x y` and `[x, y] = x⁻¹ x^y`. In Lean these are `x ^ᶜ y` and `comm x y`.
Mathlib's `MulAut.conj` and `⁅x, y⁆` have the inverses on the other side, and would not give the printed words.
-/

namespace TwoRelators

variable {G H : Type} [Group G] [Group H] {x y z : G}

/-- The conjugate `y⁻¹ x y`. -/
def conj (x y : G) : G := y⁻¹ * x * y

@[inherit_doc] scoped infixl:80 " ^ᶜ " => conj

/-- The commutator `x⁻¹ y⁻¹ x y`. -/
def comm (x y : G) : G := x⁻¹ * x ^ᶜ y

/-! ## Conjugates -/

@[simp] theorem conj_one (x : G) : x ^ᶜ 1 = x := by simp [conj]
@[simp] theorem one_conj (x : G) : 1 ^ᶜ x = 1 := by simp [conj]
theorem conj_conj (x y z : G) : x ^ᶜ y ^ᶜ z = x ^ᶜ (y * z) := by simp [conj, mul_assoc]
@[simp] theorem map_conj (φ : G →* H) (x y : G) : φ (x ^ᶜ y) = φ x ^ᶜ φ y := by simp [conj]

/-- Conjugation by `z`, as a homomorphism. -/
def conjHom (z : G) : G →* G := (MulAut.conj z).symm

@[simp] theorem conjHom_apply (z x : G) : conjHom z x = x ^ᶜ z := rfl
theorem mul_conj (x y z : G) : (x * y) ^ᶜ z = x ^ᶜ z * y ^ᶜ z := map_mul (conjHom z) x y
theorem inv_conj (x z : G) : x⁻¹ ^ᶜ z = (x ^ᶜ z)⁻¹ := map_inv (conjHom z) x
theorem pow_conj (x z : G) (n : ℕ) : (x ^ n) ^ᶜ z = (x ^ᶜ z) ^ n := map_pow (conjHom z) x n
@[simp] theorem conj_conj_inv (x z : G) : x ^ᶜ z ^ᶜ z⁻¹ = x := by simp [conj_conj]
@[simp] theorem conj_inv_conj (x z : G) : x ^ᶜ z⁻¹ ^ᶜ z = x := by simp [conj_conj]

theorem conj_eq_iff : x ^ᶜ y = z ↔ x * y = y * z := by rw [conj, mul_assoc, inv_mul_eq_iff_eq_mul]

theorem conj_eq_self : x ^ᶜ y = x ↔ Commute x y := conj_eq_iff

@[simp] theorem commute_conj (z : G) : Commute (x ^ᶜ z) (y ^ᶜ z) ↔ Commute x y :=
  commute_map_iff (MulAut.conj z).symm.injective

theorem conj_mem {K : Subgroup G} (hx : x ∈ K) (hy : y ∈ K) : x ^ᶜ y ∈ K := mul_mem (mul_mem (inv_mem hy) hx) hy

/-! ## Commutators -/

@[simp] theorem comm_one (x : G) : comm x 1 = 1 := by simp [comm]
@[simp] theorem one_comm (x : G) : comm 1 x = 1 := by simp [comm]
@[simp] theorem map_comm (φ : G →* H) (x y : G) : φ (comm x y) = comm (φ x) (φ y) := by simp [comm]

theorem comm_eq_one : comm x y = 1 ↔ Commute x y := by rw [comm, inv_mul_eq_one, eq_comm, conj_eq_self]

/-- A commutator is a quotient of two conjugates of its second entry, as well as of its first. -/
theorem comm_eq_conj_inv_mul (x y : G) : comm x y = (y ^ᶜ x)⁻¹ * y := by simp [comm, conj, mul_assoc]

theorem comm_inv (x y : G) : (comm x y)⁻¹ = comm y x := by simp [comm, conj, mul_assoc]

theorem comm_mem {K : Subgroup G} (hx : x ∈ K) (hy : y ∈ K) : comm x y ∈ K := mul_mem (inv_mem hx) (conj_mem hx hy)

/-- When a commutator commutes with one of its entries, an exponent can be moved onto that entry. -/
theorem comm_pow_left (h : Commute (comm x y) x) (n : ℕ) : comm x y ^ n = comm (x ^ n) y := by
  have : x ^ᶜ y = x * comm x y := by simp [comm]
  rw [comm.eq_1 (x ^ n), pow_conj, this, h.symm.mul_pow, inv_mul_cancel_left]

@[inherit_doc comm_pow_left]
theorem comm_pow_right (h : Commute (comm x y) y) (n : ℕ) : comm x y ^ n = comm x (y ^ n) := by
  rw [← comm_inv y x] at h ⊢
  rw [inv_pow, comm_pow_left (Commute.inv_left_iff.1 h), comm_inv]

/-! ## Commuting elements -/

/-- What commutes with some elements commutes with every word in them. -/
theorem commute_of_mem_closure {s : Set G} (h : ∀ y ∈ s, Commute y z) (hx : x ∈ Subgroup.closure s) : Commute x z :=
  Subgroup.mem_centralizer_singleton_iff.1 <|
    (Subgroup.closure_le _).2 (fun y hy => Subgroup.mem_centralizer_singleton_iff.2 (h y hy)) hx

@[inherit_doc commute_of_mem_closure]
theorem commute_of_generators (φ : H →* G) {s : Set H} (hs : Subgroup.closure s = ⊤) (h : ∀ y ∈ s, Commute (φ y) z)
    (y : H) : Commute (φ y) z :=
  commute_of_mem_closure (Set.forall_mem_image.2 h) (φ.map_closure s ▸ ⟨y, hs ▸ trivial, rfl⟩)

theorem mem_center_iff_commute : x ∈ Subgroup.center G ↔ ∀ y, Commute y x := Subgroup.mem_center_iff

end TwoRelators
