import ShiftConjugacy.Definitions
/-!
# Isomorphisms of dimension modules as integer matrices

The proofs work with integer matrices, so that they can subtract. Up to a power of t, an isomorphism D_A → D_B is
v ↦ vR for a matrix R that is part of a shift equivalence over ℤ. This file has the matrix forms of "isomorphism",
"order isomorphism" and "realizable". `DimensionModules` and `Williams` show that they agree with the definitions.
-/
namespace ShiftConjugacy
open Matrix
variable {ι κ μ : Type}

-- A product whose sizes are left to inference is a product of ordinary matrices.
attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ## Non-negative matrices -/

def Nonneg (A : Matrix ι κ ℤ) : Prop := ∀ i j, 0 ≤ A i j

def toInt (A : Matrix ι κ ℕ) : Matrix ι κ ℤ := A.map Nat.cast

def toNat (A : Matrix ι κ ℤ) : Matrix ι κ ℕ := A.map Int.toNat

@[simp] theorem toInt_apply (A : Matrix ι κ ℕ) (i : ι) (j : κ) : toInt A i j = A i j := rfl

@[simp] theorem toNat_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) : toNat A i j = (A i j).toNat := rfl

@[simp] theorem toNat_toInt (A : Matrix ι κ ℕ) : toNat (toInt A) = A := rfl

theorem toInt_injective : Function.Injective (toInt : Matrix ι κ ℕ → _) := Function.LeftInverse.injective toNat_toInt

theorem nonneg_toInt (A : Matrix ι κ ℕ) : Nonneg (toInt A) := fun _ _ => Int.natCast_nonneg _

theorem Nonneg.toInt_toNat {A : Matrix ι κ ℤ} (h : Nonneg A) : toInt (toNat A) = A := by
  ext i j; exact Int.toNat_of_nonneg (h i j)

theorem Nonneg.exists_nat {A : Matrix ι κ ℤ} (h : Nonneg A) : ∃ A', A = toInt A' := ⟨_, h.toInt_toNat.symm⟩

theorem Nonneg.zero : Nonneg (0 : Matrix ι κ ℤ) := fun _ _ => le_rfl

theorem Nonneg.one [DecidableEq ι] : Nonneg (1 : Matrix ι ι ℤ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem Nonneg.add {A B : Matrix ι κ ℤ} (hA : Nonneg A) (hB : Nonneg B) : Nonneg (A + B) :=
  fun i j => add_nonneg (hA i j) (hB i j)

theorem Nonneg.transpose {A : Matrix ι κ ℤ} (h : Nonneg A) : Nonneg Aᵀ := fun i j => h j i

theorem Nonneg.mul [Fintype κ] {A : Matrix ι κ ℤ} {B : Matrix κ μ ℤ} (hA : Nonneg A) (hB : Nonneg B) : Nonneg (A * B) :=
  fun i k => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hB j k)

/-- The paths through one vertex are among all the paths. -/
theorem Nonneg.le_mul [Fintype κ] {A : Matrix ι κ ℤ} {B : Matrix κ μ ℤ} (hA : Nonneg A) (hB : Nonneg B) (i : ι) (j : κ)
    (k : μ) : A i j * B j k ≤ (A * B) i k :=
  Finset.single_le_sum (f := fun j => A i j * B j k) (fun j _ => mul_nonneg (hA i j) (hB j k)) (Finset.mem_univ j)

theorem toInt_mul [Fintype κ] (A : Matrix ι κ ℕ) (B : Matrix κ μ ℕ) : toInt (A * B) = toInt A * toInt B := by
  ext i j; simp [Matrix.mul_apply]

theorem toInt_one [DecidableEq ι] : toInt (1 : Matrix ι ι ℕ) = 1 := by
  ext i j; simp [Matrix.one_apply]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {C : Matrix μ μ ℤ} {R R₁ : Matrix ι κ ℤ} {S : Matrix κ ι ℤ}
  {R' : Matrix κ μ ℤ} {S' : Matrix μ κ ℤ} {l l' : ℕ}

theorem Nonneg.pow (h : Nonneg A) (k : ℕ) : Nonneg (A ^ k) := pow_apply_nonneg h k

theorem toInt_pow (A : Matrix ι ι ℕ) (k : ℕ) : toInt (A ^ k) = toInt A ^ k := A.map_pow (Nat.castRingHom ℤ) k

theorem primitive_iff {A : Matrix ι ι ℕ} : Primitive A ↔ ∃ k, 1 ≤ k ∧ ∀ i j, 0 < (A ^ k) i j :=
  (isPrimitive_iff (toInt A)).trans (by simp [← toInt_pow, Nat.succ_le_iff])

/-- The form of `InfiniteMixing` that the proofs use: for some length, any two vertices are joined by two paths. -/
structure Mixing (A : Matrix ι ι ℤ) : Prop where
  nonneg : Nonneg A
  nonempty : Nonempty ι
  two_paths : ∃ k, ∀ i j, 2 ≤ (A ^ k) i j

/-- The orbit counts of a non-negative integer matrix. -/
noncomputable def orbits (A : Matrix ι ι ℤ) : ℕ → ℕ := orbitCount (toNat A)

theorem orbits_toInt (A : Matrix ι ι ℕ) : orbits (toInt A) = orbitCount A := by rw [orbits, toNat_toInt]

/-! ## Shift equivalence over ℤ -/

theorem pow_intertwine (h : A * R = R * B) (k : ℕ) : A ^ k * R = R * B ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- The equations of a shift equivalence with lag `l`. Nothing is asked of the signs. -/
structure IsShiftEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (l : ℕ) :
    Prop where
  AR : A * R = R * B
  BS : B * S = S * A
  RS : R * S = A ^ l
  SR : S * R = B ^ l

namespace IsShiftEquivalence

theorem step (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) : IsShiftEquivalence (R * S) (S * R) R S 1 :=
  ⟨Matrix.mul_assoc .., Matrix.mul_assoc .., (pow_one _).symm, (pow_one _).symm⟩

theorem pow (A : Matrix ι ι ℤ) (a b : ℕ) : IsShiftEquivalence A A (A ^ a) (A ^ b) (a + b) :=
  ⟨(pow_mul_comm' ..).symm, (pow_mul_comm' ..).symm, (pow_add ..).symm, by rw [add_comm, pow_add]⟩

theorem symm (h : IsShiftEquivalence A B R S l) : IsShiftEquivalence B A S R l := ⟨h.BS, h.AR, h.SR, h.RS⟩

theorem trans (h : IsShiftEquivalence A B R S l) (h' : IsShiftEquivalence B C R' S' l') :
    IsShiftEquivalence A C (R * R') (S' * S) (l + l') where
  AR := by rw [← Matrix.mul_assoc, h.AR, Matrix.mul_assoc, h'.AR, Matrix.mul_assoc]
  BS := by rw [← Matrix.mul_assoc, h'.BS, Matrix.mul_assoc, h.BS, Matrix.mul_assoc]
  RS := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R', h'.RS, pow_intertwine h.BS, ← Matrix.mul_assoc, h.RS, pow_add]
  SR := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, h.SR, pow_intertwine h'.AR, ← Matrix.mul_assoc, h'.SR, add_comm,
      pow_add]

/-- Either matrix may be multiplied by a power. -/
theorem delay (h : IsShiftEquivalence A B R S l) (a b : ℕ) :
    IsShiftEquivalence A B (A ^ a * R) (B ^ b * S) (a + b + l) := by
  rw [pow_intertwine h.BS]; exact (pow A a b).trans h

end IsShiftEquivalence

/-- v ↦ vR is an isomorphism D_A → D_B. -/
def IsEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop := ∃ S l, IsShiftEquivalence A B R S l

/-- R is part of a shift equivalence in Williams' sense, so v ↦ vR is an order isomorphism. -/
def IsPositiveEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop :=
  ∃ S l, IsShiftEquivalence A B R S l ∧ Nonneg R ∧ Nonneg S

theorem IsEquivalence.AR (h : IsEquivalence A B R) : A * R = R * B := let ⟨_, _, h⟩ := h; h.AR

theorem IsEquivalence.pow (A : Matrix ι ι ℤ) (a : ℕ) : IsEquivalence A A (A ^ a) := ⟨_, _, .pow A a 0⟩

theorem IsEquivalence.trans : IsEquivalence A B R → IsEquivalence B C R' → IsEquivalence A C (R * R') :=
  fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.trans h'⟩

theorem IsPositiveEquivalence.isEquivalence : IsPositiveEquivalence A B R → IsEquivalence A B R :=
  fun ⟨_, _, h, _⟩ => ⟨_, _, h⟩

/-! ## Strong shift equivalence -/

/-- `Steps P A B R`: steps R_i S_i → S_i R_i, all of whose entries satisfy `P`, lead from A to B, and R is the product
of the matrices R_i. -/
inductive Steps (P : ℤ → Prop) : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    Matrix ι ι ℤ → Matrix κ κ ℤ → Matrix ι κ ℤ → Prop
  | step {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
      {R : Matrix ι κ ℤ} (S : Matrix κ ι ℤ) :
      (∀ i j, P (R i j)) → (∀ i j, P (S i j)) → R * S = A → S * R = B → Steps P A B R
  | trans {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {C : Matrix μ μ ℤ} {R : Matrix ι κ ℤ} {R' : Matrix κ μ ℤ} :
      Steps P A B R → Steps P B C R' → Steps P A C (R * R')

/-- A strong shift equivalence. -/
abbrev PositiveSteps (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop := Steps (0 ≤ ·) A B R

/-- A strong shift equivalence over ℤ. -/
abbrev SignedSteps (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop := Steps (fun _ => True) A B R

variable {P : ℤ → Prop}

/-- The steps can be taken backwards, and the two products form a shift equivalence. -/
theorem Steps.reverse (h : Steps P A B R) : ∃ S l, Steps P B A S ∧ IsShiftEquivalence A B R S l := by
  induction h with
  | step S hR hS hA hB => subst hA hB; exact ⟨S, 1, .step _ hS hR rfl rfl, .step _ _⟩
  | trans _ _ ih ih' =>
    obtain ⟨S, l, s, e⟩ := ih
    obtain ⟨S', l', s', e'⟩ := ih'
    exact ⟨_, _, s'.trans s, e.trans e'⟩

theorem Steps.isEquivalence (h : Steps P A B R) : IsEquivalence A B R := let ⟨S, l, _, e⟩ := h.reverse; ⟨S, l, e⟩

theorem Steps.nonneg (h : PositiveSteps A B R) : Nonneg A ∧ Nonneg B ∧ Nonneg R := by
  induction h with
  | step S hR hS hA hB => subst hA hB; exact ⟨.mul hR hS, .mul hS hR, hR⟩
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2.1, ih.2.2.mul ih'.2.2⟩

theorem Steps.isPositiveEquivalence (h : PositiveSteps A B R) : IsPositiveEquivalence A B R :=
  let ⟨S, l, s, e⟩ := h.reverse; ⟨S, l, e, h.nonneg.2.2, s.nonneg.2.2⟩

theorem Steps.pow (hA : Nonneg A) (k : ℕ) : PositiveSteps A A (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .step A Nonneg.one hA (one_mul A) (mul_one A)
  | succ k ih => rw [pow_succ]; exact ih.trans (.step 1 hA Nonneg.one (mul_one A) (one_mul A))

/-- Up to powers of A, the matrix R comes from a strong shift equivalence. This says that a conjugacy induces
v ↦ vR. -/
def RealizableBySteps (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop :=
  ∃ a : ℕ, PositiveSteps A B (A ^ a * R)

theorem Steps.realizable (h : PositiveSteps A B R) : RealizableBySteps A B R := ⟨0, by rwa [pow_zero, Matrix.one_mul]⟩

/-- The powers of A come from the shift map, so they make no difference. -/
theorem realizableBySteps_pow_mul (k : ℕ) : RealizableBySteps A B (A ^ k * R) ↔ RealizableBySteps A B R := by
  refine ⟨fun ⟨a, h⟩ => ⟨a + k, by rwa [pow_add, Matrix.mul_assoc]⟩, fun ⟨a, h⟩ => ⟨a, ?_⟩⟩
  rw [← Matrix.mul_assoc, pow_mul_comm, Matrix.mul_assoc]
  exact (Steps.pow h.nonneg.1 k).trans h

theorem RealizableBySteps.trans (h : RealizableBySteps A B R) (hR : A * R = R * B) (h' : RealizableBySteps B C R') :
    RealizableBySteps A C (R * R') := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  rw [pow_add, Matrix.mul_assoc, ← Matrix.mul_assoc _ R, pow_intertwine hR]
  simpa only [Matrix.mul_assoc] using Steps.trans h h'

/-- The inverse of a realizable isomorphism is realizable. -/
theorem RealizableBySteps.symm (h : RealizableBySteps A B R) (e : IsShiftEquivalence A B R S l) :
    RealizableBySteps B A S := by
  obtain ⟨a, h⟩ := h
  obtain ⟨S₁, l₁, s, e₁⟩ := h.reverse
  refine ⟨l₁, ?_⟩
  rw [← e₁.SR, Matrix.mul_assoc, Matrix.mul_assoc, e.RS, ← pow_add]
  exact s.trans (.pow h.nonneg.1 _)

/-- Composing with a realizable isomorphism does not affect realizability. -/
theorem RealizableBySteps.mul_iff_right (h : RealizableBySteps A B R) (e : IsEquivalence A B R) :
    RealizableBySteps A C (R * R') ↔ RealizableBySteps B C R' := by
  obtain ⟨S, l, e⟩ := e
  refine ⟨fun h' => ?_, h.trans e.AR⟩
  have := (h.symm e).trans e.BS h'
  rwa [← Matrix.mul_assoc, e.SR, realizableBySteps_pow_mul] at this

theorem RealizableBySteps.mul_iff_left (h' : RealizableBySteps B C R') (e : IsEquivalence B C R') (hR : A * R = R * B) :
    RealizableBySteps A C (R * R') ↔ RealizableBySteps A B R := by
  obtain ⟨S, l, e⟩ := e
  refine ⟨fun h => ?_, fun h => h.trans hR h'⟩
  have := h.trans (by rw [← Matrix.mul_assoc, hR, Matrix.mul_assoc, e.AR, Matrix.mul_assoc]) (h'.symm e)
  rwa [Matrix.mul_assoc, e.RS, ← pow_intertwine hR, realizableBySteps_pow_mul] at this

end ShiftConjugacy
