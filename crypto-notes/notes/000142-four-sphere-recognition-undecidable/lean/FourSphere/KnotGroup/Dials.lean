import FourSphere.Groups.Conjugation

/-!
# Dials

A *dial* of period `n` in a group is an image of the generators `aᵢ` of `Γ(n) = ⟨aᵢ, i ∈ ℤ/n | aᵢ = aᵢ₊₁ aᵢ₊₂⁻¹⟩`.
Together with a meridian `μ` that turns it by one click it forms a *block*, an image of `Π(n) = Γ(n) ⋊ ⟨μ⟩`.

This file has what Section 3 proves about every block: the identities of Lemma 3.1, and Lemmas 3.2 and 3.3. The element
`y` of the paper is `a 0`.
-/
namespace FourSphere

variable {ι G H : Type} [Group G] [Group H] {n : ℕ} {a : ℤ → G} {f g μ ρ τ : G} {i j k : ℤ}

/-- The elements `a i` satisfy the relations of `Γ(n)`. -/
structure IsDial (n : ℕ) (a : ℤ → G) : Prop where
  rel : ∀ i, a i = a (i + 1) * (a (i + 2))⁻¹
  periodic : ∀ {i j}, (n : ℤ) ∣ i - j → a i = a j

/-- Conjugation by `f` turns the dial by `j` clicks. -/
def Shifts (f : G) (a : ℤ → G) (j : ℤ) : Prop := ∀ i, a i ^ᶜ f = a (i + j)

/-- The element `f` commutes with the whole dial. -/
def Centralizes (f : G) (a : ℤ → G) : Prop := ∀ i, Commute f (a i)

/-- The elements `a i` and `μ` satisfy the relations of `Π(n)`. -/
structure IsBlock (n : ℕ) (a : ℤ → G) (μ : G) : Prop extends IsDial n a where
  shifts : Shifts μ a 1

/-- The *letter* `x = a₀ a₃` of a block. -/
def letter (a : ℤ → G) : G := a 0 * a 3

theorem map_letter (φ : G →* H) (a : ℤ → G) : φ (letter a) = letter fun i => φ (a i) := map_mul ..

theorem Centralizes.letter (h : Centralizes f a) : Commute f (letter a) := (h 0).mul_right (h 3)

/-! ## Turning a dial -/

theorem Shifts.mul (hf : Shifts f a j) (hg : Shifts g a k) : Shifts (f * g) a (j + k) := fun i => by
  rw [conjBy_mul, hf, hg, add_assoc]

theorem Shifts.inv (h : Shifts f a j) : Shifts f⁻¹ a (-j) := fun i => by
  simpa using congrArg (· ^ᶜ f⁻¹) (h (i + -j)).symm

theorem Shifts.zpow (h : Shifts f a j) (k : ℤ) : Shifts (f ^ k) a (k * j) := by
  induction k using Int.induction_on with
  | zero => simp [Shifts]
  | succ k ih => simpa only [zpow_add_one, add_mul, one_mul] using ih.mul h
  | pred k ih => rw [zpow_sub_one, sub_mul, one_mul]; exact ih.mul h.inv

namespace IsDial

variable (d : IsDial n a)
include d

theorem shifts_congr (h : Shifts f a j) (dvd : (n : ℤ) ∣ j - k) : Shifts f a k :=
  fun i => (h i).trans (d.periodic (by rwa [add_sub_add_left_eq_sub]))

/-- Whole turns do nothing. -/
theorem centralizes (h : Shifts f a j) (dvd : (n : ℤ) ∣ j) : Centralizes f a :=
  fun i => conjBy_eq_self.1 ((h i).trans (d.periodic (by simpa)))

/-- The defining relation, as `aᵢ aᵢ₊₂ = aᵢ₊₁`. -/
theorem mul_eq (i j k : ℤ) (h : j = i + 1 ∧ k = i + 2 := by omega) : a i * a k = a j := by
  rw [h.1, h.2, d.rel i, inv_mul_cancel_right]

/-- **Lemma 3.1(a).** The letter is `aᵢ aᵢ₊₃` for every `i`. -/
theorem mul_eq_letter (i j : ℤ) (h : j = i + 3 := by omega) : a i * a j = letter a := by
  have step (i : ℤ) : a (i + 1) * a (i + 1 + 3) = a i * a (i + 3) := by
    rw [← d.mul_eq i (i + 1) (i + 2), mul_assoc, d.mul_eq (i + 2) (i + 3) (i + 1 + 3)]
  subst h
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← step, sub_add_cancel, ih]

/-- **Lemma 3.1(a).** The letter turns its dial by six clicks. -/
theorem letter_shifts : Shifts (letter a) a 6 := fun i => by
  rw [conjBy, mul_assoc, inv_mul_eq_iff_eq_mul]
  conv_lhs => rw [← d.mul_eq_letter (i + 3) (i + 6), ← mul_assoc, d.mul_eq_letter i (i + 3)]

theorem map (φ : G →* H) : IsDial n fun i => φ (a i) :=
  ⟨fun i => by rw [← map_inv, ← map_mul, ← d.rel], fun dvd => congrArg φ (d.periodic dvd)⟩

end IsDial

/-- **Lemma 3.1(c).** For the period 3, the letter is central. -/
theorem IsDial.letter_central (d : IsDial 3 a) : Centralizes (letter a) a := d.centralizes d.letter_shifts (by decide)

/-- **Lemma 3.1(c).** For the period 3, the square of the letter is trivial. -/
theorem IsDial.letter_sq (d : IsDial 3 a) : letter a * letter a = 1 := by
  have period : a 3 = a 0 := d.periodic (by decide)
  have : a 0 * a 1 * a 0 = a 1 := by rw [mul_assoc, ← period, d.mul_eq 1 2 3, period, d.mul_eq 0 1 2]
  have inverts : a 0 ^ᶜ a 1 = (a 0)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, conjBy, mul_assoc, mul_assoc, ← mul_assoc (a 0), this, inv_mul_cancel]
  conv_lhs => lhs; rw [← (d.letter_central 1).symm.conjBy_eq]
  simp [letter, period, mul_conjBy, inverts, mul_assoc]

namespace IsBlock

variable (b : IsBlock n a μ)
include b

theorem zpow_shifts (k : ℤ) : Shifts (μ ^ k) a k := by simpa using b.shifts.zpow k

theorem eq_conjBy (i : ℤ) : a i = a 0 ^ᶜ (μ ^ i) := by rw [b.zpow_shifts, zero_add]

/-- **Lemma 3.1(a).** The letter commutes with the meridian. -/
theorem commute_letter : Commute μ (letter a) := conjBy_eq_self.1 <| by
  conv_lhs => rw [letter, mul_conjBy, b.shifts, b.shifts]
  exact b.mul_eq_letter _ _

/-- The image of a block, with any meridian that acts as the old one does. -/
theorem map_of (φ : G →* H) {ν : H} (h : ∀ g, φ g ^ᶜ ν = φ (g ^ᶜ μ)) : IsBlock n (fun i => φ (a i)) ν :=
  ⟨b.toIsDial.map φ, fun i => (h _).trans (congrArg φ (b.shifts i))⟩

theorem map (φ : G →* H) : IsBlock n (fun i => φ (a i)) (φ μ) := b.map_of φ (by simp)

/-- The meridian can be multiplied by anything that centralizes the dial. -/
theorem mul (h : Centralizes f a) : IsBlock n a (μ * f) :=
  ⟨b.toIsDial, fun i => by rw [conjBy_mul, b.shifts, (h _).conjBy_eq]⟩

/-- A dial dies in every commutative group. -/
theorem map_eq_one {A : Type} [CommGroup A] (ε : G →* A) (i : ℤ) : ε (a i) = 1 := by
  rw [b.rel i, show i + 2 = i + 1 + 1 by omega, ← b.shifts (i + 1)]
  simp [(Commute.all (ε μ) _).conjBy_eq]

/-- **Lemma 3.1(b).** The reflected dial is a block, with the inverse meridian. -/
theorem reflect : IsBlock n (fun i => (a (-i - 3))⁻¹) μ⁻¹ where
  rel i := by simp [← b.mul_eq (-(i + 2) - 3) (-(i + 1) - 3) (-i - 3), -neg_add_rev]
  periodic {i j} dvd := congrArg _ (b.periodic (by rwa [show -j - 3 - (-i - 3) = i - j by omega])).symm
  shifts i := by rw [inv_conjBy, b.shifts.inv, show -i - 3 + -1 = -(i + 1) - 3 by omega]

/-- **Lemma 3.2.** If the meridian commutes with both `f` and `f ^ᶜ y`, then `f` centralizes the dial. -/
theorem centralizes_of_commute (h : Commute μ f) (h' : Commute μ (f ^ᶜ a 0)) : Centralizes f a := fun i => by
  have same (i : ℤ) : f ^ᶜ a i = f ^ᶜ a 0 := by
    rw [b.eq_conjBy i, show a 0 ^ᶜ (μ ^ i) = (μ ^ i)⁻¹ * a 0 * μ ^ i from rfl, conjBy_mul, conjBy_mul,
      (h.zpow_left i).inv_left.conjBy_eq, (h'.zpow_left i).conjBy_eq]
  refine (conjBy_eq_self.1 ?_).symm
  rw [b.rel i, conjBy_mul, same, ← same (i + 2), conjBy_conjBy_inv]

end IsBlock

/-- The conjugates of `y` by the powers of `μ` form a block as soon as two relations hold. -/
theorem IsBlock.of_element {y : G} (rel : y = y ^ᶜ μ * (y ^ᶜ μ ^ᶜ μ)⁻¹) (period : Commute (μ ^ n) y) :
    IsBlock n (fun i : ℤ => y ^ᶜ (μ ^ i)) μ where
  rel i := by
    conv_lhs => rw [rel]
    simp only [add_comm i, zpow_add, zpow_one, zpow_two, conjBy_mul, mul_conjBy, inv_conjBy]
  periodic {i j} := by
    rintro ⟨k, e⟩
    rw [show i = n * k + j by omega, zpow_add, conjBy_mul, zpow_mul, zpow_natCast, (period.zpow_left k).conjBy_eq]
  shifts i := by simp only [zpow_add_one, conjBy_mul]

/-! ## Several dials that turn together -/

/-- The Chinese remainder theorem: some power of `τ` turns one dial by one click, and leaves alone those dials of a list
whose periods are prime to its period. -/
theorem exists_turn {period : ι → ℕ} {dial : ι → ℤ → G} {clicks : ι → ℤ} (l : List ι)
    (dials : ∀ J, IsDial (period J) (dial J)) (shifts : ∀ J ∈ l, Shifts τ (dial J) (clicks J)) {J : ι} (mem : J ∈ l)
    (unit : IsCoprime (clicks J) (period J)) (coprime : ∀ J' ∈ l, J' ≠ J → IsCoprime (period J' : ℤ) (period J)) :
    ∃ t : ℤ, IsBlock (period J) (dial J) (τ ^ t) ∧ ∀ J' ∈ l, J' ≠ J → Centralizes (τ ^ t) (dial J') := by
  classical
  let N : ℤ := ∏ J' ∈ l.toFinset.erase J, (period J' : ℤ)
  have hN : IsCoprime N (period J) :=
    .prod_left fun J' h => coprime J' (List.mem_toFinset.1 (Finset.mem_of_mem_erase h)) (Finset.ne_of_mem_erase h)
  have dvd (J') (h : J' ∈ l) (ne : J' ≠ J) : (period J' : ℤ) ∣ N :=
    Finset.dvd_prod_of_mem (fun J => (period J : ℤ)) (by simp [h, ne])
  obtain ⟨x, y, eq⟩ := hN.mul_left unit
  exact ⟨x * N, ⟨dials J, (dials J).shifts_congr ((shifts J mem).zpow _) ⟨-y, by linear_combination eq⟩⟩,
    fun J' h ne => (dials J').centralizes ((shifts J' h).zpow _) (((dvd J' h ne).mul_left x).mul_right _)⟩

/-- **Lemma 3.3.** Let `τ` turn dials of pairwise coprime periods, each by a number of clicks prime to its period, and
let `b` be the product of their elements `y`. A subgroup that contains `τ` and `τ ^ᶜ b` contains all the dials. -/
theorem dials_mem {period : ι → ℕ} {dial : ι → ℤ → G} {clicks : ι → ℤ} (S : Subgroup G) (l : List ι) (nodup : l.Nodup)
    (dials : ∀ J, IsDial (period J) (dial J))
    (turns : ∀ J ∈ l, Shifts τ (dial J) (clicks J) ∧ IsCoprime (clicks J) (period J))
    (coprime : ∀ J ∈ l, ∀ J' ∈ l, J' ≠ J → IsCoprime (period J' : ℤ) (period J))
    (h : τ ∈ S) (h' : τ ^ᶜ (l.map fun J => dial J 0).prod ∈ S) : ∀ J ∈ l, ∀ i, dial J i ∈ S := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l J ih =>
    have mem : J ∈ l ++ [J] := by simp
    obtain ⟨t, block, others⟩ := exists_turn _ dials (fun J h => (turns J h).1) mem (turns J mem).2 (coprime J mem)
    have fixes : Commute (τ ^ t) (l.map fun J => dial J 0).prod :=
      .list_prod_right _ _ (List.forall_mem_map.2 fun J' h => others J' (by simp [h]) (by grind) 0)
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h'
    -- With `ρ = τ ^ t`, the subgroup contains `(ρ ^ᶜ b)⁻¹ ρ = a₀⁻¹ a₁ = a₂`.
    have two : dial J 2 ∈ S := by
      have := mul_mem (inv_mem (zpow_mem h' t)) (zpow_mem h t)
      rwa [← zpow_conjBy, conjBy_mul, fixes.symm.conjBy_eq,
        show ((τ ^ t) ^ᶜ dial J 0)⁻¹ * τ ^ t = (dial J 0)⁻¹ * dial J 0 ^ᶜ (τ ^ t) by simp [conjBy, mul_assoc],
        block.shifts, ← block.mul_eq 0 (0 + 1) 2, inv_mul_cancel_left] at this
    have all (i) : dial J i ∈ S := by
      rw [show i = 2 + (i - 2) by omega, ← block.zpow_shifts]
      exact mul_mem (mul_mem (inv_mem (zpow_mem (zpow_mem h _) _)) two) (zpow_mem (zpow_mem h _) _)
    refine List.forall_mem_append.2 ⟨ih (List.nodup_append.1 nodup).1 (fun J h => turns J (by simp [h]))
      (fun J h J' h' => coprime J (by simp [h]) J' (by simp [h'])) ?_, by simpa using all⟩
    simpa [conjBy, mul_assoc] using mul_mem (mul_mem (all 0) h') (inv_mem (all 0))

end FourSphere
