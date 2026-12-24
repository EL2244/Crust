import Shared.Complexity.Computability.Minsky
import Shared.Complexity.Computability.Search
import TwoRelators.Higman.Tests

/-!
# Enumerable sets are testable

Every enumerable set of numbers is recognized by iterating a map that is affine on residue classes, as Collatz's is. Such a
map is a recursion of the kind that testable sets allow. We keep a group element beside a register, and run this program:
guess a word, recording its value and its number; turn the number into the input of the map; iterate the map; and keep the
value of the word if the register reaches zero.
-/

namespace TwoRelators.Higman

open Function Complexity
open Group (IsFinitelyPresented)

variable {ι α β Γ : Type} [Group Γ]

/-! ## Two facts about enumerable sets -/

theorem isEnumerable_image [Coded α] [Listable α] [Coded β] {A : Set α} (h : IsEnumerable A) {f : α → β}
    (hf : TuringComputable f) : IsEnumerable (f '' A) := by
  obtain ⟨D, hD, h⟩ := isEnumerable_iff.1 h
  have : f '' A = {b | ∃ p, p ∈ D ∧ f p.1 = b} := by ext; simp [h]
  rw [this]
  exact IsEnumerable.exists (IsDecidable.isEnumerable (by computable))

/-- The theorems of Minsky and Conway: a Collatz-like map recognizes any enumerable set of numbers. -/
theorem exists_recognizer {A : Set ℕ} (h : IsEnumerable A) :
    ∃ (g : ℕ → ℕ) (d b q : ℕ), IsCollatzLike g ∧ ∀ n, n ∈ A ↔ ∃ s, g^[s] (d * (b ^ n - 1) + q) = 0 := by
  classical
  have graph : {p : ℕ × ℕ | (if p.1 ∈ A then some 0 else none) = some p.2} = (·, 0) '' A := by
    ext ⟨n, y⟩
    by_cases hy : 0 = y <;> simp [hy]
  obtain ⟨_, M, hM⟩ := IsEnumerable.exists_counterMachine (f := fun n => if n ∈ A then some 0 else none)
    (graph ▸ isEnumerable_image h (by computable))
  obtain ⟨g, d, b, q, like, -, hg⟩ := M.exists_collatz
  exact ⟨g, d, b, q, like, fun n => by rw [← hg, hM]; by_cases hn : n ∈ A <;> simp [hn, funext_iff]⟩

/-! ## A register -/

/-- A register, which holds an integer. -/
abbrev Register : Type := Multiplicative ℤ

/-- The register with the content `n`. -/
def holding (n : ℕ) : Register := .ofAdd (n : ℤ)

/-- Multiplies the group element by `c`, and replaces the content `n` of the register by `a n + b`. -/
def move (c : Γ) (a b : ℕ) (x : Γ × Register) : Γ × Register := (c * x.1, .ofAdd (a * x.2.toAdd + b))

@[simp] theorem move_holding (c γ : Γ) (a b n : ℕ) : move c a b (γ, holding n) = (c * γ, holding (a * n + b)) := rfl

theorem isAffine_move (c : Γ) (a b : ℕ) : IsAffine (move c a b) := fun x y =>
  Prod.ext (by simp [move, mul_assoc]) (Multiplicative.toAdd.injective (by simp [move]; ring))

theorem move_injective (c : Γ) {a : ℕ} (pos : 0 < a) (b : ℕ) : Injective (move c a b) := fun x y h =>
  have : a * x.2.toAdd + b = a * y.2.toAdd + b := congrArg Prod.snd h
  Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (Int.eq_of_mul_eq_mul_left (by omega) (add_right_cancel this))

variable [IsFinitelyPresented Γ]

/-- We can iterate a map that is affine on the residue classes modulo `m`. The powers of `c` count the steps. -/
theorem Testable.iterate {γ : ι → Γ} {n : ι → ℕ} (h : Testable (.range fun i => (γ i, holding (n i)))) (c : Γ)
    (g : ℕ → ℕ) {m : ℕ} (pos : 0 < m) (affine : ∀ r, ∃ a, ∀ x, g (m * x + r) = a * x + g r) :
    Testable (.range fun p : ι × ℕ => (c ^ p.2 * γ p.1, holding (g^[p.2] (n p.1)))) := by
  choose a affine using affine
  refine h.reach (fun r : Fin m => move 1 m r) (fun r => move c (a r) (g r)) (fun _ => isAffine_move _ _ _)
    (fun _ => move_injective _ pos _) (fun _ => isAffine_move _ _ _) ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(i, 0), by simp⟩
  · rintro r ⟨w, z⟩ ⟨⟨i, s⟩, h⟩
    obtain ⟨hw, hz⟩ : c ^ s * γ i = 1 * w ∧ (g^[s] (n i) : ℤ) = m * z.toAdd + r := Prod.ext_iff.1 h
    obtain ⟨x, rfl⟩ : ∃ x : ℕ, z = holding x := Int.eq_ofNat_of_zero_le (a := z.toAdd) <| not_lt.1 fun neg => by
      have := Int.mul_le_mul_of_nonneg_left (show z.toAdd ≤ -1 by omega) (Int.natCast_nonneg m)
      omega
    have hz : g^[s] (n i) = m * x + r := Int.ofNat_inj.1 hz
    exact ⟨(i, s + 1), by simp only [move_holding, iterate_succ_apply', hz, affine, pow_succ', mul_assoc, hw, one_mul]⟩
  · rintro S ⟨start, closed⟩ _ ⟨⟨i, s⟩, rfl⟩
    induction s with
    | zero => exact start ⟨i, by simp⟩
    | succ s ih =>
      have := closed ⟨g^[s] (n i) % m, Nat.mod_lt _ pos⟩ (c ^ s * γ i, holding (g^[s] (n i) / m))
      simp only [move_holding, ← affine, Nat.div_add_mod, one_mul] at this
      simpa only [iterate_succ_apply', pow_succ', mul_assoc] using this ih

/-- We can keep those group elements whose register lies in a given enumerable set. -/
theorem Testable.filter {γ : ι → Γ} {n : ι → ℕ} (h : Testable (.range fun i => (γ i, holding (n i)))) {A : Set ℕ}
    (hA : IsEnumerable A) : Testable (γ '' (n ⁻¹' A)) := by
  obtain ⟨g, d, b, q, ⟨m, pos, like⟩, recognizes⟩ := exists_recognizer hA
  have power (s : ℕ) : (fun x => b * x + (b - 1))^[s] 0 = b ^ s - 1 := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [iterate_succ_apply', ih, pow_succ', Nat.mul_sub_one]
      obtain rfl | hb := b.eq_zero_or_pos
      · simp
      · have := Nat.le_mul_of_pos_right b (pow_pos hb s)
        omega
  -- Add a second register. While the first is lowered by `s`, the second rises to `bˢ - 1`.
  have h := h.image (f := (·, holding 0)) fun x y => by simp
  rw [← Set.range_comp] at h
  have h := Testable.iterate h (1, (holding 1)⁻¹) (fun x => b * x + (b - 1)) one_pos fun r => ⟨b, fun x => by ring⟩
  -- Run the recognizer on the second register.
  have h := h.image (isAffine_move 1 d q)
  simp only [← Set.range_comp, comp_def, move_holding, power] at h
  have h := h.iterate 1 g pos fun r => (like r).imp fun _ => And.right
  -- Keep what ends with both registers at zero.
  have h := h.preimage (f := fun γ : Γ => ((γ, 1), 1)) (fun x y => by simp) fun _ _ h => congrArg (·.1.1) h
  refine (congrArg Testable (Set.ext fun w => ?_)).mp h
  have first (s n : ℕ) : (holding 1 ^ s)⁻¹ * holding n = 1 ↔ s = n := by
    rw [inv_mul_eq_one, ← Multiplicative.toAdd.injective.eq_iff]; simp [holding]
  have second (n : ℕ) : holding n = 1 ↔ n = 0 := by simp [holding]
  simp [recognizes, first, second, and_assoc, and_comm (a := γ _ = w)]

/-! ## The number of a word -/

variable [Fintype β]

/-- The number whose digits are the letters of a word. The digits start from one. -/
noncomputable def number (v : List β) : ℕ := v.foldr (fun b n => Fintype.card β * n + (Fintype.equivFin β b + 1)) 0

theorem number_injective : Injective (number : List β → ℕ)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | b :: v, b' :: v', h => by
    have h : Fintype.card β * number v + Fintype.equivFin β b = Fintype.card β * number v' + Fintype.equivFin β b' :=
      Nat.succ.inj h
    obtain rfl : b = b' := by simpa [Nat.mod_eq_of_lt, Fin.val_inj] using congrArg (· % Fintype.card β) h
    rw [number_injective (Nat.eq_of_mul_eq_mul_left (Fintype.equivFin β b).pos (Nat.add_right_cancel h))]

/-- We can guess a word letter by letter, and record its value and its number. -/
theorem testable_numbered (x : β → Γ) : Testable (.range fun v : List β => ((v.map x).prod, holding (number v))) := by
  refine (testable_singleton (1, holding 0)).reach (fun _ => id)
    (fun b => move (x b) (Fintype.card β) (Fintype.equivFin β b + 1)) (fun _ _ _ => by simp) (fun _ => injective_id)
    (fun _ => isAffine_move _ _ _) ⟨⟨Set.singleton_subset_iff.2 ⟨[], rfl⟩, ?_⟩, ?_⟩
  · rintro b _ ⟨v, rfl⟩
    exact ⟨b :: v, rfl⟩
  · rintro S ⟨start, closed⟩ _ ⟨v, rfl⟩
    induction v with
    | nil => exact start rfl
    | cons b v ih => exact closed b _ ih

/-- **The values of an enumerable set of words form a testable set.** -/
theorem testable_of_isEnumerable [Coded β] [Nonempty β] (x : β → Γ) {R : Set (List β)} (hR : IsEnumerable R) :
    Testable ((fun v => (v.map x).prod) '' R) := by
  have := (testable_numbered x).filter (isEnumerable_image hR (f := number) (by unfold number; computable))
  rwa [Set.preimage_image_eq _ number_injective] at this

end TwoRelators.Higman
