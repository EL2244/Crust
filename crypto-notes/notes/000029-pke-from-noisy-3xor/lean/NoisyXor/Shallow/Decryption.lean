import LpnObfuscation.Cipher.Formulas

/-! # Decryption is a shallow formula

The rows of a noisy lookup matrix are divided into `g` groups of `R`. The key holds the tables of all rows, and marks one
group. A ciphertext holds the pointers of its address, and the message under the entry of each row. Decryption computes
each entry from the tables, as if there were no errors, and takes the majority in the marked group. -/

-- Keys are deeply nested tuples, so their instances of `Bits` are large.
set_option synthInstance.maxSize 4096

noncomputable section
namespace NoisyXor.Shallow
open Complexity Cryptography LpnObfuscation Finset

/-- The lookup tables of one row. -/
abbrev Tables (l K ν H : ℕ) : Type := Fin ν → Fin (2 ^ H) → Fin K → Str l → F2

/-- The pointers of one address, as indicator vectors, so that a lookup is an inner product. -/
abbrev Indicators (l K ν : ℕ) : Type := Fin ν → Fin K → Str l → F2

abbrev Key (g R l K ν H : ℕ) : Type := Str g × (Fin g × Fin R → Tables l K ν H)

abbrev Ciphertext (g R l K ν : ℕ) : Type := Indicators l K ν × (Fin g × Fin R → F2)

variable {g R l K ν H a b ρ : ℕ}

/-- The entry that the tables and the pointers predict. -/
def lookUp (T : Tables l K ν H) (χ : Indicators l K ν) : F2 := ∑ m, ∑ ι, ∏ a, ∑ π, χ m a π * T m ι a π

def decrypt (p : Key g R l K ν H × Ciphertext g R l K ν) : F2 :=
  ∑ i, p.1.1 i * majority fun v => p.2.2 (i, v) + lookUp (p.1.2 (i, v)) p.2.1

section Formulas
variable {X ι : Type} [Bits X] {d : ℕ} {f : ι → X → F2}

theorem formula_sum [Fintype ι] (few : Fintype.card ι ≤ 2 ^ a) (h : ∀ i, HasFormula (f i) (2 ^ b) d) :
    HasFormula (fun x => ∑ i, f i x) (2 ^ (a + b + 1)) d := by
  refine (HasFormula.sum univ fun i _ => h i).mono ?_ le_rfl
  have := (Nat.mul_le_mul_right (2 ^ b) few).trans_eq (pow_add 2 a b).symm
  have := Nat.two_pow_pos (a + b)
  rw [card_univ]
  omega

theorem formula_prod (T : Finset ι) (few : #T ≤ 2 ^ a) (h : ∀ i, HasFormula (f i) (2 ^ b) d) :
    HasFormula (fun x => ∏ i ∈ T, f i x) (2 ^ (b + a)) (d + a) := by
  classical
  induction a generalizing T with
  | zero =>
    obtain hT | hT : #T = 0 ∨ #T = 1 := by omega
    · obtain rfl := card_eq_zero.1 hT
      exact (HasFormula.const 1).mono (Nat.two_pow_pos _) le_rfl
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hT
      simpa only [prod_singleton, add_zero] using h i
  | succ a ih =>
    obtain ⟨half, sub, size⟩ := exists_subset_card_eq (min_le_left #T (2 ^ a))
    exact (((ih (T \ half) (by rw [card_sdiff_of_subset sub]; omega)).mul (ih half (by omega))).mono
      (le_of_eq (by ring)) le_rfl).congr fun x => (prod_sdiff sub).symm

/-- An input bit is added to a formula, or multiplied with it. -/
theorem formula_with_wire {wire f : X → F2} (h : HasFormula f (2 ^ b) d) (hw : IsProj wire) :
    HasFormula (fun x => wire x + f x) (2 ^ (b + 1)) d ∧ HasFormula (fun x => wire x * f x) (2 ^ (b + 1)) (d + 1) :=
  have input := (HasFormula.of_proj hw).mono (Nat.two_pow_pos b) d.zero_le
  ⟨(input.add h).mono (by omega) le_rfl, (input.mul h).mono (by omega) le_rfl⟩

theorem formula_lookUp {T : X → Tables l (2 ^ a) ν H} {χ : X → Indicators l (2 ^ a) ν} (hT : IsProj T) (hχ : IsProj χ)
    (copies : ν ≤ 2 ^ b) : HasFormula (fun x => lookUp (T x) (χ x)) (2 ^ (b + H + l + a + 4)) (a + 1) := by
  have term (m ι a π) : HasFormula (fun x => χ x m a π * T x m ι a π) (2 ^ 1) 1 :=
    (HasFormula.of_proj (IsProj.comp (g := fun χ : Indicators _ _ _ => χ m a π) (by fun_prop) hχ)).mul
      (.of_proj (IsProj.comp (g := fun T : Tables _ _ _ _ => T m ι a π) (by fun_prop) hT))
  have lookup (m ι a) := formula_sum (a := l) (by simp) (term m ι a)
  have product (m ι) := formula_prod (a := a) univ (by simp) (lookup m ι)
  have copy (m) := formula_sum (a := H) (by simp) (product m)
  exact (formula_sum (a := b) (by simpa using copies) copy).mono (Nat.pow_le_pow_right two_pos (by omega)) (by omega)

end Formulas

/-- With `2 ^ a` lookups in a product and `2 ^ ρ` votes in a majority, decryption has multiplicative depth `a + ρ + 2`. -/
theorem formula_decrypt (groups : g ≤ 2 ^ b) (copies : ν ≤ 2 ^ b) (votes : R ≤ 2 ^ ρ) :
    HasFormula (decrypt (g := g) (R := R) (l := l) (K := 2 ^ a) (ν := ν) (H := H))
      (2 ^ (2 * b + H + l + a + (ρ + 2) ^ 2 + 7)) (a + ρ + 2) := by
  let Input := Key g R l (2 ^ a) ν H × Ciphertext g R l (2 ^ a) ν
  have entry (row) := formula_lookUp (T := fun p : Input => p.1.2 row) (χ := fun p => p.2.1)
    ((IsProj.apply row).comp IsProj.id.fst.snd) IsProj.id.snd.fst copies
  have vote (row) := (formula_with_wire (wire := fun p : Input => p.2.2 row) (entry row)
    ((IsProj.apply row).comp IsProj.id.snd.snd)).1
  have group (i : Fin g) := HasFormula.majority (ρ := ρ) (fun v : Fin R => vote (i, v)) (by simpa using votes)
  rw [← pow_add] at group
  have marked (i) :=
    (formula_with_wire (wire := fun p : Input => p.1.1 i) (group i) ((IsProj.apply i).comp IsProj.id.fst.fst)).2
  exact (formula_sum (a := b) (by simpa using groups) marked).mono (Nat.pow_le_pow_right two_pos (by omega)) (by omega)

theorem len_key_add_len_ciphertext (groups : g ≤ 2 ^ b) (copies : ν ≤ 2 ^ b) (votes : R ≤ 2 ^ ρ) :
    len (Key g R l (2 ^ a) ν H) + len (Ciphertext g R l (2 ^ a) ν) ≤ 2 ^ (2 * b + H + l + a + ρ + 2) := by
  have le (c : ℕ) (h : c ≤ 2 * b + H + l + a + ρ) := Nat.pow_le_pow_right two_pos h
  calc _ = g + g * R * (ν * (2 ^ H * (2 ^ a * 2 ^ l))) + (ν * (2 ^ a * 2 ^ l) + g * R) := by simp
    _ ≤ 2 ^ b + 2 ^ b * 2 ^ ρ * (2 ^ b * (2 ^ H * (2 ^ a * 2 ^ l))) + (2 ^ b * (2 ^ a * 2 ^ l) + 2 ^ b * 2 ^ ρ) := by gcongr
    _ = 2 ^ b + 2 ^ (2 * b + H + l + a + ρ) + (2 ^ (b + a + l) + 2 ^ (b + ρ)) := by ring
    _ ≤ _ := by
      have := le b (by omega); have := le (b + a + l) (by omega); have := le (b + ρ) (by omega)
      rw [pow_add 2 _ 2]
      omega

end NoisyXor.Shallow
