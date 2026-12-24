import ThresholdCircuits.Regions.Strings
import Shared.LinearAlgebra.Growth

/-!
# Formulas can compare long numbers

A word `x` stands for the number `Nat.ofBits x`. The program will test linear inequalities between numbers that are far
too long for a table. We add them column by column, as at school. The running sum of a column is small, so it fits into
one cell.
-/

namespace ThresholdCircuits.Simulation

open Finset Shared
open Nat (ofBits)

variable {Ω ι κ : Type} {cells : Ω → ι → ℕ} {Z t w : ℕ} {q : Ω → ℤ}

/-- In `t` steps, the small number `q` can be written into a new cell. A step is a table on three cells. -/
structure Computes (cells : Ω → ι → ℕ) (Z t : ℕ) (q : Ω → ℤ) : Prop where
  small : ∀ ω, |q ω| ≤ Z
  cheap : Cheap (withCell cells (2 * Z + 2)) (t * (tripleSize (2 * Z + 2) + (2 * Z + 2))) (6 * t)
    fun p => if q p.1 = (p.2 : ℕ) - Z then 1 else 0

namespace Computes

theorem zero : Computes cells Z 1 fun _ => 0 :=
  ⟨by simp, .mono (.table_three none none none (fun p => ⟨p.2.2, p.2.2, p.2.2⟩) (fun _ => by split_ifs <;> simp)
    fun _ _ (e : Fin.val _ = Fin.val _) _ _ => by rw [e]) (by omega) (by omega)⟩

/-- Read one more bit, and update the number. -/
theorem step (h : Computes cells Z t q) {b : Ω → Bool} (hb : IsCell cells fun ω => (b ω).toNat) (δ : ℤ → ℕ → ℤ)
    (small : ∀ ω, |δ (q ω) (b ω).toNat| ≤ Z) : Computes cells Z (t + 1) fun ω => δ (q ω) (b ω).toNat := by
  have old := h.cheap.comp (cells' := withCell (withCell cells (2 * Z + 2)) (2 * Z + 2)) (fun p => (p.1.1, p.2))
    fun o => .inl ⟨o.map some, fun _ => by cases o <;> rfl⟩
  have table : Cheap (withCell (withCell (fun (b : Bool) (_ : Unit) => b.toNat) (2 * Z + 2)) (2 * Z + 2))
      (tripleSize (2 * Z + 2)) 5 fun p => if δ ((p.2 : ℕ) - Z) p.1.1.toNat = (p.1.2 : ℕ) - Z then 1 else 0 :=
    .table_three none (some none) (some (some ())) (fun p => ⟨p.2.2, p.1.2.2, (Bool.toNat_lt _).trans_le le_add_self⟩)
      (fun _ => by split_ifs <;> simp) fun _ _ e₁ e₂ e₃ => by
        simp only [withCell, Option.elim] at e₁ e₂ e₃
        rw [e₁, e₂, e₃]
  have new := table.comp (cells' := withCell (withCell cells (2 * Z + 2)) (2 * Z + 2))
      (fun p => ((b p.1.1, p.1.2), p.2)) <| by
    rintro (_ | _ | _)
    exacts [.inl ⟨none, fun _ => rfl⟩, .inl ⟨some none, fun _ => rfl⟩,
      hb.comp (φ := fun p : (Ω × _) × _ => p.1.1) fun i => .inl ⟨some (some i), fun _ => rfl⟩]
  refine ⟨small, ((old.mul new).sum_cell.mono (by rw [add_one_mul t, add_assoc]) le_rfl).congr fun p => ?_⟩
  obtain ⟨r, hr, e⟩ : ∃ r < 2 * Z + 2, q p.1 = (r : ℕ) - Z :=
    ⟨(q p.1 + Z).toNat, by have := abs_le.1 (h.small p.1); omega⟩
  rw [Fintype.sum_eq_single (⟨r, hr⟩ : Fin _) fun r' ne => by
    exact mul_eq_zero_of_left (ite_eq_right fun h => ne (Fin.ext (by dsimp only at h ⊢; omega))) _]
  simp [e]

/-- Add up a column of bits with signs. -/
theorem add_sum {n : ℕ} (h : Computes cells Z t q) (hq : ∀ ω, |q ω| ≤ n) {b : κ → Ω → Bool}
    (hb : ∀ i, IsCell cells fun ω => (b i ω).toNat) {c : κ → ℤ} (hc : ∀ i, |c i| ≤ 1) (I : Finset κ) (hZ : n + #I ≤ Z) :
    Computes cells Z (t + #I) (fun ω => q ω + ∑ i ∈ I, c i * (b i ω).toNat) ∧
      ∀ ω, |q ω + ∑ i ∈ I, c i * (b i ω).toNat| ≤ (n + #I : ℕ) := by
  induction I using Finset.cons_induction with
  | empty => simpa using ⟨h, hq⟩
  | cons i I _ ih =>
    simp only [card_cons, sum_cons, add_comm (c i * _), ← add_assoc] at hZ ⊢
    obtain ⟨ih, le⟩ := ih (by omega)
    have term (ω : Ω) : |c i * (b i ω).toNat| ≤ 1 := by cases b i ω <;> simp [hc]
    have small (ω : Ω) : |q ω + ∑ i ∈ I, c i * (b i ω).toNat + c i * (b i ω).toNat| ≤ (n + #I + 1 : ℕ) :=
      (abs_add_le ..).trans ((add_le_add (le ω) (term ω)).trans (by omega))
    exact ⟨ih.step (hb i) (fun a b => a + c i * b) fun ω => (small ω).trans (Nat.cast_le.2 hZ), small⟩

/-- The sign of a sum of `n` bits with coefficients of `W` binary digits. The number `q` is the carry. -/
theorem sign [Fintype κ] {n W : ℕ} (hn : Fintype.card κ = n) {b : κ → Ω → Bool}
    (hb : ∀ i, IsCell cells fun ω => (b i ω).toNat) {c : κ → ℤ} (hc : ∀ i, |c i| ≤ 2 ^ W)
    (h : Computes cells (n + n) t q) (hq : ∀ ω, |q ω| ≤ n) :
    Computes cells (n + n) (t + (W + 1) * (n + 1)) fun ω => if 0 ≤ q ω + ∑ i, c i * (b i ω).toNat then 0 else n := by
  have noBit : IsCell cells fun _ => false.toNat := .inr ⟨0, fun _ => rfl⟩
  induction W generalizing t q c with
  | zero =>
    simpa [add_assoc, hn] using (h.add_sum hq hb hc univ (by simp [hn])).1.step noBit
      (fun a _ => if 0 ≤ a then 0 else n) fun _ => by split_ifs <;> simp
  | succ W ih =>
    obtain ⟨column, le⟩ := h.add_sum (c := (c · % 2)) hq hb (fun i => abs_le.2 (by omega)) univ (by simp [hn])
    rw [card_univ, hn] at column le
    have carry (ω : Ω) : |(q ω + ∑ i, c i % 2 * (b i ω).toNat) / 2| ≤ n :=
      abs_le.2 (by have := abs_le.1 (le ω); omega)
    convert ih (c := (c · / 2)) (fun i => abs_le.2 (by have := abs_le.1 (hc i); omega))
      (column.step noBit (fun a _ => a / 2) fun ω => (carry ω).trans (by simp)) carry using 1
    · ring
    funext ω
    have : ∑ i, c i * (b i ω).toNat = ∑ i, c i % 2 * (b i ω).toNat + 2 * ∑ i, c i / 2 * (b i ω).toNat := by
      simp only [mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, show ∀ x : ℤ, x % 2 + 2 * (x / 2) = x by omega]
    exact if_congr (by omega) rfl rfl

end Computes

theorem ofBits_eq_sum (x : Bits w) : ofBits x = ∑ j : Fin w, 2 ^ j.1 * (x j).toNat := by
  induction w with
  | zero => simp
  | succ w ih => simp [Nat.ofBits_succ, ih, Fin.sum_univ_succ, mul_sum, pow_succ', mul_assoc, add_comm (x 0).toNat]

theorem existsUnique_word {a : ℕ} (h : a < 2 ^ w) : ∃! x : Bits w, ofBits x = a :=
  ⟨_, (Nat.ofBits_testBit a w).trans (Nat.mod_eq_of_lt h), by rintro x rfl; simp⟩

/-- In a linear inequality between three words, the constant need not be much longer than a word. -/
theorem exists_short_constant (w : ℕ) (c₀ : ℤ) {c : Fin 3 → ℤ} (hc : ∀ k, |c k| ≤ 1) : ∃ c₁ : ℤ, |c₁| ≤ 2 ^ (w + 2) ∧
    ∀ x : Fin 3 → Bits w, c₀ ≤ ∑ k, c k * ofBits (x k) ↔ c₁ ≤ ∑ k, c k * ofBits (x k) := by
  have : (0 : ℤ) < 2 ^ w := by positivity
  refine ⟨max (-2 ^ (w + 2)) (min c₀ (2 ^ (w + 2))), abs_le.2 (by rw [pow_add]; omega), fun x => ?_⟩
  have term (k : Fin 3) : |c k * ofBits (x k)| ≤ 2 ^ w := by
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_left (by positivity) (hc k)).trans (mod_cast (Nat.ofBits_lt_two_pow _).le)
  have := And.intro (abs_le.1 (term 0)) (And.intro (abs_le.1 (term 1)) (abs_le.1 (term 2)))
  rw [Fin.sum_univ_three, pow_add]
  omega

/-- **A linear inequality between three words has a formula of polynomial size and degree.** -/
theorem exists_cheap_inequality : ∃ P, PolyBounded P ∧
    ∀ {Ω ι : Type} {cells : Ω → ι → ℕ} {w : ℕ} (x : Fin 3 → Ω → Bits w) (c₀ : ℤ) (c : Fin 3 → ℤ),
      (∀ k j, IsCell cells fun ω => (x k ω j).toNat) → (∀ k, |c k| ≤ 1) →
      Cheap cells (P w) (P w) fun ω => if c₀ ≤ ∑ k, c k * ofBits (x k ω) then 1 else 0 := by
  let steps (w : ℕ) := 1 + (w + 2 + 1) * (3 * w + 1 + 1)
  let Z (w : ℕ) := 3 * w + 1 + (3 * w + 1)
  refine ⟨fun w => steps w * (tripleSize (2 * Z w + 2) + (2 * Z w + 2)) + 6 * steps w,
    by simp only [tripleSize, steps, Z]; fun_prop, fun {Ω ι cells w} x c₀ c hx hc => ?_⟩
  obtain ⟨c₁, short, same⟩ := exists_short_constant w c₀ hc
  -- The constant is the coefficient of one more bit, which is always 1.
  let coefficient (i : Option (Fin 3 × Fin w)) : ℤ := i.elim (-c₁) fun p => c p.1 * 2 ^ p.2.1
  have bounded : ∀ i, |coefficient i| ≤ 2 ^ (w + 2) := by
    rintro (_ | ⟨k, j⟩)
    · simpa [coefficient] using short
    · simpa [coefficient, abs_mul] using mul_le_mul (hc k)
        (pow_le_pow_right₀ (one_le_two (α := ℤ)) (show j.1 ≤ w + 2 by omega)) (by positivity) zero_le_one
  have sign := Computes.sign (cells := cells) (n := 3 * w + 1) (b := fun i ω => i.elim true fun p => x p.1 ω p.2)
    (c := coefficient) (by simp) (Option.rec (.inr ⟨1, fun _ => rfl⟩) fun p => hx p.1 p.2) bounded .zero
    fun _ => by positivity
  refine ((sign.cheap.comp (fun ω => (ω, ⟨Z w, by simp only [Z]; omega⟩)) ?_).mono le_self_add le_add_self).congr
    fun ω => if_congr ?_ rfl rfl
  · rintro (_ | i)
    exacts [.inr ⟨Z w, fun _ => rfl⟩, .inl ⟨i, fun _ => rfl⟩]
  rw [same, sub_self, Ne.ite_eq_left_iff (by omega)]
  simp [coefficient, Fintype.sum_option, Fintype.sum_prod_type, ofBits_eq_sum, mul_sum, mul_assoc]

end ThresholdCircuits.Simulation
