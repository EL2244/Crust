import RandomizedEncodings.Junk.Vote
import RandomizedEncodings.Junk.Typical
import Shared.Complexity.Math.F2

/-!
# A pair of symbols, over the integers (Lemma 9.2)

Two symbols `u` and `u + v`, next to a complemented copy, multiply integers by `v` apart from junk. The fraction of junk
is `1/4` for `v = 0` and `1/2` for `v = 1`, and a vote with the threshold `3/8` makes it exponentially small.

The junk space depends on the state, so the encoder cannot simply add a random vector from it. The paper finds a
substitute by a random choice in a lattice. We use instead that a row which is told `v` knows the whole state. So for
each guess of `v` a basis of the junk space is a local matrix, and the encoder adds a random vector for both guesses.
-/

noncomputable section

namespace RandomizedEncodings.Fourier

open Complexity Finset Matrix Junk

/-- The character `(-1) ^ v`, with integer values. -/
def sign : AddChar F2 ℤ := .zmodChar 2 neg_one_sq

theorem sign_eq : ∀ v : F2, sign v = 1 - 2 * (v.val : ℤ) := by decide

/-- The paper's `N(u, v)`. The row `(ι, c)` depends only on `u + v ι`. -/
def pair (u v : F2) : Matrix (F2 × F2) (F2 × F2) ℤ := of fun i j =>
  if i.2 = j.2 ∧ u + v * i.1 ≠ i.2 then (if i.1 = j.1 then 1 else -1) else 0

/-- The change of coordinates that adds `s` times the second member of each pair to the first. -/
def shear (s : ℤ) : Matrix (F2 × F2) (F2 × F2) ℤ := of fun i j =>
  if i = j then 1 else if i.2 = j.2 ∧ i.1 = 0 then s else 0

/-- The coordinates that are free of junk after the shear by `sign v`. -/
abbrev Clean (u v : F2) (i : F2 × F2) : Prop := i.1 = 0 ∨ v = 0 ∧ u = i.2

theorem shear_mul_pair : ∀ u v i, Clean u v i → ∀ j, (shear (sign v) * pair u v) i j = v.val * shear (sign v) i j := by
  decide

theorem shear_inverse : ∀ v, shear (-sign v) * shear (sign v) = 1 := by decide

/-- A matrix that has at most `k` nonzero rows in some basis factors through `k` dimensions. -/
theorem factor_of_few_rows {ι : Type} [Fintype ι] [DecidableEq ι] {Φ Ψ E : Matrix ι ι ℤ} {k : ℕ} (hΨ : Ψ * Φ = 1)
    (h : Nat.card {x // ¬∀ y, (Φ * E) x y = 0} ≤ k) :
    ∃ (L : Matrix ι (Fin k) ℤ) (M : Matrix (Fin k) ι ℤ), E = L * M := by
  let Row := {x // ¬∀ y, (Φ * E) x y = 0}
  obtain ⟨e⟩ : Nonempty (Row ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
  refine ⟨Ψ.submatrix id (fun x : Row => x.val) * (1 : Matrix (Fin k) (Fin k) ℤ).submatrix e id,
    (1 : Matrix (Fin k) (Fin k) ℤ).submatrix id e * (Φ * E).submatrix (fun x : Row => x.val) id, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (submatrix 1 e id), submatrix_mul_submatrix_eq_one (mul_one 1) e.injective,
    Matrix.one_mul]
  conv_lhs => rw [← Matrix.one_mul E, ← hΨ, Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype fun x => ∀ y, (Φ * E) x y = 0,
    sum_eq_zero fun x _ => by rw [x.2 j, mul_zero], zero_add]
  rfl

/-- The vote among `32 t` pairs. -/
def pairVote (t : ℕ) (u : Fin (32 * t) → F2) (v : F2) : Matrix (Fin (32 * t) → F2 × F2) (Fin (32 * t) → F2 × F2) ℤ :=
  vote (12 * t) fun l => pair (u l) v

/-- The vote multiplies by `v`, apart from junk in a fraction `2 / 2 ^ t` of the dimensions. -/
theorem pairVote_factors (t : ℕ) (u : Fin (32 * t) → F2) (v : F2) :
    ∃ (L : Matrix (Fin (32 * t) → F2 × F2) (Fin (2 * 4 ^ (32 * t) / 2 ^ t)) ℤ)
      (M : Matrix (Fin (2 * 4 ^ (32 * t) / 2 ^ t)) (Fin (32 * t) → F2 × F2) ℤ),
      pairVote t u v - (v.val : ℤ) • 1 = L * M := by
  classical
  let Φ := tensor fun _ : Fin (32 * t) => shear (sign v)
  let Right (x : Fin (32 * t) → F2 × F2) : Prop := ∀ y, (Φ * (pairVote t u v - (v.val : ℤ) • 1)) x y = 0
  have clean (l : Fin (32 * t)) : (#{i | Clean (u l) v i} : ℝ) / Fintype.card (F2 × F2) = (3 - v.val) / 4 := by
    have count : (#{i | Clean (u l) v i} : ℝ) + v.val = 3 := by
      exact_mod_cast (by decide : ∀ u v : F2, #{i | Clean u v i} + v.val = 3) (u l) v
    rw [← count, show Fintype.card (F2 × F2) = 4 from rfl]
    push_cast
    ring
  have few := card_atypical_le (t := t) (ε := 1 / 8) (fun l => Clean (u l) v) Right clean (by norm_num)
    (by push_cast; linarith) fun x low _ y => by
      have rows (l) (hl : l ∈ ({l | Clean (u l) v (x l)} : Finset _)) := shear_mul_pair _ _ _ (mem_filter.1 hl).2
      have many : 20 * t < #{l | Clean (u l) v (x l)} + 8 * t * v.val := by
        rw [Nat.cast_mul, Nat.cast_ofNat] at low
        exact_mod_cast (by linarith : (20 * t : ℝ) < #{l | Clean (u l) v (x l)} + 8 * t * v.val)
      generalize ({l | Clean (u l) v (x l)} : Finset _) = good at rows many
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply, sub_eq_zero]
      obtain hv | hv : v.val = 0 ∨ v.val = 1 := (by decide : ∀ v : F2, v.val = 0 ∨ v.val = 1) v
      · simp only [hv, Nat.cast_zero, zero_mul, zero_smul] at rows many ⊢
        exact vote_no good rows (by have := card_add_card_compl good; rw [Fintype.card_fin] at this; omega) y
      · simp only [hv, Nat.cast_one, one_mul, one_smul] at rows many ⊢
        exact vote_yes good rows (by omega) y
  refine factor_of_few_rows (Φ := Φ) (Ψ := tensor fun _ => shear (-sign v))
    (by rw [tensor_mul, shear_inverse, tensor_one]) ((Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).2 ?_)
  rw [show Fintype.card (F2 × F2) = 4 from rfl, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at few
  exact_mod_cast few

/-- At the state `(u, v)`, the row `(ι, c)` has the address `u + v ι`. -/
def pairAddress {a : ℕ} (j : Fin a → F2 × F2) (s : (Fin a → F2) × F2) : Fin a → F2 := fun l => s.1 l + s.2 * (j l).1

/-- **Lemma 9.2.** Multiplication by `(-1) ^ v` is local, apart from junk in the columns of a narrow local
matrix `Z`. -/
theorem exists_pair (t : ℕ) : ∃ (κ : Type) (_ : Fintype κ)
    (Z : (Fin (32 * t) → F2) × F2 → Matrix (Fin (32 * t) → F2 × F2) κ ℤ)
    (S : (Fin (32 * t) → F2) × F2 → Matrix κ (Fin (32 * t) → F2 × F2) ℤ),
    Fintype.card κ * 2 ^ t ≤ 4 * 4 ^ (32 * t) ∧ IsLocal pairAddress Z ∧
      IsLocal pairAddress fun s => sign s.2 • 1 + Z s * S s := by
  choose L M h using pairVote_factors t
  have local_vote : IsLocal pairAddress fun s : (Fin (32 * t) → F2) × F2 => pairVote t s.1 s.2 :=
    IsLocal.vote (address := fun l (i : F2 × F2) (s : (Fin (32 * t) → F2) × F2) => s.1 l + s.2 * i.1)
      (H := fun l s => pair (s.1 l) s.2) (fun l i j s s' e => by simp only [pair, of_apply, e]) _
  refine ⟨F2 × Fin (2 * 4 ^ (32 * t) / 2 ^ t), inferInstance,
    fun s => of fun j c => -2 * L (fun l => pairAddress j s l + c.1 * (j l).1) c.1 j c.2,
    fun s => of fun c j => if c.1 = s.2 then M s.1 s.2 c.2 j else 0, ?_,
    fun j c s s' e => by simp only [of_apply, e], ?_⟩
  · have := Nat.div_mul_le_self (2 * 4 ^ (32 * t)) (2 ^ t)
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_assoc]
    omega
  · have right_guess (s : (Fin (32 * t) → F2) × F2) (j j') :
        ∑ c : F2 × Fin _, -2 * L (fun l => pairAddress j s l + c.1 * (j l).1) c.1 j c.2 *
          (if c.1 = s.2 then M s.1 s.2 c.2 j' else 0) = -2 * (L s.1 s.2 * M s.1 s.2) j j' := by
      rw [Fintype.sum_prod_type, sum_comm, Matrix.mul_apply, Finset.mul_sum]
      simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, pairAddress, add_add_cancel_right, mul_assoc]
    intro j j' s s' e
    have := local_vote j j' e
    simp only [Matrix.add_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [of_apply, right_guess, ← h, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sign_eq]
    linear_combination -2 * this

end RandomizedEncodings.Fourier
