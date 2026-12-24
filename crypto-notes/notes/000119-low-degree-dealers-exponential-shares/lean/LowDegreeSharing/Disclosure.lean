import LowDegreeSharing.LowerBound.Expansion
import LowDegreeSharing.Background.OneWayIndex

/-!
# Conditional disclosure of secrets (Theorem 5.2)

The database takes over the role of the access structure. The affine map is public randomness, Alice sends the rough
copy of the server with the database, and Bob computes the copies of the other servers for himself.
-/

namespace LowDegreeSharing

open Finset Real

theorem chooseAtMost_le {m : ℕ} (hm : 2 ≤ m) (d : ℕ) : chooseAtMost m d ≤ 2 * m ^ d := by
  induction d with
  | zero => simp [chooseAtMost]
  | succ d ih =>
    rw [chooseAtMost, sum_range_succ, two_mul]
    exact add_le_add (ih.trans (by rw [pow_succ']; gcongr)) (Nat.choose_le_pow m _)

/-- It takes at least `N / 2` bits to name the two polynomials that make up the copy of the first server, because they
determine most of the database. -/
theorem Disclosure.Realizes.many_copies {k N d M : ℕ} {δ ε : ℝ} {X : Fin (k + 1) → Type} {f : (∀ i, X i) → Bool}
    {P : Disclosure X} [AddCommGroup P.Randomness] [AddCommGroup (P.Message 0)] (realizes : P.Realizes f δ ε)
    (errors : SmallErrors δ ε) (isIndex : IsIndexFunction f N) (degree : ∀ x s, DegreeLE (P.send 0 x s) d)
    (short : P.size ≤ M) :
    N / 2 ≤ logb 2 (Nat.card {g : (Fin (M + extraBits δ ε) → Bool) → P.Message 0 // IsCubePolynomial g d} ^ 2 : ℕ) := by
  obtain ⟨database, index, value⟩ := isIndex
  obtain ⟨s₀, s₁, distinct⟩ := exists_pair_ne P.Secret
  let Seed := Fin (M + extraBits δ ε)
  -- All the messages, as Bob puts them together from the copy `g` of the first.
  let messages (y : Fin N) (ρ : Affine Seed P.Randomness) (s : P.Secret) (g : (Seed → Bool) → P.Message 0) (u) :
    ∀ i, P.Message i := Fin.cons (g u) fun i => P.send i.succ (index.symm y i) s (affine ρ u)
  rw [sq, ← Nat.card_prod]
  refine index_needs_long_message (R := Affine Seed P.Randomness)
    (fun D ρ => (⟨_, (degree (database.symm D) s₀).comp_affine ρ⟩, ⟨_, (degree (database.symm D) s₁).comp_affine ρ⟩))
    (fun y (g, ρ) => threshold δ ε < statDist (law (messages y ρ s₀ g.1)) (law (messages y ρ s₁ g.2))) fun D y => ?_
  -- Bob is right whenever `ρ` gives a rough copy.
  let x : ∀ i, X i := Fin.cons (database.symm D) (index.symm y)
  refine le_trans (Law.pr_mono _ fun ρ => mt fun rough => ?_)
    (pr_not_roughCopy errors (card_le_of_size_le short) (P.view x s₀) (P.view x s₁))
  have copy (s) : (messages y ρ s fun u => P.send 0 (database.symm D) s (affine ρ u)) =
      fun u => P.view x s (affine ρ u) := funext fun u => funext (Fin.cases rfl fun _ => rfl)
  have bit : f x = D y := by simp [value, x]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, copy, copy, ← bit]
  exact (rough.allowed_iff distinct (realizes.reveals x) fun h => realizes.hides x (by simpa using h)).symm

/-- **Theorem 5.2.** -/
theorem disclosure_lower_bound : DisclosureLowerBound := by
  rintro k N d M δ ε X f P - errors isIndex realizes ⟨_, degree⟩ short
  obtain ⟨_, degree⟩ := degree 0 rfl
  have many := realizes.many_copies errors isIndex degree short
  have six := errors.six_le_extraBits
  rw [← Nat.cast_add]
  generalize hm : M + extraBits δ ε = m at many
  have first : Nat.card (P.Message 0) ≤ 2 ^ M := by
    have := (single_le_sum (fun i _ => logb_two_natCast_nonneg (Nat.card (P.Message i))) (mem_univ 0)).trans short
    exact_mod_cast (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 Nat.card_pos)).1 this
  have : Nonempty {g : (Fin m → Bool) → P.Message 0 // IsCubePolynomial g d} := ⟨⟨_, .const 0⟩⟩
  have few : Nat.card {g : (Fin m → Bool) → P.Message 0 // IsCubePolynomial g d} ^ 2 ≤ 2 ^ (4 * m ^ (d + 1)) :=
    calc _ ≤ ((2 ^ M) ^ chooseAtMost (Fintype.card (Fin m)) d) ^ 2 :=
          Nat.pow_le_pow_left (card_cubePolynomials.trans (Nat.pow_le_pow_left first _)) 2
      _ ≤ 2 ^ (m * (2 * m ^ d) * 2) := by
        rw [← pow_mul 2, ← pow_mul, Fintype.card_fin]
        exact Nat.pow_le_pow_right two_pos
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (by omega) (chooseAtMost_le (by omega) d)))
      _ = _ := by congr 1; ring
  have bits := many.trans ((logb_le_iff_le_pow (k := 4 * m ^ (d + 1)) one_lt_two
    (Nat.cast_pos.2 (pow_pos Nat.card_pos 2))).2 (mod_cast few))
  rw [one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), ← Nat.cast_add_one, rpow_natCast]
  push_cast at bits
  linarith

end LowDegreeSharing
