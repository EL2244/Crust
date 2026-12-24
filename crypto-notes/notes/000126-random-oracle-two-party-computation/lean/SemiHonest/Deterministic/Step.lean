import SemiHonest.Background.Security
import SemiHonest.Deterministic.Rehearsable
import SemiHonest.Deterministic.Rehearsal.Combine
import SemiHonest.Deterministic.Rehearsal.Numbers

/-!
# One step of the new protocol

A correct and private protocol can be rehearsed (`exists_rehearsable`), and rehearsals with one more cut make a step
(`Setting.exists_isStep`). It remains to check that a fixed power of `2nR / δ` covers all the queries and errors involved.
-/

noncomputable section
namespace SemiHonest.Deterministic

/-- **Proposition 8.10.** If no value of `f` has more than half of the weight `ρ`, then a correct and private protocol with `R`
messages yields a step with `R + 2` bits that cuts off a share `1 / (1000 (R + 1))` of the weight. -/
theorem exists_step : ∃ C : ℕ, ∀ {X Y O : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (P : Protocol X Y O O) {dom : Set (X × Y)} {f : X → Y → O} {n k : ℕ} {δ K : ℝ},
    1 ≤ n → 1 ≤ k → Nat.card X ≤ 2 ^ n → Nat.card Y ≤ 2 ^ n → 0 < δ → δ < 1 → (2 * n * P.messages / δ) ^ C ≤ K →
    P.QueriesAtMost k → P.Correct dom f f (1 / K) → P.Private dom f f ⌊k ^ 2 * K⌋₊ (1 / K) →
    ∀ ρ : Law (X × Y), (∀ e ∈ ρ.support, e ∈ dom) → (∀ o, (ρ.pr fun e => f e.1 e.2 = o) ≤ 1 / 2) →
      ∃ step, IsStep dom f ρ (P.messages + 2) (1 / (1000 * (P.messages + 1))) δ step := by
  obtain ⟨c, exists_rehearsable⟩ := exists_rehearsable
  refine ⟨21 * (17 * c + 41), ?_⟩
  intro X Y O _ _ _ _ P dom f n k δ K hn hk cardX cardY δ_pos δ_lt hK few correct priv ρ within varied
  have n_le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have R_le : (1 : ℝ) ≤ P.messages := by exact_mod_cast P.messages_pos
  obtain ⟨a, precise, large, le⟩ := exists_base n_le R_le δ_pos δ_lt
  have a_le : (1 : ℝ) ≤ a := by linarith
  have a_pos : (0 : ℝ) < a := by linarith
  have large' : 1000 * (P.messages + 1) ≤ a := by exact_mod_cast (by linarith : (1000 : ℝ) * (P.messages + 1) ≤ a)
  have covers : (a : ℝ) ^ (17 * c + 41) ≤ K := by grw [le, ← pow_mul, hK]
  let b := Budget.ofBase (P.messages + 1) (k ^ 2 * a ^ (17 * c)) a (Nat.succ_le_succ P.messages_pos)
    (Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos (by omega))) large'
  have error : 1 / K ≤ (b.ζ ^ 4) ^ 2 / 100 :=
    calc 1 / K ≤ 1 / a ^ (17 * c + 41) := by gcongr
      _ ≤ 1 / a ^ 33 := by gcongr; omega
      _ ≤ 1 / (100 * a ^ 32) := by rw [pow_succ']; gcongr; linarith
      _ = ((1 / (a : ℝ) ^ 4) ^ 4) ^ 2 / 100 := by field_simp
  have learner : k ^ 2 * (2 * P.messages / b.ζ ^ 4) ^ c ≤ b.Q :=
    calc k ^ 2 * (2 * P.messages / (1 / (a : ℝ) ^ 4) ^ 4) ^ c ≤ k ^ 2 * (a / (1 / (a : ℝ) ^ 4) ^ 4) ^ c := by gcongr; linarith
      _ = ((k ^ 2 * a ^ (17 * c) : ℕ) : ℝ) := by push_cast; rw [pow_mul]; congr 2; field_simp
  have queries : 2 * b.Q + 3 * b.S ≤ ⌊k ^ 2 * K⌋₊ := Nat.le_floor <|
    calc ((2 * (k ^ 2 * a ^ (17 * c)) + 3 * (k ^ 2 * a ^ (17 * c) * a ^ 40) : ℕ) : ℝ)
        = k ^ 2 * (a ^ (17 * c) * (2 + 3 * a ^ 40)) := by push_cast; ring
      _ ≤ k ^ 2 * (a ^ (17 * c) * (a * a ^ 40)) := by gcongr; nlinarith only [one_le_pow₀ (n := 40) a_le, large, R_le]
      _ ≤ k ^ 2 * K := by grw [← pow_succ', ← pow_add, covers]
  obtain ⟨M, runs, rehearsable⟩ := exists_rehearsable P (dom := dom) (f := f) (s := 3 * b.S) hk (pow_pos b.ζ_pos 4)
    (by linarith [b.ζ_pow_le, b.ζ_le, b.τ_le]) learner few (correct.mono error) (priv.mono queries error)
  have card : Nat.card (X × Y) ≤ 2 ^ (n + n) := by rw [Nat.card_prod, pow_add]; gcongr
  have step := Setting.exists_isStep (m := a ^ 3) (x := 1 / a) (δ := δ) ⟨b, runs, dom, f, ρ, rehearsable⟩ card within varied
    (by positivity) (Nat.pow_pos (by omega))
  simp only [b, Budget.ofBase, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at step
  exact step (enough_rehearsals (by linarith) large) (small_error n_le (by linarith) a_le precise)

end SemiHonest.Deterministic
