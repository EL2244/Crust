import LargeCoefficients.Game
import LargeCoefficients.Background.Binary
/-!
# Raising the weights cannot lose the game; Max wins every row and loses every column (Section 3.2)
-/
namespace LargeCoefficients.Game
variable {G : Game}

@[simp] theorem layer_root : G.layer G.root = 0 := rfl
@[simp] theorem layer_next (u : G.Inner) (s : Fin G.n) : G.layer (G.next u s) = G.layer u + 1 := rfl
@[simp] theorem layer_last (s : Fin G.n) : G.layer (G.last s) = G.w + 1 := rfl

theorem card_vertex : Fintype.card G.Vertex = G.N := by simp [N, add_comm]

/-- Backward induction, from the last layer to the root. -/
theorem backward_induction {P : G.Vertex → Prop} (last : ∀ s, P (G.last s))
    (inner : ∀ u : G.Inner, (∀ s, P (G.next u s)) → P u) (u : G.Vertex) : P u := by
  induction h : G.w + 1 - G.layer u generalizing u with
  | zero =>
    obtain _ | ⟨i, s⟩ := u <;> simp only [layer] at h
    · omega
    · exact (Fin.ext (by simp; omega) : Fin.last G.w = i) ▸ last s
  | succ d ih => exact inner ⟨u, by omega⟩ fun s => ih _ (by simp only [layer_next]; omega)

theorem WinsFrom.mono {c c' : G.Weight → ℤ} {u j gain gain'} (h : G.WinsFrom c u j gain) (hc : ∀ e, c e ≤ c' e)
    (hgain : gain ≤ gain') : G.WinsFrom c' u j gain' := by
  induction h generalizing gain' with
  | finish h => exact .finish (h.trans (add_le_add hgain (hc _)))
  | move reply _ ih => exact .move reply fun s => ih s (add_le_add hgain (hc _))

theorem win_iff {x : G.InputBit → Bool} :
    G.win x = true ↔ ∃ j, G.WinsFrom (G.weights x) G.root j (G.weights x (.start j)) := by simp [win]

theorem win_monotone : Monotone G.win := fun x x' h => by
  have raised (e) : G.weights x e ≤ G.weights x' e := sub_le_sub_right (Nat.cast_le.2 (ofBits_mono fun i => h _)) _
  rw [Bool.le_iff_imp, win_iff, win_iff]
  exact .imp fun j wins => wins.mono raised (raised _)

theorem weights_bits {c : G.Weight → ℤ} (h : ∀ e, -(2 * G.M) ≤ c e ∧ c e < 2 * G.M) : G.weights (G.bits c) = c := by
  funext e
  have := h e
  have : 2 ^ (G.k + 2) = 4 * G.M := by rw [M]; ring
  simp only [weights, bits]
  rw [ofBits_testBit_of_lt (by omega)]
  omega

/-- Max wins a row by staying on the true copies. -/
theorem win_row (x : G.Row) : G.win (G.bits (G.rowWeights x)) = true := by
  have stay (u) : G.WinsFrom (G.rowWeights x) u (x u).1 (-(x u).2.val) := by
    induction u using backward_induction with
    | last s => exact .finish (by simp [rowWeights])
    | inner u ih => exact .move (fun s => (x (G.next u s)).1) fun s => (ih s).mono (fun _ => le_rfl) (by simp [rowWeights])
  have := (x G.root).2.pos
  rw [win_iff, weights_bits fun e => by cases e <;> simp only [rowWeights] <;> omega]
  exact ⟨(x G.root).1, (stay _).mono (fun _ => le_rfl) (by simp [rowWeights])⟩

/-- Max loses a column when Min follows the successors. -/
theorem win_column (y : G.Column) : G.win (G.bits (G.columnWeights y)) = false := by
  have rounding (q s : ℕ) : 0 ≤ 2 ^ s * (q / 2 ^ s : ℤ) ∧ 2 ^ s * (q / 2 ^ s : ℤ) ≤ q := by
    exact_mod_cast And.intro (Nat.zero_le (2 ^ s * (q / 2 ^ s))) (Nat.mul_div_le q (2 ^ s))
  have follow {u j gain} (h : G.WinsFrom (G.columnWeights y) u j gain) : 0 < gain + (y (u, j)).2.val := by
    induction h with
    | @finish s j _ h =>
      have := rounding (y (G.last s, j)).2 (y (G.last s, j)).1
      simp only [columnWeights] at h; omega
    | @move u j _ reply _ ih =>
      have := ih (y (u, j)).1
      simp only [columnWeights, ite_true] at this; omega
  have pos : 0 < G.M := Nat.two_pow_pos _
  rw [← Bool.not_eq_true, win_iff, weights_bits]
  · exact fun ⟨j, wins⟩ => by simpa [columnWeights] using follow wins
  · rintro (_ | _ | ⟨s, j⟩) <;> simp only [columnWeights]
    · omega
    · omega
    · have := rounding (y (G.last s, j)).2 (y (G.last s, j)).1
      omega

/-! ## The final weight of a column -/

/-- From position `s` upward, `q` exceeds `p` by exactly 1. If `p < q`, the highest position at which they differ is
such. -/
def OneAhead (s p q : ℕ) : Prop := q / 2 ^ s = p / 2 ^ s + 1

theorem exists_oneAhead {p q k : ℕ} (lt : p < q) (hq : q < 2 ^ k) : ∃ s < k, OneAhead s p q := by
  induction k generalizing p q with
  | zero => omega
  | succ k ih =>
    by_cases h : q = p + 1
    · exact ⟨0, by omega, by simpa [OneAhead]⟩
    · obtain ⟨s, hs, ahead⟩ := ih (p := p / 2) (q := q / 2) (by omega) (by omega)
      exact ⟨s + 1, by omega, by simpa only [OneAhead, Nat.div_div_eq_div_mul, pow_succ'] using ahead⟩

/-- **Lemma 3.2.** Rounded at such a position, the final weight of the column has a 1 wherever that of the row does. -/
theorem OneAhead.testBit {s p q k i : ℕ} (ahead : OneAhead s p q) (hp : p < 2 ^ k) (hq : q < 2 ^ k)
    (h : (p + 2 ^ k).testBit i) : (2 ^ s * (q / 2 ^ s) + 2 ^ k - 1).testBit i := by
  have pos := Nat.two_pow_pos s
  have le := Nat.mul_div_le q (2 ^ s)
  rw [ahead, mul_add] at le ⊢
  rw [show p + 2 ^ k = 2 ^ k * 1 + p by omega, Nat.testBit_two_pow_mul_add _ hp] at h
  rw [show 2 ^ s * (p / 2 ^ s) + 2 ^ s * 1 + 2 ^ k - 1 = 2 ^ k * 1 + (2 ^ s * (p / 2 ^ s) + (2 ^ s - 1)) by omega,
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  grind

end LargeCoefficients.Game
