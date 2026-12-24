import MinRankToLPN.Statements.Merging
import MinRankToLPN.Merging.Formal

/-!
# Fewer products (Sections 4 and 11)

Selector bits let us choose the layout of every product (`exists_deals`). For some choice, the cross terms read only a fraction `1 / b`
of the bits after `G = O(b² g)` generations, and each factor a fraction `1 / gb` (`exists_layout`). These generations leave `G²`
products (`merges_of_layout`). The number of cross terms is raised to a power in each of them, and we can afford that because `r` is a
tiny power of the size of a pad.
-/

namespace MinRankToLPN
open Merging Filter

namespace Merging
variable {g b e r G A A' W k : ℕ}

/-- The three steps together. The position has `G` blocks of `W * k` bits, a cross term reads `A` blocks, a column index has room for
`A'` blocks, and each step of depth saves `k` bits. -/
theorem exists_merger (two : 2 ≤ g) (some : 0 < r) (pos : 0 < G) (hk : 0 < k) (long : 41 ^ 2 * (g * (G + 1)) ≤ A ^ 2)
    (share : A + A' ≤ g * A') (spare : 41 ≤ A') (hg : g ≤ G) (wide : 2 * (G + (4 * g ^ g + 4) * (2 * g) ^ G) ≤ W)
    (few : (r ^ g + 1) ^ (G * W) ≤ 2 ^ k) :
    Nonempty (Merger g r (Fin (2 ^ (A' * (W * k)))) (Fin (2 ^ (A' * (W * k) + G * (W * k)))) (2 ^ (G * (W * k)))
      (1 + (G * W + 1) * G + 1) (G * G)) := by
  have : NeZero g := ⟨by omega⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (4 * g ^ g + 4) * k := ⟨_, rfl⟩
  have block : 2 * (G + L * (2 * g) ^ G) ≤ W * k := by
    refine le_trans ?_ (Nat.mul_le_mul_right k wide)
    rw [mul_assoc 2, hL, add_mul G, mul_right_comm _ k]
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _)
  have many := Nat.le_mul_of_pos_right L (Nat.pow_pos (n := G) (show 0 < 2 * g by omega))
  have bits : k * (G * W) = G * (W * k) := by ring
  have leaves : 2 ^ (L * (2 * g) ^ G) * 2 ^ L ≤ Fintype.card (Fin (2 ^ (A' * (W * k)))) := by
    have := Nat.mul_le_mul_right (W * k) spare
    rw [Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  -- A slice has room for the name of a cross term and for all that it reads.
  have room : Fintype.card (Fin (2 ^ (A' * (W * k)))) * Fintype.card (Fin (2 ^ (A * (W * k)))) ≤
      Fintype.card (Fin (2 ^ (A' * (W * k)))) ^ g := by
    rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_right (W * k) share])
  have : Nonempty (Fin (2 ^ (A' * (W * k)))) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  refine nonempty_merger (Pos := Fin G × Fin (W * k) → Bool) ?_ (Function.Embedding.nonempty_of_card_le (by simp)).some
    (Function.Embedding.nonempty_of_card_le (by simpa using Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))).some
  generalize formalPads _ _ _ _ _ = p
  -- Each cross term can be traded for at most `2 ^ L` products with layouts of our choice.
  obtain ⟨Idx, _, lower, upper, deals⟩ := p.exists_deals (Fin G × Fin (W * k) → Bool) _ room some
    (Nat.mul_pos pos (by omega)).ne' few (by rw [hL]; linarith) leaves (by simp [bits, pow_add])
  have : Nontrivial Idx := Fintype.one_lt_card_iff_nontrivial.1 lower
  -- A block has more bits than it takes to name a node, so one choice suits all nodes.
  have count (j) (le : j ≤ G) : Fintype.card (generation g Idx j).Node ≤ 2 ^ (L * (2 * g) ^ G) :=
    (card_generation_le upper j).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le)))
  have factors : Fintype.card Idx * g + 1 ≤ 2 ^ L * 2 ^ g :=
    (Nat.add_le_add (Nat.mul_le_mul_right g upper) Nat.one_le_two_pow).trans (Nat.mul_le_mul_left (2 ^ L) Nat.lt_two_pow_self)
  obtain ⟨layout⟩ := exists_layout g Idx (w := W * k) long (by omega) spare count <|
    (Nat.mul_le_mul Nat.lt_two_pow_self (Nat.mul_le_mul_left _ factors)).trans <| by
      simp only [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
  exact Pads.merges_of_layout layout (by simpa [bits] using deals) (by simp) (by simp) count
    ((Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans leaves)).trans room)

/-- The same, with all sizes written as powers of `q = 2 ^ l`. -/
theorem canMerge_of_blocks (two : 2 ≤ g) (pos : 0 < A' * b) (he : 0 < e) (long : 41 ^ 2 * (g * (A' * b + 1)) ≤ A ^ 2)
    (share : A + A' ≤ g * A') (spare : 41 ≤ A') (hg : g ≤ A' * b)
    (wide : 2 * (A' * b + (4 * g ^ g + 4) * (2 * g) ^ (A' * b)) ≤ W) :
    CanMerge g e (e * (A' * W * (g + 1) * (A' * b) * W)) b (A' * b * (A' * b)) := by
  refine ⟨1 + (A' * b * W + 1) * (A' * b) + 1, e * (A' * W * (g + 1) * (A' * b) * W) * (1 + b), ?_⟩
  filter_upwards [eventually_ge_atTop 2]
  rintro _ large ⟨l, rfl⟩
  have hl : 0 < l := Nat.pos_of_ne_zero fun h => by simp [h] at large
  have r2 : 2 ≤ (2 ^ l) ^ e := large.trans (Nat.le_self_pow he.ne' _)
  have merger := exists_merger (r := (2 ^ l) ^ e) (k := l * e * (g + 1) * (A' * b * W)) two (by omega) pos
    (Nat.mul_pos (by positivity) (Nat.mul_pos pos (by omega))) long share spare hg wide (by
      rw [pow_mul 2, pow_mul 2, pow_mul 2, pow_succ]
      exact Nat.pow_le_pow_left (by nlinarith [Nat.one_le_pow g ((2 ^ l) ^ e) (by omega)]) _)
  have transport {x y z x' y' z' r pads H : ℕ} (h : Nonempty (Merger g r (Fin x) (Fin y) z pads H)) (hx : x = x') (hy : y = y')
      (hz : z = z') : Nonempty (Merger g r (Fin x') (Fin y') z' pads H) := by subst hx hy hz; exact h
  apply transport merger <;> rw [← pow_mul] <;> congr 1 <;> ring

/-- The exponent is huge, but its logarithm is polynomial: each of the constants in it is at most a small power of `2 ^ G²`. -/
theorem exponent_le (hA : A ≤ G) (hg : 2 * g ≤ G) (large : 18 ≤ G) (hW : W = 2 * (G + (4 * g ^ g + 4) * (2 * g) ^ G)) :
    A * W * (g + 1) * G * W ≤ 2 ^ (9 * G ^ 2) := by
  have power {x y} (hx : x ≤ G) (hy : y ≤ G) : x ^ y ≤ 2 ^ G ^ 2 := by
    rw [pow_two, pow_mul]
    exact (Nat.pow_le_pow_left (hx.trans Nat.lt_two_pow_self.le) y).trans (Nat.pow_le_pow_right (Nat.two_pow_pos G) hy)
  rw [pow_mul']
  generalize 2 ^ G ^ 2 = Y at power
  have hG : G ≤ Y := by simpa using power le_rfl (show 1 ≤ G by omega)
  have hW : W ≤ Y * Y * Y := calc
    W ≤ 2 * (Y + 8 * Y * Y) := hW.trans_le <| Nat.mul_le_mul_left 2 <| Nat.add_le_add hG <|
      Nat.mul_le_mul (by have := power (x := g) (y := g) (by omega) (by omega); omega) (power hg le_rfl)
    _ ≤ _ := by linarith [Nat.mul_le_mul_left (Y * Y) (large.trans hG), Nat.le_mul_self Y]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hA.trans hG) hW) (show g + 1 ≤ Y by omega)) hG) hW).trans_eq
    (by ring)

end Merging

/-- **Merging (Section 4.3, and our form of Proposition 11.1).** Let the `g` column indices have a fraction `1 / b` of the bits of a position.
Then products of `g` factors merge into `G²` products, where `G = 2¹³ b² g`, however many there were. The number of column indices has to be a
huge constant power of the number of products. -/
theorem canMerge {g b e G : ℕ} (two : 2 ≤ g) (hb : 1 ≤ b) (he : 1 ≤ e) (hG : G = 2 ^ 13 * b ^ 2 * g) :
    ∃ a, e ≤ a ∧ a ≤ e * 2 ^ (9 * G ^ 2) ∧ CanMerge g e a (g * b) (G ^ 2) := by
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (h + 1) * b := ⟨_, rfl⟩
  have gx : h + 1 ≤ x := hx ▸ Nat.le_mul_of_pos_right _ hb
  have bx : b ≤ x := hx ▸ Nat.le_mul_of_pos_left _ h.succ_pos
  have blocks : 8192 * b * x = G := by rw [hG, hx]; ring
  have bG : 8192 * b ≤ G := blocks ▸ Nat.le_mul_of_pos_right _ (by omega)
  have xG : 8192 * x ≤ G := blocks ▸ Nat.mul_le_mul_right _ (by omega)
  have long : 41 ^ 2 * ((h + 1) * (8192 * b * x + 1)) ≤ (h * (8192 * b)) ^ 2 := by
    have half : x ≤ 2 * (h * b) := by rw [hx, ← mul_assoc]; exact Nat.mul_le_mul_right b (by omega)
    rw [show (h + 1) * (8192 * b * x + 1) = 8192 * (x * x) + (h + 1) by rw [hx]; ring]
    linarith [Nat.le_mul_self x, Nat.mul_le_mul half half]
  have merge := canMerge_of_blocks two (by omega) he long (le_of_eq (by ring)) (by omega) (by omega) le_rfl
  rw [blocks, ← pow_two] at merge
  have : 0 < G := by omega
  exact ⟨_, Nat.le_mul_of_pos_right _ (by positivity), Nat.mul_le_mul_left e (exponent_le bG (by omega) (by omega) rfl), hx ▸ merge⟩

theorem productsMerge : ProductsMerge := fun _ two _ hb _ he => canMerge two hb he rfl

/-- The race needs only this much: the number of products and the logarithm of the exponent are polynomial in `g` and `b`. -/
theorem few_products : ∃ C : ℕ, ∀ g ≥ 2, ∀ b ≥ 1, ∀ e ≥ 1, ∃ a H,
    e ≤ a ∧ a ≤ e * 2 ^ (g * b) ^ C ∧ H ≤ (g * b) ^ C ∧ CanMerge g e a (g * b) H := by
  refine ⟨34, fun g two b hb e he => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ 13 * b ^ 2 * g := ⟨_, rfl⟩
  obtain ⟨a, lower, upper, merge⟩ := canMerge two hb he hG
  have polynomial : 9 * G ^ 2 ≤ (g * b) ^ 34 := calc
    _ ≤ 9 * G ^ 2 * g ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    _ = 9 * 2 ^ 26 * (g * b) ^ 4 := by rw [hG]; ring
    _ ≤ (g * b) ^ 30 * (g * b) ^ 4 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.mul_le_mul two hb) 30))
    _ = _ := by rw [← pow_add]
  exact ⟨a, G ^ 2, lower, upper.trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_right two_pos polynomial)), by omega, merge⟩

end MinRankToLPN
