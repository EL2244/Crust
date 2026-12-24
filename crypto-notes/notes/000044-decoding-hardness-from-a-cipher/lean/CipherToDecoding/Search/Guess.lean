import CipherToDecoding.Cipher.Basic

/-!
# Undoing the last step under a guessed key

Let `C = χ u + k`. Someone who takes `κ` for the final key reads `C` as the block `reread k κ u`. Where the guess is
right for a stretch, the reading is right too, unless a long chain carries an error in from above.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Function

section Windows
variable {n : ℕ} {u v : Block n} {a : ZMod n} {lo hi : ℤ}

/-- The two blocks agree at the positions `a + x` with `lo ≤ x < hi`. -/
def AgreeOn (u v : Block n) (a : ZMod n) (lo hi : ℤ) : Prop := ∀ x : ℤ, lo ≤ x → x < hi → u (a + x) = v (a + x)

theorem AgreeOn.mono (h : AgreeOn u v a lo hi) {lo' hi' : ℤ} (left : lo ≤ lo') (right : hi' ≤ hi) :
    AgreeOn u v a lo' hi' := fun x _ _ => h x (by omega) (by omega)

theorem AgreeOn.neighbours (h : AgreeOn u v a lo hi) {x : ℤ} (left : lo < x) (right : x + 1 < hi) :
    u (a + x + 1) = v (a + x + 1) ∧ u (a + x - 1) = v (a + x - 1) := by
  have up := h (x + 1) (by omega) right
  have down := h (x - 1) (by omega) (by omega)
  push_cast at up down
  exact ⟨by rwa [add_assoc], by rwa [add_sub_assoc]⟩

/-- Offsets that differ by less than `n` give different positions. -/
theorem offset_inj (a : ZMod n) {x y : ℤ} (left : y < x + n) (right : x < y + n) : a + x = a + y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (add_left_cancel h)
  exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 (by omega)))).symm

/-- The block that has the bits `w` from the position `a` on, and zeros elsewhere. -/
def bitsAt {m : ℕ} (a : ZMod n) (w : Fin m → F2) : Block n := fun x => if h : (x - a).val < m then w ⟨_, h⟩ else 0

/-- The `m` bits of a block from the position `a` on. -/
def bitsFrom (m : ℕ) (a : ZMod n) (k : Block n) : Fin m → F2 := fun i => k (a + i.val)

theorem bitsAt_bitsFrom [NeZero n] (m : ℕ) (a : ZMod n) (k : Block n) :
    AgreeOn (bitsAt a (bitsFrom m a k)) k a 0 m := by
  intro x nonneg lt
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
  have : (i : ZMod n).val < m := by rw [ZMod.val_natCast]; exact (Nat.mod_le i n).trans_lt (by omega)
  simp only [bitsAt, bitsFrom, Int.cast_natCast, add_sub_cancel_left, this, dite_true, ZMod.natCast_zmod_val]

/-- The effect of a change `δ` on the image under `χ` depends only on the neighbours of the changed bits. -/
theorem chi_add_congr {k κ δ : Block n} (same : chi u + k = chi v + κ)
    (near : ∀ i, δ i ≠ 0 → u (i + 1) = v (i + 1) ∧ u (i - 1) = v (i - 1)) : chi (u + δ) + k = chi (v + δ) + κ := by
  funext i
  have up : δ (i + 1) * u (i + 2) = δ (i + 1) * v (i + 2) := by
    by_cases h : δ (i + 1) = 0
    · rw [h, zero_mul, zero_mul]
    · rw [show i + 2 = i + 1 + 1 by ring, (near _ h).1]
  have down : δ (i + 2) * u (i + 1) = δ (i + 2) * v (i + 1) := by
    by_cases h : δ (i + 2) = 0
    · rw [h, zero_mul, zero_mul]
    · rw [show i + 1 = i + 2 - 1 by ring, (near _ h).2]
  have here := congrFun same i
  simp only [chi, Pi.add_apply] at here ⊢
  linear_combination here + up + down

/-- `u` shows the pattern `v` on the positions `S`. -/
def Shows (S : Finset (ZMod n)) (v u : Block n) : Prop := Set.EqOn u v S

variable [NeZero n]

theorem pr_shows (S : Finset (ZMod n)) (v : Block n) : (unif (Block n)).pr (Shows S v) = 1 / 2 ^ S.card := by
  refine ((congrArg (Law.pr · _) (unif_fun _ _)).trans (Law.pr_pi_forall_mem _ S fun a (b : F2) => b = v a)).trans ?_
  simp [pr_unif_eq]

/-- A pattern is independent of every event that ignores its positions. -/
theorem pr_shows_and (S : Finset (ZMod n)) (v : Block n) {B : Block n → Prop}
    (ignores : ∀ u u' : Block n, (∀ a, a ∉ S → u a = u' a) → B u → B u') :
    ((unif (Block n)).pr fun u => Shows S v u ∧ B u) = (unif (Block n)).pr B / 2 ^ S.card := by
  rw [div_eq_mul_one_div, ← pr_shows S v, ← Law.pr_prod_and, Law.pr_prod, unif_fun]
  conv_lhs => rw [Law.iid, ← Law.pi_resample _ (· ∈ S), Law.pr_bind]
  refine Law.ex_congr _ fun u => (Law.pr_map _ _ _).trans <| Law.pr_congr _ fun w => and_comm.trans (and_congr ?_ ?_)
  · exact ⟨ignores _ _ fun a ha => ite_eq_right ha, ignores _ _ fun a ha => (ite_eq_right ha).symm⟩
  · exact forall₂_congr fun a (ha : a ∈ S) => by simp only [ha, ite_true]

end Windows

variable {E : Cipher} {k κ u : Block E.n} {a : ZMod E.n} {lo hi : ℤ} {ℓ : ℕ}

/-- Undo the last step under the final key `κ`. -/
def undo (κ C : Block E.n) : Block E.n := invFun chi (C + κ)

theorem chi_undo (κ C : Block E.n) : chi (undo κ C) + κ = C := by
  rw [undo, rightInverse_invFun E.chi_bijective.2, add_add_cancel_right]

/-- The block `u` as it is read under the guess `κ`, when the final key is `k`. -/
def reread (k κ u : Block E.n) : Block E.n := undo κ (chi u + k)

theorem chi_reread (k κ u : Block E.n) : chi (reread k κ u) + κ = chi u + k := chi_undo _ _

theorem reread_eq {v : Block E.n} (h : chi v + κ = chi u + k) : reread k κ u = v :=
  E.chi_bijective.1 (add_right_cancel ((chi_reread k κ u).trans h.symm))

theorem chi_reread_apply (u : Block E.n) (right : κ a = k a) : chi (reread k κ u) a = chi u a :=
  add_right_cancel ((congrFun (chi_reread k κ u) a).trans (congrArg (chi u a + ·) right.symm))

theorem reread_bijective (k κ : Block E.n) : Bijective (reread k κ) :=
  Finite.injective_iff_bijective.1 fun u v h =>
    E.chi_bijective.1 (add_right_cancel (b := k) (by rw [← chi_reread k κ u, h, chi_reread]))

/-- Below a blocked interval, the reading is right as far as the guess is. -/
theorem reread_agreeOn (keys : AgreeOn κ k a lo (hi + 2 * ℓ)) (blocks : Blocks (chi u) (a + hi) ℓ) :
    AgreeOn (reread k κ u) u a lo hi := by
  intro x left right
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, hi = x + d := ⟨(hi - x).toNat, by omega⟩
  refine (eq_of_blocks (d := d) (ℓ := ℓ) (by omega) (by simpa [add_assoc] using blocks) fun j hj => ?_).symm
  exact (chi_reread_apply u (by simpa [add_assoc] using keys (x + j) (by omega) (by omega))).symm

theorem pr_not_blocks_chi (a : ZMod E.n) (fits : 2 * ℓ ≤ E.n) :
    ((unif (Block E.n)).pr fun u => ¬Blocks (chi u) a ℓ) ≤ 2 / 2 ^ ℓ :=
  (pr_unif_comp (law_bijective E.chi_bijective) fun z => ¬Blocks z a ℓ).trans_le (pr_not_blocks a fits)

/-- A guess that is right for `2 ℓ` more positions misreads a stretch with probability at most `2 / 2 ^ ℓ`. -/
theorem pr_not_agreeOn (keys : AgreeOn κ k a lo (hi + 2 * ℓ)) (fits : 2 * ℓ ≤ E.n) :
    ((unif (Block E.n)).pr fun u => ¬AgreeOn (reread k κ u) u a lo hi) ≤ 2 / 2 ^ ℓ :=
  (Law.pr_mono _ fun _ => mt (reread_agreeOn keys)).trans (pr_not_blocks_chi _ fits)

end CipherToDecoding.Search
