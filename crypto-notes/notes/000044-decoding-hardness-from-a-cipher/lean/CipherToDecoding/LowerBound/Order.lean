import CipherToDecoding.Cipher.Degree
import CipherToDecoding.LowerBound.Steps
import CipherToDecoding.RandomMatrices

/-!
# A round halves the order of a set of texts

The *order* of a set of blocks is the least degree of a polynomial whose sum over the set is 1. Here a set is given by a
list of blocks `x` and its indicator vector `w`. Lemma 17.6(a) says that a random matrix followed by the S-boxes halves
the order: with probability `1 / 4`, the first output bit of a word does the work of two variables.
-/

noncomputable section
namespace CipherToDecoding.LowerBound
open Complexity Finset Function Matrix

variable {I : Type} [Fintype I] {n d e : ℕ} [NeZero n] {w : I → F2} {x : I → Block n}

/-- The blocks `x i` with `w i = 1` have order at most `d`. -/
def OrderLE (w : I → F2) (x : I → Block n) (d : ℕ) : Prop := ∃ f : Block n → F2, DegLE f d ∧ ∑ i, w i * f (x i) = 1

theorem OrderLE.mono (h : OrderLE w x d) (le : d ≤ e) : OrderLE w x e := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem OrderLE.add_const (h : OrderLE w x d) (k : Block n) : OrderLE w (fun i => x i + k) d :=
  let ⟨f, deg, odd⟩ := h
  ⟨fun v => f (v + k), deg.comp_affine (IsAffine.id.add (.const k)), by simpa only [LinearBits.add_add_cancel_right]⟩

theorem orderLE_zero : OrderLE w x 0 ↔ ∑ i, w i = 1 := by
  refine ⟨fun ⟨f, deg, odd⟩ => ?_, fun odd => ⟨fun _ => 1, .const 1, by simpa only [mul_one]⟩⟩
  rw [sum_congr rfl fun i _ => congrArg (w i * ·) (LowDegree.eq_of_zero deg (x i) 0), ← sum_mul] at odd
  exact (F2.mul_eq_one_iff.1 odd).1

/-- Restricting the set by an affine condition lowers the order by at most one. -/
theorem OrderLE.of_restrict {g : Block n → F2} (hg : DegLE g 1) (h : OrderLE (fun i => w i * g (x i)) x d) :
    OrderLE w x (d + 1) :=
  let ⟨f, deg, odd⟩ := h
  ⟨fun v => f v * g v, deg.mul hg, (sum_congr rfl fun i _ => by ring).trans odd⟩

/-- The order of a set of distinct blocks is at most the logarithm of its size. -/
theorem orderLE_of_injective (distinct : Injective x) (nonzero : w ≠ 0) (small : hammingNorm w < 2 ^ d) :
    OrderLE w x d := by
  induction d generalizing w with
  | zero => exact (nonzero (hammingNorm_eq_zero.1 (by omega))).elim
  | succ d ih =>
    obtain ⟨i, hi⟩ := ne_iff.1 nonzero
    by_cases single : ∀ j ≠ i, w j = 0
    · exact (orderLE_zero.2 ((Fintype.sum_eq_single i single).trans (F2.eq_one_of_ne_zero hi))).mono (Nat.zero_le _)
    obtain ⟨j, ne, hj⟩ := not_forall₂.1 single
    obtain ⟨p, hp⟩ := ne_iff.1 (distinct.ne ne)
    -- both values of the coordinate `p` occur, and we fix it to the rarer one
    let half (b : F2) (s : I) : F2 := w s * (x s p + b)
    have occurs (b) : half b ≠ 0 := fun zero => hp <|
      (LinearBits.add_eq_zero.1 ((mul_eq_zero.1 (congrFun zero j)).resolve_left hj)).trans
        (LinearBits.add_eq_zero.1 ((mul_eq_zero.1 (congrFun zero i)).resolve_left hi)).symm
    have total : hammingNorm (half 0) + hammingNorm (half 1) = hammingNorm w := by
      simp only [hammingNorm_eq_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rcases F2.eq_zero_or_one (x s p) with h | h <;> simp [half, h, CharTwo.add_self_eq_zero]
    obtain ⟨b, rarer⟩ : ∃ b, hammingNorm (half b) < 2 ^ d :=
      (by omega : hammingNorm (half 0) < 2 ^ d ∨ hammingNorm (half 1) < 2 ^ d).elim (⟨0, ·⟩) (⟨1, ·⟩)
    exact .of_restrict (g := fun v => v p + b) ((DegLE.apply p).add (.const b)) (ih (occurs b) rarer)

/-! ## One word -/

/-- The first output bit of a word, whose three input bits are `rows j ⬝ᵥ v + k j`. -/
def wordBit (k : Fin 3 → F2) (rows : Fin 3 → Block n) (v : Block n) : F2 :=
  rows 0 ⬝ᵥ v + k 0 + (rows 1 ⬝ᵥ v + k 1 + 1) * (rows 2 ⬝ᵥ v + k 2)

/-- Up to a constant, every monomial of degree at most two is such a bit. -/
theorem exists_wordBit_eq (k : Fin 3 → F2) (o o' : Option (ZMod n)) :
    ∃ rows c, ∀ v : Block n, o.elim 1 v * o'.elim 1 v = wordBit k rows v + c := by
  obtain ⟨a, b, c, product⟩ : ∃ a b c, ∀ v : Block n, o.elim 1 v * o'.elim 1 v = a ⬝ᵥ v * b ⬝ᵥ v + c := by
    rcases o with _ | p <;> rcases o' with _ | q
    exacts [⟨0, 0, 1, by simp⟩, ⟨Pi.single q 1, Pi.single q 1, 0, by simp [F2.mul_self]⟩,
      ⟨Pi.single p 1, Pi.single p 1, 0, by simp [F2.mul_self]⟩, ⟨Pi.single p 1, Pi.single q 1, 0, by simp⟩]
  refine ⟨![(-k 2) • a + (-(k 1 + 1)) • b, a, b], c - k 0 - (k 1 + 1) * k 2, fun v => (product v).trans ?_⟩
  change _ = ((-k 2) • a + (-(k 1 + 1)) • b) ⬝ᵥ v + k 0 + (a ⬝ᵥ v + k 1 + 1) * (b ⬝ᵥ v + k 2) + _
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- The order is attained by a monomial. -/
theorem OrderLE.exists_monomial (h : OrderLE w x d) : ∃ T : Fin d → Option (ZMod n), ∑ i, w i * monVal T (x i) = 1 := by
  obtain ⟨f, deg, odd⟩ := h
  obtain ⟨c, hc⟩ := deg.exists_tuple
  by_contra none
  have even (T : Fin d → Option (ZMod n)) := F2.ne_one_iff.1 (not_exists.1 none T)
  simp only [hc, mul_sum, mul_left_comm (w _)] at odd
  rw [sum_comm] at odd
  simp [← mul_sum, even] at odd

/-- The bit of a word is quadratic in the entries of its rows. -/
theorem degLE_wordBit (k : Fin 3 → F2) (v : Block n) :
    DegLE (fun entries : Fin 3 × ZMod n → F2 => wordBit k (curry entries) v) 2 := by
  have input (j : Fin 3) :=
    (DegLE.sum univ fun (p : ZMod n) _ => LowDegree.mul_const (DegLE.apply (j, p)) (v p)).add (DegLE.const (k j))
  have product := ((input 1).add (DegLE.const 1)).mul (input 2)
  have sum := ((input 0).mono (Nat.le_succ 1)).add product
  simpa only [wordBit, dotProduct, curry] using sum

/-- If the order is not yet `d`, restricting the set by the bit of a random word may well lower it by two. -/
theorem le_pr_orderLE_wordBit (k : Fin 3 → F2) (h : OrderLE w x (d + 2)) (high : ¬OrderLE w x d) :
    1 / 2 ^ 2 ≤ (unif (Fin 3 → Block n)).pr fun rows => OrderLE (fun i => w i * wordBit k rows (x i)) x d := by
  obtain ⟨T, hT⟩ := h.exists_monomial
  obtain ⟨rows, b, hrows⟩ := exists_wordBit_eq k (T 0) (T (Fin.succ 0))
  obtain ⟨rest, deg, factor⟩ :
      ∃ rest : Block n → F2, DegLE rest d ∧ ∀ v, monVal T v = (wordBit k rows v + b) * rest v := by
    refine ⟨monVal fun q : Fin d => T q.succ.succ, degLE_monVal _, fun v => ?_⟩
    rw [← hrows, monVal, Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc, monVal]
  have low : ∑ i, w i * rest (x i) = 0 := F2.ne_one_iff.1 fun odd => high ⟨rest, deg, odd⟩
  have expand : ∑ i, w i * monVal T (x i) =
      ∑ i, w i * wordBit k rows (x i) * rest (x i) + b * ∑ i, w i * rest (x i) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [factor]; ring
  rw [expand, low, mul_zero, add_zero] at hT
  -- this sum is a non-zero quadratic polynomial in the rows
  have quadratic := DegLE.sum univ fun i _ =>
    LowDegree.mul_const (LowDegree.const_mul (w i) (degLE_wordBit k (x i))) (rest (x i))
  have often := LowDegree.le_pr_one quadratic (x := uncurry rows) (by simpa only [curry_uncurry] using hT)
  have uniform : law (curry : (Fin 3 × ZMod n → F2) → _) = unif _ := law_bijective (Equiv.curry _ _ _).bijective
  rw [← pr_unif_comp uniform]
  refine often.trans (Law.pr_mono _ fun v odd => ?_)
  exact ⟨rest, deg, odd⟩

/-! ## One round -/

theorem sboxes_first (v : Block n) (t : Fin (n / 3)) :
    sboxes v (3 * t : ℕ) = v (3 * t + 0 : ℕ) + (v (3 * t + 1 : ℕ) + 1) * v (3 * t + 2 : ℕ) := by
  rw [sboxes, ZMod.val_natCast_of_lt (by omega), Nat.mul_div_cancel_left _ three_pos,
    show ((3 * t.val : ℕ) : ZMod 3) = 0 by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]]
  rfl

/-- **Lemma 17.6(a).** A round with a random matrix very probably halves the order. -/
theorem OrderLE.pr_round (h : OrderLE w x (2 * d)) (k : Block n) :
    ((unif (GL (ZMod n) F2)).pr fun L => ¬OrderLE w (fun i => sboxes (L.val *ᵥ x i + k)) d) ≤
      4 * (2 ^ d * (7 / 8) ^ (n / 3)) := by
  -- a step may restrict the set by the bit of a new word, which costs one degree after the round
  let step (t : Fin (n / 3)) (rows : Fin 3 → Block n) (w w' : I → F2) :=
    w' = w ∨ w' = fun i => w i * wordBit (fun j => k (3 * t + j : ℕ)) rows (x i)
  have halves (L : Matrix (ZMod n) (ZMod n) F2) (j U w)
      (wins : Wins step (OrderLE · x (2 * 0)) (fun t j => L (3 * t + j : ℕ)) j U w) :
      OrderLE w (fun i => sboxes (L *ᵥ x i + k)) j := by
    induction j generalizing U w with
    | zero => exact orderLE_zero.2 (orderLE_zero.1 wins)
    | succ j ih =>
      obtain ⟨t, -, w', rfl | rfl, rest⟩ := wins
      · exact (ih _ _ rest).mono j.le_succ
      · refine .of_restrict (DegLE.apply ((3 * t : ℕ) : ZMod n)) ?_
        simp only [sboxes_first]
        exact ih _ _ rest
  -- each word lowers the order before the round by two, with probability at least `1 / 4`
  have tail := pr_not_wins_le (step := step) (unif (Fin 3 → Block n)) (fun j w => OrderLE w x (2 * j)) (p := 1 / 2 ^ 2)
    (by norm_num) (reserve := 0) (fun j w U within pos => by
      obtain ⟨t, ht⟩ := card_pos.1 pos
      refine ⟨t, ht, ?_⟩
      by_cases low : OrderLE w x (2 * j)
      · rw [Law.pr_eq_one _ fun _ => ⟨w, .inl rfl, low⟩]; norm_num
      · exact (le_pr_orderLE_wordBit _ within low).trans (Law.pr_mono _ fun _ h => ⟨_, .inr rfl, h⟩))
    (m := n / 3) (U := univ) h (by simp)
  rw [← unif_fun, ← pr_unif_comp (law_table (e := fun (t : Fin (n / 3)) (j : Fin 3) => ((3 * t + j : ℕ) : ZMod n))
    fun t t' j j' same => by
      have : 3 * t.val + j = 3 * t'.val + j' := (natCast_inj_of_lt (by omega) (by omega)).1 same
      omega), show (1 - 1 / 2 ^ 2 / 2 : ℝ) = 7 / 8 by norm_num] at tail
  exact (pr_invertible_le fun L => ¬OrderLE w (fun i => sboxes (L *ᵥ x i + k)) d).trans <|
    mul_le_mul_of_nonneg_left (le_trans (Law.pr_mono _ fun L => mt (halves L d univ w)) tail) (by norm_num)

end CipherToDecoding.LowerBound
