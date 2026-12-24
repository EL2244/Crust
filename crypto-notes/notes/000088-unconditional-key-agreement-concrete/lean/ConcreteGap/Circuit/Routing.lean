import ConcreteGap.Circuit.Strings
import Shared.Complexity.Bits.Binary

/-!
# Switching and selecting

A switch costs two gates for each bit that passes through it. Selecting one row of a table costs two gates for each bit
of the table.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

theorem ptime_two_pow_of_le {n m : α → ℕ} (h : PTime e fun a => 2 ^ n a) (hm : PTime e m)
    (le : ∀ a, m a ≤ n a) : PTime e fun a => 2 ^ m a :=
  ((PTime.const 2).min_pow hm h).congr fun a => (min_eq_left (Nat.pow_le_pow_right two_pos (le a))).symm

/-- Two strings are exchanged if the bit `c` is set. -/
theorem Mat.swap {n : α → ℕ} {c : α → F2} {y : α → ℕ × ℕ → F2} (hc : Bit e Γ free c)
    (hy : Makes e Γ free (fun a k => k.1 < 2 ∧ k.2 < n a) y) (hn : PTime e n := by ptime) :
    Mat e Γ (fun a => 4 * n a) (fun _ => 2) n fun a b i => y a ((c a + b).val, i) :=
  .as (let_bits sum := Vec.of n (Bit.add (hy.get fun p => (0, p.2)) (hy.get fun p => (1, p.2)));
    let_bits first := Vec.of n (Bit.add (hy.get fun p => (0, p.2)) (Bit.mul hc.within (sum.get fun p => p.2)));
    Mat.entries (fun _ => 2) n (Bit.ite (fun p => p.1.2 = 0) (first.get fun p => p.2)
      (Bit.add (first.get fun p => p.2) (sum.get fun p => p.2))))
    (by
      rintro a - ⟨b, i⟩ ⟨hb, -⟩
      have two : (2 : F2) = 0 := rfl
      obtain rfl | rfl : b = 0 ∨ b = 1 := by dsimp only at hb; omega
      all_goals rcases F2.eq_zero_or_one (c a) with h | h
      all_goals simp [h, show (1 : F2).val = 1 from rfl, show (1 + 1 : F2) = 0 from rfl]
      all_goals generalize y a (0, i) = u; generalize y a (1, i) = v; revert u v; decide)
    (fun a _ => by simp [sum_range_succ]; omega)

/-- The gates of a decoder for `k` bits. It decodes the two halves of the address and multiplies the results. -/
def decoderCost (k : ℕ) : ℕ := 2 ^ (k / 2) * (k / 2) + (2 ^ (k - k / 2) * (k - k / 2) + 2 ^ k)

/-- One wire for each address, which is set if the address is `z`. -/
theorem Vec.decoder {k : α → ℕ} {z : α → ℕ → F2} (hz : Vec e Γ free k z) (hk : PTime e k)
    (h2 : PTime e fun a => 2 ^ k a) :
    Vec e Γ (fun a => decoderCost (k a)) (fun a => 2 ^ k a) fun a x => bitOf (∀ i < k a, z a i = binDigit x i) := by
  have hlow : PTime e fun a => 2 ^ (k a / 2) := ptime_two_pow_of_le h2 (by ptime) fun _ => Nat.div_le_self _ _
  have hhigh : PTime e fun a => 2 ^ (k a - k a / 2) := ptime_two_pow_of_le h2 (by ptime) fun _ => Nat.sub_le _ _
  refine .as (let_bits low := Vec.of (fun a => 2 ^ (k a / 2))
      (Test.equals (fun p => k p.1 / 2) (fun p => if p.1.2.testBit p.2 then 1 else 0) (hz.get fun p => p.2));
    let_bits high := Vec.of (fun a => 2 ^ (k a - k a / 2)) (Test.equals (fun p => k p.1 - k p.1 / 2)
      (fun p => if p.1.2.testBit p.2 then 1 else 0) (hz.get fun p => k p.1.1 / 2 + p.2));
    Vec.of (fun a => 2 ^ k a) (Test.and (low.get (fun p => p.2 % 2 ^ (k p.1 / 2)) fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
      (high.get (fun p => p.2 / 2 ^ (k p.1 / 2)) fun p live => Nat.div_lt_of_lt_mul (by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self _ _)]; exact live.2))))
    (fun a _ x _ => congrArg bitOf (propext ?_)) (by unfold decoderCost; count)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, binDigit]
  refine ⟨fun ⟨low, high⟩ i hi => ?_, fun all => ⟨fun i hi => by simp [all i (by omega), hi],
    fun i hi => by rw [all _ (by omega), add_comm]⟩⟩
  rcases lt_or_ge i (k a / 2) with h | h
  · simpa [h] using low i h
  · simpa only [Nat.add_sub_cancel' h, Nat.sub_add_cancel h] using high (i - k a / 2) (by omega)

/-- **A pass**: the row of a table at the address `z`. -/
theorem Vec.select {k w : α → ℕ} {z : α → ℕ → F2} {y : α → ℕ × ℕ → F2} (hz : Vec e Γ free k z)
    (table : Makes e Γ free (fun a i => i.1 < 2 ^ k a ∧ i.2 < w a) y) (hk : PTime e k := by ptime)
    (h2 : PTime e fun a => 2 ^ k a := by ptime) (hw : PTime e w := by ptime) :
    Vec e Γ (fun a => decoderCost (k a) + 2 * 2 ^ k a * w a) w fun a i => y a (num fun j : Fin (k a) => z a j, i) :=
  .as (let_bits chosen := Vec.decoder hz hk h2;
    Vec.of w (Bit.sum (fun p => 2 ^ k p.1) (Bit.mul (chosen.get fun p => p.2) (table.get fun p => (p.2, p.1.2)))))
    fun a _ i _ => by
      rw [sum_eq_single_of_mem (num fun j : Fin (k a) => z a j) (mem_range.2 (num_lt _)),
        bitOf_eq_one.2, one_mul]
      · exact fun j hj => (congrFun (bin_num fun j : Fin (k a) => z a j) ⟨j, hj⟩).symm
      intro x hx ne
      rw [bitOf_eq, ite_eq_right, zero_mul]
      exact fun same => ne ((num_bin (mem_range.1 hx)).symm.trans (congrArg num (funext fun j => (same j j.2).symm)))

/-- A table of `2 ^ w` values is doubled `w` times, each time by adding a table of differences. For a polynomial of low
degree, the differences have lower degree. -/
theorem Vec.byDifferences (w B : α → ℕ) (f : α → ℕ → F2) {t s c g} (start : Bit e Γ t c)
    (differences : Vec (counted e) (Γ.loop w) s (fun p => 2 ^ p.2) g)
    (right : ∀ a, Γ.live a → 2 ^ w a ≤ B a ∧ f a 0 = c a ∧ ∀ l < w a, ∀ x < 2 ^ l, f a (2 ^ l + x) = f a x + g ⟨a, l⟩ x)
    (hw : PTime e w := by ptime) (hB : PTime e B := by ptime) :
    Vec e Γ (fun a => t a + ∑ l ∈ range (w a), s ⟨a, l⟩ + 2 ^ w a) (fun a => 2 ^ w a) f := by
  have hsize : PTime (counted e) fun p => min (2 ^ p.2) (B p.1) := (PTime.const 2).min_pow .var hB.weaken
  have size (a) (live : Γ.live a) (l) (hl : l ≤ w a) : min (2 ^ l) (B a) = 2 ^ l :=
    min_eq_left ((Nat.pow_le_pow_right two_pos hl).trans (right a live).1)
  refine .as (Vec.iterate (t := t) (s := fun p => s p + 2 ^ p.2) w (fun a l => min (2 ^ l) (B a)) (fun a _ => f a)
    (Makes.reindex start (fun _ _ => ()) (.const _) (fun _ _ => le_rfl) fun a live x hx =>
      ⟨trivial, by rw [show x = 0 by omega, (right a live).2.1]⟩) (fun old => ?_) hw hsize) (by intros; rfl)
    (fun a _ => ?_) fun a live x hx => hx.trans_eq (size a live _ le_rfl).symm
  · refine .as (let_bits new := differences.within;
      Vec.append old.within (Vec.of (fun p => min (2 ^ p.2) (B p.1)) (Bit.add (old.get fun p => p.2) (new.get fun p => p.2))))
      ?_ (fun p _ => by tally; omega) ?_
    all_goals rintro ⟨a, l⟩ ⟨live, hl⟩ x
    all_goals simp only [size a live l hl.le, size a live (l + 1) hl]
    · intro hx
      split_ifs with low
      · rfl
      · rw [← (right a live).2.2 l hl _ (by omega), Nat.add_sub_cancel' (not_lt.1 low)]
    · omega
  · have := Nat.geomSum_lt (s := range (w a)) le_rfl fun _ => mem_range.1
    simp only [sum_add_distrib]; omega

/-- An affine function costs one gate for each value. -/
theorem Vec.affine (w B : α → ℕ) (f : α → ℕ → F2) {t s c u} (start : Bit e Γ t c) (slopes : Bit (counted e) (Γ.loop w) s u)
    (right : ∀ a, Γ.live a → 2 ^ w a ≤ B a ∧ f a 0 = c a ∧ ∀ l < w a, ∀ x < 2 ^ l, f a (2 ^ l + x) = f a x + u ⟨a, l⟩)
    (hw : PTime e w := by ptime) (hB : PTime e B := by ptime) :
    Vec e Γ (fun a => t a + ∑ l ∈ range (w a), s ⟨a, l⟩ + 2 ^ w a) (fun a => 2 ^ w a) f :=
  Vec.byDifferences w B f (g := fun p _ => u p) start
    (Makes.reindex slopes (fun _ _ => ()) (.const _) (fun _ _ => le_rfl) fun _ _ _ _ => ⟨trivial, rfl⟩) right hw hB

theorem binDigit_two_pow_add {l x : ℕ} (hx : x < 2 ^ l) (i : ℕ) :
    binDigit (2 ^ l + x) i = binDigit x i + if i = l then 1 else 0 := by
  unfold binDigit
  rcases lt_trichotomy i l with h | rfl | h
  · simp [Nat.testBit_two_pow_add_gt h, h.ne]
  · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
  · have := Nat.pow_le_pow_right two_pos h
    rw [Nat.pow_succ] at this
    simp [Nat.testBit_lt_two_pow (x := 2 ^ l + x) (i := i) (by omega), Nat.testBit_lt_two_pow (x := x) (i := i) (by omega), h.ne']

theorem sum_range_mul {M : Type} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∑ t ∈ range (m * n), f t = ∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem mul_add_div {n j : ℕ} (i : ℕ) (h : j < n) : (i * n + j) / n = i := by
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, zero_add]

theorem mul_add_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n :=
  mul_comm n i ▸ Nat.mul_add_lt_mul_of_lt_of_lt hi hj

theorem div_mod_lt {m n t : ℕ} (h : t < m * n) : t / n < m ∧ t % n < n :=
  ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ (Nat.pos_of_lt_mul_left h)⟩

theorem sum_div_mod {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) (m n : ℕ) :
    ∑ t ∈ range (m * n), f (t / n) (t % n) = ∑ i ∈ range m, ∑ j ∈ range n, f i j :=
  (sum_range_mul _ m n).trans <| sum_congr rfl fun i _ => sum_congr rfl fun j hj => by
    rw [mul_add_div i (mem_range.1 hj), Nat.mul_add_mod_of_lt (mem_range.1 hj)]

end ConcreteGap.Circuit
