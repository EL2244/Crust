import ConcreteGap.Circuit.Routing

/-!
# Alice's circuit for a bucket

A bit of Alice's position is a function `Z` of the two bits of the label, and these are affine in the tile. So it has degree
two, and costs two gates for each tile.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

/-- The affine form with the coefficients `c 0, …, c (w - 1)` and the constant `c w`. -/
def affineForm (w : ℕ) (c x : ℕ → F2) : F2 := ∑ l ∈ range w, c l * x l + c w

theorem affineForm_zero (w : ℕ) (c : ℕ → F2) : affineForm w c (binDigit 0) = c w := by simp [affineForm, binDigit]

theorem affineForm_step {w l x : ℕ} (c : ℕ → F2) (hl : l < w) (hx : x < 2 ^ l) :
    affineForm w c (binDigit (2 ^ l + x)) = affineForm w c (binDigit x) + c l := by
  simp only [affineForm, binDigit_two_pow_add hx, mul_add, sum_add_distrib]
  simp [hl, add_right_comm]

/-- A function of two bits is a table of four. -/
theorem table_induction {P : (F2 → F2 → F2) → Prop} (Z : F2 → F2 → F2)
    (h : ∀ p q r s : F2, P fun u v => if u = 0 then if v = 0 then p else q else if v = 0 then r else s) : P Z := by
  convert h (Z 0 0) (Z 0 1) (Z 1 0) (Z 1 1) with u v
  rcases F2.eq_zero_or_one u with rfl | rfl <;> rcases F2.eq_zero_or_one v with rfl | rfl <;> rfl

/-- The gates for one bit of all of Alice's positions in a bucket. -/
def quadraticCost (w : ℕ) : ℕ := 12 + w * (2 * w + 3) + 2 * 2 ^ w

/-- All values of a function `Z` of two affine forms. Its differences are affine. -/
theorem Vec.quadratic {w : α → ℕ} {c d : α → ℕ → F2} (Z : α → F2 → F2 → F2) (hZ : ∀ u v, Bit e Γ free fun a => Z a u v)
    (hc : Vec e Γ free (fun a => w a + 1) c) (hd : Vec e Γ free (fun a => w a + 1) d) (hw : PTime e w)
    (hT : PTime e fun a => 2 ^ w a) :
    Vec e Γ (fun a => quadraticCost (w a)) (fun a => 2 ^ w a)
      fun a x => Z a (affineForm (w a) (c a) (binDigit x)) (affineForm (w a) (d a) (binDigit x)) := by
  refine .mono (let_bits first := Bit.add (hZ 0 0) (hZ 1 0);
    let_bits second := (Bit.add (hZ 0 0) (hZ 0 1)).within;
    let_bits mixed := Bit.add first.within (Bit.add (hZ 0 1) (hZ 1 1)).within;
    -- The two partial derivatives at the label of the tile 0.
    let_bits along_c := Bit.add first.within (Bit.mul (hd.get w) mixed);
    let_bits along_d := Bit.add second.within (Bit.mul (hc.get w) mixed.within);
    Vec.byDifferences w (fun a => 2 ^ w a) _
      (Bit.add (Bit.add (hZ 0 0).within (Bit.mul (hc.get w) along_c.within)) (Bit.mul (hd.get w) second.within))
      (Vec.affine (fun p => p.2) (fun p => 2 ^ w p.1)
        (fun p x =>
          Z p.1 (affineForm (w p.1) (c p.1) (binDigit x) + c p.1 p.2) (affineForm (w p.1) (d p.1) (binDigit x) + d p.1 p.2) -
          Z p.1 (affineForm (w p.1) (c p.1) (binDigit x)) (affineForm (w p.1) (d p.1) (binDigit x)))
        (Bit.add (Bit.mul (hc.get fun p => p.2) (Bit.add along_c.within (Bit.mul (hd.get fun p => p.2) mixed.within)))
          (Bit.mul (hd.get fun p => p.2) along_d.within))
        (Bit.mul (Bit.add (Bit.mul (hc.get fun p => p.1.2) (hd.get fun p => p.2))
          (Bit.mul (hd.get fun p => p.1.2) (hc.get fun p => p.2))) mixed.within)
        fun ⟨a, l⟩ live => ⟨Nat.pow_le_pow_right two_pos live.2.le, ?_, fun l' hl' x hx => ?_⟩)
      fun a _ => ⟨le_rfl, ?_, fun l hl x hx => ?_⟩) fun a _ => ?_
  · simp only [affineForm_zero]
    generalize c a (w a) = u, d a (w a) = v, c a l = u', d a l = v', Z a = z
    revert u v u' v'; induction z using table_induction with | h p q r s => revert p q r s; decide +kernel
  · simp only [affineForm_step _ (lt_trans hl' live.2) hx]
    generalize affineForm (w a) (c a) _ = u, affineForm (w a) (d a) _ = v, c a l = u', d a l = v', c a l' = u'', d a l' = v'',
      Z a = z
    induction z using table_induction with | h p q r s => ?_
    rcases F2.eq_zero_or_one u with rfl | rfl <;> rcases F2.eq_zero_or_one v with rfl | rfl <;>
      revert u' v' u'' v'' p q r s <;> decide +kernel
  · simp only [affineForm_zero]
    generalize c a (w a) = u, d a (w a) = v, Z a = z
    revert u v; induction z using table_induction with | h p q r s => revert p q r s; decide +kernel
  · simp only [affineForm_step _ hl hx, add_sub_cancel]
  · have triangle (n) : ∑ l ∈ range n, (5 + l * 4) = n * (2 * n + 3) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sum_range_succ]; linarith
    have := Nat.geomSum_lt (s := range (w a)) le_rfl fun _ => mem_range.1
    tally
    rw [sum_add_distrib, quadraticCost]
    simp only [Nat.reduceAdd, triangle]; omega

end ConcreteGap.Circuit
