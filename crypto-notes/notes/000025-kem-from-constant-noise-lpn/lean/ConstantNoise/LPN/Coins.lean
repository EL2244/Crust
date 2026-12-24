import ConstantNoise.LPN.Samples

/-!
# Making coins from samples

The secret that is left after the cancellation has a second part of `b` bits and a third part of `k` bits. A *batch*
claims to express each bit of the second part by the third. The solver reduces its samples by a batch, and adds a chosen
equation to a random half of them. They remain samples if the batch and the equation are right, and become uniform
otherwise.
-/

noncomputable section
namespace ConstantNoise.LPN
variable {b k R : ℕ}

abbrev Batch (b k : ℕ) : Type := Fin b → Equation k

/-- The error of the `l`-th equation for the third part is bit `l` of the second part. -/
def Good (s : Str (b + k)) (batch : Batch b k) : Prop := ∀ l, errorOf (back s) (batch l) = front s l

/-- Reduce the sample `x` by the batch, and add the equation `q` to it if `d = 1`. -/
def reduce (batch : Batch b k) (q : Equation k) (x : Equation (b + k)) (d : F2) : Equation k :=
  (back x.1, x.2) + (∑ l, front x.1 l • batch l + d • q)

open Classical in
theorem reduced_sample (s : Str (b + k)) (batch : Batch b k) (q : Equation k) (c : F2) :
    ((sampleOff s c).bind fun x => (unif F2).map (reduce batch q x)) =
      if Good s batch ∧ errorOf (back s) q = 0 then sampleOff (back s) c else unif _ := by
  let wrong : Str b := fun l => front s l + errorOf (back s) (batch l)
  have good_iff : Good s batch ↔ wrong = 0 :=
    (forall_congr' fun l => (by decide : ∀ x y : F2, y = x ↔ x + y = 0) _ _).trans funext_iff.symm
  -- The reduced sample is off by a linear function of its second part and of d.
  have offset : ((sampleOff s c).bind fun x => (unif F2).map (reduce batch q x)) = (unif (Str b)).bind fun u =>
      (unif F2).bind fun d => sampleOff (back s) (c + u ⬝ᵥ wrong + d * errorOf (back s) q) := by
    rw [sampleOff_split, Law.bind_bind]
    refine Law.bind_congr _ fun u => (Law.bind_comm (sampleOff (back s) _) (unif F2) _).trans (Law.bind_congr _ fun d => ?_)
    simp only [reduce, front_append, back_append]
    refine (sampleOff_add _ _ _).trans (congrArg _ ?_)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct, wrong, mul_add, Finset.sum_add_distrib]
    ring
  have uniform (c : F2) : ((unif F2).bind fun y => sampleOff (back s) (c + y)) = unif _ := by
    rw [← law_bind, law_add_left, sampleOff_unif]
  rw [offset]
  by_cases holds : errorOf (back s) q = 0
  · simp only [holds, mul_zero, add_zero, Law.bind_const, and_true, good_iff]
    split_ifs with good
    · simp only [good, dotProduct_zero, add_zero, Law.bind_const]
    · rw [← uniform c, ← law_dotProduct_left good, law_bind]
  · rw [ite_eq_right fun h => holds h.2, (by decide : ∀ x : F2, x ≠ 0 → x = 1) _ holds]
    simp only [mul_one, uniform, Law.bind_const]

/-- A test takes `R` samples for a secret of `k` bits. -/
abbrev Test (R k : ℕ) : Type := (Fin R → Equation k) → Law Bool

/-- One run of the test, on the samples `x` of a bucket. -/
def run (D : Test R k) (batch : Batch b k) (q : Equation k) (x : Fin R → Equation (b + k)) : Law Bool :=
  (Law.pi fun i => (unif F2).map (reduce batch q (x i))).bind D

open Classical in
/-- **The probability of a coin.** The test sees a bucket for the third part if the batch is good and the equation holds.
Otherwise it sees uniform bits. -/
theorem run_eq (D : Test R k) (s : Str (b + k)) (batch : Batch b k) (q : Equation k) :
    (bucket R s).bind (run D batch q) =
      (if Good s batch ∧ errorOf (back s) q = 0 then bucket R (back s) else unif _).bind D := by
  have each (c : F2) := Law.pi_bind (fun _ : Fin R => sampleOff s c) fun _ x => (unif F2).map (reduce batch q x)
  refine congrArg (Law.bind · D) (a₁ := (bucket R s).bind _) ?_
  rw [bucket, Law.bind_bind, ← Law.bind_congr _ each]
  simp only [reduced_sample]
  split_ifs
  · rfl
  · rw [Law.bind_const, unif_fun]

end ConstantNoise.LPN
