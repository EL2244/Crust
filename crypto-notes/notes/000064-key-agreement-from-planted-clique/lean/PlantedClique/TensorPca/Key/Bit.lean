import PlantedClique.Key.Amplification
import PlantedClique.Key.Decoys
import PlantedClique.Machines.Filter
import PlantedClique.Machines.Simulation

/-!
# From runs to a key bit (Construction 14.6 and Proposition 14.17)

Alice sends her key times her output in each of many runs, and Bob takes a majority vote (`votedBit`). He needs about
`1 / κ²` runs. Eve's correlation with Alice's output is much smaller than `κ²`, so all these runs together tell her
little.

We know that the outputs correlate only for networks of a fixed size, but the parties also use larger ones. So Alice
first tries the run in private, playing both parts, and calls the key bit off if the votes are not good enough
(`testedBit`). This makes the key bit correct for any run whatever. In the paper she tests each network once, and here
once for each key bit.

Signs are Booleans, so `==` is their product. A run gives the transcript, Alice's output and Bob's output. A key bit
gives the transcript, Bob's key and Alice's key, in this order because `tradeoff_of_key_bits` expects the hidden key
last.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Complexity Cryptography Finset

variable {V : Type} {run : Law (V × Bool × Bool)} {R θ S : ℕ} {ε : ℝ}

/-! ## Counting votes -/

/-- The correlation of the two outputs of a run. -/
def outputCorrelation (run : Law (V × Bool × Bool)) : ℝ := run.ex fun o => sgn o.2.1 * sgn o.2.2

/-- The outputs of `R` runs. -/
def outputPairs (run : Law (V × Bool × Bool)) (R : ℕ) : Law (Fin R → Bool × Bool) := (run.map (·.2)).iid (Fin R)

/-- The number of pairs that agree, minus the number that differ. -/
def margin (pairs : Fin R → Bool × Bool) : ℤ := ∑ i, if (pairs i).1 == (pairs i).2 then 1 else -1

/-- Multiplying one sign of each pair by the key multiplies the margin by the key. -/
theorem margin_beq (key : Bool) (pairs : Fin R → Bool × Bool) :
    (margin fun i => (key == (pairs i).1, (pairs i).2)) = if key then margin pairs else -margin pairs := by
  cases key
  · rw [ite_eq_right Bool.false_ne_true, margin, margin, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by grind
  · simp only [Bool.true_beq, ite_true]

/-- Hoeffding's bound on the probability that a sum of `R` independent signs is at least `θ` away from its mean. -/
def hoeffdingBound (R θ : ℕ) : ℝ := 2 * Real.exp (-(θ ^ 2 / R / 2))

/-- The margin is rarely far from its mean. -/
theorem pr_margin_far (run : Law (V × Bool × Bool)) (R θ : ℕ) :
    ((outputPairs run R).pr fun pairs => θ ≤ |margin pairs - R * outputCorrelation run|) ≤ hoeffdingBound R θ := by
  have real (pairs : Fin R → Bool × Bool) : (margin pairs : ℝ) = ∑ i, sgn (pairs i).1 * sgn (pairs i).2 := by
    simp only [← sgn_beq]
    simp [margin, sgn]
  have hoeffding := Law.hoeffding_abs (μ := fun _ : Fin R => run.map (·.2)) (S := univ)
    (X := fun _ p => sgn p.1 * sgn p.2) (l := fun _ => -1) (u := fun _ => 1)
    (fun _ _ _ _ => abs_le.1 (by simp [abs_mul])) θ.cast_nonneg
  simp only [← real, sum_const, card_fin, nsmul_eq_mul] at hoeffding
  exact hoeffding.trans_eq (by rw [hoeffdingBound]; ring_nf)

theorem pr_margin_low {a : ℤ} (below : a + θ ≤ R * outputCorrelation run) :
    (outputPairs run R).pr (margin · ≤ a) ≤ hoeffdingBound R θ := by
  refine le_trans (Law.pr_mono _ fun pairs low => ?_) (pr_margin_far run R θ)
  have low : (margin pairs : ℝ) ≤ a := by exact_mod_cast low
  exact le_trans (by linarith) (neg_le_abs _)

theorem pr_margin_high {a : ℤ} (above : R * outputCorrelation run + θ ≤ a) :
    (outputPairs run R).pr (a ≤ margin ·) ≤ hoeffdingBound R θ := by
  refine le_trans (Law.pr_mono _ fun pairs high => ?_) (pr_margin_far run R θ)
  have high : (a : ℝ) ≤ margin pairs := by exact_mod_cast high
  exact le_trans (by linarith) (le_abs_self _)

/-! ## The vote -/

/-- **Construction 14.6,** with `R` runs. Alice draws her key, and sends its product with each of her outputs. Bob's key
says whether at least half of these products agree with his own outputs. -/
def votedBit (run : Law (V × Bool × Bool)) (R : ℕ) : Law ((Fin R → V × Bool) × Bool × Bool) :=
  (unif Bool).bind fun key => (run.iid (Fin R)).map fun r =>
    (fun i => ((r i).1, key == (r i).2.1), decide (0 ≤ margin fun i => (key == (r i).2.1, (r i).2.2)), key)

/-- If the outputs correlate well, then their margin is nearly always positive, and Bob finds the key. -/
theorem votedBit_correct (correlated : θ ≤ R * outputCorrelation run) :
    disagreement (votedBit run R) ≤ hoeffdingBound R θ := by
  refine le_trans ?_ (pr_margin_low (run := run) (a := 0) (by simpa using correlated))
  simp only [disagreement, votedBit, outputPairs, Law.iid, Law.pi_map, Law.pr_bind, Law.pr_map]
  refine Law.ex_le_const _ fun key => Law.pr_mono _ fun r wrong => ?_
  -- If the margin of the outputs were positive, that of Bob's votes would have the sign of the key.
  have votes := margin_beq key fun i => (r i).2
  grind

/-- The hybrid argument of **Proposition 14.17.** Each run adds at most `ε` to Eve's correlation with the key. -/
theorem votedBit_hidden [Bits V] (hidden : SignIsHidden S ε (run.map fun o => (o.1, o.2.1))) (R : ℕ) :
    SignIsHidden S (R * ε) ((votedBit run R).map fun o => (o.1, o.2.2)) := fun f test => by
  -- One run looks nearly the same for both keys, and so do `R` independent runs.
  have hybrid := indist_iff_tests.1 (hidden.indist.iid (Fin R)) f test
  simp only [Law.iid, Law.pi_map, Law.ex_map, Fintype.card_fin] at hybrid
  simp only [votedBit, Law.iid, Law.ex_map, Law.ex_bind, Law.ex_const_mul, ex_unif_bool, sgn_true, sgn_false]
  obtain ⟨low, high⟩ := abs_le.1 hybrid
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The private test -/

/-- Alice's test, from Construction 14.18. She plays both parts in `R` runs, and asks for a margin of `2 θ`. -/
def privateTest (run : Law (V × Bool × Bool)) (R θ : ℕ) : Law Bool :=
  (outputPairs run R).map fun trials => decide (2 * θ ≤ margin trials)

/-- The key bit with the test. Alice makes her verdict public. The runs take place either way, but if the test has
failed, both keys are `false`. -/
def testedBit (run : Law (V × Bool × Bool)) (R θ : ℕ) : Law ((Bool × (Fin R → V × Bool)) × Bool × Bool) :=
  (privateTest run R θ).bind fun keep => (votedBit run R).map fun o => ((keep, o.1), keep && o.2.1, keep && o.2.2)

/-- The keys agree. If the outputs correlate well, Bob's vote is right, and if they do not, Alice's test fails. -/
theorem testedBit_correct (run : Law (V × Bool × Bool)) (R θ : ℕ) :
    disagreement (testedBit run R θ) ≤ hoeffdingBound R θ := by
  have both : disagreement (testedBit run R θ)
      = (outputPairs run R).pr (2 * θ ≤ margin ·) * disagreement (votedBit run R) := by
    rw [Law.pr_eq, ← Law.ex_mul_const]
    simp only [disagreement, testedBit, privateTest, Law.pr_bind, Law.ex_map, Law.pr_map]
    exact Law.ex_congr _ fun trials => by split_ifs with keep <;> simp [keep]
  rw [both]
  obtain good | bad := le_total (θ : ℝ) (R * outputCorrelation run)
  · exact (mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _)).trans (votedBit_correct good)
  · exact (mul_le_of_le_one_right (Law.pr_nonneg _ _) (Law.pr_le_one _ _)).trans
      (pr_margin_high (by push_cast; linarith))

/-- If the outputs correlate so well that Alice's test nearly always succeeds, then the key stays hidden. -/
theorem testedBit_hidden [Bits V] (correlated : 3 * θ ≤ R * outputCorrelation run)
    (hidden : SignIsHidden S ε (run.map fun o => (o.1, o.2.1))) :
    SignIsHidden S (R * ε + hoeffdingBound R θ) ((testedBit run R θ).map fun o => (o.1, o.2.2)) := by
  refine signIsHidden_iff.2 fun f small => ?_
  -- Eve's correlation with the key, given Alice's verdict.
  let given (keep : Bool) : ℝ := (votedBit run R).ex fun o => sgn (keep && o.2.2) * sgn (f (keep, o.1))
  have bounded (keep : Bool) : |given keep| ≤ 1 := Law.abs_ex_le_const _ fun _ => by simp [abs_mul]
  have kept : |given true| ≤ R * ε :=
    signIsHidden_iff.1 (votedBit_hidden hidden R) (fun v => f (true, v)) (small.comp_proj (by fun_prop))
  calc _ ≤ (outputPairs run R).ex fun trials => |given (decide (2 * θ ≤ margin trials))| :=
        (outputPairs run R).abs_ex_le _
    _ ≤ R * ε + (outputPairs run R).pr (margin · ≤ 2 * θ) :=
        Law.ex_le_add_pr _ ((abs_nonneg _).trans kept) (fun _ => bounded _) fun trials high => by
          rwa [decide_eq_true (not_le.1 high).le]
    _ ≤ R * ε + hoeffdingBound R θ := add_le_add le_rfl (pr_margin_low (by push_cast; linarith))

/-- The key bit is feasible if the run is. -/
theorem feasible_testedBit {α : Type} {e : α → Tree} {r R θ : α → ℕ} {V : α → Type} [∀ a, Bits (V a)]
    {run : ∀ a, Law (V a × Bool × Bool)} (h : Feasible e r fun a (_ _ : Unit) => run a) (hR : PTime e R)
    (hθ : PTime e θ) : Feasible e r fun a (_ _ : Unit) => testedBit (run a) (R a) (θ a) := fun hr => by
  have runs := Feasible.pi (fun a (_ : Fin (R a)) (_ _ : Unit) => run a) (h.pull _ ptree_ext hr)
  have trial := h.simulate hr
  -- Alice tries the run and draws her key. After the runs she sends her verdict and the products with her outputs.
  have steps := (Feasible.start e r (fun _ => Unit) fun _ => Unit)
    |>.alice (fun a _ => privateTest (run a) (R a) (θ a)) (by unfold privateTest outputPairs; polytime)
    |>.alice (fun _ _ => unif Bool)
    |>.call runs (fun _ _ _ => ()) (fun _ _ _ => ())
    |>.aliceSends (fun _ (((_, keep), _), _) (_ : Unit) => keep)
    |>.aliceSends fun _ ((_, key), A) i => key == A i
  -- The transcript contains every message. Bob counts the votes, and his key is put first.
  exact steps.swap.finish (fun _ (keep, seen) => ((((), fun i => (seen i).1), fun _ => keep), fun i => (seen i).2))
    (fun _ (((_, B), keep), heard) => keep () && 0 ≤ margin fun i => (heard i, B i))
    (fun _ (((_, keep), key), _) => keep && key) (fun _ _ _ => rfl) (by polytime) (by ptime) (by intro; fun_prop) hr

end PlantedClique.Pca
