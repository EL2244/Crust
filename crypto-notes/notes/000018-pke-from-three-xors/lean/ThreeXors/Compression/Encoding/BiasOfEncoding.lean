import ThreeXors.Compression.Encoding.ChangingOnePoint

/-! # The encoding is thin and biased

Lemma 13.4. The encoding lies in U (`NoiseSystem.text_mem`). For a program with r wires and noise of bias β, it equals
the output at each point with probability at least 1/2 + β²/2^(r+3) (`NoiseSystem.pr_text_eq`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] {B : NoiseSystem X} {P : Shape ι} {v t : ι → Table X}
  {β : ℝ}

/-- The encoding of inputs from V lies in U, by (Range). -/
theorem NoiseSystem.text_mem (sp : B.Spaces) (hv : ∀ w, v w ∈ B.word) (ω : B.TextCoins ι) : B.text P v ω ∈ B.thin := by
  have guess {f : Table X} (h : f ∈ B.guess) : f ∈ B.word ⊔ B.guess * B.guess :=
    Submodule.mem_sup_right (mul_one f ▸ Submodule.mul_mem_mul h sp.one_guess)
  refine add_mem (add_mem (add_mem ?_ (sum_mem fun w _ => ?_)) (sp.thin_blk _ _ ω.2.1.1.2 _))
    (sp.thin_blk _ _ ω.2.2.1.2 _)
  · simpa using sp.thin_mul (Submodule.mul_mem_mul sp.one_guess (guess (ω.1.1 P.out).2))
  · exact sp.thin_mul (Submodule.mul_mem_mul (ω.1.2 w).2 (add_mem (add_mem (guess (ω.1.1 w).2)
      (Submodule.mem_sup_left (hv w))) (Submodule.mem_sup_right (P.gate_mem (fun i => (ω.1.1 i).2) w))))

omit [Fintype ι] [DecidableEq X] in
/-- At a fixed point, independent uniform members of spaces that contain 1 have independent uniform entries. -/
private theorem law_entries_eq_unif [Finite ι] {S : ι → Submodule F2 (Table X)} (one : ∀ i, 1 ∈ S i) (x : X → F2) :
    (law fun (μ : ∀ i, S i) i => (μ i : Table X) x) = unif (ι → F2) :=
  law_of_surjective (AddMonoidHom.mk' (fun (μ : ∀ i, S i) i => (μ i : Table X) x) fun _ _ => rfl)
    fun z => ⟨fun i => z i • ⟨1, one i⟩, funext fun i => by simp⟩

omit [DecidableEq X] in
/-- The same for a single space. -/
private theorem law_entry_eq_unif {S : Submodule F2 (Table X)} (one : 1 ∈ S) (x : X → F2) :
    (law fun μ : S => (μ : Table X) x) = unif F2 :=
  law_of_surjective (AddMonoidHom.mk' (fun μ : S => (μ : Table X) x) fun _ _ => rfl) fun z => ⟨z • ⟨1, one⟩, by simp⟩

/-- For a program on bits with r wires, guessing and checking has bias 2^-r toward the output. If all guesses are right,
the checks vanish. Otherwise some check is 1, and its multiplier makes the sum uniform. -/
private theorem bias_of_guessed_bits {v t : ι → F2} (run : ∀ w, t w = v w + P.gate t w) :
    ((unif ((ι → F2) × (ι → F2))).ex fun p =>
      F2.sign (p.1 P.out + ∑ w, p.2 w * (p.1 w + v w + P.gate p.1 w) + t P.out)) = 1 / 2 ^ Fintype.card ι := by
  classical
  -- For fixed guesses `z`, the bias over the multipliers is 1 if all guesses are right, and 0 otherwise.
  have inner (z : ι → F2) : ((unif (ι → F2)).ex fun φ =>
      F2.sign (z P.out + ∑ w, φ w * (z w + v w + P.gate z w) + t P.out)) = if z = t then 1 else 0 := by
    split_ifs with hz
    · subst hz
      have (w : ι) : z w + v w + P.gate z w = 0 := by rw [add_assoc, ← run w, CharTwo.add_self_eq_zero]
      simp [this, CharTwo.add_self_eq_zero]
    · have ne : (fun w => z w + v w + P.gate z w) ≠ 0 := fun h => hz <| funext fun w => by
        induction w using (measure P.rk).wf.induction with
        | h w ih =>
          have := congrFun h w
          rw [Pi.zero_apply, P.gate_congr ih, add_assoc, ← run w] at this
          exact CharTwo.add_eq_zero.1 this
      have := congrArg (·.ex fun b => F2.sign (z P.out + b + t P.out)) (law_dotProduct ne)
      simp only [law, Law.ex_map, dotProduct, ex_unif_F2] at this
      simp only [mul_comm _ (z _ + v _ + P.gate z _)]
      rw [this]
      simp only [F2.sign_add, F2.sign_zero, F2.sign_one]
      ring
  -- All guesses are right with probability 2^-r.
  rw [ex_unif_pair]
  simp only [inner]
  rw [← Law.pr_eq, pr_unif_eq]
  simp

omit [DecidableEq X] in
/-- At each point, T(v; μ, φ) has bias 2^-r toward the output, where r is the number of wires. -/
theorem Shape.Runs.ex_sign_body {S T : ι → Submodule F2 (Table X)} (run : P.Runs v t) (hS : ∀ w, 1 ∈ S w)
    (hT : ∀ w, 1 ∈ T w) (x : X → F2) : ((unif ((∀ w, S w) × ∀ w, T w)).ex fun g =>
      F2.sign (P.body v (fun w => g.1 w) (fun w => g.2 w) x + t P.out x)) = 1 / 2 ^ Fintype.card ι := by
  rw [← bias_of_guessed_bits (P := P) (v := fun w => v w x) (t := fun w => t w x) fun w => by
      rw [← P.gate_apply]; exact congrFun (run w) x,
    ← law_pair_unif (law_entries_eq_unif hS x) fun _ => law_entries_eq_unif hT x]
  simp only [law, Law.ex_map, Shape.body, Pi.add_apply, Pi.mul_apply, P.gate_apply, Finset.sum_apply]

/-- At each point the encoding is biased toward the output. Its three summands are independent, so their biases
multiply. -/
theorem NoiseSystem.pr_text_eq (sp : B.Spaces) (bias : B.Biased β) (hβ : 0 ≤ β) (run : P.Runs v t) (x : X → F2) :
    1 / 2 + β ^ 2 / 2 ^ (Fintype.card ι + 3) ≤ (unif (B.TextCoins ι)).pr fun ω => B.text P v ω x = t P.out x := by
  classical
  -- The argument of a noise is 0 at `x` with probability 1/2, so each noise has bias at least β/2.
  have noise (j : Fin 2) : β / 2 ≤ (unif (B.mark × B.Coins j)).ex fun p => F2.sign (B.blk j p.1 p.2 x) := by
    have := congrArg (·.ex fun b => (unif (B.Coins j)).ex fun ξ => F2.sign (B.val j x ξ b))
      (law_entry_eq_unif sp.one_mark x)
    simp only [law, Law.ex_map, ex_unif_F2, bias.one] at this
    rw [ex_unif_pair]
    exact le_of_le_of_eq (by linarith [bias.zero j x]) this.symm
  -- The guesses and their checks have bias 2^-r.
  have body : ((unif ((ι → B.guess) × (ι → B.guess))).ex fun g =>
      F2.sign (P.body v (fun w => g.1 w) (fun w => g.2 w) x + t P.out x)) = 1 / 2 ^ Fintype.card ι :=
    run.ex_sign_body (fun _ => sp.one_guess) (fun _ => sp.one_guess) x
  -- The three biases multiply.
  have mean : ((unif (B.TextCoins ι)).ex fun ω => F2.sign (B.text P v ω x + t P.out x)) = 1 / 2 ^ Fintype.card ι *
      (((unif (B.mark × B.Coins 0)).ex fun p => F2.sign (B.blk 0 p.1 p.2 x)) *
        (unif (B.mark × B.Coins 1)).ex fun p => F2.sign (B.blk 1 p.1 p.2 x)) := by
    rw [← body, ← Law.ex_prod_mul, ← Law.ex_prod_mul]
    simp only [unif_prod (Ξ := (ι → B.guess) × (ι → B.guess)), unif_prod (Ξ := B.mark × B.Coins 0), Law.prod,
      Law.ex_bind, Law.ex_map, NoiseSystem.text, Pi.add_apply, F2.sign_add, mul_assoc, mul_comm, mul_left_comm]
  -- Turn the bias into a probability.
  have prob : ((unif (B.TextCoins ι)).pr fun ω => B.text P v ω x = t P.out x) =
      1 / 2 + 1 / 2 * (unif (B.TextCoins ι)).ex fun ω => F2.sign (B.text P v ω x + t P.out x) := by
    rw [Law.pr_eq, ← Law.ex_const_mul, ← (unif (B.TextCoins ι)).ex_const (1 / 2), ← Law.ex_add, Law.ex_const]
    refine congrArg _ (funext fun ω => ?_)
    generalize B.text P v ω x = a
    generalize t P.out x = b
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;>
      simp only [F2.sign_add, F2.sign_zero, F2.sign_one] <;> norm_num
  rw [prob, mean]
  have := mul_le_mul (noise 0) (noise 1) (by positivity) (le_trans (by positivity) (noise 0))
  have e : β ^ 2 / 2 ^ (Fintype.card ι + 3) = 1 / 2 * (1 / 2 ^ Fintype.card ι * (β / 2 * (β / 2))) := by
    field_simp
    ring
  rw [e]
  gcongr

end Pke.Keys.W
