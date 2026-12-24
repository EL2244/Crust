import ApproximateObfuscation.Background.Majority
import ApproximateObfuscation.Obfuscators.Prefixes

/-!
# One output bit (Section 7.2)

The caller names a parity `u` of the output: `G(x, u) = ⟨F(x), u⟩`. Parities are linear, so a circuit for `G` can be corrected
to a circuit for `F`, at the price of multiplying its error by a little more than four. This bound is linear in the error, so it
holds on average over the obfuscator's coins. That replaces the paper's three successive uses of Markov's inequality.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

section OneLength
variable {a L W m k : ℕ} {θ : ℝ}

/-- The function `(x, u) ↦ ⟨f x, u⟩`. If `u` is longer than `f x`, then its last bits are ignored. -/
def parities (W : ℕ) (f : Str a → Str L) (z : Str (a + W)) : Str 1 := fun _ =>
  beginning W (f fun i => z (Fin.castAdd W i)) ⬝ᵥ fun i => z (Fin.natAdd a i)

theorem parities_append (f : Str a → Str L) (x : Str a) (u : Str W) :
    parities W f (Fin.append x u) 0 = beginning W (f x) ⬝ᵥ u := by
  simp [parities]

/-- A guess for each bit `j` of `f x`: the sum of the parities at `u` and at `u` with its bit `j` flipped. -/
def differences (le : L ≤ W) (g : Str (a + W) → Str 1) (u : Str W) (x : Str a) : Str L := fun j =>
  g (Fin.append x u) 0 + g (Fin.append x (u + Pi.single (j.castLE le) 1)) 0

/-- **Self-correction.** The majority of the guesses is almost surely right at every `x` where `g` is wrong for at most a fraction
`θ < 1 / 4` of the parities. -/
theorem ex_distance_corrected_le (le : L ≤ W) (f : Str a → Str L) (g : Str (a + W) → Str 1) (pos : 0 < θ) (small : θ ≤ 1 / 4)
    (enough : k ≤ 2 * m * (1 / 2 - 2 * θ) ^ 2) :
    (((unif (Str W)).iid (Fin m)).ex fun u => distance (fun x => vote fun i => differences le g (u i) x) f) ≤
      L / 2 ^ k + distance g (parities W f) / θ := by
  let Wrong (x : Str a) (u : Str W) : Prop := g (Fin.append x u) ≠ parities W f (Fin.append x u)
  have mean : ((unif (Str a)).ex fun x => (unif (Str W)).pr (Wrong x)) = distance g (parities W f) :=
    (pr_unif_prod _).symm.trans (pr_unif_equiv (Fin.appendEquiv a W) fun z => g z ≠ parities W f z)
  refine (ex_distance_vote_le (unif (Str W)) (differences le g) f (fun x => θ < (unif (Str W)).pr (Wrong x)) (by linarith) enough
    fun x good j => ?_).trans (add_le_add le_rfl (mean ▸ Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) pos))
  have flipped := pr_unif_comp (law_add_right (Pi.single (j.castLE le) 1 : Str W)) (Wrong x)
  have either := (unif (Str W)).pr_le_add (E := fun u => ¬differences le g u x j = f x j) (F := Wrong x)
    (G := fun u => Wrong x (u + Pi.single (j.castLE le) 1)) fun u wrong => by
      by_contra! right
      simp only [Wrong, not_not] at right
      simp [differences, right.1, right.2, parities_append, dotProduct_add, LinearBits.add_add_cancel_left,
        beginning, orZero] at wrong
  rw [Law.pr_not] at either
  linarith [not_lt.1 good]

end OneLength

/-- The family `G_κ`, where the string `u` has `W n` bits. -/
abbrev Family.parities (F : Family) (W : ℕ → ℕ) : Family :=
  ⟨F.rest, fun n => F.inputs n + W n, fun _ => 1, fun n κ => ApproximateObfuscation.parities (W n) (F.eval n κ)⟩

variable {F : Family} {W : ℕ → ℕ}

theorem Family.IsEfficient.parities (hF : F.IsEfficient) (hW : PTime enc W) (mono : Monotone W) : (F.parities W).IsEfficient := by
  have inputs := hF.inputs.ptime
  refine ⟨hF.rest, ?_, ?_, ?_, fun _ _ lt => Nat.add_lt_add_of_lt_of_le (hF.grows lt) (mono lt.le)⟩ <;> dsimp only
  · efficient
  · efficient
  · unfold ApproximateObfuscation.parities
    efficient [hF.eval.call₂]

/-- A query to `G_κ` is answered with one query to `F_κ`. -/
theorem Family.Hides.parities {𝒜 : Attackers} (hides : F.Hides 𝒜) (hF : F.IsEfficient) (hW : PTime enc W) :
    (F.parities W).Hides 𝒜 := by
  have inputs := hF.inputs.ptime
  have outputs := hF.outputs.ptime
  exact HidesSecret.nonadaptive (ι := fun _ => Unit) (default := fun _ _ => 0) hides
    (fun n (z : Str (F.inputs n + W n)) _ i => z (Fin.castAdd _ i))
    (fun n z y (_ : Fin 1) => beginning (W n) (y ()) ⬝ᵥ fun i => z (Fin.natAdd _ i))
    (by efficient) (by efficient) (by ptime) (by ptime) (by ptime)

/-- The guesser corrects its circuit, with the random parities hardwired, and guesses from the result. -/
theorem Family.Guessable.parities {ε ε' θ : ℝ} (guessable : F.Guessable ε') (hF : F.IsEfficient) (hW : PTime enc W)
    (le : ∀ n, F.outputs n ≤ W n) (pos : 0 < θ) (small : θ < 1 / 4) (lt : ε / θ < ε') : (F.parities W).Guessable ε := by
  have inputs := hF.inputs.ptime
  have outputs := hF.outputs.ptime
  obtain ⟨guess, c, fast, chance, finds⟩ := guessable
  have margin : 0 < 2 * (1 / 2 - 2 * θ) ^ 2 := mul_pos two_pos (pow_pos (by linarith) 2)
  obtain ⟨T, many⟩ := exists_nat_one_div_lt margin
  obtain ⟨M, accuracy⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
  obtain ⟨corrected, hcorrected, run⟩ := PTime.exists_netlist
    (e := ext enc fun n => Netlist (Fin (F.inputs n + W n)) (Fin 1) × (Fin (F.outputs n * (M + 1) * (T + 1)) → Str (W n)))
    (f := fun p x => vote fun i => differences (le p.1) p.2.1.run (p.2.2 i) x) (by unfold differences; ptime)
  have correct : Efficient (Y := fun n => Netlist (Fin (F.inputs n)) (Fin (F.outputs n))) fun n p => corrected ⟨n, p⟩ :=
    efficient_iff.2 hcorrected
  refine ⟨fun n C => ((unif (Str (W n))).iid _).bind fun u => guess n (corrected ⟨n, C, u⟩), c,
    by dsimp only; efficient [fast.call, correct.call], chance, fun n κ μ mean =>
      finds n κ (μ.bind fun C => ((unif (Str (W n))).iid _).map fun u => corrected ⟨n, C, u⟩) ?_⟩
  have enough (k : ℕ) : k ≤ 2 * (k * (T + 1) : ℕ) * (1 / 2 - 2 * θ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).1 many.le) (k.cast_nonneg (α := ℝ))
    push_cast
    linarith
  have tail : (F.outputs n : ℝ) / 2 ^ (F.outputs n * (M + 1)) ≤ 1 / (M + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.lt_two_pow_self.le
  simp only [Law.ex_bind, Law.ex_map, run]
  refine (μ.ex_mono fun C => ex_distance_corrected_le (le n) (F.eval n κ) C.run pos small.le (enough _)).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_div_const]
  linarith [div_le_div_of_nonneg_right mean pos.le]

end ApproximateObfuscation
