import EvaluationWithoutOT.Attacks.Dialogue
import EvaluationWithoutOT.Background.Averages

/-!
# What independent views are not good for (Lemmas 5.1 and 6.7)

If two views are independent given a record, then whoever has the record guesses a key as often as the parties agree on
it, and breaks any attempt at OT. If they are nearly independent, then their covariance given the record is small.
-/

noncomputable section
namespace EvaluationWithoutOT

variable {Ω X Y X' Y' Z : Type} {δ : ℝ} {ρ : Law (Z × X × Y)}

theorem IndepGiven.map (h : IndepGiven ρ) (f : X → X') (g : Y → Y') :
    IndepGiven (ρ.map fun x => (x.1, f x.2.1, g x.2.2)) := by
  obtain ⟨π, α, β, rfl⟩ := h
  exact ⟨π, fun z => (α z).map f, fun z => (β z).map g, rfl⟩

theorem NearlyIndepGiven.map (h : NearlyIndepGiven δ ρ) (f : X → X') (g : Y → Y') :
    NearlyIndepGiven δ (ρ.map fun x => (x.1, f x.2.1, g x.2.2)) :=
  let ⟨_, indep, close⟩ := h
  ⟨_, indep.map f g, close.map _⟩

theorem NearlyIndepGiven.swap (h : NearlyIndepGiven δ ρ) : NearlyIndepGiven δ (ρ.map fun x => (x.1, x.2.2, x.2.1)) := by
  obtain ⟨_, ⟨π, α, β, rfl⟩, close⟩ := h
  exact ⟨_, ⟨π, β, α, Law.ext' fun φ => π.ex_congr fun z => Law.ex_comm (α z) (β z) fun a b => φ (z, b, a)⟩,
    close.map fun x => (x.1, x.2.2, x.2.1)⟩

/-! ## Key agreement -/

/-- **Lemma 6.7(b).** The likelier value of Bob's key, given the record, is right almost as often as Alice's key is. -/
theorem NearlyIndepGiven.guess_key {ρ : Law (Z × Bool × Bool)} (h : NearlyIndepGiven δ ρ) :
    ∃ guess : Z → Bool, (ρ.pr fun (_, a, b) => a = b) ≤ (ρ.pr fun (z, _, b) => guess z = b) + 2 * δ := by
  obtain ⟨ideal, ⟨π, α, β, product⟩, close⟩ := h
  choose guess best using fun z => Finite.exists_max fun b => (β z).pr (b = ·)
  have ideally : (ideal.pr fun (_, a, b) => a = b) ≤ ideal.pr fun (z, _, b) => guess z = b := by
    subst product
    exact π.ex_mono fun z => (α z).ex_mono fun a => best z a
  exact ⟨guess, by linarith [close.pr_le fun (_, a, b) => a = b, close.symm.pr_le fun (z, _, b) => guess z = b]⟩

/-! ## Oblivious transfer -/

/-- The inequality behind Lemma 5.1. Here `w i` is the probability of the choice `i`, and `m i` is the chance of
guessing Alice's bit `i`. Bob can guess the chosen bit better than the other one only if his choice is predictable. -/
private theorem chosen_sub_other_le {w m : Bool → ℝ} {best : ℝ} (total : w false + w true = 1) (hw : ∀ i, w i ≤ best)
    (low : ∀ i, 1 / 2 ≤ m i) (high : ∀ i, m i ≤ 1) :
    w false * m false + w true * m true - (w false * m true + w true * m false) ≤ best - 1 / 2 := by
  rcases le_total (w false) (w true) with le | le
  · nlinarith [low false, high true, hw true]
  · nlinarith [low true, high false, hw false]

/-- Lemma 5.1 for one value of the record. -/
private theorem break_transfer_of_product (α : Law X) (β : Law Y) (s : X → Bool → Bool) (c out : Y → Bool) :
    ∃ (choice : Bool) (bit : Bool → Bool), ((α.prod β).pr fun x => out x.2 = s x.1 (c x.2)) + 1 / 2 ≤
      ((α.prod β).pr fun x => choice = c x.2) + (α.prod β).pr fun x => bit (!c x.2) = s x.1 (!c x.2) := by
  obtain ⟨choice, bestChoice⟩ := Finite.exists_max fun b => β.pr (b = c ·)
  choose bit bestBit using fun i => Finite.exists_max fun b => α.pr (b = s · i)
  let m (i : Bool) := α.pr (bit i = s · i)
  have mean (f : Bool → ℝ) : (β.ex fun b => f (c b)) = β.pr (false = c ·) * f false + β.pr (true = c ·) * f true := by
    rw [Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_mul_const, ← Law.ex_add]
    exact β.ex_congr fun b => by cases c b <;> simp
  -- Being independent of Alice's bits, Bob's output is at best a guess at the chosen one.
  have correct : ((α.prod β).pr fun x => out x.2 = s x.1 (c x.2)) ≤ β.ex fun b => m (c b) :=
    (Law.pr_prod' ..).trans_le (β.ex_mono fun b => bestBit (c b) (out b))
  have aliceGuesses : ((α.prod β).pr fun x => choice = c x.2) = β.pr (choice = c ·) := by simp [Law.pr_prod]
  have bobGuesses : ((α.prod β).pr fun x => bit (!c x.2) = s x.1 (!c x.2)) = β.ex fun b => m (!c b) := Law.pr_prod' ..
  have inequality := chosen_sub_other_le (w := fun i => β.pr (i = c ·)) (m := m) (pr_guess_add β c) bestChoice
    (fun i => show _ ≤ α.pr _ by linarith [bestBit i true, bestBit i false, pr_guess_add α (s · i)])
    fun _ => Law.pr_le_one ..
  rw [mean m] at correct
  rw [mean fun i => m !i, Bool.not_false, Bool.not_true] at bobGuesses
  exact ⟨choice, bit, by linarith⟩

/-- **Lemma 5.1.** Let Alice, who has the bits `s`, be independent of Bob, who has the choice `c` and the output `out`,
given a record. Then the chance of guessing `c` from the record, and that of guessing the other bit from the record and
`c`, add up to at least 1/2 more than the chance that the output is right. -/
theorem IndepGiven.break_transfer (h : IndepGiven ρ) (s : X → Bool → Bool) (c out : Y → Bool) :
    ∃ (choice : Z → Bool) (bit : Z → Bool → Bool), (ρ.pr fun (_, a, b) => out b = s a (c b)) + (1 / 2 : ℝ) ≤
      (ρ.pr fun (z, _, b) => choice z = c b) + ρ.pr fun (z, a, b) => bit z (!c b) = s a (!c b) := by
  obtain ⟨π, α, β, rfl⟩ := h
  choose choice bit each using fun z => break_transfer_of_product (α z) (β z) s c out
  have average := π.ex_mono each
  simp only [Law.ex_add, Law.ex_const] at average
  exact ⟨choice, bit, average⟩

/-! ## Covariance -/

/-- **Lemma 6.7(a).** Bits that are nearly independent given a record have a small covariance given it, with whatever
signs or weights `g` the records are averaged. -/
theorem NearlyIndepGiven.covariance {ν : Law Ω} {σ : Ω → Z} {U W : Ω → Bool}
    (h : NearlyIndepGiven δ (ν.map fun ω => (σ ω, U ω, W ω))) {g : Z → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    |ν.ex fun ω => g (σ ω) * (((U ω).toNat - ν.condEx (fun ω => (U ω).toNat) σ ω) *
      ((W ω).toNat - ν.condEx (fun ω => (W ω).toNat) σ ω))| ≤ 2 * δ := by
  obtain ⟨_, ⟨π, α, β, rfl⟩, close⟩ := h
  -- Centre `U` at its true mean and `W` at its ideal mean. Ideally, the product `φ` then has the mean 0.
  let φ (x : Z × Bool × Bool) : ℝ := g x.1 * (x.2.1.toNat - (ν.cond (σ · = x.1)).ex fun ω => (U ω).toNat) *
    (x.2.2.toNat - (β x.1).ex (·.toNat))
  have bounded (x : Z × Bool × Bool) : |φ x| ≤ 1 := by
    simp only [φ, abs_mul]
    refine mul_le_one₀ (mul_le_one₀ (hg _) (abs_nonneg _) ?_) (abs_nonneg _) ?_ <;>
      exact Real.dist_le_of_mem_Icc_01 (toNat_mem_Icc _) (ex_mem_Icc _ fun _ => toNat_mem_Icc _)
  have ideal : (π.bind fun z => ((α z).prod (β z)).map (z, ·)).ex φ = 0 := by
    simp [φ, Law.ex_prod, Law.ex_const_mul, Law.ex_sub]
  have near := close.abs_ex_sub_le_mul (fun x => (abs_le.1 (bounded x)).1) fun x => (abs_le.1 (bounded x)).2
  -- In the true law it does not matter where `W` is centred.
  have shift := ex_mul_sub_condEx ν (σ := σ)
    (fun ω => g (σ ω) * (ν.condEx (fun ω => (W ω).toNat) σ ω - (β (σ ω)).ex (·.toNat)))
    (fun _ _ e => by simp only [Law.condEx, e]) fun ω => (U ω).toNat
  rw [ideal, ← shift, Law.ex_map, ← Law.ex_sub] at near
  refine le_trans (le_of_eq (congrArg abs (ν.ex_congr fun ω => ?_))) (near.trans (le_of_eq (by ring)))
  simp only [φ, Law.condEx]
  ring

end EvaluationWithoutOT
