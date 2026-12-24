import Foundations.Prob.Hiding
import Foundations.Prob.Majority

/-! Proves that for most shifts of the coins, majority decoding is correct at every argument, seed and position,
and that copies run on shifted pseudorandom coins hide whatever a single copy hides. -/

noncomputable section

namespace Pke

variable {X I K R T ι : Type} [Fintype ι] [AddCommGroup R] [Finite R]

/-- For most shifts of the coins, the majority is correct at every argument, seed and position. -/
theorem pr_not_shifts_le [Fintype X] [Fintype I] [Fintype K] {enc : X → R → T} {dec : T → I → F2} {f : X → I → F2}
    {η : ℝ} (hη : 0 ≤ η) (err : ∀ x i, 1 / 2 + η ≤ (unif R).pr fun ρ => dec (enc x ρ) i = f x i) (G : K → ι → R) :
    ((unif (ι → R)).pr fun a => ¬∀ x σ i, (majority fun j => dec (enc x (G σ j + a j)) i) = f x i) ≤
      Fintype.card (X × K × I) * (1 - η ^ 2) ^ Fintype.card ι := by
  have bad (p : X × K × I) : ((unif (ι → R)).pr fun a =>
      (majority fun j => dec (enc p.1 (G p.2.1 j + a j)) p.2.2) ≠ f p.1 p.2.2) ≤ (1 - η ^ 2) ^ Fintype.card ι :=
    pr_majority_ne_le (X := fun j ρ => dec (enc p.1 (G p.2.1 j + ρ)) p.2.2) hη fun j =>
      (err p.1 p.2.2).trans_eq (congrArg (·.pr fun ρ => dec (enc p.1 ρ) p.2.2 = f p.1 p.2.2)
        (law_add_left (G p.2.1 j)).symm)
  exact (Law.pr_mono _ fun a ha => by simpa using ha).trans ((unif _).pr_exists_le_card_mul_const bad)

/-- Whatever a single copy hides is also hidden by the copies run on shifted pseudorandom coins. -/
theorem indist_shifted [Finite K] [Nonempty K] [Bits R] [LinearBits R] [Bits T] {s s' g : ℕ} {ε δ : ℝ} {A B : R → T}
    (h : law A ≈[s, δ] law B) (hA : HasCirc A g) (hB : HasCirc B g) {G : K → ι → R} (hG : Pseudorandom s ε G)
    (a : ι → R) (le : s' + Fintype.card ι * g ≤ s) :
    (law fun σ j => A (G σ j + a j)) ≈[s', 2 * ε + Fintype.card ι * δ] law fun σ j => B (G σ j + a j) := by
  -- substitute uniform coins for the shifted pseudorandom ones
  have coins {C : R → T} (hC : HasCirc C g) :
      (law fun σ j => C (G σ j + a j)) ≈[s', ε] law fun (ρ : ι → R) j => C (ρ j) :=
    (hG.add_const a).coins_circ (HasCirc.pi_const fun j => hC.comp_proj (IsProj.apply j)) le
  have copies := Indist.pi fun _ : ι => h.mono (s' := s') (by omega) le_rfl
  exact (((coins hA).trans copies).trans (coins hB).symm).mono le_rfl (by simp [two_mul, add_right_comm])

end Pke
