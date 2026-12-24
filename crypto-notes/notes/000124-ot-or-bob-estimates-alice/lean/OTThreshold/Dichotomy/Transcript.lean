import OTThreshold.Dichotomy.Trivial

/-! # The common value stands in for a transcript (Lemma 12.6 and Proposition 12.8)

In a trivial protocol the common value has the two properties of a transcript that impossibility proofs use: both parties
know it, and their outputs are nearly independent given it. It takes finitely many values, so an attack on it is a table, and
is efficient. In this way the proof that plain communication gives no weak OT (Lemma 9.4) carries over to trivial
protocols. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

variable {X Y Z : Type} {I J : Set ℕ} {δ : ℝ}

/-- Together with either party's copy of the common value, the outputs are within `δ` of one triple in which they are
independent given that value. -/
def NearlyIndependent (δ : ℝ) (π : Protocol X Y) (ZA ZB : View Unit → Law Z) : Prop :=
  ∃ (ζ : Law Z) (a : Z → Law X) (b : Z → Law Y),
    let ideal := ζ.bind fun z => ((a z).prod (b z)).map (z, ·)
    Close δ ((π.views () ()).bind fun v => (ZA v.1).map (·, π.outA v.1, π.outB v.2)) ideal ∧
    Close δ ((π.views () ()).bind fun v => (ZB v.2).map (·, π.outA v.1, π.outB v.2)) ideal

/-- **Lemma 12.6.** The ideal triple is the real one with Bob's output drawn afresh. -/
theorem IsTrivialOn.nearlyIndependent [Coded X] [Coded Y] [Finite X] [Finite Y] {π : ℕ → Protocol X Y}
    (h : IsTrivialOn J δ π) (hπ : IsPPT π) : ∃ (n : ℕ) (ZA ZB : ℕ → View Unit → Law (Fin n)), PPT ZA ∧ PPT ZB ∧
      ∀ᶠ κ in along J, NearlyIndependent (2 * δ) (π κ) (ZA κ) (ZB κ) := by
  classical
  obtain ⟨n, ZA, ZB, hA, hB, agree, ⟨ν, fools⟩, -⟩ := h
  have tables (E : Fin n × X × Y → F2) :=
    fools (fun κ w => .pure (E (w.2.1, (π κ).outA w.1, w.2.2))) (by efficient [ptime_table E, hπ.outA.call])
  refine ⟨n, ZA, ZB, hA, hB, ?_⟩
  filter_upwards [eventually_all.2 tables, eventually_mem_along] with κ tables hκ
  let μ := (π κ).views () ()
  let ρ := μ.bind fun v => (ZA κ v.1).map (·, (π κ).outA v.1)
  have alice : Close δ (μ.bind fun v => (ZA κ v.1).map (·, (π κ).outA v.1, (π κ).outB v.2))
      (ρ.bind fun p => (ν p.1).map (p.1, p.2, ·)) := fun E => by
    have same (l : Law (Fin n × X × Y)) : l.pr E = l.pr fun w => (if E w then 1 else 0 : F2) = 1 := l.pr_congr (by simp)
    rw [same, same]
    exact tables fun w => if E w then 1 else 0
  have bob : Close δ (μ.bind fun v => (ZB κ v.2).map (·, (π κ).outA v.1, (π κ).outB v.2))
      (μ.bind fun v => (ZA κ v.1).map (·, (π κ).outA v.1, (π κ).outB v.2)) := by
    refine (Close.bind_ex μ fun v => ?_).symm.mono ((Law.pr_bind ..).ge.trans (agree κ hκ))
    simpa using (close_map_map ((ZA κ v.1).prod (ZB κ v.2)) Prod.fst Prod.snd).map (·, (π κ).outA v.1, (π κ).outB v.2)
  refine ⟨ρ.map Prod.fst, fun z => (ρ.cond (·.1 = z)).map Prod.snd, ν, ?_⟩
  intro ideal
  rw [show ideal = ρ.bind fun p => (ν p.1).map (p.1, p.2, ·) from
    Law.ext' fun φ => ρ.ex_ex_cond Prod.fst fun z p => (ν z).ex fun y => φ (z, p.2, y), two_mul]
  exact ⟨alice.mono (le_add_of_nonneg_left alice.nonneg), bob.trans alice⟩

/-- Lemma 9.4, for outputs that are only nearly independent. Each party guesses by a table, from the common value. -/
theorem NearlyIndependent.exists_guesses {π : Protocol Sent Received} {ZA ZB : View Unit → Law Z}
    (h : NearlyIndependent δ π ZA ZB) : ∃ (c' : Z → F2) (m' : Z × F2 → F2), 1 - 6 * δ ≤ 2 * π.source.error +
      guessCorrelation π.source.forSender (fun v => (ZA v).map c') +
      guessCorrelation π.source.forReceiver (fun v => (ZB v.1).map fun z => m' (z, (π.outB v.1).1)) := by
  obtain ⟨ζ, a, b, alice, bob⟩ := h
  choose c' m' one_le using fun z => OTThreshold.exists_guesses (a z) (b z)
  have signs {l l' : Law (Z × Sent × Received)} (close : Close δ l l') (x y : Z × Sent × Received → F2) :=
    (abs_le.1 (close.abs_ex_sub_le_mul (φ := fun w => bitSign (x w + y w))
      (fun _ => (abs_le.1 (abs_bitSign _).le).1) fun _ => (abs_le.1 (abs_bitSign _).le).2)).1
  have sender := signs alice (·.2.2.1) (c' ·.1)
  have receiver := signs bob (fun w => w.2.1 (1 - w.2.2.1)) fun w => m' w.1 w.2.2.1
  have outputs : Close δ π.source.outputs (ζ.bind fun z => (a z).prod (b z)) := by
    convert alice.map Prod.snd using 1
    · exact Law.ext' fun φ => (π.views () ()).ex_congr fun v => ((ZA v.1).ex_const (φ (π.outA v.1, π.outB v.2))).symm
    · rfl
  have error : -δ ≤ π.source.error - _ := (abs_le.1 (outputs fun w => w.2.2 ≠ w.1 w.2.1)).1
  have ideal := ζ.ex_mono one_le
  refine ⟨c', fun p => m' p.1 p.2, ?_⟩
  simp only [guessCorrelation, Source.forSender, Source.forReceiver, Law.pr_eq, bitSign_add, Law.ex_bind, Law.ex_map,
    Law.ex_prod, Law.ex_add, Law.ex_const, Law.ex_const_mul] at sender receiver error ideal ⊢
  linarith

/-- **Proposition 12.8.** -/
theorem IsWeakOTOn.le_of_trivial {π : ℕ → Protocol Sent Received} {p q ε : ℝ} (weak : IsWeakOTOn I π p q ε) (hπ : IsPPT π)
    (trivial : IsTrivialOn J δ π) (sub : J ⊆ I) (hJ : J.Infinite) : 1 - 12 * δ ≤ p + q + 2 * ε := by
  obtain ⟨n, ZA, ZB, hA, hB, independent⟩ := trivial.nearlyIndependent hπ
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  have pos : 0 < γ / 4 := by positivity
  -- There are finitely many tables, so for a large `κ` none of them does better than the weak OT allows.
  have sender (c' : Fin n → F2) :=
    weak.sender (.ofTest (D := fun κ v => (ZA κ v).map c') (by efficient [hA.call, ptime_table c']))
      |>.eventually_le_add pos
  have receiver (m' : Fin n × F2 → F2) :=
    weak.receiver (.ofTest (D := fun κ v => (ZB κ v.1).map fun z => m' (z, ((π κ).outB v.1).1))
      (by efficient [hB.call, ptime_table m', hπ.outB.call])) |>.eventually_le_add pos
  obtain ⟨κ, -, independent, sender, receiver, error⟩ := exists_of_eventually hJ <| independent.and <| along_mono sub <|
    (eventually_all.2 sender).and <| (eventually_all.2 receiver).and (weak.error.eventually_le_add pos)
  obtain ⟨c', m', attack⟩ := independent.exists_guesses
  simp only [Predictor.ex_mul, Predictor.mean_ofTest, guessCorrelation] at sender receiver attack
  linarith [sender c', receiver m']

end OTThreshold
