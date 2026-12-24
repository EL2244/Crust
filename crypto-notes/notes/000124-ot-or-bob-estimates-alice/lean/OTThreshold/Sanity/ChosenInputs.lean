import OTThreshold.Criterion.Amplifiers

/-! # Random OT is the familiar OT (Section 9.2)

Two more messages turn a random OT into one with chosen inputs. Bob sends his choice, masked by his random choice. Alice then
masks each of her inputs with one of her random bits, in such a way that he holds the mask of the one that he chose. Each of
the two hidden bits serves as a one-time pad. Conversely, an OT on random inputs is a random OT. -/

noncomputable section
namespace OTThreshold.Sanity
open Complexity Cryptography

/-- Every PPT test has negligible advantage on `I`. -/
def IndistinguishableOn (I : Set ℕ) {X : Type} [Coded X] (μ ν : ℕ → Law X) : Prop :=
  ∀ D : ℕ → X → Law F2, PPT D → NegligibleOn I fun κ => advantage (D κ) (μ κ) (ν κ)

/-- OT as the textbooks define it for semi-honest parties, on the set `I`. Alice has two bits `m` and Bob has a choice `c`.
He gets `m c` and learns nothing about the other bit, and she learns nothing about `c`. -/
structure IsOTWithInputsOn (I : Set ℕ) (π : ℕ → ProtocolWithInputs Sent F2 Unit F2) : Prop where
  correct : ∀ m c, NegligibleOn I fun κ => ((π κ).views m c).pr fun v => (π κ).outB v.2 ≠ m c
  alice : ∀ m c c',
    IndistinguishableOn I (fun κ => ((π κ).views m c).map Prod.fst) fun κ => ((π κ).views m c').map Prod.fst
  bob : ∀ m m' c, m c = m' c →
    IndistinguishableOn I (fun κ => ((π κ).views m c).map Prod.snd) fun κ => ((π κ).views m' c).map Prod.snd

namespace ChosenInputs

/-- A hidden bit is a one-time pad. To guess it, run the distinguisher on a random bit and add that bit to the answer. -/
theorem one_time_pad {I : Set ℕ} {V W : Type} [Coded V] [Coded W] {μ : ℕ → Law (V × F2)} (hidden : Hidden I μ)
    (g : ℕ → V × F2 → W) (hg : Efficient g) (a b : F2) :
    IndistinguishableOn I (fun κ => (μ κ).map fun p => g κ (p.1, a + p.2))
      fun κ => (μ κ).map fun p => g κ (p.1, b + p.2) := fun D hD => by
  let accepts (κ : ℕ) (v : V) (y : F2) : ℝ := (D κ (g κ (v, y))).pr (· = 1)
  let guess (κ : ℕ) (v : V) : Law F2 := (unif F2).bind fun y => (D κ (g κ (v, y))).map fun answer => y + answer
  have gap (κ : ℕ) (p : V × F2) : accepts κ p.1 (a + p.2) - accepts κ p.1 (b + p.2) =
      (bitSign b - bitSign a) / 2 * (bitSign p.2 * (guess κ p.1).ex bitSign) := by
    have affine (y : F2) : accepts κ p.1 y =
        (1 + bitSign y) / 2 * accepts κ p.1 0 + (1 - bitSign y) / 2 * accepts κ p.1 1 := by
      rcases F2.eq_zero_or_one y with rfl | rfl <;> norm_num
    rw [affine (a + p.2), affine (b + p.2)]
    simp only [guess, Law.ex_bind, Law.ex_map, ex_unif_F2, bitSign_add, bitSign_zero, bitSign_one, Law.ex_const_mul]
    simp only [accepts, fun ν : Law F2 => ν.ex_bitSign fun y => y]
    ring
  have small := hidden_iff_guessCorrelation.1 hidden guess (by unfold guess; efficient [hD.call, hg.call])
  refine (small.const_mul ((bitSign b - bitSign a) / 2)).trans_abs_le fun κ => le_of_eq ?_
  rw [guessCorrelation, ← Law.ex_const_mul, ← (μ κ).ex_congr (gap κ), Law.ex_sub]
  exact abs_abs _

/-- Alice's inputs `m`, masked by her random bits `pads` in the order `d` that Bob asks for. -/
def masked (m pads : Sent) (d : F2) : Sent := fun j => m j + pads (j + d)

/-- Bob's random choice `r` is the place of the pad on `m c`. -/
theorem masked_eq (m pads : Sent) (c r : F2) :
    masked m pads (c + r) = fun j => if j = c then m c + pads r else m (1 - c) + pads (1 - r) := by decide +revert

/-- The two messages, when Alice holds `x = (m, pads)` and Bob holds `y = (c, r)`. -/
def twoMessages (x : Sent × Sent) (y : F2 × F2) : F2 × Sent := (y.1 + y.2, masked x.1 x.2 (y.1 + y.2))

theorem talks_twoMessages : Talks enc (fun _ => 2) fun _ : ℕ => twoMessages :=
  (Talks.bobSends (g := fun _ (y : F2 × F2) => y.1 + y.2) (by ptime)).seq
    (.aliceSends (f := fun _ (x : (Sent × Sent) × F2) => masked x.1.1 x.1.2 x.2) (by unfold masked; ptime))
    (fun _ x y => (x, y.1 + y.2)) (fun _ _ _ => ()) (fun _ _ _ _ h => h) fun _ _ _ _ _ => .const _

/-- A random OT followed by the two messages is a PPT protocol. Apart from its input, a party's view is an efficient function
`seen` of its view of the random OT and those messages. The output is wrong only if the random OT's is. -/
theorem exists_protocol_twoMessages {ot : ℕ → Protocol Sent Received} (ppt : IsPPT ot) :
    ∃ (π : ℕ → ProtocolWithInputs Sent F2 Unit F2) (seen : ℕ → View Unit × F2 × Sent → Tape × List Message),
      IsPPT π ∧ Efficient seen ∧ ∀ κ m c,
        (π κ).views m c = ((ot κ).views () ()).map (fun v =>
          let said := twoMessages (m, (ot κ).outA v.1) (c, ((ot κ).outB v.2).1)
          (⟨m, (seen κ (v.1, said)).1, (seen κ (v.1, said)).2⟩, ⟨c, (seen κ (v.2, said)).1, (seen κ (v.2, said)).2⟩)) ∧
        ((π κ).views m c).pr (fun v => (π κ).outB v.2 ≠ m c) = (ot κ).source.error := by
  have coins := ppt.coins.ptime
  let history (κ : ℕ) (r s : Str (ot κ).coins) := (ot κ).history () () (.ofFn r) (.ofFn s) (ot κ).rounds
  have first := ppt.talks.comp (fun κ (x : Sent × Str (ot κ).coins) => ((), .ofFn x.2))
    (fun κ (y : F2 × Str (ot κ).coins) => ((), .ofFn y.2)) (by ptime) (by ptime)
  have alice : Efficient fun κ (x : (Sent × Str (ot κ).coins) × List Message) =>
    (x.1.1, (ot κ).outA ⟨(), .ofFn x.1.2, x.2⟩) := by efficient [ppt.outA.call]
  have bob : Efficient fun κ (y : (F2 × Str (ot κ).coins) × List Message) =>
    (y.1.1, ((ot κ).outB ⟨(), .ofFn y.1.2, y.2⟩).1) := by efficient [ppt.outB.call]
  have talks := first.seq talks_twoMessages (fun κ x y => (x.1, (ot κ).outA ⟨(), .ofFn x.2, history κ x.2 y.2⟩))
    (fun κ x y => (y.1, ((ot κ).outB ⟨(), .ofFn y.2, history κ x.2 y.2⟩).1))
    (fun _ _ _ hκ h => alice.call hκ h) fun _ _ _ hκ h => bob.call hκ h
  obtain ⟨π, tape, write, hπ, htape, hwrite, runs⟩ := talks.exists_protocol (inA := fun _ m => m) (inB := fun _ c => c)
    (by ptime) (by ptime) (.str coins) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (outA := fun _ _ => ())
    (outB := fun κ y => y.2.2.2 y.1.1 + ((ot κ).outB ⟨(), .ofFn y.1.2, y.2.1⟩).2) (by efficient)
    (by efficient [ppt.outB.call])
  refine ⟨π, fun κ v => (tape κ fun i => v.1.tape.getD i 0, write κ (v.1.messages, v.2)), hπ,
    by efficient [htape.call, hwrite.call], fun κ m c => ?_⟩
  obtain ⟨-, views, outputs⟩ := runs κ
  have executions : (ot κ).views () () = ((unif _).prod (unif _)).map fun r =>
    (⟨(), .ofFn r.1, history κ r.1 r.2⟩, ⟨(), .ofFn r.2, history κ r.1 r.2⟩) := rfl
  have unmasks (x pad bit : F2) : x + pad + bit = x ↔ bit = pad := by clear * -; decide +revert
  simp only [views, Source.error, Source.outputs, executions, Law.map_map, Law.pr_map,
    fun r s => (outputs (m, r) (c, s)).2]
  exact ⟨by simp [history], Law.pr_congr _ fun r => by simp [history, twoMessages, masked_eq, unmasks]⟩

end ChosenInputs

open ChosenInputs in
/-- **OT with chosen inputs,** for the same security parameters. -/
theorem exists_ot_with_inputs {I : Set ℕ} (h : OTExistsOn I) : ∃ π, IsPPT π ∧ IsOTWithInputsOn I π := by
  obtain ⟨ot, ppt, secure⟩ := h
  obtain ⟨π, seen, hπ, hseen, runs⟩ := exists_protocol_twoMessages ppt
  have views (κ m c) := (runs κ m c).1
  refine ⟨π, hπ, fun m c => ?_, fun m c c' => ?_, fun m m' c same => ?_⟩
  · simpa only [fun κ => (runs κ m c).2] using secure.error
  · -- Alice sees `c` only under the pad of Bob's random choice.
    simp only [views]
    exact one_time_pad (V := View Unit) secure.sender (fun κ v =>
      let s := seen κ (v.1, v.2, masked m ((ot κ).outA v.1) v.2)
      View.mk m s.1 s.2) (by unfold masked; efficient [hseen.call, ppt.outA.call]) c c'
  · -- Bob sees `m (1 - c)` only under the pad that he did not receive.
    simp only [views, twoMessages, masked_eq, same]
    exact one_time_pad (V := View Unit × F2) secure.receiver (fun κ v =>
      let s := seen κ (v.1.1, c + ((ot κ).outB v.1.1).1, fun j => if j = c then m' c + v.1.2 else v.2)
      View.mk c s.1 s.2) (by efficient [hseen.call, ppt.outB.call]) (m (1 - c)) (m' (1 - c))

/-- Averages of finitely many negligible functions are negligible. -/
theorem negligibleOn_ex {Ω : Type} {I : Set ℕ} (μ : Law Ω) {x : Ω → ℕ → ℝ} (h : ∀ ω, NegligibleOn I (x ω)) :
    NegligibleOn I fun κ => μ.ex fun ω => x ω κ := by
  simp only [μ.ex_eq_sum_support]
  induction μ.support using Finset.cons_induction with
  | empty => exact Asymptotics.superpolynomialDecay_zero (along I) fun κ : ℕ => (κ : ℝ)
  | cons ω s _ ih => simp only [Finset.sum_cons]; exact ((h ω).const_mul _).add ih

/-- A bit of a random input `ω` is hidden if the view looks the same when that bit is flipped. -/
theorem hidden_of_flip {Ω V : Type} [Finite Ω] [Nonempty Ω] [Coded V] {I : Set ℕ} (flip : Ω ≃ Ω) {secret : Ω → F2}
    (flips : ∀ ω, secret (flip ω) = secret ω + 1) {ν : Ω → ℕ → Law V}
    (alike : ∀ ω, IndistinguishableOn I (ν ω) (ν (flip ω))) :
    Hidden I fun κ => (unif Ω).bind fun ω => (ν ω κ).map (·, secret ω) :=
  hidden_iff_guessCorrelation.2 fun D hD => by
    let x (κ : ℕ) (ω : Ω) : ℝ := bitSign (secret ω) * ((ν ω κ).bind (D κ)).ex fun b => bitSign b
    refine (negligibleOn_ex (unif Ω) fun ω => alike ω D hD).trans_abs_le fun κ => ?_
    have both : guessCorrelation ((unif Ω).bind fun ω => (ν ω κ).map (·, secret ω)) (D κ) =
        (unif Ω).ex fun ω => (x κ ω + x κ (flip ω)) / 2 := by
      rw [Law.ex_div_const, Law.ex_add, ex_unif_equiv flip (x κ), add_self_div_two]
      simp only [guessCorrelation, x, Law.ex_bind, Law.ex_map, Law.ex_const_mul]
    refine both ▸ ((unif Ω).abs_ex_le _).trans (((unif Ω).ex_mono fun ω => le_of_eq ?_).trans (le_abs_self _))
    have gap : (x κ ω + x κ (flip ω)) / 2 = bitSign (secret ω) *
        (((ν (flip ω) κ).bind (D κ)).pr (· = 1) - ((ν ω κ).bind (D κ)).pr (· = 1)) := by
      simp only [x, flips, bitSign_add, bitSign_one, fun μ : Law F2 => μ.ex_bitSign fun b => b]
      ring
    rw [gap, abs_mul, abs_bitSign, one_mul, abs_sub_comm, advantage]

theorem IndistinguishableOn.map {X Y : Type} [Coded X] [Coded Y] {I : Set ℕ} {μ ν : ℕ → Law X}
    (h : IndistinguishableOn I μ ν) {g : ℕ → X → Y} (hg : Efficient g) :
    IndistinguishableOn I (fun κ => (μ κ).map (g κ)) fun κ => (ν κ).map (g κ) :=
  fun D hD => h (fun κ x => D κ (g κ x)) (by efficient [hD.call, hg.call])

/-- Conversely, the parties can run an OT with chosen inputs on random ones. -/
theorem otExistsOn_of_inputs {I : Set ℕ} {π : ℕ → ProtocolWithInputs Sent F2 Unit F2} (hπ : IsPPT π)
    (ot : IsOTWithInputsOn I π) : OTExistsOn I := by
  let Ω := (Sent × F2) × Sent × F2
  have generated := (generated_coins fun _ => Sent × F2).andThen (x := fun _ w => w.1) (y := fun _ w => w.2) hπ
    (by efficient) (by efficient)
  rw [unif_prod_unif] at generated
  refine OTExistsAgainst.otExistsOn <| generated.otExistsAgainst (x := fun _ a => a.1.1)
    (y := fun κ b => (b.1.2, (π κ).outB b.2)) (by efficient) (by efficient [hπ.outB.call]) (forall_eq.2 ⟨?_, ?_, ?_⟩)
  · let flip (ω : Ω) : Ω := (ω.1, ω.2.1, ω.2.2 + 1)
    have twice : Function.Involutive flip := fun ω => by simp [flip, add_assoc, CharTwo.add_self_eq_zero]
    exact hidden_of_flip twice.toPerm (secret := fun ω => ω.2.2) (fun _ => rfl)
      (ν := fun ω κ => (((π κ).views ω.1.1 ω.2.2).map Prod.fst).map fun u => ((ω.1, u), []))
      fun ω => (ot.alice _ _ _).map (by efficient)
  · let flip (ω : Ω) : Ω := ((fun j => if j = ω.2.2 then ω.1.1 j else ω.1.1 j + 1, ω.1.2), ω.2)
    have twice : Function.Involutive flip := by unfold Function.Involutive; decide
    have other (c : F2) : 1 - c ≠ c := by decide +revert
    refine hidden_of_flip twice.toPerm (secret := fun ω => ω.1.1 (1 - ω.2.2)) (fun ω => ite_eq_right (other _))
      (ν := fun ω κ => (((π κ).views ω.1.1 ω.2.2).map Prod.snd).map fun u => (((ω.2, u), []), ω.1.1 ω.2.2)) fun ω => ?_
    have same : (flip ω).1.1 ω.2.2 = ω.1.1 ω.2.2 := ite_eq_left rfl
    change IndistinguishableOn I _ fun κ => (((π κ).views (flip ω).1.1 ω.2.2).map Prod.snd).map fun u =>
      (((ω.2, u), []), (flip ω).1.1 ω.2.2)
    rw [same]
    exact (ot.bob _ _ _ same.symm).map (by efficient)
  · exact negligibleOn_ex (unif Ω) fun ω => ot.correct ω.1.1 ω.2.2

/-- **Random OT exists exactly when the textbook OT does.** -/
theorem otExistsOn_iff_inputs (I : Set ℕ) : OTExistsOn I ↔ ∃ π, IsPPT π ∧ IsOTWithInputsOn I π :=
  ⟨exists_ot_with_inputs, fun ⟨_, hπ, ot⟩ => otExistsOn_of_inputs hπ ot⟩

end OTThreshold.Sanity
