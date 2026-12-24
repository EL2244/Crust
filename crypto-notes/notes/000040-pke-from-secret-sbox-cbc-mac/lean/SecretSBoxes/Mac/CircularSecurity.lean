import SecretSBoxes.Mac.HiddenSBox
import SecretSBoxes.Mac.Labels
import SecretSBoxes.Selection

/-!
# The labels are safe (Proposition 8.5(b))

The strings were made from samples alone. So a circuit that finds the hidden bits from them has recovered the S-box: select
samples with the first words that the coins ask for, guess `S 0`, form the strings, and run the circuit.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Mac
open Complexity Cryptography Filter Fintype
variable {n w m M : ℕ}

/-- From enough examples, a circuit selects one for each of a list of first words. -/
theorem select_examples {H : Type} [Fintype H] {k : ℕ} (first : H → Word w) (enough : card H * (k * N w) ≤ M) :
    ∃ select : Examples n w M → H → Message (n + 1) w × Word w,
      HasCirc select (M * (len (Word w) + 3 * len (Message (n + 1) w × Word w))) ∧
      ∀ S, Close (card H / 2 ^ k) ((samples (secondWord S) M).map select)
        (law fun (u : H → Message (n + 1) w) h => (u h, secondWord S (first h, u h))) := by
  obtain ⟨select, small, close⟩ := select_samples (M := M) (k := k)
    (fun (_ : H) (x : Point n w × Word w) => (x.1.1, x.1.2, x.2)) (fun _ => by fun_prop) first (by rwa [card_word])
  refine ⟨select, small, fun S => ?_⟩
  rw [samples_eq_iid, law_pi_eq_pi fun h (u : Message (n + 1) w) => (u, secondWord S (first h, u))]
  exact close _ (fun _ e => law fun u => (u, secondWord S (e, u))) fun _ => by rw [law_map, law_prod]; rfl

/-- The public parameter and the hidden bits, for an S-box drawn from `μ`. -/
def secrets (n m : ℕ) (μ : Law (SBox w)) : Law (Parameter n w m × (BitName w → F2)) :=
  μ.bind fun S => law fun u => ((u, S 0), differences S)

/-- If the S-box is hidden, then the strings do not give away its differences. -/
theorem differences_are_hidden {Z Z' k : ℕ} {μ : Law (SBox w)} (hides : Hides n M Z' μ)
    (enough : card (Slot w m) * (k * N w) ≤ M) (rare : card (Slot w m) * 8 ≤ 2 ^ k)
    (room : Z + card (Slot w m) + M * (len (Word w) + 3 * len (Message (n + 1) w × Word w)) ≤ Z') :
    Unpredictable (planted (secrets n m μ) labels) Z (3 / 4) := by
  intro A small
  -- What `A` answers, given the coins, a guess at `S 0` and the selected examples.
  let answer (coins : Slot w m → F2) (guess : Word w) (x : Slot w m → Message (n + 1) w × Word w) :=
    A ((fun h => (x h).1, guess), strings coins fun h => (x h).2)
  have answer_small (coins guess) : HasCirc (answer coins guess) (Z + card (Slot w m)) := by
    have formed := (wires fun (x : Slot w m → Message (n + 1) w × Word w) (q : BitName w) b i => (x (q, b, i)).2 q.2).add
      (wires fun _ q b i => b * coins (q, b, i))
    refine (small.comp ((wires fun x : Slot w m → _ × Word w => (fun h => (x h).1, guess)).prodMk formed)).mono ?_
    simp only [len_fun, len_F2, card_prod, zero_add, mul_one, le_rfl]
  have fixed (coins : Slot w m → F2) : (μ.ex fun S => (unif (Slot w m → Message (n + 1) w)).pr fun u =>
      answer coins (S 0) (fun h => (u h, secondWord S (firstWord coins h, u h))) = differences S) ≤ 3 / 4 := by
    obtain ⟨select, select_small, close⟩ := select_examples (n := n) (firstWord coins) enough
    have unlucky : (card (Slot w m) / 2 ^ k : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      exact_mod_cast rare
    have read : IsProj fun (V : BitName w → F2) e j => V (e, j) := by fun_prop
    have found := hides _ fun guess => (read.comp_circ ((answer_small coins guess).comp select_small)).mono room
    refine le_trans ?_ ((add_le_add found unlucky).trans (by norm_num))
    rw [← μ.ex_const (_ / 2 ^ k), ← Law.ex_add]
    refine Law.ex_mono _ fun S => ((close S).symm.pr_le fun x => answer coins (S 0) x = differences S).trans ?_
    refine add_le_add (Law.pr_mono (samples (secondWord S) M) fun examples right => ⟨S 0, S 0, fun e => ?_⟩) le_rfl
    simp only [right]
    exact add_add_cancel_right (S e) (S 0)
  refine le_trans (le_of_eq ?_) ((unif (Slot w m → F2)).ex_le_const fixed)
  rw [Law.ex_comm, planted, secrets, Law.pr_bind, Law.ex_bind]
  refine Law.ex_congr _ fun S => Eq.trans ?_ (Law.ex_comm _ _ _)
  exact Law.ex_congr (unif (Slot w m → Message (n + 1) w)) fun u =>
    (congrArg (Law.pr · fun Y => A ((u, S 0), Y) = differences S) (strings_are_planted S u)).symm

/-- **The second requirement**, with an exponent `c` that does not depend on the length of the messages. -/
theorem labels_are_hard : ∃ c, ∀ n ρ, Implies ρ (SBoxIsHidden n) (HardLabels c) := by
  obtain ⟨s, circuit, _⟩ := labels_circuit
  obtain ⟨c, costs⟩ : PolyInN fun w => s w + N w * w + N w * w * 2 * (N w * N w) + (N w * w * 2 * (w * w) + w) := by
    poly_in_N
  refine ⟨c, fun n ρ => ?_⟩
  obtain ⟨d, samples_le⟩ := PolyInN.floor_rpow ρ
  obtain ⟨loss, overhead⟩ :
    PolyInN fun w => 1 + N w ^ d + N w ^ d * (len (Word w) + 3 * len (Message (n + 1) w × Word w)) := by poly_in_N
  have exponential : ∀ᶠ x : ℕ in atTop, x ^ d * 8 ≤ 2 ^ x := by growth
  refine ⟨loss, ?_⟩
  filter_upwards [eventually_gt_atTop n, for_large_N exponential] with w long exponential
  intro Z Z_pos Z' room ⟨μ, hides⟩ m m_pos enough
  specialize costs w (by omega)
  specialize samples_le w (by omega)
  specialize overhead w (by omega)
  beta_reduce at costs samples_le overhead
  have slots : card (Slot w m) = m * (N w * w * 2) := by
    simp only [card_prod, ↓card_word, card_fin, ZMod.card]
    ring
  have batches : card (Slot w m) * (N w * N w) ≤ ⌊(N w : ℝ) ^ ρ⌋₊ := by
    rw [slots, mul_assoc m]
    exact (Nat.mul_le_mul_left m (by omega)).trans enough
  have few : card (Slot w m) ≤ N w ^ d :=
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (N_pos w) (N_pos w))).trans (batches.trans samples_le)
  refine ⟨Parameter n w m, BitName w, inferInstance, inferInstance, secrets n m μ, labels, ?bits, ?parameter,
    (circuit w n m long).mono (Nat.mul_le_mul_left m (by omega)), differences_are_hidden hides batches (by omega) ?size⟩
  case bits => rw [card_prod, card_word, card_fin]; omega
  case parameter => calc
    _ = card (Slot w m) * ((n + 1) * w) + w := by simp only [len_prod, len_fun, len_F2, card_fin, mul_one]
    _ ≤ card (Slot w m) * (w * w) + m * w :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ long)) (Nat.le_mul_of_pos_left _ m_pos)
    _ ≤ _ := by rw [slots, mul_assoc m, ← mul_add]; exact Nat.mul_le_mul_left m (by omega)
  case size =>
    refine le_trans ?_ ((Nat.mul_le_mul_left Z overhead).trans room)
    rw [mul_add Z, mul_add Z, mul_one]
    exact Nat.add_le_add (Nat.add_le_add_left (few.trans (Nat.le_mul_of_pos_left _ Z_pos)) _)
      ((Nat.mul_le_mul_right _ samples_le).trans (Nat.le_mul_of_pos_left _ Z_pos))

end SecretSBoxes.Mac
