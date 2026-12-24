import ThreeXors.Background.Arithmetic.CombiningExponentialBounds
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictorsAndVotes

/-! # The size of the predictors

The predictor for one output and the majority vote each depend only on the number of ones among some computed bits.
Every such function is a constant plus a sum of thresholds, so it has a small circuit (`symm`). With
`majority_iff_count_gt`, this is what the paragraph "Size" of Section 15.6 needs.

The rest of the file bounds the size of the candidate key for a predicate in which one argument enters by an XOR
(`xor_candidate_is_small`). The main theorem does not need that part; its own candidate is treated in
`CircuitForCandidateKey`. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke KeySearch Finset Classical

/-! ## Functions of a count -/

/-- A bit that depends on a number n ≤ N is its value at 0 plus the jumps at the thresholds that n has reached. -/
theorem eq_sum_of_thresholds (φ : ℕ → F2) {n N : ℕ} (le : n ≤ N) :
    φ n = φ 0 + ∑ θ : Fin N, (φ (θ + 1) - φ θ) * if θ + 1 ≤ n then 1 else 0 := by
  have reached : (range N).filter (· + 1 ≤ n) = range n := by grind
  rw [Fin.sum_univ_eq_sum_range fun θ => (φ (θ + 1) - φ θ) * if θ + 1 ≤ n then 1 else 0]
  simp only [mul_boole, ← sum_filter, reached, sum_range_sub, add_sub_cancel]

/-- A form of Lemma 12.2(f). Any function `φ` of the number `g` of ones among N bits, each computed in size s, has a
circuit of size about N (s + 3N). -/
theorem symm {α ι : Type} [Bits α] [Fintype ι] {s : ℕ} {b : ι → α → F2} (h : ∀ i, HasCirc (b i) s)
    (φ : ℕ → F2) (g : α → ℕ) (hg : ∀ x, g x = (univ.filter fun i => b i x = 1).card) :
    HasCirc (fun x => φ (g x)) (Fintype.card ι * (s + 3 * (Fintype.card ι + 1) + 2) + 1) := by
  -- Compute, for each threshold from 0 to N, whether the count has reached it.
  have thresholds := HasCirc.le_count univ (fun i _ => h i) (Fintype.card ι)
  have count_le (x : α) : g x ≤ Fintype.card ι := hg x ▸ card_le_univ _
  rw [card_univ] at thresholds
  generalize Fintype.card ι = N at *
  -- Each threshold takes two more gates: one to multiply by its jump, and one to add.
  have jump (θ : Fin N) : HasCirc (fun reached : Fin (N + 1) → F2 => (φ (θ + 1) - φ θ) * reached θ.succ) 1 :=
    HasCirc.op (s := 0) (t := 0) (· * ·) (IsProj.const _).hasCirc (IsProj.hasCirc (by fun_prop))
  have total := HasCirc.op (s := 0) (· + ·) (IsProj.const (φ 0)).hasCirc (HasCirc.sum univ fun θ _ => jump θ)
  refine ((total.comp thresholds).mono (le_of_eq (by simp; ring))).congr fun x => ?_
  rw [eq_sum_of_thresholds φ (count_le x), hg]
  rfl

/-- A majority among the voters that satisfy `P` can be read off a single count. Give each of the n voters two bits,
"votes 1" and "does not vote 0". Then the ones win exactly if more than n of these 2n bits are set. -/
theorem majority_iff_count_gt {n : ℕ} (P : Fin n → Prop) (w : Fin n → F2) (b : Fin n ⊕ Fin n → F2)
    (h1 : ∀ r, b (.inl r) = 1 ↔ P r ∧ w r = 1) (h0 : ∀ r, b (.inr r) = 1 ↔ ¬(P r ∧ w r = 0)) :
    (#{r | P r ∧ w r = 0} < #{r | P r ∧ w r = 1}) ↔ n < (univ.filter fun i => b i = 1).card := by
  have set_bits : #{i | b i = 1} = #{r | P r ∧ w r = 1} + #{r | ¬(P r ∧ w r = 0)} := by
    simp only [card_filter, Fintype.sum_sum_type, h1, h0]
  have voters : #{r | P r ∧ w r = 0} + #{r | ¬(P r ∧ w r = 0)} = n := by
    rw [card_filter_add_card_filter_not, card_fin]
  omega

/-! ## Circuits for the three stages

The coins are fixed, and everything else is computed from one input `o`. -/

section
variable {α X : Type} [Bits α] [Bits X] {c m M n E R s t : ℕ}

/-- Adding a fixed bit takes one gate. -/
theorem hasCirc_add_fixed_bit {f : α → F2} (hf : HasCirc f s) (σ : F2) : HasCirc (fun o => f o + σ) (s + 1) :=
  HasCirc.op (t := 0) (· + ·) hf (IsProj.const σ).hasCirc

/-- A sum of c bits of the input takes c gates. -/
theorem hasCirc_sum_of_input_bits {f : Fin c → α → F2} (hf : ∀ i, IsProj (f i)) : HasCirc (fun o => ∑ i, f i o) c :=
  (HasCirc.sum (s := 0) univ fun i _ => (hf i).hasCirc).mono (by simp)

/-- A value of `hybridPredictor` costs one run of the distinguisher, its m known outputs and two more gates. -/
theorem hasCirc_hybridPredictor_of_inputs {A : (Fin m → X) × V m → F2} (hA : HasCirc A s) (co : HybridCoins X m)
    {W : α → Fin m → X} {z : α → V m} {a : α → X}
    (hW : IsProj W) (hz : ∀ j, HasCirc (fun o => z o j) t) (ha : IsProj a) :
    HasCirc (fun o => hybridPredictor A (W o) (z o) co (a o)) (s + m * t + 2) := by
  obtain ⟨i, W', z', σ⟩ := co
  have hyperedges : HasCirc (fun o j => if j < i then W o j else if j = i then a o else W' j) 0 :=
    IsProj.hasCirc (by fun_prop)
  have bit (j : Fin m) : HasCirc (fun o => if j < i then z o j else z' j) t := by
    split_ifs
    exacts [hz j, (IsProj.const _).hasCirc]
  have answer := hA.comp (hyperedges.prodMk (HasCirc.pi_const bit))
  exact (hasCirc_add_fixed_bit (hasCirc_add_fixed_bit answer (z' i)) σ).mono (by simp)

/-- A value of `summandPredictor` costs M^c runs of the predictor for sums `h`, and a function of the number of
combinations that predict 0. -/
theorem hasCirc_summandPredictor_of_inputs {h : α → (Fin c → X) → F2}
    (hh : ∀ p : α → Fin c → X, IsProj p → HasCirc (fun o => h o (p o)) s)
    (La : ℕ) (co : SummandCoins X c E) (threshold : Fin R)
    {y : α → Fin c → Fin M → X} {ly : α → Fin c → Fin M → F2} {a : α → X}
    (hy : IsProj y) (hly : IsProj ly) (ha : IsProj a) :
    HasCirc (fun o => summandPredictor La (h o) (y o) (ly o) co (a o) threshold)
      (M ^ c * (s + c + 3 + 3 * (M ^ c + 1) + 2) + 1) := by
  -- For each combination, the bit that says that it predicts 0.
  have predicts_zero (j : Fin c → Fin M) : HasCirc (fun o => h o (queryTuple (y o) co (a o) j) +
      (∑ i, if i = co.2.1 ∨ co.1 i = 1 then 0 else ly o i (j i)) + co.2.2.2.1 + 1) (s + c + 3) :=
    hasCirc_add_fixed_bit (hasCirc_add_fixed_bit
      (HasCirc.op (· + ·) (hh _ (by unfold queryTuple; fun_prop)) (hasCirc_sum_of_input_bits fun i => by fun_prop)) _) 1
  have negation : ∀ x : F2, x + 1 = 1 ↔ x = 0 := by decide
  let round (count : ℕ) : F2 :=
    if (2 * La / 2 ^ co.2.2.2.2.1 : ℝ) * (2 * threshold.1 / R - 1) < 2 * (count : ℝ) / (M : ℝ) ^ c - 1 then 0 else 1
  exact (symm predicts_zero round (fun o => zeroPredictions (h o) (y o) (ly o) co (a o))
    fun o => by simp only [zeroPredictions, negation]).mono (by simp)

/-- The size of a majority among n voters, if it takes size t to tell whether a voter takes part and size s to compute
a vote. -/
theorem hasCirc_majority_of_voters {P : α → Fin n → Prop} [∀ o r, Decidable (P o r)] {w : α → Fin n → F2}
    (hP : ∀ r, HasCirc (fun o => if P o r then (1 : F2) else 0) t) (hw : ∀ r, HasCirc (fun o => w o r) s) :
    HasCirc (fun o => if #{r | P o r ∧ w o r = 0} < #{r | P o r ∧ w o r = 1} then (1 : F2) else 0)
      ((n + n) * (t + s + 1 + 3 * (n + n + 1) + 2) + 1) := by
  -- Each of the bits "votes 1" and "does not vote 0" takes one more gate.
  let bit : Fin n ⊕ Fin n → α → F2 := Sum.elim
    (fun r o => (if P o r then 1 else 0) * w o r) (fun r o => (if P o r then 1 else 0) * (w o r + 1) + 1)
  have size : ∀ i, HasCirc (bit i) (t + s + 1) := Sum.forall.2
    ⟨fun r => HasCirc.op (· * ·) (hP r) (hw r), fun r => HasCirc.op (fun p x => p * (x + 1) + 1) (hP r) (hw r)⟩
  refine ((symm size (fun count => if n < count then 1 else 0) _ fun _ => rfl).mono (by simp)).congr
    fun o => if_congr ?_ rfl rfl
  have negation : ∀ x : F2, x + 1 = 0 ↔ ¬x = 0 := by decide
  convert majority_iff_count_gt (P o) (w o) (bit · o)
    (fun r => by by_cases part : P o r <;> simp [bit, part])
    (fun r => by by_cases part : P o r <;> simp [bit, part, negation])

end

/-! ## The candidate key, when an argument enters by an XOR -/

/-- The size of the 2^u majorities is linear in s and of degree 5 in the bound 2^τ on the other parameters. -/
theorem xor_candidate_size_le {u c m K n s τ : ℕ}
    (hu : u ≤ τ) (hc : c ≤ τ) (hm : m ≤ 2 ^ τ) (hK : K ≤ 2 ^ τ) (hn : n ≤ 2 ^ τ) :
    letI prediction := K * (s + m * c + 2 + c + 3 + 3 * (K + 1) + 2) + 1
    2 ^ u * ((n + n) * (u + (2 * prediction + 3) + 1 + 3 * (n + n + 1) + 2) + 1) ≤ (s + 1) * 2 ^ (20 * τ + 20) :=
  calc _ ≤ (s + 1) * (2 ^ 11 * (2 ^ τ) ^ 5) := by
        grw [Nat.pow_le_pow_right two_pos hu, le_two_pow_of_le hu, le_two_pow_of_le hc, hm, hK, hn]
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_one.2 (Nat.two_pow_pos τ)
        rw [ht]
        ring_nf
        omega
    _ = (s + 1) * 2 ^ (5 * τ + 11) := by ring
    _ ≤ _ := by gcongr <;> omega

/-- A vote costs two values of `summandPredictor`, and each of the 2^u bits of the key is a majority among n voters. -/
theorem xor_candidate_is_small : XorCandidateIsSmall := by
  refine ⟨20, fun u k c m M n E R La s τ A ⟨hybridCoins, summandCoins, guess, voteCoins⟩ hu _ hc hm _ hMc hn hA => ?_⟩
  let View := XorBatch u k c m M n × XorBatchOutputs c m M n
  -- The predictor for sums.
  let h (o : View) := hybridPredictor A o.1.1 (fun i => ∑ a, o.2.1 i a) hybridCoins
  have h_size (p : View → Fin c → XorHyperedge u k) (hp : IsProj p) : HasCirc (fun o => h o (p o)) (s + m * c + 2) :=
    hasCirc_hybridPredictor_of_inputs hA _ (by fun_prop) (fun j => hasCirc_sum_of_input_bits fun i => by fun_prop) hp
  -- The predictor for one output.
  let ψ (o : View) := summandPredictor (R := R) La (h o) o.1.2.1 o.2.2.1 summandCoins
  let prediction := M ^ c * (s + m * c + 2 + c + 3 + 3 * (M ^ c + 1) + 2) + 1
  have ψ_size (a : View → XorHyperedge u k) (ha : IsProj a) (t : Fin R) : HasCirc (fun o => ψ o (a o) t) prediction :=
    hasCirc_summandPredictor_of_inputs h_size La _ t (by fun_prop) (by fun_prop) ha
  -- A vote is the sum of a known output, two predictions and the guessed bit.
  have vote_size (r : Fin n) :
      HasCirc (fun o => xorVote (ψ o) guess (o.1.2.2 r) (o.2.2.2 r) (voteCoins r)) (2 * prediction + 3) := by
    have output : HasCirc (fun o : View => o.2.2.2 r) 0 := IsProj.hasCirc (by fun_prop)
    have at_sample := ψ_size (fun o => ((o.1.2.2 r).1, (voteCoins r).1)) (by fun_prop) (voteCoins r).2.1
    have at_guess := ψ_size (fun _ => (guess.1, (voteCoins r).1)) (IsProj.const _) (voteCoins r).2.2
    exact (hasCirc_add_fixed_bit (HasCirc.op (· + ·) (HasCirc.op (· + ·) output at_sample) at_guess) guess.2).mono
      (by omega)
  -- A sample votes on the key bit at its XORed position.
  have part_size (v : V u) (r : Fin n) : HasCirc (fun o : View => if (o.1.2.2 r).2 = v then (1 : F2) else 0) u :=
    ((hasCirc_eq_const v).comp_proj (f := fun o : View => (o.1.2.2 r).2) (by fun_prop)).mono (by simp)
  have bit_size (v : V u) := (hasCirc_majority_of_voters (part_size v) vote_size).congr
    (g := fun o => xorMajority (ψ o) guess o.1.2.2 o.2.2.2 voteCoins v) fun o => by unfold xorMajority; congr!
  refine (HasCirc.pi_const bit_size).mono ?_
  rw [show Fintype.card (V u) = 2 ^ u by simp]
  exact xor_candidate_size_le hu hc hm hMc hn

end Prediction
