import ThreeXors.ThreeObjects.InvertingToDistinguishing.CircuitForPredictor
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # The circuit for a candidate key ("Size" in Section 15.6)

Once the coins are fixed, every hyperedge that is given to a predictor is a projection of the batch. The predictor for a
sum then calls the distinguisher once, the predictor for one output counts among M^c such calls, and each bit of the
candidate counts among the votes (`candidate_has_small_circuit`). -/

open scoped Classical

set_option synthInstance.maxSize 4096
namespace AnyPredicate
open Pke KeySearch Finset Pke.Keys
open Prediction (HybridCoins SummandCoins hybridPredictor summandPredictor queryTuple zeroPredictions)

/-! ## The two predictors

In each lemma, α is the input of the circuit. The samples and the question to the predictor are among its bits. -/

variable {α X : Type} [Bits α] [Bits X] {u j k c m M n E R s : ℕ}

/-- The predictor for a sum costs one call of the distinguisher, and the additions that form m known sums. -/
theorem hasCirc_predict_sum {A : (Fin m → X) × V m → F2} (distinguisher : HasCirc A s) (coins : HybridCoins X m)
    {W : α → Fin m → X} {z : α → Fin m → Fin c → F2} (hW : IsProj W) (hz : IsProj z) (a : α → X) (ha : IsProj a) :
    HasCirc (fun o => hybridPredictor A (W o) (fun l => ∑ i, z o l i) coins (a o)) (s + m * c + 1) := by
  obtain ⟨index, freshTuples, freshBits, σ⟩ := coins
  have tuples : IsProj fun o l => if l < index then W o l else if l = index then a o else freshTuples l :=
    .pi fun l => .ite _ (by fun_prop) (.ite _ ha (.const _))
  have sums (l : Fin m) : HasCirc (fun o => if l < index then ∑ i, z o l i else freshBits l) c := by
    split_ifs
    · exact (HasCirc.sum (s := 0) univ fun i _ => IsProj.hasCirc (by fun_prop)).mono (by simp)
    · exact (IsProj.const _).hasCirc
  have answer := distinguisher.comp ((tuples.hasCirc (s := 0)).prodMk (.pi_const sums))
  exact (answer.op (· + freshBits index + ·) ((IsProj.const σ).hasCirc (s := 0))).mono (by simp)

/-- The predictor for one output is a function of the number of zeros among M^c bits, each of which calls the predictor
h for a sum once. -/
theorem hasCirc_predict_output {h : α → (Fin c → X) → F2}
    (predictor : ∀ a : α → Fin c → X, IsProj a → HasCirc (fun o => h o (a o)) s) (Λ : ℕ) (coins : SummandCoins X c E)
    {y : α → Fin c → Fin M → X} {z : α → Fin c → Fin M → F2} (hy : IsProj y) (hz : IsProj z)
    (a : α → X) (ha : IsProj a) (t : Fin R) :
    HasCirc (fun o => summandPredictor Λ (h o) (y o) (z o) coins (a o) t)
      (M ^ c * (s + c + 1 + 3 * (M ^ c + 1) + 2) + 1) := by
  -- For each choice ι from the c lists, predict the sum and subtract the known outputs.
  have query (ι : Fin c → Fin M) : IsProj fun o => queryTuple (y o) coins (a o) ι :=
    .pi fun i => .ite _ ha (.ite _ (.const _) (by fun_prop))
  have known (ι : Fin c → Fin M) :
      HasCirc (fun o => ∑ i, if i = coins.2.1 ∨ coins.1 i = 1 then 0 else z o i (ι i)) c :=
    (HasCirc.sum (s := 0) univ fun i _ => IsProj.hasCirc (.ite _ (.const _) (by fun_prop))).mono (by simp)
  have isZero (ι : Fin c → Fin M) :=
    (predictor _ (query ι)).op (fun p q => if p + q + coins.2.2.2.1 = 0 then 1 else 0) (known ι)
  -- Count the zeros, and compare their mean sign with the threshold t.
  have round := Prediction.symm isZero
    (fun zeros => if (2 * Λ / 2 ^ coins.2.2.2.2.1 : ℝ) * (2 * t.1 / R - 1) < 2 * zeros / M ^ c - 1 then 0 else 1)
    (fun o => zeroPredictions (h o) (y o) (z o) coins (a o)) fun o => by simp [zeroPredictions]
  exact round.mono (by simp)

/-! ## The votes -/

section
variable {T : Type} {ψ : α → Hyperedge u k → T → F2}

/-- A vote calls the predictor ψ once. -/
theorem hasCirc_one_vote (predictor : ∀ a : α → Hyperedge u k, IsProj a → ∀ t, HasCirc (fun o => ψ o (a o) t) s)
    (b : V j) (guess : Fin k × V u × F2) (coins : V j × Hyperedge u k × T × F2)
    {y : α → SheetOf (V j) (V u) k × Hyperedge u k} {z : α → ((Fin k → V j) → F2) × F2}
    (hy : IsProj y) (hz : IsProj z) : HasCirc (fun o => vote b (ψ o) guess (y o) (z o) coins) (s + 1) := by
  have prediction {a : α → Hyperedge u k} (ha : IsProj a) :
      HasCirc (fun o => ψ o (spliceGuess guess coins.2.1 (a o)) coins.2.2.1) s :=
    predictor _ (.pi fun l => .ite _ (by fun_prop) (.const _)) _
  unfold vote
  split_ifs
  · exact (HasCirc.op (s := 0) (· + · + guess.2.2) (IsProj.hasCirc (by fun_prop)) (prediction (by fun_prop))).mono
      (by simp)
  · exact (HasCirc.op (s := 0) (· + · + guess.2.2 + 1) (IsProj.hasCirc (by fun_prop)) (prediction (by fun_prop))).mono
      (by simp)

/-- The majority on a bit is a threshold of 2n bits. For each of the n votes, one of them says that it is a 1 on this
bit, and another that it is not a 0 on this bit. -/
theorem hasCirc_majorityKey_bit (predictor : ∀ a : α → Hyperedge u k, IsProj a → ∀ t, HasCirc (fun o => ψ o (a o) t) s)
    (b : V j) (guess : Fin k × V u × F2) (coins : Fin n → V j × Hyperedge u k × T × F2)
    {y : α → Fin n → SheetOf (V j) (V u) k × Hyperedge u k} {z : α → Fin n → ((Fin k → V j) → F2) × F2}
    (hy : IsProj y) (hz : IsProj z) (h : V j) (v : V u) :
    HasCirc (fun o => majorityKey b (ψ o) guess (y o) (z o) coins h v)
      ((n + n) * (u + (s + 1) + 1 + 3 * (n + n + 1) + 2) + 1) := by
  let value (o : α) (r : Fin n) := vote b (ψ o) guess (y o r) (z o r) (coins r)
  let position (o : α) (r : Fin n) := (y o r).1 (votePattern b guess.1 (coins r).1) guess.1
  let here (o : α) (r : Fin n) := (coins r).1 = h ∧ position o r = v
  let counted (o : α) : Fin n ⊕ Fin n → F2 :=
    Sum.elim (fun r => if here o r ∧ value o r = 1 then 1 else 0) fun r => if here o r ∧ value o r = 0 then 0 else 1
  -- Each of these bits is one gate, applied to the vote and to a test of its position.
  have gate (r : Fin n) (β yes no : F2) :
      HasCirc (fun o => if here o r ∧ value o r = β then yes else no) (u + (s + 1) + 1) := by
    have test := (hasCirc_eq_const v).comp_proj (f := (position · r)) (by fun_prop)
    have cast : HasCirc (value · r) (s + 1) := hasCirc_one_vote predictor b guess _ (by fun_prop) (by fun_prop)
    refine ((test.op (fun e w => if ((coins r).1 = h ∧ e = 1) ∧ w = β then yes else no) cast).mono (by simp)).congr ?_
    simp [here]
  have each : ∀ i, HasCirc (counted · i) (u + (s + 1) + 1) := Sum.rec (gate · 1 1 0) (gate · 0 0 1)
  refine ((Prediction.symm each (fun ones => if n < ones then 1 else 0) _ fun _ => rfl).mono (by simp)).congr
    fun o => ?_
  have threshold :=
    Prediction.majority_iff_count_gt (here o) (value o) (counted o) (by simp [counted]) (by simp [counted])
  exact if_congr (by convert threshold) rfl rfl

end

/-! ## The candidate -/

/-- **The candidate has a small circuit.** Put the three stages together, for each of the 2^(u + j) bits of the key. -/
theorem candidate_has_small_circuit : CandidateHasSmallCircuit := by
  refine ⟨20, fun u j k c m M n E R Λ s τ A b coins key _ summands sums _ combinations votes distinguisher => ?_⟩
  have predictSum := hasCirc_predict_sum (α := BatchHyperedges u j k c m M n × BatchOutputs j k c m M n)
    distinguisher coins.1 (W := (·.1.1)) (z := (·.2.1)) (by fun_prop) (by fun_prop)
  have predictOutput := hasCirc_predict_output (R := R)
    predictSum Λ coins.2.1 (y := (·.1.2.1)) (z := (·.2.2.1)) (by fun_prop) (by fun_prop)
  have keyBit := hasCirc_majorityKey_bit
    predictOutput b coins.2.2.1 coins.2.2.2 (y := (·.1.2.2)) (z := (·.2.2.2)) (by fun_prop) (by fun_prop)
  refine (HasCirc.pi_const fun h => .pi_const (keyBit h)).mono ?_
  -- Apart from s, every number in this size is at most N.
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ τ = N := ⟨_, rfl⟩
  have small : τ < N := hN ▸ Nat.lt_two_pow_self
  have bits : Fintype.card (V j) * Fintype.card (V u) ≤ N := by
    simpa [← hN, ← pow_add, add_comm] using Nat.pow_le_pow_right two_pos key
  rw [← mul_assoc]
  calc _ ≤ N * ((N + N) *
        (N + (N * (s + N * N + 1 + N + 1 + 3 * (N + 1) + 2) + 1 + 1) + 1 + 3 * (N + N + 1) + 2) + 1) := by
        gcongr <;> omega
    _ ≤ (s + 1) * (2 * N) ^ 6 := by
        obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt small)
        ring_nf
        omega
    _ ≤ (s + 1) * (2 * N) ^ 20 := by gcongr <;> omega
    _ = (s + 1) * 2 ^ (20 * τ + 20) := by rw [← hN]; ring

end AnyPredicate
