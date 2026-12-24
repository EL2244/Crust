import ThreeXors.AnyPredicate.ToParities.BlocksForListDecoder
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CircuitForPredictor

/-! # A list decoder from a distinguisher

A distinguisher for sums of noisy parities gives a list decoder for noisy parities (`listSt`). The decoder divides its
samples into batches, shifts the key at random for each batch, and computes several candidate keys from each batch with
fresh coins.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)
open Prediction (xorCandidate nthSampleBatch sampleBatchEquiv IndexInBatch XorBatch XorBatchOutputs XorAttemptCoins)

/-- B batches are enough: the expected number of batches on which some attempt wins is at least z. -/
theorem le_expected_winning_batches {δ La z B : ℝ} (L0 : 0 < La) (h : 1024 * La * z ≤ B * δ ^ 2) :
    z ≤ B * (δ / 2 * (δ / (256 * La) * (1 / 2))) := by
  have e : B * (δ / 2 * (δ / (256 * La) * (1 / 2))) = B * δ ^ 2 / (1024 * La) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- One attempt wins with noticeable probability by `noisyCandidate_of_distinguisher`, so by `some_shifted_attempt_wins`
one of the B R' attempts almost always does. -/
theorem listSt : DistinguisherGivesList := by
  obtain ⟨c₁, hc⟩ := Prediction.xor_candidate_is_small
  refine ⟨c₁ + 8,
    fun u r c m n ρ E B R' M z s τ N _ _ ν δ c0 m0 E0 δ0 ρ0 z0 h1 h2 h3 hB hR hN uτ kτ cτ Nτ Mτ Rτ nd => ?_⟩
  -- With the distinguisher A, one attempt gives the key with noticeable probability.
  obtain ⟨A, hA, far⟩ := exists_distinguisher_of_noisy_sums ν nd
  have La0 : 0 < 2 ^ c * ρ ^ 2 := Nat.mul_pos (Nat.two_pow_pos c) (Nat.pow_pos ρ0)
  haveI : NeZero c := ⟨by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero E := ⟨by omega⟩
  haveI : NeZero (64 * (2 ^ c * ρ ^ 2)) := ⟨by omega⟩
  have bl := noisyCandidate_of_distinguisher (S := (Fin r → V u) × N) u c m n ρ E (64 * (2 ^ c * ρ ^ 2))
    (restOfParity ν) (fun p => A (fun i a => ((p.1 i a).1.1, (p.1 i a).2), p.2)) δ δ0 ρ0 h1 h2 le_rfl h3 far
  -- So for every key, one of the B R' attempts almost always wins.
  have ρr : (0 : ℝ) < ρ := Nat.cast_pos.2 ρ0
  have mr : (0 : ℝ) < m := Nat.cast_pos.2 m0
  have cr : (0 : ℝ) < c := Nat.cast_pos.2 c0
  have Er : (0 : ℝ) < E := Nat.cast_pos.2 E0
  have zr : (0 : ℝ) < z := Nat.cast_pos.2 z0
  have Lr : (0 : ℝ) < 2 ^ c * ρ ^ 2 := by positivity
  have Dr : (0 : ℝ) < 2 ^ 30 * m ^ 4 * (2 ^ c * ρ ^ 2) ^ 4 * 2 ^ c * c * E := by positivity
  have am := some_shifted_attempt_wins (Key u) (NoisyBatch (((Fin r → V u) × N) × V u) c m (ρ ^ 2) n)
    (NoisyCoins ((Fin r → V u) × N) u c m n E (64 * (2 ^ c * ρ ^ 2))) B R' z
    (fun x y co => noisyCandidate (2 ^ c * ρ ^ 2) (fun p => A (fun i a => ((p.1 i a).1.1, (p.1 i a).2), p.2)) co y
       (mapNoisyBatch (noisyOutput (restOfParity ν x) x) y) = x)
    (δ / 2) _ _ (div_pos δ0 (mul_pos (by norm_num) Lr)).le (le_expected_winning_batches Lr hB)
    (by rw [← mul_div_assoc, le_div_iff₀ Dr]; linarith) bl
  -- The B batches fit into the M samples.
  have B0 : 0 < B := Nat.pos_of_ne_zero fun e => by
    rw [e, Nat.cast_zero, zero_mul] at hB
    have := mul_pos (mul_pos (show (0 : ℝ) < 1024 by norm_num) Lr) zr
    linarith
  have mc : 0 < m * c := Nat.mul_pos m0 c0
  have s1 : m * c + c * ρ ^ 2 + n ≤ M := (Nat.le_mul_of_pos_left _ B0).trans hN
  have s2 : B ≤ M := (Nat.le_mul_of_pos_right _ (by omega)).trans hN
  have s3 : m ≤ m * c := Nat.le_mul_of_pos_right _ c0
  have s4 : ρ ^ 2 ≤ (ρ ^ 2) ^ c := by
    calc ρ ^ 2 = (ρ ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos ρ0) c0
  obtain ⟨e⟩ : Nonempty (Fin B × IndexInBatch c m (ρ ^ 2) n ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [← add_assoc]; exact hN)
  have card : Fintype.card (Fin B × Fin R') ≤ 2 ^ (τ + τ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact mul_le_two_pow_add (s2.trans Nτ) Rτ
  -- The decoder's coins are a shift of the key for each batch, and the coins of each attempt.
  refine ⟨Fin B → Key u × (Fin R' → NoisyCoins ((Fin r → V u) × N) u c m n E (64 * (2 ^ c * ρ ^ 2))),
    inferInstance, inferInstance,
    fun cs w l => xorCandidate (2 ^ c * ρ ^ 2) A (mapNoisyCoins Prod.fst ((cs l.1).2 l.2))
      (viewOfBatch e l.1 (shiftViewKey (cs l.1).1 w)) + (cs l.1).1,
    fun cs => ?_, fun x _ => ?_⟩
  -- For fixed coins it is a small circuit.
  · have l2 : len (Key u) = 2 ^ u := by simp
    have circ := HasCirc.pi_const (δ := fun _ : Fin B × Fin R' => Key u)
      (f := fun (w : View u (r + 1) M) (l : Fin B × Fin R') =>
        xorCandidate (2 ^ c * ρ ^ 2) A (mapNoisyCoins Prod.fst ((cs l.1).2 l.2))
          (viewOfBatch e l.1 (shiftViewKey (cs l.1).1 w)) + (cs l.1).1) fun l =>
        HasCirc.add (((hc u r c m (ρ ^ 2) n E _ (2 ^ c * ρ ^ 2) s τ A (mapNoisyCoins Prod.fst ((cs l.1).2 l.2)) uτ
            (by omega) cτ (by omega) (by omega) Mτ (by omega) hA).comp_proj (isProj_viewOfBatch e l.1)).comp
            (hasCirc_shiftViewKey (cs l.1).1))
          ((IsProj.const (cs l.1).1).hasCirc (s := 0))
    rw [l2] at circ
    exact circ.mono (list_decoder_size_le uτ kτ Nτ card)
  -- The batches are uniform and independent, and a winning attempt puts the key on the list.
  · have g0 : (law fun (z : Fin M → Hyperedge u (r + 1) × N) i => splitSampleEquiv u r N (z i)) = unif _ :=
      law_pi_unif (ι := Fin M) (K := fun _ => Hyperedge u (r + 1) × N) (K' := fun _ => ((Fin r → V u) × N) × V u)
        (X := fun _ => splitSampleEquiv u r N) fun _ => law_bijective (splitSampleEquiv u r N).bijective
    have l0 : (law fun z : Fin M → ((Fin r → V u) × N) × V u =>
        (sampleBatchEquiv (((Fin r → V u) × N) × V u) c m (ρ ^ 2) n B) fun p => z (e p)) = unif _ :=
      (law_comp (law_restrict (Ω := ((Fin r → V u) × N) × V u) e.injective) (sampleBatchEquiv _ c m (ρ ^ 2) n B)).trans
        (law_bijective (sampleBatchEquiv _ c m (ρ ^ 2) n B).bijective)
    have l1 := (law_comp g0 _).trans l0
    have l := law_pair_unif
      (X := fun cs : Fin B → Key u × (Fin R' → NoisyCoins ((Fin r → V u) × N) u c m n E (64 * (2 ^ c * ρ ^ 2))) => cs)
      law_id fun _ => l1
    have a := am x
    rw [← l, pr_law] at a
    exact a.trans (Law.pr_mono _ fun w ⟨l, hl⟩ => ⟨l, key_of_shifted_candidate _ ν A e l.1 x _ _ w.2 hl⟩)

end NoisyPredicate
