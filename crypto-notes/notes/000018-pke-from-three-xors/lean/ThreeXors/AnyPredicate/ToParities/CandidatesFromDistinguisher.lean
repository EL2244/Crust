import ThreeXors.ThreeObjects.InvertingToDistinguishing.DistinguisherToPredictor
import ThreeXors.ThreeObjects.InvertingToDistinguishing.NestedAveraging
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictingOneSummand
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits
import Foundations.Prob.Characters

/-! # Candidate keys from a distinguisher

The key recovery of `ThreeObjects/InvertingToDistinguishing` has three stages. A distinguisher for sums of outputs gives
a predictor for such sums, that gives a predictor for single outputs, and votes then give the key. This file repeats it
for samples that have a hidden part, namely the coin of the noise.

One batch of samples gives a candidate `noisyCandidate` that equals the key with noticeable probability, for a
noticeable fraction of keys (`noisyCandidate_of_distinguisher`). Repetition with random shifts of the key, fresh batches
and fresh coins makes some attempt succeed with high probability for every key (`some_shifted_attempt_wins`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open Prediction

/-- One batch, with entries in X: m groups of c samples for predicting sums, c groups of M samples for passing to single
outputs, and n samples for the votes. -/
abbrev NoisyBatch (X : Type) (c m M n : ℕ) : Type := (Fin m → Fin c → X) × (Fin c → Fin M → X) × (Fin n → X)

/-- The coins for one candidate: those of the predictor for sums, those of the predictor for single outputs, and two
sets for the votes. A sample is one position together with its rest, which lies in S. -/
abbrev NoisyCoins (S : Type) (u c m n E R : ℕ) : Type :=
  HybridCoins (Fin c → S × V u) m × SummandCoins (S × V u) c E × (S × F2) × (Fin n → V u × Fin R × Fin R)

/-- Applies f to every sample of a batch. -/
def mapNoisyBatch {X X' : Type} {c m M n : ℕ} (f : X → X') (y : NoisyBatch X c m M n) : NoisyBatch X' c m M n :=
  (fun i a => f (y.1 i a), fun i j => f (y.2.1 i j), fun r => f (y.2.2 r))

/-- The candidate key that the three stages compute from the distinguisher A, the coins co, the batch y and its outputs
lb. The number La scales the random threshold of the second stage. -/
def noisyCandidate {S : Type} {u c m M n E R : ℕ} (La : ℕ) (A : (Fin m → Fin c → S × V u) × V m → F2)
    (co : NoisyCoins S u c m n E R) (y : NoisyBatch (S × V u) c m M n) (lb : NoisyBatch F2 c m M n) : Key u :=
  xorMajority (summandPredictor (R := R) La (hybridPredictor A y.1 (fun i => ∑ a, lb.1 i a) co.1) y.2.1 lb.2.1 co.2.1)
    co.2.2.1 y.2.2 lb.2.2 co.2.2.2

/-- The output of a sample w: the key bit at the position w.2, plus a function q of the rest w.1. For noisy parities,
the rest consists of the other positions and the coin of the noise. -/
def noisyOutput {S : Type} {u : ℕ} (q : S → F2) (x : Key u) (w : S × V u) : F2 := q w.1 + x w.2

section
variable {S : Type} [Finite S] [Nonempty S]

/-- The last stage. If the predictor for single outputs has correlation κ, then for a fraction κ²/4 of the coins g, the
votes give the key with probability at least 3/4. -/
theorem noisyCandidate_of_single_predictor {u c m n M E R La : ℕ} [NeZero R] (q : S → F2)
    (A : (Fin m → Fin c → S × V u) × V m → F2) (x : Key u) {κ : ℝ} (κ0 : 0 < κ)
    (e3 : 8 * 2 ^ u * (u + 2 : ℝ) ≤ n * κ ^ 4) (W : Fin m → Fin c → S × V u) (a : HybridCoins (Fin c → S × V u) m)
    (y : Fin c → Fin M → S × V u) (b : SummandCoins (S × V u) c E)
    (gb : κ ≤ (unif ((S × V u) × Fin R)).ex fun w =>
      sg (summandPredictor La (hybridPredictor A W (fun j => ∑ i, noisyOutput q x (W j i)) a) y
        (fun i j => noisyOutput q x (y i j)) b w.1 w.2 + noisyOutput q x w.1)) :
    κ ^ 2 / 4 ≤ (unif (S × F2)).pr fun g =>
      3 / 4 ≤ (unif ((Fin n → S × V u) × (Fin n → V u × Fin R × Fin R))).pr fun w =>
        noisyCandidate La A (a, b, g, w.2) (W, y, w.1) (mapNoisyBatch (noisyOutput q x) (W, y, w.1)) = x :=
  xor_votes_recover_key S (V u) (Fin R) n u q x
    (summandPredictor La (hybridPredictor A W (fun j => ∑ i, noisyOutput q x (W j i)) a) y
       (fun i j => noisyOutput q x (y i j)) b) κ κ0 (by simp) e3 gb

/-- The last two stages. Suppose that the first part W of a batch gives a predictor for sums with correlation ε, for a
fraction q1 of its coins. Then a noticeable fraction of the ways to complete the batch give the key, each for a
noticeable fraction of all coins. -/
theorem noisyCandidate_of_sum_predictor {u c m n ρ E R : ℕ} [NeZero c] [NeZero m] [NeZero E] [NeZero R] (q : S → F2)
    (A : (Fin m → Fin c → S × V u) × V m → F2) (x : Key u) {ε q1 : ℝ} (ε0 : 0 < ε) (q0 : 0 < q1) (ρ0 : 0 < ρ)
    (e1 : 1 < ε * ρ ^ c) (e2 : 8 * (2 ^ c * ρ ^ 2 : ℝ) ≤ ε ^ 2 * 4 ^ E) (h3 : 64 * (2 ^ c * ρ ^ 2) ≤ R)
    (e3 : 8 * 2 ^ u * (u + 2 : ℝ) ≤ n * (1 / (32 * (2 ^ c * ρ ^ 2 : ℝ))) ^ 4) (W : Fin m → Fin c → S × V u)
    (gW : q1 ≤ (unif (HybridCoins (Fin c → S × V u) m)).pr fun co => ε ≤ (unif (Fin c → S × V u)).ex fun a =>
      sg (hybridPredictor A W (fun j => ∑ i, noisyOutput q x (W j i)) co a + ∑ i, noisyOutput q x (a i))) :
    1 / (8 * (2 ^ c * ρ ^ 2 : ℝ)) / 2 * (1 / 4) ≤
      (unif ((Fin c → Fin (ρ ^ 2) → S × V u) × (Fin n → S × V u))).pr fun y =>
      q1 * (1 / (8 * (2 ^ c * ρ ^ 2 : ℝ))) / 2 *
        (ε ^ 2 / (16 * (2 ^ c * ρ ^ 2) * 2 ^ c * c * E) * ((1 / (32 * (2 ^ c * ρ ^ 2 : ℝ))) ^ 2 / 4)) / 4 * (1 / 2) ≤
      (unif (NoisyCoins S u c m n E R)).pr fun co =>
        noisyCandidate (2 ^ c * ρ ^ 2) A co (W, y) (mapNoisyBatch (noisyOutput q x) (W, y)) = x := by
  have c0 : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have E0 : (0 : ℝ) < E := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne E))
  have r0 : (0 : ℝ) < ρ := Nat.cast_pos.2 ρ0
  have k0 : (0 : ℝ) < 1 / (32 * (2 ^ c * ρ ^ 2)) := by positivity
  have a2 : (0 : ℝ) < ε ^ 2 / (16 * (2 ^ c * ρ ^ 2) * 2 ^ c * c * E) := by positivity
  have a3 : (0 : ℝ) < (1 / (32 * (2 ^ c * ρ ^ 2))) ^ 2 / 4 := by positivity
  have a4 : (0 : ℝ) < 1 / (8 * (2 ^ c * ρ ^ 2)) := by positivity
  -- The XOR lemma gives a predictor for single outputs, and the votes then give the key.
  exact often_through_stages (Y2 := Fin c → Fin (ρ ^ 2) → S × V u) (Y3 := Fin n → S × V u)
    (D1 := HybridCoins (Fin c → S × V u) m) (D2 := SummandCoins (S × V u) c E) (D3 := S × F2)
    (D4 := Fin n → V u × Fin R × Fin R) _
    (fun a y co => 1 / (32 * (2 ^ c * ρ ^ 2 : ℝ)) ≤ (unif ((S × V u) × Fin R)).ex fun w =>
      sg (summandPredictor (2 ^ c * ρ ^ 2) (hybridPredictor A W (fun j => ∑ i, noisyOutput q x (W j i)) a) y
        (fun i j => noisyOutput q x (y i j)) co w.1 w.2 + noisyOutput q x w.1))
    (fun y co => noisyCandidate (2 ^ c * ρ ^ 2) A co (W, y) (mapNoisyBatch (noisyOutput q x) (W, y)) = x) q0 a2 a3 a4 gW
    (fun a ga => xor_lemma_with_few_samples (S × V u) c ρ E R (noisyOutput q x) _ ε ρ0 ε0 e1 e2 h3 ga)
    fun a y b gb => noisyCandidate_of_single_predictor q A x k0 e3 W a y b gb

/-- All three stages. If A distinguishes sums of outputs from uniform bits with advantage δ, then for a fraction δ/2 of
the keys, a noticeable fraction of the batches give the key, each for a noticeable fraction of the coins. -/
theorem noisyCandidate_of_distinguisher (u c m n ρ E R : ℕ) [NeZero c] [NeZero m] [NeZero E] [NeZero R]
    (q : Key u → S → F2) (A : (Fin m → Fin c → S × V u) × V m → F2) (δ : ℝ) (δ0 : 0 < δ) (ρ0 : 0 < ρ)
    (h1 : 4 * m < δ * ρ ^ c) (h2 : 128 * (2 ^ c * ρ ^ 2 : ℝ) * m ^ 2 ≤ δ ^ 2 * 4 ^ E) (h3 : 64 * (2 ^ c * ρ ^ 2) ≤ R)
    (h4 : 2 ^ 23 * 2 ^ u * (u + 2) * (2 ^ c * ρ ^ 2) ^ 4 ≤ n)
    (far : δ ≤ |((unif ((Fin m → Fin c → S × V u) × Key u)).pr fun ω =>
        A (ω.1, fun i => ∑ a, noisyOutput (q ω.2) ω.2 (ω.1 i a)) = 1) -
      (unif ((Fin m → Fin c → S × V u) × V m)).pr fun ω => A ω = 1|) :
    δ / 2 ≤ (unif (Key u)).pr fun x =>
      δ / (256 * (2 ^ c * ρ ^ 2)) ≤ (unif (NoisyBatch (S × V u) c m (ρ ^ 2) n)).pr fun y =>
        δ ^ 3 / (2 ^ 30 * m ^ 4 * (2 ^ c * ρ ^ 2) ^ 4 * 2 ^ c * c * E) ≤ (unif (NoisyCoins S u c m n E R)).pr fun co =>
          noisyCandidate (2 ^ c * ρ ^ 2) A co y (mapNoisyBatch (noisyOutput (q x) x) y) = x := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  have c0 : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have E0 : (0 : ℝ) < E := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne E))
  have r0 : (0 : ℝ) < ρ := Nat.cast_pos.2 ρ0
  have t0 : (0 : ℝ) < 2 ^ c := by positivity
  have L0 : (0 : ℝ) < 2 ^ c * ρ ^ 2 := by positivity
  have h4' : (2 ^ 23 * 2 ^ u * (u + 2) * (2 ^ c * ρ ^ 2) ^ 4 : ℝ) ≤ n := by exact_mod_cast h4
  have e1 : 1 < δ / 2 / (2 * m) * ρ ^ c := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith
  have e3 := enough_xor_votes (a := 8 * 2 ^ u * (u + 2 : ℝ)) (n := n) L0 (le_trans (le_of_eq (by ring)) h4')
  have ε0 : 0 < δ / 2 / (2 * m) := by positivity
  have q0 : 0 < δ / 2 / (4 * m ^ 2) := by positivity
  have b0 : (0 : ℝ) ≤ 1 / (8 * (2 ^ c * ρ ^ 2)) / 2 * (1 / 4) := by positivity
  rw [useful_batch_fraction_eq L0, useful_xor_coin_fraction_eq L0 m0 t0 c0 E0]
  -- The distinguisher has advantage δ/2 on a fraction δ/2 of the keys.
  refine (advantage_on_many_keys _ (Law.pr_nonneg _ _) (Law.pr_le_one _ _) δ0 far).trans (Law.pr_mono _ fun x gx => ?_)
  -- For such a key, the first part of a batch often gives a predictor for sums, and the other stages follow.
  have d := distinguisher_gives_predictor (Fin c → S × V u) m (fun a => ∑ i, noisyOutput (q x) x (a i)) A (δ / 2)
    (by linarith) gx
  exact mul_le_pr_pair (X := Fin m → Fin c → S × V u) (Y := (Fin c → Fin (ρ ^ 2) → S × V u) × (Fin n → S × V u)) b0 d
    fun W gW => noisyCandidate_of_sum_predictor (n := n) (q x) A x ε0 q0 ρ0 e1 (enough_rounding_scales m0 h2) h3 e3 W gW

end

/-- If the distinguisher sees its inputs only through f, then so does the predictor for sums. -/
theorem sum_predictor_comp_map {Y Y' : Type} {m : ℕ} (f : Y → Y') (A : (Fin m → Y') × V m → F2) (W : Fin m → Y)
    (z : V m) (co : HybridCoins Y m) (a : Y) :
    hybridPredictor (fun p => A (fun i => f (p.1 i), p.2)) W z co a =
      hybridPredictor A (fun i => f (W i)) z (co.1, fun i => f (co.2.1 i), co.2.2) (f a) := by
  have e : (fun j => f (if j < co.1 then W j else if j = co.1 then a else co.2.1 j)) =
      fun j => if j < co.1 then f (W j) else if j = co.1 then f a else f (co.2.1 j) := funext fun j => by
    rw [apply_ite f, apply_ite f]
  exact congrArg (fun g => A (g, fun j => if j < co.1 then z j else co.2.2.1 j) + co.2.2.1 co.1 + co.2.2.2) e

/-- If the predictor h for sums sees the samples only through f, then so does the predictor for single outputs. -/
theorem single_predictor_comp_map {X X' : Type} {c M E R : ℕ} (La : ℕ) (f : X → X') (h : (Fin c → X') → F2)
    (y : Fin c → Fin M → X) (ly : Fin c → Fin M → F2) (co : SummandCoins X c E) (a : X) (t : Fin R) :
    summandPredictor La (fun b => h fun i => f (b i)) y ly co a t =
      summandPredictor La h (fun i j => f (y i j)) ly (co.1, co.2.1, fun i => f (co.2.2.1 i), co.2.2.2) (f a) t := by
  have e : (fun j i => f (queryTuple y co a j i)) =
      queryTuple (fun i j => f (y i j)) (co.1, co.2.1, fun i => f (co.2.2.1 i), co.2.2.2) (f a) :=
    funext fun j => funext fun i => by
      unfold queryTuple
      rw [apply_ite f, apply_ite f]
  have e2 : zeroPredictions (fun b => h fun i => f (b i)) y ly co a =
      zeroPredictions h (fun i j => f (y i j)) ly (co.1, co.2.1, fun i => f (co.2.2.1 i), co.2.2.2) (f a) := by
    unfold zeroPredictions
    rw [← e]
  unfold summandPredictor
  rw [e2]

/-- Applies π to the rest of every sample among the coins. It is used to forget the coins of the noise. -/
def mapNoisyCoins {S S' : Type} {u c m n E R : ℕ} (π : S → S') (co : NoisyCoins S u c m n E R) :
    NoisyCoins S' u c m n E R :=
  ((co.1.1, fun i a => (π (co.1.2.1 i a).1, (co.1.2.1 i a).2), co.1.2.2),
    (co.2.1.1, co.2.1.2.1, fun i => (π (co.2.1.2.2.1 i).1, (co.2.1.2.2.1 i).2), co.2.1.2.2.2),
    (π co.2.2.1.1, co.2.2.1.2), co.2.2.2)

/-- If the distinguisher sees only the positions of each sample, then the candidate is the one for noiseless samples,
computed from the positions and the outputs. So it has the same circuit. -/
theorem noisyCandidate_eq_of_visible {S : Type} {u k c m M n E R : ℕ} (La : ℕ) (π : S → Fin k → V u)
    (A : (Fin m → Fin c → XorHyperedge u k) × V m → F2) (co : NoisyCoins S u c m n E R)
    (y : NoisyBatch (S × V u) c m M n) (lb : NoisyBatch F2 c m M n) :
    noisyCandidate La (fun p => A (fun i a => (π (p.1 i a).1, (p.1 i a).2), p.2)) co y lb =
      xorCandidate La A (mapNoisyCoins π co) (mapNoisyBatch (fun w => (π w.1, w.2)) y, lb) := by
  let f : S × V u → XorHyperedge u k := fun w => (π w.1, w.2)
  have e1 : hybridPredictor (fun p : (Fin m → Fin c → S × V u) × V m => A (fun i a => f (p.1 i a), p.2)) y.1
        (fun i => ∑ a, lb.1 i a) co.1 =
      fun b => hybridPredictor A (mapNoisyBatch f y).1 (fun i => ∑ a, lb.1 i a) (mapNoisyCoins π co).1
        fun i => f (b i) :=
    funext fun b => sum_predictor_comp_map (fun (b : Fin c → S × V u) i => f (b i)) A _ _ _ b
  have e2 : summandPredictor (R := R) La
        (hybridPredictor (fun p : (Fin m → Fin c → S × V u) × V m => A (fun i a => f (p.1 i a), p.2)) y.1
          (fun i => ∑ a, lb.1 i a) co.1) y.2.1 lb.2.1 co.2.1 =
      fun a => summandPredictor (R := R) La
        (hybridPredictor A (mapNoisyBatch f y).1 (fun i => ∑ a, lb.1 i a) (mapNoisyCoins π co).1)
        (mapNoisyBatch f y).2.1 lb.2.1 (mapNoisyCoins π co).2.1 (f a) := by
    rw [e1]
    exact funext fun a => funext fun t => single_predictor_comp_map La f _ _ _ _ a t
  exact (congrArg (fun ψ => xorMajority ψ co.2.2.1 y.2.2 lb.2.2 co.2.2.2) e2).trans rfl

/-- Amplification. Let an attempt win for a fraction γ of the keys, on a fraction p of the batches, with a fraction q of
the coins. Take B batches, shift the key at random for each, and make R attempts on each. Then for every key x some
attempt wins, except with probability 2^-z. -/
theorem some_shifted_attempt_wins (K Y C : Type) [Finite K] [Nonempty K] [AddGroup K] [Finite Y] [Nonempty Y] [Finite C]
    [Nonempty C] (B R z : ℕ) (win : K → Y → C → Prop) (γ p q : ℝ) (p0 : 0 ≤ p) (hB : z ≤ B * (γ * (p * (1 / 2))))
    (hR : 1 ≤ R * q) (h : γ ≤ (unif K).pr fun x => p ≤ (unif Y).pr fun y => q ≤ (unif C).pr (win x y)) (x : K) :
    1 - 1 / 2 ^ z ≤ (unif ((Fin B → K × (Fin R → C)) × (Fin B → Y))).pr fun w =>
      ∃ l : Fin B × Fin R, win (x + (w.1 l.1).1) (w.2 l.1) ((w.1 l.1).2 l.2) := by
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  -- The shifted key is uniform.
  have sh : ((unif K).pr fun s => p ≤ (unif Y).pr fun y => q ≤ (unif C).pr (win (x + s) y)) =
      (unif K).pr fun x => p ≤ (unif Y).pr fun y => q ≤ (unif C).pr (win x y) :=
    congrArg (·.pr fun x => p ≤ (unif Y).pr fun y => q ≤ (unif C).pr (win x y)) (law_add_left x)
  -- So on one batch, some attempt wins with probability at least γ p / 2.
  let E (v : K × Y × (Fin R → C)) : Prop := ∃ r, win (x + v.1) v.2.1 (v.2.2 r)
  have one : γ * (p * (1 / 2)) ≤ (unif (K × Y × (Fin R → C))).pr E :=
    mul_le_pr_pair (by linarith) (h.trans sh.ge) fun s g =>
      mul_le_pr_pair (by norm_num) g fun y gy =>
        half_le_pr_some_trial R (win (x + s) y) (hR.trans (mul_le_mul_of_nonneg_left gy R0))
  -- The batches are independent, so all of them fail with probability at most 2^-z.
  have a := pr_unif_forall (ι := Fin B) fun ω => ¬E ω
  rw [Law.pr_not, Fintype.card_fin] at a
  have b := miss_pow_le_half_pow (n := B) (k := z) (Law.pr_le_one (unif (K × Y × (Fin R → C))) E)
    (hB.trans (mul_le_mul_of_nonneg_left one B0))
  rw [div_pow, one_pow] at b
  have c := Law.pr_not (unif (Fin B → K × Y × (Fin R → C))) fun ω => ∃ i, E (ω i)
  have d : ((unif (Fin B → K × Y × (Fin R → C))).pr fun ω => ¬∃ i, E (ω i)) =
      (unif (Fin B → K × Y × (Fin R → C))).pr fun ω => ∀ i, ¬E (ω i) :=
    congrArg _ (funext fun ω => propext not_exists)
  -- Regroup the shifts, samples and coins by batch.
  let F : ((Fin B → K × (Fin R → C)) × (Fin B → Y)) ≃ (Fin B → K × Y × (Fin R → C)) :=
    ⟨fun w b => ((w.1 b).1, w.2 b, (w.1 b).2), fun v => (fun b => ((v b).1, (v b).2.2), fun b => (v b).2.1),
      fun _ => rfl, fun _ => rfl⟩
  have e : ((unif ((Fin B → K × (Fin R → C)) × (Fin B → Y))).pr fun w => ∃ i, E (F w i)) =
      (unif (Fin B → K × Y × (Fin R → C))).pr fun ω => ∃ i, E (ω i) :=
    congrArg (·.pr fun ω : Fin B → K × Y × (Fin R → C) => ∃ i, E (ω i)) (law_bijective F.bijective)
  refine le_trans (le_trans (by linarith) e.ge) (Law.pr_mono _ fun w ⟨b, r, hw⟩ => ⟨(b, r), hw⟩)

end NoisyPredicate
