import ThreeXors.ThreeObjects.InvertingToDistinguishing.KeysAndSamples

/-! # The two predictors of Section 15

The proof of Theorem 15.3 builds an inverter around a distinguisher for sums of c outputs. It first predicts such a sum
(`hybridPredictor`, Section 15.3), then predicts a single output (`summandPredictor`, Section 15.4), and then lets the
known outputs vote on the bits of the key. This file defines the two predictors and states how well they work
(`DistinguisherGivesPredictor`, `XorLemmaWithFewSamples`).

Samples are scarce and coins are cheap, so the statements account for them separately. Each says that an event holds
(p, q)-often: with probability p over the samples, it holds for a fraction q of the coins.

The last section is the voting step for a predicate in which one argument enters by an XOR. The main theorem does not
need it, since it uses the votes for any balanced predicate that are defined in `RandomLocalFunctions`. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke KeySearch Finset Classical

/-! ## Signs and guesses -/

/-- The sign (-1)^b of a bit, the paper's sgn. The mean of `sg (guess + truth)` is the correlation of a guess with the
truth. -/
def sg (b : F2) : ℝ := if b = 0 then 1 else -1

/-- The sign of a sum of bits is the product of their signs. -/
theorem sg_add (a b : F2) : sg (a + b) = sg a * sg b := by
  obtain rfl | rfl := F2.eq_zero_or_one a <;> obtain rfl | rfl := F2.eq_zero_or_one b <;>
    simp [sg, CharTwo.add_self_eq_zero]

theorem sg_eq_one_or_neg_one (a : F2) : sg a = 1 ∨ sg a = -1 := ite_eq_or_eq ..

theorem neg_one_le_sg (a : F2) : -1 ≤ sg a := by obtain h | h := sg_eq_one_or_neg_one a <;> norm_num [h]

theorem sg_le_one (a : F2) : sg a ≤ 1 := by obtain h | h := sg_eq_one_or_neg_one a <;> norm_num [h]

theorem sg_mul_self (a : F2) : sg a * sg a = 1 := mul_self_eq_one_iff.2 (sg_eq_one_or_neg_one a)

/-- The price of guessing. Let the coins consist of two parts, and let a fraction p of the first parts be good together
with some second part. Then the good coins are a fraction p divided by the number of second parts. -/
theorem pr_good_by_guessing {Ξ Ω C : Type} [Finite Ξ] [Nonempty Ξ] [Fintype Ω] [Nonempty Ω] [Finite C] [Nonempty C]
    (join : Ξ × Ω ≃ C) {good : C → Prop} {p : ℝ} (h : p ≤ (unif Ξ).pr fun ξ => ∃ ω, good (join (ξ, ω))) :
    p / Fintype.card Ω ≤ (unif C).pr good := by
  rw [div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos), ← law_bijective join.bijective, pr_law]
  exact h.trans (pr_exists_le_card_mul fun w => good (join w))

/-! ## From a distinguisher to a predictor -/

/-- The coins (i, W', z, σ) of Section 15.3: the index of a hybrid, fresh hyperedges and fresh bits with which to fill
the distinguisher's input, and a bit that is added to the prediction. -/
abbrev HybridCoins (Y : Type) (m : ℕ) : Type := Fin m × (Fin m → Y) × V m × F2

/-- The predictor h of Section 15.3, which guesses the output at the hyperedge `a` from the hyperedges `W` and their
known outputs `z`. It shows the distinguisher `A` the samples before the index i, then `a` with a random bit, then fresh
hyperedges with random bits. The answer tells it whether to keep that bit as its guess or to flip it. -/
def hybridPredictor {Y : Type} {m : ℕ} (A : (Fin m → Y) × V m → F2) (W : Fin m → Y) (z : V m)
    (co : HybridCoins Y m) (a : Y) : F2 :=
  letI i := co.1; letI W' := co.2.1; letI bits := co.2.2.1; letI σ := co.2.2.2
  A (fun j => if j < i then W j else if j = i then a else W' j, fun j => if j < i then z j else bits j) + bits i + σ

/-- **Lemma 15.13.** Let `l` assign outputs to the hyperedges in `Y`, and let `A` distinguish m outputs from random bits
with advantage δ. Then for a fraction δ/2 of the lists of samples, a fraction δ/(4m²) of the coins gives
`hybridPredictor` correlation at least δ/(2m) with `l`. The point is that the fraction of useful samples does not shrink
with m. -/
def DistinguisherGivesPredictor : Prop :=
  ∀ (Y : Type) [Finite Y] [Nonempty Y] (m : ℕ) [NeZero m] (l : Y → F2) (A : (Fin m → Y) × V m → F2) (δ : ℝ), 0 < δ →
    δ ≤ |((unif (Fin m → Y)).pr fun W => A (W, fun j => l (W j)) = 1) -
      (unif ((Fin m → Y) × V m)).pr fun ω => A ω = 1| →
    δ / 2 ≤ (unif (Fin m → Y)).pr fun W =>
      δ / (4 * m ^ 2) ≤ (unif (HybridCoins Y m)).pr fun co =>
        δ / (2 * m) ≤ (unif Y).ex fun a => sg (hybridPredictor A W (fun j => l (W j)) co a + l a)

/-! ## From a sum of outputs to one output -/

/-- The coins (J, i₀, b, σ, η) of Section 15.4: the set J of summands that are held fixed (as its indicator), the
summand i₀ to be predicted, the hyperedges b for the fixed summands, a bit that is added to each prediction, and one of
`E` scales for the rounding. -/
abbrev SummandCoins (X : Type) (c E : ℕ) : Type := (Fin c → F2) × Fin c × (Fin c → X) × F2 × Fin E

/-- The tuple p(a, ι) of Section 15.4, with `j` for ι, on which the predictor for sums is run. It has `a` at i₀, the
coins b on the rest of J, and entry `j i` of the list of samples `y i` at every other i. -/
def queryTuple {X : Type} {c M E : ℕ} (y : Fin c → Fin M → X) (co : SummandCoins X c E) (a : X)
    (j : Fin c → Fin M) : Fin c → X :=
  letI J := co.1; letI i₀ := co.2.1; letI b := co.2.2.1
  fun i => if i = i₀ then a else if J i = 1 then b i else y i (j i)

/-- The number of combinations of the lists `y` that predict 0 for the output at `a`. A combination runs the predictor
for sums `h` on its `queryTuple`, removes the known outputs `ly` of the summands that came from the lists, and adds σ.
The average sign of the predictions, the paper's ŵ(a), is twice this number divided by M^c, minus 1. -/
def zeroPredictions {X : Type} {c M E : ℕ} (h : (Fin c → X) → F2) (y : Fin c → Fin M → X) (ly : Fin c → Fin M → F2)
    (co : SummandCoins X c E) (a : X) : ℕ :=
  letI J := co.1; letI i₀ := co.2.1; letI σ := co.2.2.2.1;
  #{j : Fin c → Fin M | h (queryTuple y co a j) + (∑ i, if i = i₀ ∨ J i = 1 then 0 else ly i (j i)) + σ = 0}

/-- The predictor ψ of Section 15.4 for the single output at `a`. It rounds the average prediction ŵ(a) to a bit by
comparing it with the t-th of `R` evenly spaced thresholds in [-θ, θ). Here θ = 2Λ/2^η, and `La` is Λ. -/
def summandPredictor {X : Type} {c M E R : ℕ} (La : ℕ) (h : (Fin c → X) → F2)
    (y : Fin c → Fin M → X) (ly : Fin c → Fin M → F2) (co : SummandCoins X c E) (a : X) (t : Fin R) : F2 :=
  letI η := co.2.2.2.2.1
  letI θ : ℝ := 2 * La / 2 ^ η
  letI average : ℝ := 2 * (zeroPredictions h y ly co a : ℝ) / (M : ℝ) ^ c - 1
  if θ * (2 * t.1 / R - 1) < average then 0 else 1

/-- **A form of Lemma 15.14,** an XOR lemma that needs only c lists of r = ρ² samples. Let Λ = 2^c r, and let `h`
predict the sum of c outputs with correlation ε > ρ^(-c). Then with probability 1/(8Λ) over the lists, a fraction
ε²/(16 Λ 2^c c E) of the coins gives `summandPredictor` correlation at least 1/(32Λ) with one output. The paper writes
η₀ for `E`, takes R = 64Λ, and has 1/(4Λ) for the first probability. -/
def XorLemmaWithFewSamples : Prop :=
  ∀ (X : Type) [Finite X] [Nonempty X] (c ρ E R : ℕ) [NeZero c] [NeZero E] [NeZero R]
    (l : X → F2) (h : (Fin c → X) → F2) (ε : ℝ),
    0 < ρ → 0 < ε → 1 < ε * ρ ^ c → 8 * (2 ^ c * ρ ^ 2 : ℝ) ≤ ε ^ 2 * 4 ^ E → 64 * (2 ^ c * ρ ^ 2) ≤ R →
    ε ≤ ((unif (Fin c → X)).ex fun a => sg (h a + ∑ i, l (a i))) →
    1 / (8 * (2 ^ c * ρ ^ 2 : ℝ)) ≤ (unif (Fin c → Fin (ρ ^ 2) → X)).pr fun y =>
      ε ^ 2 / (16 * (2 ^ c * ρ ^ 2) * 2 ^ c * c * E) ≤ (unif (SummandCoins X c E)).pr fun co =>
        1 / (32 * (2 ^ c * ρ ^ 2 : ℝ)) ≤ (unif (X × Fin R)).ex fun w =>
          sg (summandPredictor (2 ^ c * ρ ^ 2) h y (fun i j => l (y i j)) co w.1 w.2 + l w.1)

/-! ## From one output to the key, when an argument enters by an XOR -/

/-- The vote of the sample `z` = (s, v), with output `lz` = q(s) + x(v), on the key bit x(v). The guess `g` consists of
some s' and a bit that is meant to be q(s'). The coins choose a position v', and `ψ` predicts the outputs at (s, v') and
(s', v'). If both predictions and the guess are right, everything cancels but x(v). -/
def xorVote {S P T : Type} (ψ : S × P → T → F2) (g : S × F2) (z : S × P) (lz : F2) (co : P × T × T) : F2 :=
  lz + ψ (z.1, co.1) co.2.1 + ψ (g.1, co.1) co.2.2 + g.2

/-- The majority of the votes on the key bit at `v`, which are cast by the samples whose XORed position is `v`. A tie
gives 0. -/
def xorMajority {S P T : Type} {n : ℕ} (ψ : S × P → T → F2) (g : S × F2) (z : Fin n → S × P) (lz : V n)
    (co : Fin n → P × T × T) (v : P) : F2 :=
  if #{r | (z r).2 = v ∧ xorVote ψ g (z r) (lz r) (co r) = 0} <
     #{r | (z r).2 = v ∧ xorVote ψ g (z r) (lz r) (co r) = 1} then 1 else 0

/-- The counterpart of Lemma 15.15 for outputs of the form q(s) + x(v). Let `ψ` predict an output with correlation κ,
and let the key have at most 2^u bits. Then for a fraction κ²/4 of the guesses, the votes of 8 · 2^u (u + 2)/κ⁴ samples
give the whole key with probability at least 3/4. -/
def XorVotesRecoverKey : Prop :=
  ∀ (S P T : Type) [Finite S] [Nonempty S] [Fintype P] [Nonempty P] [Finite T] [Nonempty T]
    (n u : ℕ) (q : S → F2) (x : P → F2) (ψ : S × P → T → F2) (κ : ℝ),
    0 < κ → Fintype.card P ≤ 2 ^ u → 8 * 2 ^ u * (u + 2 : ℝ) ≤ n * κ ^ 4 →
    κ ≤ ((unif ((S × P) × T)).ex fun w => sg (ψ w.1 w.2 + (q w.1.1 + x w.1.2))) →
    κ ^ 2 / 4 ≤ (unif (S × F2)).pr fun g =>
      3 / 4 ≤ (unif ((Fin n → S × P) × (Fin n → P × T × T))).pr fun w =>
        xorMajority ψ g w.1 (fun r => q (w.1 r).1 + x (w.1 r).2) w.2 = x

/-- The hyperedges used in one attempt to find the key: m tuples of c for `hybridPredictor`, c lists of M for
`summandPredictor`, and n that vote. -/
abbrev XorBatch (u k c m M n : ℕ) : Type :=
  (Fin m → Fin c → XorHyperedge u k) × (Fin c → Fin M → XorHyperedge u k) × (Fin n → XorHyperedge u k)

/-- The outputs at the hyperedges of an `XorBatch`. -/
abbrev XorBatchOutputs (c m M n : ℕ) : Type := (Fin m → Fin c → F2) × (Fin c → Fin M → F2) × V n

/-- The coins of one attempt: those of the two predictors, the guess, and the coins of each of the n votes. -/
abbrev XorAttemptCoins (u k c m n E R : ℕ) : Type :=
  HybridCoins (Fin c → XorHyperedge u k) m × SummandCoins (XorHyperedge u k) c E ×
    ((Fin k → V u) × F2) × (Fin n → V u × Fin R × Fin R)

/-- The candidate key of one attempt. The distinguisher `A` gives a predictor for sums, this gives a predictor for one
output, and with it the last n samples vote on the bits of the key. -/
def xorCandidate {u k c m M n E R : ℕ} (La : ℕ) (A : (Fin m → Fin c → XorHyperedge u k) × V m → F2)
    (co : XorAttemptCoins u k c m n E R) (o : XorBatch u k c m M n × XorBatchOutputs c m M n) : Key u :=
  xorMajority
    (summandPredictor (R := R) La (hybridPredictor A o.1.1 (fun i => ∑ a, o.2.1 i a) co.1) o.1.2.1 o.2.2.1 co.2.1)
    co.2.2.1 o.1.2.2 o.2.2.2 co.2.2.2

/-- For fixed coins, `xorCandidate` has a circuit of size (s + 1) 2^O(τ + 1). Here s is the size of the distinguisher, τ
bounds u, k and c, and 2^τ bounds the lengths of the lists of samples and the number M^c of combinations. -/
def XorCandidateIsSmall : Prop :=
  ∃ C, ∀ (u k c m M n E R La s τ : ℕ)
    (A : (Fin m → Fin c → XorHyperedge u k) × V m → F2) (co : XorAttemptCoins u k c m n E R),
    u ≤ τ → k ≤ τ → c ≤ τ → m ≤ 2 ^ τ → M ≤ 2 ^ τ → M ^ c ≤ 2 ^ τ → n ≤ 2 ^ τ → HasCirc A s →
    HasCirc (xorCandidate (M := M) La A co) ((s + 1) * 2 ^ (C * τ + C))

end Prediction
