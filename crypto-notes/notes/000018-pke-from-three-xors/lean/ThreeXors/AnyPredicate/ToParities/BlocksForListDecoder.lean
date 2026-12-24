import ThreeXors.AnyPredicate.ToParities.CandidatesFromDistinguisher
import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import ThreeXors.Background.Arithmetic.CombiningExponentialBounds
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.Probability.UniformPairsAndRestrictions
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! # The parts of the list decoder

The list decoder divides samples of a noisy parity into batches (`viewOfBatch`), and shifts the key by adding known
parities to their outputs (`shiftViewKey`). A correct candidate for the shifted key gives the key
(`key_of_shifted_candidate`), and `list_decoder_size_le` bounds the resulting number of gates.

The main theorem does not need this file. -/

section
set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke KeySearch SampleTests Finset Classical

/-- Indexes the samples of one batch, in the three parts of `NoisyBatch`. -/
abbrev IndexInBatch (c m M n : ℕ) : Type := (Fin m × Fin c) ⊕ (Fin c × Fin M) ⊕ Fin n

/-- Block number b of the samples z. -/
def nthSampleBatch {Ω : Type} {c m M n B : ℕ} (z : Fin B × IndexInBatch c m M n → Ω) (b : Fin B) :
    (Fin m → Fin c → Ω) × (Fin c → Fin M → Ω) × (Fin n → Ω) :=
  (fun i a => z (b, .inl (i, a)), fun i j => z (b, .inr (.inl (i, j))), fun r => z (b, .inr (.inr r)))

/-- Dividing samples into B batches is a bijection. -/
def sampleBatchEquiv (Ω : Type) (c m M n B : ℕ) :
    (Fin B × IndexInBatch c m M n → Ω) ≃ (Fin B → (Fin m → Fin c → Ω) × (Fin c → Fin M → Ω) × (Fin n → Ω)) :=
  ⟨nthSampleBatch,
    fun y p => p.2.elim (fun x => (y p.1).1 x.1 x.2) fun x => x.elim (fun x => (y p.1).2.1 x.1 x.2) (y p.1).2.2,
    fun z => funext fun p => by rcases p with ⟨b, x | x | x⟩ <;> rfl, fun _ => rfl⟩

end Prediction

end

end

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)
open Prediction (xorCandidate nthSampleBatch sampleBatchEquiv IndexInBatch XorBatch XorBatchOutputs XorAttemptCoins)
variable {u r : ℕ} {N : Type}

/-- Puts a position that has been split off back in front of the other r positions. -/
def consPosition (w : XorHyperedge u r) : Hyperedge u (r + 1) := fun l => Fin.cases (motive := fun _ => V u) w.2 w.1 l

/-- Splits a tuple into its last r positions and its first position, on whose key bit the sample will vote. -/
def splitFirstPosition (a : Hyperedge u (r + 1)) : XorHyperedge u r := (fun i => a i.succ, a 0)

/-- Splits a sample of a noisy parity into its first position and its rest, which consists of the other positions and
the coin of the noise. -/
def splitSampleEquiv (u r : ℕ) (N : Type) : (Hyperedge u (r + 1) × N) ≃ (((Fin r → V u) × N) × V u) :=
  ⟨fun w => ((fun i => w.1 i.succ, w.2), w.1 0), fun v => (consPosition (v.1.1, v.2), v.1.2),
    fun w => Prod.ext (funext fun l => Fin.cases rfl (fun _ => rfl) l) rfl, fun _ => rfl⟩

/-- What the rest of a sample contributes to a noisy parity: the key bits at its r positions, plus the noise. -/
def restOfParity (ν : N → F2) (x : Key u) (s : (Fin r → V u) × N) : F2 := ∑ i, x (s.1 i) + ν s.2

/-- A noisy parity has the form that key recovery needs: one key bit plus a function of the rest of the sample. -/
theorem noisyOutput_eq_par (ν : N → F2) (x : Key u) (w : Hyperedge u (r + 1) × N) :
    noisyOutput (restOfParity ν x) x (splitSampleEquiv u r N w) = par (r + 1) ν (fun l => x (w.1 l)) w.2 := by
  show ∑ i : Fin r, x (w.1 i.succ) + ν w.2 + x (w.1 0) = ∑ l, x (w.1 l) + ν w.2
  rw [Fin.sum_univ_succ]
  ring

/-- Adding s to the key adds a parity of s to each output. -/
theorem noisyOutput_add_key (ν : N → F2) (x s : Key u) (w : Hyperedge u (r + 1) × N) :
    noisyOutput (restOfParity ν (x + s)) (x + s) (splitSampleEquiv u r N w) =
      par (r + 1) ν (fun l => x (w.1 l)) w.2 + ∑ l, s (w.1 l) := by
  rw [noisyOutput_eq_par]
  show ∑ l, (x (w.1 l) + s (w.1 l)) + ν w.2 = ∑ l, x (w.1 l) + ν w.2 + ∑ l, s (w.1 l)
  rw [sum_add_distrib]
  ring

/-- The distinguisher A, reading tuples whose first position has been split off. -/
def onSplitPositions {c m : ℕ} (A : (Fin m → Fin c → Hyperedge u (r + 1)) × V m → F2)
    (p : (Fin m → Fin c → XorHyperedge u r) × V m) : F2 :=
  A (fun i a => consPosition (p.1 i a), p.2)

/-- Rearranging the positions costs no gates. -/
theorem hasCirc_onSplitPositions {c m s : ℕ} {A : (Fin m → Fin c → Hyperedge u (r + 1)) × V m → F2} (hA : HasCirc A s) :
    HasCirc (onSplitPositions A) s := by
  have p0 (i : Fin m) (a : Fin c) : IsProj fun p : (Fin m → Fin c → XorHyperedge u r) × V m => (p.1 i a).2 := by
    fun_prop
  have p1 (i : Fin m) (a : Fin c) (l : Fin r) :
      IsProj fun p : (Fin m → Fin c → XorHyperedge u r) × V m => (p.1 i a).1 l := by fun_prop
  have p2 : IsProj fun p : (Fin m → Fin c → XorHyperedge u r) × V m =>
      (fun i a => consPosition (p.1 i a) : Fin m → Fin c → Hyperedge u (r + 1)) :=
    IsProj.pi (δ := fun _ => Fin c → Hyperedge u (r + 1)) fun i =>
      IsProj.pi (δ := fun _ => Hyperedge u (r + 1)) fun a => IsProj.pi (δ := fun _ => V u) fun l =>
        Fin.cases (motive := fun l =>
          IsProj fun p : (Fin m → Fin c → XorHyperedge u r) × V m => consPosition (p.1 i a) l) (p0 i a) (p1 i a) l
  exact hA.comp_proj (IsProj.prodMk p2 IsProj.id.snd)

/-- If the sums are not pseudorandom, then there is a distinguisher in the form that `noisyCandidate_of_distinguisher`
needs. -/
theorem exists_distinguisher_of_noisy_sums [Finite N] [Nonempty N] {c m s : ℕ} {δ : ℝ} (ν : N → F2)
    (h : ¬SumsPseudorandom (r + 1) ν u c m s δ) :
    ∃ A : (Fin m → Fin c → XorHyperedge u r) × V m → F2, HasCirc A s ∧
      δ ≤ |((unif ((Fin m → Fin c → ((Fin r → V u) × N) × V u) × Key u)).pr fun ω =>
          A (fun i a => ((ω.1 i a).1.1, (ω.1 i a).2),
            fun i => ∑ a, noisyOutput (restOfParity ν ω.2) ω.2 (ω.1 i a)) = 1) -
        (unif ((Fin m → Fin c → ((Fin r → V u) × N) × V u) × V m)).pr fun ω =>
          A (fun i a => ((ω.1 i a).1.1, (ω.1 i a).2), ω.2) = 1| := by
  by_contra hn
  refine h fun A hA => ?_
  by_contra far
  refine hn ⟨onSplitPositions A, hasCirc_onSplitPositions hA,
    (not_le.1 far).le.trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ ?_)))⟩
  -- Splitting off the first position preserves the distribution of the true sums.
  · have l0 : (law fun (W : Fin m → Fin c → Hyperedge u (r + 1) × N) i a => splitSampleEquiv u r N (W i a)) = unif _ :=
      law_pi_unif (ι := Fin m) (K := fun _ => Fin c → Hyperedge u (r + 1) × N)
        (K' := fun _ => Fin c → ((Fin r → V u) × N) × V u) (X := fun _ w a => splitSampleEquiv u r N (w a)) fun _ =>
        law_pi_unif (ι := Fin c) (K := fun _ => Hyperedge u (r + 1) × N) (K' := fun _ => ((Fin r → V u) × N) × V u)
          (X := fun _ => splitSampleEquiv u r N) fun _ => law_bijective (splitSampleEquiv u r N).bijective
    have l1 := law_pair_unif (Y := fun _ (y : Key u) => y) l0 fun _ => law_id
    rw [← l1, pr_law, pr_law]
    refine congrArg _ (funext fun ω => congrArg (fun v => A v = 1) (Prod.ext ?_ ?_))
    · exact funext fun i => funext fun a =>
        (congrArg Prod.fst ((splitSampleEquiv u r N).symm_apply_apply (ω.1 i a))).symm
    · simpa using funext fun i => sum_congr rfl fun a _ => (noisyOutput_eq_par ν ω.2 (ω.1 i a)).symm
  -- It also preserves the uniform distribution.
  · have l0 : (law fun (W : Fin m → Fin c → ((Fin r → V u) × N) × V u) i a =>
        ((splitSampleEquiv u r N).symm (W i a)).1) = unif _ :=
      law_pi_unif (ι := Fin m) (K := fun _ => Fin c → ((Fin r → V u) × N) × V u)
        (K' := fun _ => Fin c → Hyperedge u (r + 1))
        (X := fun _ w a => ((splitSampleEquiv u r N).symm (w a)).1) fun _ =>
        law_pi_unif (ι := Fin c) (K := fun _ => ((Fin r → V u) × N) × V u) (K' := fun _ => Hyperedge u (r + 1))
          (X := fun _ w => ((splitSampleEquiv u r N).symm w).1)
          fun _ => law_fst_of_bijective (splitSampleEquiv u r N).symm.bijective
    have l1 := law_pair_unif (Y := fun _ (y : V m) => y) l0 fun _ => law_id
    rw [← l1, pr_law]
    rfl

/-- Turns noisy parities of a key x into noisy parities of x + s, without knowing x. -/
def shiftViewKey {k M : ℕ} (s : Key u) (w : View u k M) : View u k M := (w.1, fun i => w.2 i + ∑ l, s (w.1 i l))

/-- A fixed shift costs k table lookups for each sample. -/
theorem hasCirc_shiftViewKey {k M : ℕ} (s : Key u) :
    HasCirc (shiftViewKey (k := k) (M := M) s) (M * (k * (2 ^ u * (u + 2) + 1) + 1)) := by
  have tq : HasCirc s (2 ^ u * (u + 2)) := (HasCirc.table s).mono (by simp)
  have one (i : Fin M) : HasCirc (fun w : View u k M => w.2 i + ∑ l, s (w.1 i l)) (k * (2 ^ u * (u + 2) + 1) + 1) := by
    have sm := HasCirc.sum (univ : Finset (Fin k)) (f := fun l (w : View u k M) => s (w.1 i l))
      fun l _ => tq.comp_proj (f := fun w : View u k M => w.1 i l) (by fun_prop)
    have l2 : len F2 = 1 := by simp
    rw [card_univ, Fintype.card_fin, l2] at sm
    have x0 : HasCirc (fun w : View u k M => w.2 i) 0 := IsProj.hasCirc (by fun_prop)
    exact (HasCirc.op (· + ·) x0 sm).mono (by omega)
  have all := HasCirc.pi_const (δ := fun _ : Fin M => F2) (f := fun (w : View u k M) i => w.2 i + ∑ l, s (w.1 i l)) one
  rw [Fintype.card_fin] at all
  have x1 : HasCirc (fun w : View u k M => w.1) 0 := IsProj.hasCirc (by fun_prop)
  exact (x1.prodMk all).mono (by omega)

/-- The positions and the outputs of batch b. The map e says which samples belong to which batch. -/
def viewOfBatch {c m M' n B M : ℕ} (e : Fin B × IndexInBatch c m M' n → Fin M) (b : Fin B) (w : View u (r + 1) M) :
    XorBatch u r c m M' n × XorBatchOutputs c m M' n :=
  (nthSampleBatch (fun p => splitFirstPosition (w.1 (e p))) b, nthSampleBatch (fun p => w.2 (e p)) b)

/-- Selecting a batch costs no gates. -/
theorem isProj_viewOfBatch {c m M' n B M : ℕ} (e : Fin B × IndexInBatch c m M' n → Fin M) (b : Fin B) :
    IsProj (viewOfBatch (u := u) (r := r) e b) := by
  unfold viewOfBatch nthSampleBatch splitFirstPosition; fun_prop

/-- If an attempt on batch b wins for the key x + s, then the list decoder gets the key x from what it sees, by shifting
by s, computing the candidate and shifting back. -/
theorem key_of_shifted_candidate {c m M' n B M E R : ℕ} (La : ℕ) (ν : N → F2)
    (A : (Fin m → Fin c → XorHyperedge u r) × V m → F2) (e : Fin B × IndexInBatch c m M' n → Fin M) (b : Fin B)
    (x s : Key u) (co : NoisyCoins ((Fin r → V u) × N) u c m n E R) (ω : Fin M → Hyperedge u (r + 1) × N)
    (h : noisyCandidate La (fun p => A (fun i a => ((p.1 i a).1.1, (p.1 i a).2), p.2)) co
      (nthSampleBatch (fun p => splitSampleEquiv u r N (ω (e p))) b)
      (mapNoisyBatch (noisyOutput (restOfParity ν (x + s)) (x + s))
         (nthSampleBatch (fun p => splitSampleEquiv u r N (ω (e p))) b)) = x + s) :
    xorCandidate La A (mapNoisyCoins Prod.fst co)
      (viewOfBatch e b (shiftViewKey s (view (par (r + 1) ν) x ω))) + s = x := by
  have t := (noisyCandidate_eq_of_visible La (Prod.fst : (Fin r → V u) × N → Fin r → V u) A co _ _).symm.trans h
  have o : viewOfBatch e b (shiftViewKey s (view (par (r + 1) ν) x ω)) =
      (mapNoisyBatch (fun w => (w.1.1, w.2)) (nthSampleBatch (fun p => splitSampleEquiv u r N (ω (e p))) b),
        mapNoisyBatch (noisyOutput (restOfParity ν (x + s)) (x + s))
        (nthSampleBatch (fun p => splitSampleEquiv u r N (ω (e p))) b)) :=
    Prod.ext rfl (congrArg (fun z : Fin B × IndexInBatch c m M' n → F2 => nthSampleBatch z b)
      (funext fun p => (noisyOutput_add_key ν x s (ω (e p))).symm))
  rw [o, t]
  exact funext fun v => (show ∀ a b : F2, a + b + b = a by decide) _ _

/-- Bounds the size of the list decoder, which shifts the key, computes a candidate and shifts back, K times. -/
theorem list_decoder_size_le {u k M s τ c₁ K : ℕ} (uτ : u ≤ τ) (kτ : k ≤ τ) (Mτ : M ≤ 2 ^ τ) (card : K ≤ 2 ^ (τ + τ)) :
    K * ((s + 1) * 2 ^ (c₁ * τ + c₁) + M * (k * (2 ^ u * (u + 2) + 1) + 1) + 0 + 2 ^ u) ≤
      (s + 1) * 2 ^ ((c₁ + 8) * τ + (c₁ + 8)) := by
  -- Shifting the key costs at most 2^(4τ + 4) gates.
  have p0 := Nat.two_pow_pos τ
  have u2 : u + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le uτ; omega)
  have a1 := mul_le_two_pow_add (Nat.pow_le_pow_right two_pos uτ) u2
  have a2 : 2 ^ u * (u + 2) + 1 ≤ 2 ^ (1 + (τ + (2 + τ))) :=
    absorb_factor 1 (c := 2) (by have := Nat.two_pow_pos (τ + (2 + τ)); omega)
  have a3 := mul_le_two_pow_add (le_two_pow_of_le kτ) a2
  have a4 : k * (2 ^ u * (u + 2) + 1) + 1 ≤ 2 ^ (1 + (τ + (1 + (τ + (2 + τ))))) :=
    absorb_factor 1 (c := 2) (by have := Nat.two_pow_pos (τ + (1 + (τ + (2 + τ)))); omega)
  -- So one attempt costs at most 4 (s + 1) 2^(X + 4τ + 4), where (s + 1) 2^X is the cost of a candidate.
  generalize hX : c₁ * τ + c₁ = X
  have a5 := raise_exponent (X + (4 * τ + 4)) (mul_le_two_pow_add Mτ a4)
  have a6 := raise_exponent (X + (4 * τ + 4)) (Nat.pow_le_pow_right two_pos uτ)
  have a7 : (s + 1) * 2 ^ X ≤ (s + 1) * 2 ^ (X + (4 * τ + 4)) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
  have a8 : 2 ^ (X + (4 * τ + 4)) ≤ (s + 1) * 2 ^ (X + (4 * τ + 4)) := Nat.le_mul_of_pos_left _ s.succ_pos
  have a9 : (s + 1) * 2 ^ X + M * (k * (2 ^ u * (u + 2) + 1) + 1) + 0 + 2 ^ u ≤
      4 * ((s + 1) * 2 ^ (X + (4 * τ + 4))) := by omega
  -- There are at most 2^(2τ) attempts.
  have e : (c₁ + 8) * τ + (c₁ + 8) = X + (8 * τ + 8) := by rw [← hX]; ring
  rw [e]
  refine (Nat.mul_le_mul card a9).trans ?_
  calc _ = (s + 1) * 2 ^ (X + (6 * τ + 6)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))

end NoisyPredicate
