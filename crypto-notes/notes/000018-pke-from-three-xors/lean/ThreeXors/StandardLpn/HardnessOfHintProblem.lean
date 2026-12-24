import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.Background.Arithmetic.MajorityAsSymmetricPolynomial
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit
import ThreeXors.ThreeObjects.HintProblem.LabelsFromNeighboringPositions

/-! # A hard hint problem from LPN

If LPN is hard and a majority vote removes its noise, then the hint problem is hard (`hintLpnSt`). The hidden bits are
the secret of LPN and one more bit, which is to be guessed. Noisy inner products encrypt affine functions of their own
secret (`lpnEncryptLabels_hides_selected`), so they hide the labels that the hidden bits select, while a small circuit
decrypts these labels from the secret.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Pke.GeneralProof
open Finset NoisyParity Pke.Keys Pke.WeakPrfs.Lin Classical

variable {D M J b s : ℕ} {ε δ η : ℝ}

/-- Indexes the LPN samples that encrypt the labels: a hidden bit, one of the M bits of its label, and one of 2J + 1
repetitions. The hidden bit `none` is the one to be guessed, and the others are the D bits of the secret. -/
abbrev LabelSampleIndex (D M J : ℕ) : Type := Option (Fin D) × Fin M × Fin (2 * J + 1)

/-- The ciphertexts, which are the public part of an instance: a vector and a bit for each sample. -/
abbrev EncryptedLabels (D M J : ℕ) : Type := (LabelSampleIndex D M J → V D) × (LabelSampleIndex D M J → F2)

/-- The randomness of the encryption: the public vectors, the secret, and the coins of the noise. -/
abbrev LpnLabelCoins (D M J b : ℕ) : Type :=
  (LabelSampleIndex D M J → V D) × V D × (LabelSampleIndex D M J → Fin (b + 1))

/-- Encrypts one label m v for each hidden bit v, by adding each of its bits to 2J + 1 LPN samples with noise of rate
a/(b + 1). -/
def lpnEncryptLabels (a : ℕ) (ω : LpnLabelCoins D M J b) (m : Option (Fin D) → V M) : EncryptedLabels D M J :=
  (ω.1, fun i => ∑ l, ω.1 i l * ω.2.1 l + nz a (ω.2.2 i) + m i.1 i.2.1)

/-- Decrypts bit l of the label of v by a majority vote, with the secret taken from the hidden bits x. This is the
circuit of the instance. -/
def lpnDecryptLabels (p : EncryptedLabels D M J) (x : Option (Fin D) → F2) (v : Option (Fin D)) (l : Fin M) : F2 :=
  majority fun t => p.2 (v, l, t) + ∑ k, p.1 (v, l, t) k * x (some k)

/-- The hidden bits: the bit c that is to be guessed, and the secret σ. -/
def bitAndSecret (c : F2) (σ : V D) (v : Option (Fin D)) : F2 := v.elim c σ

/-- For some bit of some label, most of the repetitions are noisy. -/
def SomeVoteFails (a : ℕ) (ω : LpnLabelCoins D M J b) : Prop :=
  ∃ q : Option (Fin D) × Fin M, J < #{t | nz a (ω.2.2 (q.1, q.2, t)) = 1}

/-- Decryption is correct unless some vote fails. -/
theorem lpnDecryptLabels_correct {a : ℕ} {ω : LpnLabelCoins D M J b} (good : ¬SomeVoteFails a ω) (c : F2)
    (m : Option (Fin D) → V M) :
    lpnDecryptLabels (lpnEncryptLabels a ω m) (bitAndSecret c ω.2.1) = m := funext₂ fun v l => by
  have key (p n y : F2) : p + n + y + p = y + n := by
    rw [add_comm _ p, add_assoc p n, CharTwo.add_cancel_left, add_comm]
  have few := Obf.majority_add_of_few (e := fun t => nz a (ω.2.2 (v, l, t)))
    (not_lt.1 fun h => good ⟨(v, l), h⟩) (m v l)
  exact Eq.trans
    (congrArg majority (funext fun t => key (∑ k, ω.1 (v, l, t) k * ω.2.1 k) (nz a (ω.2.2 (v, l, t))) (m v l))) few

/-- The ciphertexts stay pseudorandom when they hold the labels that the hidden bits select from the pairs Y, although
those bits include the secret. A selected label is an affine function of one hidden bit, so its dependence on the secret
can be absorbed in the public vectors. -/
theorem lpnEncryptLabels_hides_selected {a : ℕ}
    (H : Pseudorandom s ε fun ω : LpnLabelCoins D M J b => lpnEncryptLabels a ω 0) (c : F2)
    (Y : Option (Fin D) → F2 → V M) :
    Pseudorandom s ε fun ω : LpnLabelCoins D M J b => lpnEncryptLabels a ω fun v => Y v (bitAndSecret c ω.2.1 v) := by
  -- In the samples for hidden bit k, shift coordinate k of the public vector by the difference of the two labels.
  let Δ (i : LabelSampleIndex D M J) (k : Fin D) : F2 := if i.1 = some k then Y i.1 0 i.2.1 + Y i.1 1 i.2.1 else 0
  have main := (H.add_const (Δ, fun i => Y i.1 (bitAndSecret c 0 i.1) i.2.1)).comp_key
    (SampleTests.so_pair (law_add_right Δ) (law_id (Ω := V D × (LabelSampleIndex D M J → Fin (b + 1)))))
  -- Together with a known constant, this adds exactly the selected label.
  refine Eq.mp (congrArg _ (funext fun ω => Prod.ext (funext₂ fun i k => ?_) (funext fun ⟨v, l, t⟩ => ?_))) main
  · exact CharTwo.add_cancel_right _ _
  · show ∑ k, (ω.1 (v, l, t) k + Δ (v, l, t) k) * ω.2.1 k + _ + 0 + Y v (bitAndSecret c 0 v) l =
      ∑ k, ω.1 (v, l, t) k * ω.2.1 k + _ + Y v (bitAndSecret c ω.2.1 v) l
    simp only [add_mul, sum_add_distrib]
    cases v with
    | none => simp [Δ, bitAndSecret]
    | some k =>
      have key : ∀ p n y0 y1 x : F2, p + (y0 + y1) * x + n + 0 + y0 = p + n + (y0 + (y0 + y1) * x) :=
        fun _ _ _ _ _ => by ring
      have sel : Y (some k) (ω.2.1 k) l = _ := AnyPredicate.affine_in_one_bit (fun c => Y (some k) c l) _
      have one : ∑ k', Δ (some k, l, t) k' * ω.2.1 k' = (Y (some k) 0 l + Y (some k) 1 l) * ω.2.1 k := by simp [Δ]
      rw [one]
      exact (key ..).trans (congrArg _ sel.symm)

/-- A solver for these instances has an advantage of at most the probability δ that a vote fails plus the advantage ε
against LPN. Once the ciphertexts are replaced by uniform bits, what it sees is independent of the bit to be guessed. -/
theorem lpn_hint_advantage_le {a : ℕ} (H : Pseudorandom s ε fun ω : LpnLabelCoins D M J b => lpnEncryptLabels a ω 0)
    (bad : (unif (LpnLabelCoins D M J b)).pr (SomeVoteFails a) ≤ δ)
    (h : Solved (fun p : EncryptedLabels D M J × _ => lpnDecryptLabels p.1 p.2) none s η) : η ≤ δ + ε := by
  obtain ⟨Ω, _, _, A, circ, h⟩ := h
  let Yt := Option (Fin D) → F2 → V M
  -- E c says that the solver answers c when c is the hidden bit, and F c that it answers c on uniform ciphertexts.
  let E (c : F2) (q : LpnLabelCoins D M J b × Ω × Yt) :=
    A q.2.1 (lpnEncryptLabels a q.1 fun v => q.2.2 v (bitAndSecret c q.1.2.1 v), q.2.2) = c
  let F (c : F2) (q : (Ω × Yt) × EncryptedLabels D M J) := A q.1.1 (q.2, q.1.2) = c
  -- The ciphertexts are pseudorandom, so these are almost equally likely.
  have up (c) : (unif _).pr (E c) ≤ (unif _).pr (F c) + ε := by
    rw [KeySearch.pr_pair_eq_ex_snd, pr_unif_prod, ← Law.ex_const (unif (Ω × Yt)) ε, ← Law.ex_add]
    refine Law.ex_mono _ fun q => ?_
    have := (abs_le.1 (Indist.accept (lpnEncryptLabels_hides_selected H c q.2) (D := fun p => A q.1 (p, q.2))
      ((circ q.1).comp_proj (by fun_prop)) c)).2
    rw [pr_law] at this
    exact sub_le_iff_le_add'.1 this
  -- Unless a vote fails, the solver sees a true instance, so it is right with probability 1/2 + η.
  have low (c) : 1 / 2 + η - δ ≤ (unif _).pr (E c) := by
    refine le_trans (sub_le_sub_left bad _) ?_
    rw [pr_unif_prod (E c), Law.pr_eq _ (SomeVoteFails a), ← Law.ex_const (unif (LpnLabelCoins D M J b)) (1 / 2 + η),
      ← Law.ex_sub]
    refine Law.ex_mono _ fun ω => ?_
    by_cases good : SomeVoteFails a ω
    · rw [ite_eq_left good]
      exact le_trans (sub_nonpos.2 ((h 0 0).trans (Law.pr_le_one ..))) (Law.pr_nonneg ..)
    rw [ite_eq_right good, sub_zero]
    have pl : (law fun p : (Option (Fin D) → V M) × Yt => plant₂ p.1 (bitAndSecret c ω.2.1) p.2) = unif _ :=
      (law_equiv (Equiv.prodComm _ _) _).trans (law_plant₂ (bitAndSecret c ω.2.1))
    have pl' : (law fun p : (Option (Fin D) → V M) × Ω × Yt => (p.2.1, plant₂ p.1 (bitAndSecret c ω.2.1) p.2.2)) =
        unif (Ω × Yt) :=
      (law_left_comm _).trans (SampleTests.so_pair law_id pl)
    rw [← pl', pr_law, pr_unif_prod]
    refine Law.const_le_ex _ fun m => (h (lpnEncryptLabels a ω m) (bitAndSecret c ω.2.1)).trans_eq
      (congrArg _ (funext fun q => ?_))
    have act : (fun v => plant₂ m (bitAndSecret c ω.2.1) q.2 v (bitAndSecret c ω.2.1 v)) = m :=
      funext fun v => ite_eq_left rfl
    show (A q.1 (lpnEncryptLabels a ω m,
      plant₂ (lpnDecryptLabels (lpnEncryptLabels a ω m) (bitAndSecret c ω.2.1)) (bitAndSecret c ω.2.1) q.2) = c) =
      (A q.1 (lpnEncryptLabels a ω fun v => plant₂ m (bitAndSecret c ω.2.1) q.2 v (bitAndSecret c ω.2.1 v),
        plant₂ m (bitAndSecret c ω.2.1) q.2) = c)
    rw [act, lpnDecryptLabels_correct good]
  -- But the events F 0 and F 1 exclude each other.
  have sum : (unif _).pr (F 0) ≤ 1 - (unif _).pr (F 1) := by
    rw [← Law.pr_not]
    exact Law.pr_mono _ fun q e e' => zero_ne_one (e.symm.trans e')
  linarith [up 0, up 1, low 0, low 1]

/-- The size of the circuit that decrypts, given a circuit of size m for the majority. -/
theorem hasCirc_lpnDecryptLabels {m : ℕ} (hm : HasCirc (majority (ι := Fin (2 * J + 1))) m) :
    HasCirc (fun p : EncryptedLabels D M J × (Option (Fin D) → F2) => lpnDecryptLabels p.1 p.2)
      ((D + 1) * (M * (m + (2 * J + 1) * (D * 2 + 1)))) := by
  have bit (v) (l) :
      HasCirc (β := F2) (fun p : EncryptedLabels D M J × (Option (Fin D) → F2) => lpnDecryptLabels p.1 p.2 v l)
      (m + (2 * J + 1) * (D * 2 + 1)) := by
    have all := HasCirc.pi_const (δ := fun _ : Fin (2 * J + 1) => F2) (s := D * 2 + 1)
      (f := fun (p : EncryptedLabels D M J × (Option (Fin D) → F2)) t =>
        p.1.2 (v, l, t) + ∑ k, p.1.1 (v, l, t) k * p.2 (some k)) fun t => by
      have p₁ : IsProj fun p : EncryptedLabels D M J × (Option (Fin D) → F2) => p.1.2 (v, l, t) := by fun_prop
      have p₂ (k) : IsProj fun p : EncryptedLabels D M J × (Option (Fin D) → F2) => p.1.1 (v, l, t) k := by fun_prop
      have p₃ (k) : IsProj fun p : EncryptedLabels D M J × (Option (Fin D) → F2) => p.2 (some k) := by fun_prop
      exact (HasCirc.op (· + ·) (p₁.hasCirc (s := 0))
        (HasCirc.sum univ fun k _ => IsProj.op (· * ·) (p₂ k) (p₃ k))).mono (by simp)
    rw [Fintype.card_fin] at all
    exact hm.comp all
  simpa using HasCirc.pi_const (δ := fun _ : Option (Fin D) => V M)
    (f := fun p : EncryptedLabels D M J × (Option (Fin D) → F2) => lpnDecryptLabels p.1 p.2)
    fun v => HasCirc.pi_const (δ := fun _ : Fin M => F2) fun l => bit v l

/-- With labels of 2^y bits, decryption is small enough to be the circuit of a hint problem with 2^y hidden bits, and
encryption takes at most 2^(2y) samples. A solver with advantage 2^-L would then contradict `lpn_hint_advantage_le`. -/
theorem hintLpnSt : LpnGivesHardHint := ⟨14, fun y x D a b J ρ L hJ vote hD hy H solved => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The number q bounds the dimension and the number of votes, and q⁷ ≤ 2^y.
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (ρ + x + 2) := ⟨_, rfl⟩
  have q7 : q ^ 7 ≤ 2 ^ y := by rw [hq, ← pow_mul]; exact pow (by omega)
  have two : 2 ≤ q := hq ▸ pow (i := 1) (by omega)
  have d₁ : D + 1 ≤ q := by
    have p := Nat.two_pow_pos x
    have := pow (show x + 1 ≤ ρ + x + 2 by omega)
    rw [← hq, pow_succ] at this
    omega
  have r₀ := pow (show ρ + 2 ≤ ρ + x + 2 by omega)
  have r₁ := ρ.lt_two_pow_self
  rw [pow_add 2 ρ 2, ← hq] at r₀
  have maj (K) (e : K = 2 ^ (ρ + 1) - 1) : HasCirc (majority (ι := Fin K)) (q ^ 3) :=
    e ▸ (hasCirc_majority (ρ + 1)).mono
    ((Nat.mul_le_mul (show _ ≤ q by rw [pow_succ]; omega) (Nat.pow_le_pow_left (show _ ≤ q by omega) 2)).trans_eq
       (by ring))
  have k₁ : 2 * J + 1 ≤ q := by omega
  have yp := Nat.two_pow_pos y
  have cd : Fintype.card (LabelSampleIndex D (2 ^ y) J) = 2 ^ y * ((D + 1) * (2 * J + 1)) := by simp [mul_left_comm]
  have qq : q ≤ q ^ 7 := Nat.le_self_pow (by decide) q
  -- So decryption fits into the hint problem, and a solver for that problem solves these instances.
  obtain ⟨Ω, _, _, A, hA, find⟩ :=
    Kdm.Coord.Finds.of_hintSolved solved (g := lpnDecryptLabels (D := D) (M := 2 ^ y) (J := J))
    (hasCirc_lpnDecryptLabels (maj _ (by rw [pow_succ]; omega))) (by simp; omega) (by
      have e : len (EncryptedLabels D (2 ^ y) J) = 2 ^ y * ((D + 1) * (2 * J + 1)) * (D + 1) := by
        simp only [len_fun, len_prod, len_F2, cd, Fintype.card_fin]; ring
      have d₂ : D * 2 + 1 ≤ 2 * (D + 1) := by omega
      have t : (D + 1) * (q ^ 3 + (2 * J + 1) * (D * 2 + 1)) + (D + 1) * (2 * J + 1) * (D + 1) ≤ q ^ 7 := by
        refine le_trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ d₂) _)) _) ?_
        generalize D + 1 = D' at d₁ ⊢
        generalize 2 * J + 1 = K at k₁ ⊢
        monomial_bound two
      rw [e, mul_left_comm, mul_assoc, ← mul_add]
      exact (Nat.mul_le_mul_left _ (t.trans (q7.trans (Nat.le_self_pow two_ne_zero _)))).trans_eq (by ring)) none
  have so : Solved (fun p : EncryptedLabels D (2 ^ y) J × _ => lpnDecryptLabels p.1 p.2) none (2 ^ L) (lv L) := by
    refine ⟨Ω, inferInstance, inferInstance, A, hA, fun d c => ?_⟩
    have := find d c
    simp only [ne_eq, Law.pr_not, Kdm.Coord.plant_two] at this
    unfold lv
    linarith
  -- There are enough LPN samples for the ciphertexts.
  obtain ⟨ι⟩ : Nonempty (LabelSampleIndex D (2 ^ y) J ↪ Fin (2 ^ (2 * y))) := Function.Embedding.nonempty_of_card_le (by
    rw [cd, Fintype.card_fin, two_mul y, pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul d₁ k₁).trans (le_trans (by monomial_bound two) q7)))
  have H' : Pseudorandom (2 ^ L) (lv (L + 2)) fun ω : LpnLabelCoins D (2 ^ y) J b => lpnEncryptLabels a ω 0 := by
    have cut := Pseudorandom.map_proj H
        (f := fun p => ((fun i => p.1 (ι i), fun i => p.2 (ι i)) : EncryptedLabels D (2 ^ y) J)) (by fun_prop)
      (SampleTests.so_pair (law_restrict ι.injective) (law_restrict ι.injective))
    have l := SampleTests.so_pair (law_restrict (Ω := V D) ι.injective)
      (SampleTests.so_pair (law_id (Ω := V D)) (law_restrict (Ω := Fin (b + 1)) ι.injective))
    rw [Pseudorandom, ← law_comp l]
    refine Indist.mono (NoisyTools.indist_congr cut (law_congr fun ω => ?_) rfl) (pow (by omega)) (lv_le (by omega))
    exact Prod.ext rfl (funext fun i => (add_zero _).symm)
  -- By a union bound, some vote fails with probability at most 2^-(L + 2).
  have bad : Rare (L + 2) (SomeVoteFails (D := D) (M := 2 ^ y) (J := J) (b := b) a) := by
    refine (Rare.exists_mem (k := 2 * y) (univ : Finset (Option (Fin D) × Fin (2 ^ y))) ?_ fun i _ => ?_).mono
      fun ω ⟨i, e⟩ => ⟨i, mem_univ i, e⟩
    · rw [two_mul y, pow_add]
      simpa using d₁.trans (qq.trans q7)
    · have inj : Function.Injective fun t => ((i.1, i.2, t) : LabelSampleIndex D (2 ^ y) J) :=
        fun _ _ h => congrArg (fun r => r.2.2) h
      rw [MajorityRarelyErrs, ← law_restrict inj, pr_law, show L + 2 * y + 2 = L + 2 + 2 * y by omega] at vote
      exact Rare.prod fun _ => Rare.prod fun _ => vote
  -- So the solver's advantage is at most half of 2^-L.
  have fin := lpn_hint_advantage_le H' bad so
  have e₁ := NoisyTools.err_add_err L
  have e₂ := NoisyTools.err_add_err (L + 1)
  have e₃ := NoisyTools.err_eq (L + 2)
  have e₄ : (0 : ℝ) < 1 / 2 ^ (L + 2) := by positivity
  change NoisyTools.err L ≤ _ + NoisyTools.err (L + 2) at fin
  linarith⟩

end Pke.GeneralProof
