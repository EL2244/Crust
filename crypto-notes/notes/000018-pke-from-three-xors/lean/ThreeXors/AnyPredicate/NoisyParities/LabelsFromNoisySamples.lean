import ThreeXors.AnyPredicate.NoisyParities.DecryptionByMajority
import ThreeXors.ThreeObjects.HintProblem.HardnessOfHiddenBits

/-! # Labels from noisy samples

If the key is hard to list from sorted noisy samples, then there is a hard planted distribution (Definition 16.2): a
hint problem in which it is hard to find all the hidden bits (`lockSt`). This is the counterpart of Lemma 16.3 with
noise. The hidden bits are the differences of neighboring key bits, and the circuit obtains the selected labels by
decrypting them.

This belongs to step 7 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke KeySearch SampleTests Finset Classical Pke.Keys
open AnyPredicate (hasCirc_keyFromDifferences hasCirc_predicate_at_positions)
variable {u k K G b : ℕ} {J : Type}

/-- The size of the circuit for the selected labels, if one majority takes m gates. -/
theorem hasCirc_decryptByMajority [Fintype J] (Q : V k → F2) (e : Fin (2 ^ u) ≃ V u) {m : ℕ}
    (hm : HasCirc (majority (ι := Fin K)) m) :
    HasCirc (decryptByMajority (J := J) (K := K) Q e)
      (2 ^ u * (2 ^ u + 1) + 2 ^ u * (Fintype.card J * (m + K * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 2)))) := by
  -- Rebuild the key once.
  have c1 := hasCirc_keyFromDifferences e (α := LabelCiphertext u k J K × V (2 ^ u)) (b := fun y => y.1.2.2)
      (c := fun y => y.2) (by fun_prop) (by fun_prop)
  -- For each bit of a label, evaluate Q on each of its K hyperedges, unmask the votes and take their majority.
  have rs (r : LabelVote u J K) :=
    hasCirc_predicate_at_positions Q (α := (LabelCiphertext u k J K × V (2 ^ u)) × Key u) (x := fun y => y.2)
      (a := fun y => y.1.1.1 r) (by fun_prop) (by fun_prop)
  generalize 2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) = Z at rs ⊢
  have bit (i : Fin (2 ^ u)) (j : J) :
      HasCirc (β := F2) (fun y => decryptLabelsWithKey (J := J) (K := K) Q e y i j) (m + K * (Z + 2)) := by
    have pc : IsProj fun y : (LabelCiphertext u k J K × V (2 ^ u)) × Key u => y.2 (e i) := by fun_prop
    have ps (t : Fin K) : IsProj fun y : (LabelCiphertext u k J K × V (2 ^ u)) × Key u => y.1.1.2.1 (i, j, t) := by
      fun_prop
    have all := HasCirc.pi_const (δ := fun _ : Fin K => F2) (s := Z + 2)
      (f := fun (y : (LabelCiphertext u k J K × V (2 ^ u)) × Key u) t =>
        y.1.1.2.1 (i, j, t) + (Q (fun l => y.2 (y.1.1.1 (i, j, t) l)) + y.2 (e i))) fun t =>
      (HasCirc.op (· + ·) ((ps t).hasCirc (s := 0)) (HasCirc.op (· + ·) (rs (i, j, t)) (pc.hasCirc (s := 0)))).mono
        (by omega)
    rw [Fintype.card_fin] at all
    exact hm.comp all
  -- All the bits share the key.
  have c2 := HasCirc.pi_const (δ := fun _ : Fin (2 ^ u) => J → F2)
      (f := decryptLabelsWithKey (J := J) (K := K) Q e) fun i =>
    HasCirc.pi_const (δ := fun _ : J => F2) fun j => bit i j
  rw [Fintype.card_fin] at c2
  exact c1.share c2

/-- What the reduction is given: a hyperedge and an output for each of the G samples at each position. -/
abbrev SortedNoisySamples (u k G : ℕ) : Type := (V u × Fin G → Fin k → V u) × (V u × Fin G → F2)

/-- The instance that the reduction builds from the samples o. Here Y are the labels that it has chosen, S assigns a
sample to each vote, and c is its guess at the first key bit. -/
def instanceFromNoisySamples (Y : Fin (2 ^ u) → F2 → J → F2) (S : LabelVote u J K → V u × Fin G) (c : F2)
    (o : SortedNoisySamples u k G) : LabelCiphertext u k J K × (Fin (2 ^ u) → F2 → J → F2) :=
  ((fun r => o.1 (S r), fun r => o.2 (S r) + Y r.1 0 r.2.1, c), Y)

/-- Building the instance takes one gate for each vote. -/
theorem hasCirc_instanceFromNoisySamples [Fintype J] (Y : Fin (2 ^ u) → F2 → J → F2) (S : LabelVote u J K → V u × Fin G)
    (c : F2) : HasCirc (instanceFromNoisySamples (k := k) Y S c) (2 ^ u * (Fintype.card J * K)) := by
  have py (r : LabelVote u J K) : IsProj fun o : SortedNoisySamples u k G => o.2 (S r) := by fun_prop
  have pa : IsProj fun (o : SortedNoisySamples u k G) (r : LabelVote u J K) => o.1 (S r) := by fun_prop
  have cS := HasCirc.pi_const (δ := fun _ : LabelVote u J K => F2)
      (f := fun (o : SortedNoisySamples u k G) r => o.2 (S r) + Y r.1 0 r.2.1) fun r =>
    IsProj.op (fun y _ => y + Y r.1 0 r.2.1) (py r) (py r)
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one] at cS
  exact ((((pa.hasCirc (s := 0)).prodMk (cS.prodMk ((IsProj.const c).hasCirc (s := 0)))).prodMk
    ((IsProj.const Y).hasCirc (s := 0))).mono (by omega)).congr fun o => rfl

/-- For any fixed labels Y, an encryption of the selected ones reveals all the hidden bits with probability at most 3/8.
Otherwise the two guesses at the first key bit would list the key. -/
theorem pr_finds_hidden_bits_le [Fintype J] (Q : V k → F2) {a : ℕ} {e : Fin (2 ^ u) ≃ V u}
    (e0 : e ⟨0, Nat.two_pow_pos u⟩ = 0) (ι : F2 × J × Fin K ↪ Fin G) {s S : ℕ} (H : KeyHardToListSorted Q a b u G S)
    (hS : 2 * (2 ^ u * (2 ^ u + 1) + (s + 2 ^ u * (Fintype.card J * K))) ≤ S)
    {A : LabelCiphertext u k J K × (Fin (2 ^ u) → F2 → J → F2) → V (2 ^ u)} (hA : HasCirc A s)
    (Y : Fin (2 ^ u) → F2 → J → F2) :
    ((unif (LabelEncryptionCoins u k b J K)).pr fun w =>
       A (encryptLabels Q a e w fun i => Y i (keyDifferences e w.2.1 i), Y) = keyDifferences e w.2.1) ≤ 3 / 8 := by
  -- The reduction lists two keys, one for each guess at the first key bit.
  have circ := HasCirc.pi_const (δ := fun _ : F2 => Key u)
    (f := fun (o : SortedNoisySamples u k G) (c : F2) =>
      keyFromDifferences e c (A (instanceFromNoisySamples Y (sampleForVote e ι Y) c o))) fun c =>
      (hasCirc_keyFromDifferences e (α := V (2 ^ u)) (b := fun _ => c) (c := fun c => c)
         (IsProj.const _) IsProj.id).comp (hA.comp (hasCirc_instanceFromNoisySamples Y (sampleForVote e ι Y) c))
  have c2 : Fintype.card F2 = 2 := ZMod.card 2
  rw [c2] at circ
  have w := H F2 _ c2.le (circ.mono hS)
  -- It uses no sample twice, so the samples that it picks are independent and uniform.
  have l := so_pair (so_restrict (Ω := Fin k → V u) (sampleForVote_injective e ι Y))
      (so_pair (law_id (Ω := V u → F2)) (so_restrict (Ω := Fin (b + 1)) (sampleForVote_injective e ι Y)))
  rw [← l, pr_law]
  -- With the right guess it builds the true instance, and the hidden bits then give the key.
  refine le_trans (Law.pr_mono _ fun ω h => ⟨ω.2.1 0, ?_⟩) w
  refine Eq.trans (congrArg (keyFromDifferences e (ω.2.1 0)) ?_) (differences_determine_key e0 ω.2.1)
  have y := funext fun r => sampleForVote_encrypts_selected e ι Y ω.2.1 r
    (lab Q a ω.1 ω.2.1 ω.2.2 (sampleForVote e ι Y r))
  exact (congrArg (fun T => A ((fun r => ω.1 (sampleForVote e ι Y r), T, ω.2.1 0), Y)) y).trans h

/-- Encrypt uniform labels. Unless a majority fails, which has probability at most 1/4, the instance is a uniform pair
of labels for each hidden bit, with an encryption of the selected ones. So `pr_finds_hidden_bits_le` applies. -/
theorem lockSt : NoisySamplesGiveLabels := ⟨16, fun J _ k Q a b u R G s τ hab _ hu hk hG h2 hR H => by
  -- Number the positions, starting from 0.
  have n0 := Nat.two_pow_pos u
  let e : Fin (2 ^ u) ≃ V u := (KeySearch.positionEquiv u).trans (Equiv.swap (KeySearch.positionEquiv u ⟨0, n0⟩) 0)
  have e0 : e ⟨0, Nat.two_pow_pos u⟩ = 0 := Equiv.swap_apply_left ..
  -- Choose a number K ≤ R of votes whose majority has a small circuit.
  have x0 : 0 < 4 * (b + 1) ^ 2 * (τ + 2) := by positivity
  have xR : 2 * (4 * (b + 1) ^ 2 * (τ + 2)) ≤ R := by
    refine le_trans ?_ hR
    calc _ = 8 * (b + 1) ^ 2 * (τ + 2) := by ring
      _ ≤ 8 * (b + 1) ^ 2 * (2 * (τ + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨K, K1, K2, hm⟩ := exists_hasCirc_majority x0
  have hm' : HasCirc (majority (ι := Fin K)) (R * ((R + 2) * (R + 2))) :=
    hm.mono (Nat.mul_le_mul xR (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)))
  have KR : K ≤ R := K2.trans xR
  have R0 : 0 < R := by omega
  -- There are enough samples at each position for every vote, in both cases of `sampleForVote`.
  have JK : Fintype.card J * K ≤ Fintype.card J * R := Nat.mul_le_mul_left _ KR
  have JR : Fintype.card J ≤ Fintype.card J * R := Nat.le_mul_of_pos_right _ R0
  rw [mul_assoc] at h2
  obtain ⟨ι⟩ : Nonempty (F2 × J × Fin K ↪ Fin G) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    omega)
  -- Every term in the sizes of the ciphertext and of the circuit is at most 2^(4τ + 7).
  have p0 := Nat.two_pow_pos τ
  have X0 : 2 ^ u * (Fintype.card J * R) ≤ 2 ^ τ := (Nat.mul_le_mul_left _ (by omega)).trans hG
  have X1 : 2 ^ u * (Fintype.card J * K) ≤ 2 ^ τ := (Nat.mul_le_mul_left _ (by omega)).trans hG
  have X2 : Fintype.card (Fin (2 ^ u)) * (Fintype.card J * 2) ≤ 2 ^ τ := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_left _ (by omega)).trans hG
  have a3 : 2 ^ u * (Fintype.card J * R) * ((R + 2) * (R + 2)) ≤ 2 ^ (4 * τ + 7) := by
    rcases Nat.eq_zero_or_pos (Fintype.card J) with z | z
    · rw [z, zero_mul, mul_zero, zero_mul]; exact Nat.zero_le _
    · have r1 : R ≤ Fintype.card J * R := Nat.le_mul_of_pos_left _ z
      have r2 : Fintype.card J * R ≤ 2 ^ u * (Fintype.card J * R) := Nat.le_mul_of_pos_left _ n0
      have r3 : R + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by omega)
      exact raise_exponent _ (mul_le_two_pow_add X0 (mul_le_two_pow_add r3 r3))
  have k2 : k + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hk; omega)
  have u2 : u + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hu; omega)
  have a1 := raise_exponent (3 * τ + 2) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hk) k2)
  have a2 := raise_exponent (3 * τ + 2)
    (mul_le_two_pow_add (le_two_pow_of_le hk) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hu) u2))
  have p1 := Nat.two_pow_pos (3 * τ + 2)
  have a4 : 2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 2 ≤ 2 ^ (5 + (3 * τ + 2)) := absorb_factor 5 (c := 32) (by omega)
  have a5 := raise_exponent (4 * τ + 7) (mul_le_two_pow_add X1 a4)
  have a6 : 2 ^ u + 1 ≤ 2 ^ (1 + τ) := absorb_factor 1 (c := 2) (by have := Nat.pow_le_pow_right two_pos hu; omega)
  have a7 := raise_exponent (4 * τ + 7) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hu) a6)
  have a8 := raise_exponent (4 * τ + 7) X1
  have a10 := raise_exponent (4 * τ + 7)
    (mul_le_two_pow_add X1 (mul_le_two_pow_add (le_two_pow_of_le hk) (le_two_pow_of_le hu)))
  have p2 := Nat.two_pow_pos (4 * τ + 7)
  have top : 16 * 2 ^ (4 * τ + 7) ≤ 2 ^ (16 * τ + 16) :=
    raise_exponent _ (absorb_factor (x := 4 * τ + 7) 4 (c := 16) le_rfl)
  -- The planted distribution: encrypt uniform labels, and hide the differences of the key.
  refine ⟨LabelEncryptionCoins u k b J K × (Fin (2 ^ u) → J → F2), LabelCiphertext u k J K,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun ω => encryptLabels Q a e ω.1 ω.2, fun ω => keyDifferences e ω.1.2.1, decryptByMajority Q e, ?_,
    (hasCirc_decryptByMajority Q e hm').mono ?_, fun A hA => ?_⟩
  -- The ciphertext is short.
  · have l : len (LabelCiphertext u k J K) =
        2 ^ u * (Fintype.card J * K) * (k * u) + (2 ^ u * (Fintype.card J * K) + 1) := by
      simp only [len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fin, mul_one]
    rw [l]; omega
  -- The circuit is small.
  · generalize 2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 2 = Z at a5 ⊢
    generalize (R + 2) * (R + 2) = T at a3 ⊢
    have : 2 ^ u * (Fintype.card J * (R * T + K * Z)) =
        2 ^ u * (Fintype.card J * R) * T + 2 ^ u * (Fintype.card J * K) * Z := by ring
    omega
  -- The hidden bits are found with probability at most 3/8, plus 1/4 for a wrong majority.
  · have real := pr_finds_hidden_bits_le Q e0 ι H (by omega) hA
    have bad := pr_some_majority_wrong_le (I := Fin (2 ^ u)) (J := J) hab K1 X2
    rw [← pr_unif_snd (Ξ := V u → F2), ← pr_unif_snd (Ξ := LabelVote u J K → Fin k → V u)] at bad
    refine le_trans (lc_mix _ (fun ω : LabelEncryptionCoins u k b J K × (Fin (2 ^ u) → F2 → J → F2) =>
      A (encryptLabels Q a e ω.1 fun i => ω.2 i (keyDifferences e ω.1.2.1 i), ω.2) = keyDifferences e ω.1.2.1)
      (fun w => ∃ q : Fin (2 ^ u) × J × F2, (majority fun t : Fin K => nz a (w.2.2 (q.1, q.2.1, t)) + q.2.2) ≠ q.2.2)
      (fun w good => ?_) real)
      (le_trans (add_le_add le_rfl bad) (by norm_num))
    -- If no majority is wrong, the circuit plants the labels that were encrypted, and so all labels are uniform.
    have pl : (law fun p : (Fin (2 ^ u) → J → F2) × (Fin (2 ^ u) → F2 → J → F2) =>
        plant₂ p.1 (keyDifferences e w.2.1) p.2) = unif _ :=
      (law_equiv (Equiv.prodComm _ _) _).trans (law_plant₂ (keyDifferences e w.2.1))
    rw [← pl, pr_law]
    refine congrArg _ (funext fun q => ?_)
    have act : (fun i => plant₂ q.1 (keyDifferences e w.2.1) q.2 i (keyDifferences e w.2.1 i)) = q.1 :=
      funext fun i => ite_eq_left rfl
    show (A (encryptLabels Q a e w q.1,
      plant₂ (decryptByMajority Q e (encryptLabels Q a e w q.1, keyDifferences e w.2.1)) (keyDifferences e w.2.1) q.2) =
      keyDifferences e w.2.1) =
      (A (encryptLabels Q a e w fun i => plant₂ q.1 (keyDifferences e w.2.1) q.2 i (keyDifferences e w.2.1 i),
        plant₂ q.1 (keyDifferences e w.2.1) q.2) = keyDifferences e w.2.1)
    rw [act, decryptByMajority_encryptLabels Q a e0 w good]⟩

end NoisyParity
