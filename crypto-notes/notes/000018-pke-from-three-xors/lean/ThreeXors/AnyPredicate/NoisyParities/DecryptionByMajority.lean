import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.ThreeObjects.HintProblem.LabelsFromNeighboringPositions

/-! # Encrypting labels with noisy samples

With noise, the selected label can no longer be the output of the predicate itself. Instead each of its bits is
encrypted K times, by adding it to noisy samples (`encryptLabels`). The hidden bits are the differences of neighboring
key bits, so a circuit that has them can rebuild the key and decrypt by majority (`decryptByMajority`).

A reduction that knows both labels, but not the key, can still encrypt the selected one. Where the two labels differ, it
takes a sample from the next position (`sampleForVote`).

This belongs to step 7 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke

/-- Removing the noiseless output q + x from an encrypted bit leaves the noise n plus the bit c. -/
theorem unmask_noisy_sample : ∀ q n x c : F2, q + n + x + c + (q + x) = n + c := by decide

/-- If the two label bits agree, then the hidden bit z does not affect the selected one. -/
theorem selected_of_equal_label_bits : ∀ y0 y1 z : F2, y0 + y1 = 0 → y0 + (y0 + y1) * z = y0 := by decide

/-- If the two label bits differ, then moving from the key bit x to its neighbor x' adds the hidden bit x + x', and so
turns the first label bit into the selected one. -/
theorem selected_of_different_label_bits (p : F2) :
    ∀ y0 y1 x x' : F2, ¬y0 + y1 = 0 → p + x' + y0 = p + x + (y0 + (y0 + y1) * (x + x')) := by
  rcases F2.eq_zero_or_one p with rfl | rfl <;> decide

open KeySearch SampleTests Finset Classical Pke.Keys
open AnyPredicate (nextPosition nextPosition_injective affine_in_one_bit)

/-- Let the event E be as likely as F for every x that is not bad, and let F have probability at most a for each value
of its other coins. Then E has probability at most a plus that of a bad x. -/
theorem lc_mix {X C U D : Type} [Finite X] [Nonempty X] [Finite C] [Nonempty C] [Finite U] [Nonempty U] [Finite D]
    [Nonempty D] (E : (X × C) × U → Prop) (F : X × D → Prop) (bad : X → Prop) {a : ℝ}
    (h : ∀ x, ¬bad x → ((unif (C × U)).pr fun q => E ((x, q.1), q.2)) = (unif D).pr fun c => F (x, c))
    (hF : ∀ c, ((unif X).pr fun x => F (x, c)) ≤ a) : (unif ((X × C) × U)).pr E ≤ a + (unif X).pr bad := by
  have top : (unif (X × D)).pr F ≤ a := by rw [pr_pair_eq_ex_snd]; exact Law.ex_le_const _ hF
  rw [pr_unif_prod] at top
  rw [pr_unif_prod, ex_unif_pair]
  have le : ((unif X).ex fun x => (unif C).ex fun c => (unif U).pr fun ω => E ((x, c), ω)) ≤
      (unif X).ex fun x => ((unif D).pr fun c => F (x, c)) + if bad x then 1 else 0 := Law.ex_mono _ fun x => by
    have e := pr_unif_prod fun q : C × U => E ((x, q.1), q.2)
    refine e.symm.le.trans ?_
    by_cases b : bad x
    · rw [ite_eq_left b]
      have := Law.pr_nonneg (unif D) fun c => F (x, c)
      have := Law.pr_le_one (unif (C × U)) fun q => E ((x, q.1), q.2)
      linarith
    · rw [ite_eq_right b, add_zero]; exact (h x b).le
  rw [Law.ex_add, ← Law.pr_eq] at le
  exact le.trans (by linarith)

/-- One vote is right with probability at least 1/2 + 1/(2(b + 1)). -/
theorem pr_noisy_vote_correct_ge {a b : ℕ} (h : 2 * a ≤ b) (c : F2) :
    1 / 2 + 1 / (2 * ((b : ℝ) + 1)) ≤ (unif (Fin (b + 1))).pr fun ω => nz a ω + c = c := by
  have lt : ((unif (Fin (b + 1))).pr fun ω => ω.1 < a) = a / ((b : ℝ) + 1) := by
    have cd : #{i : Fin (b + 1) | i.1 < a} = a := Fin.card_filter_val_lt.trans (by omega)
    rw [pr_unif, cd, Fintype.card_fin]; push_cast; rfl
  have mono : ((unif (Fin (b + 1))).pr fun ω => ¬ω.1 < a) ≤ (unif (Fin (b + 1))).pr fun ω => nz a ω + c = c :=
    Law.pr_mono _ fun ω w => by
      show (if ω.1 < a then 1 else 0) + c = c
      rw [ite_eq_right w, zero_add]
  rw [Law.pr_not, lt] at mono
  refine le_trans ?_ mono
  have hb : (2 : ℝ) * a ≤ b := by exact_mod_cast h
  have p : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have e1 : (a : ℝ) / ((b : ℝ) + 1) ≤ ((b : ℝ) / 2) / ((b : ℝ) + 1) := div_le_div_of_nonneg_right (by linarith) p.le
  have e2 : ((b : ℝ) / 2) / ((b : ℝ) + 1) + 1 / (2 * ((b : ℝ) + 1)) = 1 / 2 := by field_simp
  linarith

/-- With 4(b + 1)²(τ + 2) votes each, some one of up to 2^τ majorities is wrong with probability at most 1/4. -/
theorem pr_some_majority_wrong_le {I J : Type} [Fintype I] [Fintype J] {a b K τ : ℕ} (h : 2 * a ≤ b)
    (hK : 4 * (b + 1) ^ 2 * (τ + 2) ≤ K) (hn : Fintype.card I * (Fintype.card J * 2) ≤ 2 ^ τ) :
    ((unif (I × J × Fin K → Fin (b + 1))).pr fun co => ∃ q : I × J × F2,
       (majority fun t : Fin K => nz a (co (q.1, q.2.1, t)) + q.2.2) ≠ q.2.2) ≤ 1 / 4 := by
  have p : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  -- One majority is wrong with probability at most 2^-(τ + 2), since its votes have independent coins.
  have each (q : I × J × F2) : ((unif (I × J × Fin K → Fin (b + 1))).pr fun co =>
      (majority fun t : Fin K => nz a (co (q.1, q.2.1, t)) + q.2.2) ≠ q.2.2) ≤ (1 / 2) ^ (τ + 2) := by
    have inj : Function.Injective fun t : Fin K => ((q.1, q.2.1, t) : I × J × Fin K) :=
      fun _ _ h => congrArg (fun r => r.2.2) h
    have bad : ((unif (Fin K → Fin (b + 1))).pr fun co => (majority fun t : Fin K => nz a (co t) + q.2.2) ≠ q.2.2) ≤
        (1 / 2) ^ (τ + 2) := by
      have m := pr_majority_ne_le (ι := Fin K) (Ω := fun _ => Fin (b + 1)) (X := fun _ ω => nz a ω + q.2.2) (c := q.2.2)
        (η := 1 / (2 * ((b : ℝ) + 1))) (by positivity) fun _ => pr_noisy_vote_correct_ge h q.2.2
      rw [Fintype.card_fin] at m
      have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have l1 : 1 / (2 * ((b : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      refine m.trans (Prediction.miss_pow_le_half_pow (pow_le_one₀ (by positivity) l1) ?_)
      have c : (4 : ℝ) * ((b : ℝ) + 1) ^ 2 * ((τ + 2 : ℕ) : ℝ) ≤ K := by exact_mod_cast hK
      calc ((τ + 2 : ℕ) : ℝ) = 4 * ((b : ℝ) + 1) ^ 2 * ((τ + 2 : ℕ) : ℝ) * (1 / (2 * ((b : ℝ) + 1))) ^ 2 := by
             field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)
    rw [← so_restrict (Ω := Fin (b + 1)) inj, pr_law] at bad
    exact bad
  -- Take a union bound over the majorities and the two values of the bit.
  have un := Law.pr_exists_le_card_mul_const _ each
  have cd : Fintype.card (I × J × F2) = Fintype.card I * (Fintype.card J * 2) := by
    simp only [Fintype.card_prod, ZMod.card]
  rw [cd] at un
  refine un.trans ?_
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : Fintype.card I * (Fintype.card J * 2) * 4 ≤ 1 * 2 ^ (τ + 2) := by rw [pow_add]; omega
  exact_mod_cast this

variable {u k K G b : ℕ} {J : Type}

/-- The index of a vote: a hidden bit, a position in its label, and one of K repetitions. -/
abbrev LabelVote (u : ℕ) (J : Type) (K : ℕ) : Type := Fin (2 ^ u) × J × Fin K

/-- The randomness of the encryption: a hyperedge for each vote, the key, and a noise coin for each vote. -/
abbrev LabelEncryptionCoins (u k b : ℕ) (J : Type) (K : ℕ) : Type :=
  (LabelVote u J K → Fin k → V u) × (V u → F2) × (LabelVote u J K → Fin (b + 1))

/-- The public parameter of the hint problem: a hyperedge and an encrypted bit for each vote, and the first key bit. -/
abbrev LabelCiphertext (u k : ℕ) (J : Type) (K : ℕ) : Type :=
  (LabelVote u J K → Fin k → V u) × (LabelVote u J K → F2) × F2

/-- The encryption of the labels `act`. Each vote for label i is masked by a noisy sample of Q plus key bit i, where e
numbers the positions. -/
def encryptLabels (Q : V k → F2) (a : ℕ) (e : Fin (2 ^ u) ≃ V u) (w : LabelEncryptionCoins u k b J K)
    (act : Fin (2 ^ u) → J → F2) : LabelCiphertext u k J K :=
  (w.1, fun r => lab Q a w.1 w.2.1 w.2.2 r + w.2.1 (e r.1) + act r.1 r.2.1, w.2.1 0)

/-- Decryption for one who has the key: remove the noiseless output from each vote, and take the majority. -/
def decryptLabelsWithKey (Q : V k → F2) (e : Fin (2 ^ u) ≃ V u) (y : (LabelCiphertext u k J K × V (2 ^ u)) × Key u) :
    Fin (2 ^ u) → J → F2 :=
  fun i j => majority fun t : Fin K => y.1.1.2.1 (i, j, t) + (Q (fun l => y.2 (y.1.1.1 (i, j, t) l)) + y.2 (e i))

/-- The circuit of the hint problem. It rebuilds the key from its first bit and the hidden bits, and decrypts the
selected labels. -/
def decryptByMajority (Q : V k → F2) (e : Fin (2 ^ u) ≃ V u) (y : LabelCiphertext u k J K × V (2 ^ u)) :
    Fin (2 ^ u) → J → F2 :=
  decryptLabelsWithKey Q e (y, keyFromDifferences e y.1.2.2 y.2)

/-- If the noise spoils no majority, then any labels are decrypted correctly. -/
theorem decryptByMajority_encryptLabels (Q : V k → F2) (a : ℕ) {e : Fin (2 ^ u) ≃ V u}
    (e0 : e ⟨0, Nat.two_pow_pos u⟩ = 0) (w : LabelEncryptionCoins u k b J K)
    (good : ¬∃ q : Fin (2 ^ u) × J × F2, (majority fun t : Fin K => nz a (w.2.2 (q.1, q.2.1, t)) + q.2.2) ≠ q.2.2)
    (act : Fin (2 ^ u) → J → F2) :
    decryptByMajority Q e (encryptLabels Q a e w act, keyDifferences e w.2.1) = act := by
  refine (congrArg (fun x : Key u => decryptLabelsWithKey Q e ((encryptLabels Q a e w act, keyDifferences e w.2.1), x))
    (differences_determine_key e0 w.2.1)).trans (funext fun i => funext fun j => ?_)
  have g : (majority fun t : Fin K => nz a (w.2.2 (i, j, t)) + act i j) = act i j :=
    by_contra fun n => good ⟨(i, j, act i j), n⟩
  exact Eq.trans (congrArg majority (funext fun t => unmask_noisy_sample _ _ _ _)) g

/-- The sorted sample that the reduction uses for a vote, given both labels Y. Its position is that of the hidden bit if
the two label bits agree, and the next one if they differ. The map ι keeps the two cases in separate samples. -/
def sampleForVote (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × Fin K ↪ Fin G) (Y : Fin (2 ^ u) → F2 → J → F2)
    (r : LabelVote u J K) : V u × Fin G :=
  (e (if Y r.1 0 r.2.1 + Y r.1 1 r.2.1 = 0 then r.1 else nextPosition r.1), ι (Y r.1 0 r.2.1 + Y r.1 1 r.2.1, r.2))

/-- No sample is used twice. -/
theorem sampleForVote_injective (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × Fin K ↪ Fin G) (Y : Fin (2 ^ u) → F2 → J → F2) :
    Function.Injective (sampleForVote e ι Y) := fun r r' h => by
  have a := ι.injective (congrArg Prod.snd h)
  have b := e.injective (congrArg Prod.fst h)
  have a1 : Y r.1 0 r.2.1 + Y r.1 1 r.2.1 = Y r'.1 0 r'.2.1 + Y r'.1 1 r'.2.1 := congrArg Prod.fst a
  have a2 : r.2 = r'.2 := (Prod.mk.inj a).2
  refine Prod.ext ?_ a2
  by_cases z : Y r.1 0 r.2.1 + Y r.1 1 r.2.1 = 0
  · rwa [ite_eq_left z, ite_eq_left (a1.symm.trans z)] at b
  · rw [ite_eq_right z, ite_eq_right fun y => z (a1.trans y)] at b
    exact nextPosition_injective b

/-- Adding the bit of the label for 0 to the chosen sample encrypts the bit of the selected label. -/
theorem sampleForVote_encrypts_selected (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × Fin K ↪ Fin G)
    (Y : Fin (2 ^ u) → F2 → J → F2) (x : Key u) (r : LabelVote u J K) (p : F2) :
    p + x (sampleForVote e ι Y r).1 + Y r.1 0 r.2.1 = p + x (e r.1) + Y r.1 (keyDifferences e x r.1) r.2.1 := by
  have q : Y r.1 (keyDifferences e x r.1) r.2.1 =
      Y r.1 0 r.2.1 + (Y r.1 0 r.2.1 + Y r.1 1 r.2.1) * (x (e r.1) + x (e (nextPosition r.1))) :=
    affine_in_one_bit (fun c => Y r.1 c r.2.1) _
  rw [q]
  show p + x (e (if Y r.1 0 r.2.1 + Y r.1 1 r.2.1 = 0 then r.1 else nextPosition r.1)) + _ = _
  by_cases z : Y r.1 0 r.2.1 + Y r.1 1 r.2.1 = 0
  · rw [ite_eq_left z, selected_of_equal_label_bits _ _ _ z]
  · rw [ite_eq_right z]
    exact selected_of_different_label_bits _ _ _ _ _ z

end NoisyParity
