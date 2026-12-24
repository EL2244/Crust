import Shared.Complexity.Bits.Basic
import SparseSearchToDecision.Lpn.Tables
import SparseSearchToDecision.Lpn.Test

/-!
# Reading the key with a sensitive test (Step 1 of the proof of Theorem 6.1)

Let the acceptance probability of a test depend only on the bits in `V`, and let it drop when the bit `u` of `ξ` is
flipped. With the bits of `ξ` and of the key in `V` as advice, one can shift the key so that it agrees with `ξ` there.
Every other position `v` then gets a turn in the sensitive place `u`. The test runs once for each guess `c` of the bit
at `v`, and it is more likely to accept for the right guess. The same batches of lists serve for all positions.
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography Finset Function

variable {ι K : Type} {n k r d : ℕ} {δ : ℝ}

/-- The guess for which more batches were accepted. -/
def moreAccepted (accepted : Fin r → F2 → F2) : F2 :=
  if #{batch | accepted batch 0 = 1} < #{batch | accepted batch 1 = 1} then 1 else 0

/-- The lists for the guess that the bit at `v` is `c`. Within `V` their key is `ξ` if the guess is right, and `ξ` with
the bit `u` flipped if it is wrong. -/
def forGuess (u : Fin n) (ξ known : Str n) (v : Fin n) (c : F2) (W : ι → K → Sample n k) : ι → K → Sample n k :=
  fun i j => shift (ξ + update known u c) (exchange u v (W i j))

/-- Reading the bit at `v` with the test `T`. -/
def readBit (T : (ι → K → Sample n k) → Law F2) (u : Fin n) (ξ known : Str n) (v : Fin n)
    (batches : Fin r → ι → K → Sample n k) : Law F2 :=
  (Law.pi fun batch => Law.pi fun c => T (forGuess u ξ known v c (batches batch))).map moreAccepted

/-- Reading all the bits that the advice does not give. -/
def readKey (T : (ι → K → Sample n k) → Law F2) (u : Fin n) (ξ known : Table (Fin n) F2 d)
    (batches : Fin r → ι → K → Sample n k) : Law (Str n) :=
  (Law.pi fun v => readBit T u (ξ.get 0) (known.get 0) v batches).map fun read v =>
    if v ∈ known.domain then known.get 0 v else read v

/-- By Hoeffding's inequality, the guess that is more likely to be accepted wins. -/
theorem pr_moreAccepted_ne_le {ν : Law (F2 → F2)} {c : F2} (nonneg : 0 ≤ δ)
    (gap : δ ≤ (ν.pr fun accepted => accepted c = 1) - ν.pr fun accepted => accepted (c + 1) = 1) :
    ((ν.iid (Fin r)).pr fun accepted => moreAccepted accepted ≠ c) ≤ Real.exp (-(r * δ ^ 2 / 2)) := by
  let lead (accepted : F2 → F2) : ℝ := ind (accepted c = 1) - ind (accepted (c + 1) = 1)
  have bounded (accepted : F2 → F2) : -1 ≤ lead accepted ∧ lead accepted ≤ 1 :=
    abs_le.1 (abs_sub_le_of_nonneg_of_le (ind_nonneg _) (ind_le_one _) (ind_nonneg _) (ind_le_one _))
  have mean : δ ≤ ν.ex lead := gap.trans_eq (ν.ex_sub _ _).symm
  have no_lead (accepted : Fin r → F2 → F2) (loses : moreAccepted accepted ≠ c) : ∑ i, lead (accepted i) ≤ 0 := by
    have fewer : #{i | accepted i c = 1} ≤ #{i | accepted i (c + 1) = 1} := by
      obtain rfl | rfl := F2.eq_zero_or_one c
      · exact le_of_lt (not_not.1 fun h => loses (ite_eq_right h))
      · exact not_lt.1 fun h => loses (ite_eq_left h)
    simp only [lead, ind_eq_ite, sum_sub_distrib, sum_boole]
    exact sub_nonpos.2 (Nat.cast_le.2 fewer)
  calc _ ≤ (ν.iid (Fin r)).pr fun accepted => (∑ i, lead (accepted i)) / Fintype.card (Fin r) ≤ ν.ex lead - δ :=
        Law.pr_mono _ fun accepted loses =>
          (div_nonpos_of_nonpos_of_nonneg (no_lead accepted loses) (Nat.cast_nonneg _)).trans (sub_nonneg.2 mean)
    _ ≤ Real.exp (-(2 * Fintype.card (Fin r) * δ ^ 2 / (1 - -1) ^ 2)) :=
        ν.hoeffding_mean_lower (Fin r) lead bounded nonneg
    _ = Real.exp (-(r * δ ^ 2 / 2)) := by
        rw [Fintype.card_fin]
        exact congrArg Real.exp (by ring)

variable [Fintype ι] [Fintype K] [NeZero n] {model : Positions} {η : ℝ} {T : (ι → K → Sample n k) → Law F2}
  {V : Finset (Fin n)} {u v : Fin n} {x ξ known : Str n}

/-- The test sees `ξ`, with the error of the guess added at `u`. -/
theorem acceptance_forGuess (junta : DependsOn (acceptance model η T) V) (correct : ∀ w ∈ V, known w = x w)
    (outside : v ∉ V) (c : F2) : acceptance model η (fun W => T (forGuess u ξ known v c W)) x =
      acceptance model η T (ξ + Pi.single u (x v + c)) := by
  have transformed : acceptance model η (fun W => T (forGuess u ξ known v c W)) x =
      acceptance model η T (x ∘ Equiv.swap u v + (ξ + update known u c)) := by
    rw [acceptance_add, acceptance_comp_swap]
    rfl
  refine transformed.trans (junta fun w (mem : w ∈ V) => ?_)
  obtain rfl | other := eq_or_ne w u
  · simp [add_left_comm]
  · have unmoved : Equiv.swap u v w = w := Equiv.swap_apply_of_ne_of_ne other fun same => outside (same ▸ mem)
    simp [unmoved, other, correct w mem, add_left_comm (x w), CharTwo.add_self_eq_zero]

/-- Each bit is read correctly, except with a probability that is exponentially small in the number of batches. -/
theorem pr_readBit_ne_le (junta : DependsOn (acceptance model η T) V) (nonneg : 0 ≤ δ)
    (gap : δ ≤ acceptance model η T ξ - acceptance model η T (ξ + Pi.single u 1)) (correct : ∀ w ∈ V, known w = x w)
    (outside : v ∉ V) :
    (((lists (model.sample (noisyXor η) x) ι K).iid (Fin r)).bind (readBit T u ξ known v)).pr (· ≠ x v) ≤
      Real.exp (-(r * δ ^ 2 / 2)) := by
  let oneBatch := (lists (model.sample (noisyXor η) x) ι K).bind fun W => Law.pi fun c => T (forGuess u ξ known v c W)
  have accepts (c : F2) :
      (oneBatch.pr fun accepted => accepted c = 1) = acceptance model η T (ξ + Pi.single u (x v + c)) := by
    rw [← acceptance_forGuess junta correct outside, acceptance, Law.pr_bind, Law.pr_bind]
    exact Law.ex_congr _ fun W => Law.pr_pi_apply (fun c => T (forGuess u ξ known v c W)) c (· = 1)
  have wins := pr_moreAccepted_ne_le (r := r) (ν := oneBatch) (c := x v) nonneg <| by
    rwa [accepts, accepts, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, Pi.single_zero, add_zero]
  rw [Law.iid, Law.pi_bind] at wins
  exact wins

/-- **Step 1.** With the right advice, a sensitive test recovers the key. -/
theorem IsSensitive.exists_advice (h : IsSensitive d δ (acceptance model η T)) (nonneg : 0 ≤ δ) (r : ℕ) (x : Str n) :
    ∃ (u : Fin n) (ξ known : Table (Fin n) F2 d),
      (((lists (model.sample (noisyXor η) x) ι K).iid (Fin r)).bind (readKey T u ξ known)).pr (· ≠ x) ≤
        n * Real.exp (-(r * δ ^ 2 / 2)) := by
  obtain ⟨V, few, junta, u, ξ₀, gap⟩ := h
  obtain ⟨ξ, -, agrees⟩ := Table.exists_agree ξ₀ few 0
  obtain ⟨known, domain, correct⟩ := Table.exists_agree x few 0
  rw [← junta agrees,
    ← junta (x := ξ.get 0 + Pi.single u 1) (y := ξ₀ + Pi.single u 1) fun w mem => by simp [agrees w mem]] at gap
  have some_bit_wrong (batches : Fin r → ι → K → Sample n k) : (readKey T u ξ known batches).pr (· ≠ x) ≤
      ∑ v ∈ Vᶜ, (readBit T u (ξ.get 0) (known.get 0) v batches).pr (· ≠ x v) := by
    let reads v := readBit T u (ξ.get 0) (known.get 0) v batches
    rw [readKey, Law.pr_map, domain]
    calc _ ≤ (Law.pi reads).pr fun read => ∃ v ∈ Vᶜ, read v ≠ x v := Law.pr_mono _ fun read wrong => by
          obtain ⟨v, differs⟩ := ne_iff.1 wrong
          have outside : v ∉ V := fun mem => differs ((ite_eq_left mem).trans (correct v mem))
          exact ⟨v, mem_compl.2 outside, by rwa [ite_eq_right outside] at differs⟩
      _ ≤ ∑ v ∈ Vᶜ, (Law.pi reads).pr fun read => read v ≠ x v := Law.pr_exists_mem_le _ _ _
      _ = _ := sum_congr rfl fun v _ => Law.pr_pi_apply reads v (· ≠ x v)
  refine ⟨u, ξ, known, ?_⟩
  calc _ ≤ _ := (Law.pr_bind _ _ _).trans_le ((Law.ex_mono _ some_bit_wrong).trans_eq (Law.ex_sum _ _ _))
    _ ≤ ∑ _v ∈ Vᶜ, Real.exp (-(r * δ ^ 2 / 2)) :=
        sum_le_sum fun v outside => pr_readBit_ne_le junta nonneg gap correct (mem_compl.1 outside)
    _ ≤ ∑ _v : Fin n, Real.exp (-(r * δ ^ 2 / 2)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    _ = n * Real.exp (-(r * δ ^ 2 / 2)) := by simp

end SparseSearchToDecision.Lpn
