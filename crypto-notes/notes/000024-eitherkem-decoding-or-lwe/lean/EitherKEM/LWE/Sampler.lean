import EitherKEM.Background.RandomStrings
import EitherKEM.LWE.Domains
import OneInstance.Scheme.Sorting
/-!
# Sample, on uniform bytes

The companion paper (note 000059) describes Sample as a stable sort by numbers of 30 bits, followed by a choice of signs. The
specification sorts words of 32 bits, whose two low bits are the entries of the list. This is the same, since the
list is in increasing order.
-/
noncomputable section
namespace EitherKEM.LWE
open Function ShannonKEM.KEM
open ShannonKEM (Bits)

/-- Sorting the words is the same as a stable sort by their high parts. -/
theorem sort_words {N M : ℕ} (numbers : Fin N → Fin M) {entry : Fin N → ℕ} (increasing : Monotone entry)
    (small : ∀ p, entry p < 4) : (List.ofFn fun p => (numbers p).val * 4 + entry p).mergeSort =
      .ofFn ((fun p => (numbers p).val * 4 + entry p) ∘ Tuple.sort numbers) := by
  obtain ⟨sorted, stable⟩ := (Tuple.eq_sort_iff (f := numbers)).1 rfl
  refine ((List.mergeSort_perm _ _).trans (Equiv.Perm.ofFn_comp_perm _ _).symm).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_mergeSort' _ _) (List.pairwise_ofFn.2 fun i j before => ?_)
  have high := sorted before.le
  have low (tie) := increasing (stable i j before (Fin.ext tie)).le
  have := small (Tuple.sort numbers i)
  simp only [comp_apply] at high ⊢
  omega

/-- The specified algorithm, in the words of the companion paper. -/
theorem shuffled_eq {N M : ℕ} (list : List ℕ) (length : list.length = N) (increasing : list.Pairwise (· ≤ ·))
    (small : ∀ a ∈ list, a < 4) (r : Fin N → ℕ) (numbers : Fin N → Fin M) (high : ∀ p, r p / 4 = numbers p) (p) :
    shuffled list r p =
      (-1) ^ r p * (((((List.ofFn numbers).zip list).mergeSort fun a b => a.1 ≤ b.1).map Prod.snd).getD p 0 : ℕ) := by
  obtain ⟨entry, rfl⟩ : ∃ entry : Fin N → ℕ, .ofFn entry = list := length ▸ ⟨_, List.ofFn_get list⟩
  rw [List.forall_mem_ofFn_iff] at small
  have get (f : Fin N → ℕ) (p : Fin N) : (List.ofFn f).getD p 0 = f p := by simp
  simp only [shuffled, high, get, OneInstance.mergeSort_zip, comp_apply, Nat.mul_add_mod_of_lt (small _),
    sort_words numbers (List.sortedLE_ofFn_iff.1 increasing.sortedLE) small]

variable (L : Level)

/-- A word consists of a number of 30 bits, a sign, and a bit that is not used. -/
def fields (r : Fin (L.n + L.n) → Fin (2 ^ 32)) :
    ((Fin (L.n + L.n) → Fin (2 ^ 30)) × (Fin L.n ⊕ Fin L.n → Bool)) × (Fin (L.n + L.n) → Bool) :=
  ((fun p => ⟨(r p).val / 4, by omega⟩, fun p => (r (finSumFinEquiv p)).val % 2 = 1), fun p => (r p).val / 2 % 2 = 1)

theorem fields_bijective : Bijective (fields L) := by
  refine ⟨fun r r' same => funext fun p => ?_, fun ((numbers, signs), unused) => ?_⟩
  · have high := congrArg (·.1.1 p |>.val) same
    have sign := congrArg (·.1.2 (finSumFinEquiv.symm p)) same
    have middle := congrArg (·.2 p) same
    simp only [fields, Equiv.apply_symm_apply, decide_eq_decide] at high sign middle
    omega
  have word (high : Fin (2 ^ 30)) (sign middle : Bool) : ∃ word : Fin (2 ^ 32),
      word.val / 4 = high ∧ decide (word.val % 2 = 1) = sign ∧ decide (word.val / 2 % 2 = 1) = middle := by
    refine ⟨⟨4 * high + 2 * middle.toNat + sign.toNat, ?_⟩, ?_⟩ <;> cases sign <;> cases middle <;> simp <;> omega
  choose word parts using word
  refine ⟨fun p => word (numbers p) (signs (finSumFinEquiv.symm p)) (unused p), ?_⟩
  simp only [fields, parts, Equiv.symm_apply_apply]

variable [L.Listed]

theorem list_facts : L.lwe.L.length = L.n + L.n ∧ L.lwe.L.Pairwise (· ≤ ·) ∧ ∀ a ∈ L.lwe.L, a < 4 := by
  have counts : ((List.finRange (L.lwe.η + 1)).map L.lwe.t).sum = L.n + L.n ∧ L.lwe.η ≤ 3 := by
    rcases L.cases with rfl | rfl | rfl <;> decide +kernel
  unfold OneInstance.Parameters.L
  refine ⟨by simpa [List.length_flatMap] using counts.1, List.pairwise_flatMap.2 ⟨by simp, ?_⟩, fun a mem => ?_⟩
  · exact (List.pairwise_le_finRange _).imp fun le _ ha _ hb => by
      rwa [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
  · obtain ⟨b, -, mem⟩ := List.mem_flatMap.1 mem
    have := List.eq_of_mem_replicate mem
    omega

/-- The output of the companion paper's Sample, for given numbers and signs. -/
def output {M : ℕ} (numbers : Fin (L.n + L.n) → Fin M) (signs : Fin L.n ⊕ Fin L.n → Bool) : L.SecretVector :=
  OneInstance.shuffle (1, signs)
    (L.lwe.pairOfList ((((List.ofFn numbers).zip L.lwe.L).mergeSort fun a b => a.1 ≤ b.1).map Prod.snd))

theorem law_shuffled :
    law (fun (r : _ → Fin (2 ^ 32)) p => (shuffled L.lwe.L (fun i => r i) (finSumFinEquiv p) : OneInstance.Zq)) =
      L.lwe.sample := by
  obtain ⟨length, increasing, small⟩ := list_facts L
  refine (law_congr fun r => funext fun p => ?_).trans <|
    (law_comp (law_fst_of_bijective (fields_bijective L)) fun c => output L c.1 c.2).trans (law_prod _)
  rw [shuffled_eq _ length increasing small (fun i => r i) (fields L r).1.1 fun _ => rfl, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (r (finSumFinEquiv p)) with parity | parity <;>
    simp [output, OneInstance.shuffle, OneInstance.Parameters.pairOfList, fields, parity]

/-- **Sample has the distribution that the companion paper analyzes.** -/
theorem law_sample : law L.sample = L.lwe.sample :=
  (law_numbers fun r p => (shuffled L.lwe.L r (finSumFinEquiv p) : OneInstance.Zq)).trans (law_shuffled L)

theorem law_samples (ℓ : ℕ) : law (fun (r : Fin ℓ → L.SampleCoins) i => L.sample (r i)) = L.lwe.sample.iid (Fin ℓ) := by
  rw [law_pi_eq_pi fun _ => L.sample, law_sample]

theorem law_vectorsOf (ℓ : ℕ) : law (L.vectorsOf (ℓ := ℓ)) = L.lwe.sample.iid (Fin ℓ) :=
  (law_equiv (Ω' := Bits (L.SamplePosition ℓ))
    ⟨fun r i p b => r (i, p, b), fun r p => r p.1 p.2.1 p.2.2, fun _ => rfl, fun _ => rfl⟩ _).trans (law_samples L ℓ)

end EitherKEM.LWE
