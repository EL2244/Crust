import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.HintProblem.HardnessWithStretchedLabels
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # The hint problem is hard

The proof of Theorem 16.1, which chooses the numbers and puts the steps together. A one-way predicate gives a
generalized hint problem with short labels and one very hard bit (`hard_bit_of_one_way`). A pseudorandom predicate gives
a generator, which lengthens the labels to those of the hint problem.

Five of the steps enter as hypotheses, and `ThreeObjects.lean` supplies their proofs: sorting the outputs by one
position (Corollary 15.11), making labels (Lemma 16.3), making one hard bit (Lemma 16.4), the generator (Lemma 15.6) and
dropping outputs (Lemma 15.4(b)). -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke Pke.Keys
open Pke.LookupMatrices (long_generator_of_doubling hint_hard_of_short_labels)

/-! ## One hard bit from one-wayness -/

/-- The function has enough outputs for labels of 2m bits. With B = 3u, each position needs S = 4 · 2m · 4^k B outputs,
and sorting finds them among S 2^u B. -/
theorem enough_outputs_for_labels {k m u l : ℕ} (hk : 2 * k + 2 ≤ l) (hm : m ≤ 2 ^ (l + 1)) (hu : 3 * u ≤ 2 ^ (l + 1)) :
    4 * (m + m) * (4 ^ k * (3 * u)) * (2 ^ u * (3 * u)) ≤ 2 ^ (u + 4 * (l + 1)) :=
  calc _ = 2 ^ u * (2 ^ (2 * k + 3) * m * (3 * u) ^ 2) := by rw [pow_add, pow_mul]; ring
    _ ≤ 2 ^ u * (2 ^ (l + 1) * 2 ^ (l + 1) * (2 ^ (l + 1)) ^ 2) := by gcongr _ * (2 ^ ?_ * ?_ * ?_ ^ 2) <;> omega
    _ = 2 ^ (u + 4 * (l + 1)) := by ring

/-- A one-way predicate gives a hard planted distribution with labels of 2m bits. The constants c₀ and c₁ are those of
sorting and of making the labels, which are both used with τ = 2u. -/
theorem planted_distribution_of_one_way (sorting : SortingByOnePosition) (neighbors : NeighborsGiveLabels) :
    ∃ c₀ c₁, ∀ {k u l m : ℕ} (P : V k → F2) (s : ℕ),
      2 * k + 2 ≤ l → 4 * (l + 1) ≤ u → 3 * u ≤ 2 ^ (l + 1) → m ≤ 2 ^ (l + 1) →
      Inv P u (2 ^ (u + 4 * (l + 1))) (2 * s + 2 ^ (c₁ * (2 * u) + c₁) + 2 ^ (c₀ * (2 * u) + c₀)) →
      Lock (2 ^ u) (Fin m ⊕ Fin m) (2 ^ (c₁ * (2 * u) + c₁)) s := by
  obtain ⟨c₀, sorting⟩ := sorting
  obtain ⟨c₁, neighbors⟩ := neighbors
  refine ⟨c₀, c₁, fun {k u l m} P s hk hl hu hm oneWay => ?_⟩
  have enough := enough_outputs_for_labels hk hm hu
  set S := 4 * (m + m) * (4 ^ k * (3 * u)) with hS
  have pos : 0 < 3 * u := by omega
  have outputs_le : 2 ^ (u + 4 * (l + 1)) ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right two_pos (by omega)
  have sorted_le : 2 ^ u * S ≤ 2 ^ (2 * u) := calc
    2 ^ u * S ≤ 2 ^ u * S * (3 * u) := Nat.le_mul_of_pos_right _ pos
    _ = S * (2 ^ u * (3 * u)) := by ring
    _ ≤ 2 ^ (2 * u) := enough.trans outputs_le
  -- Both steps take a union bound over at most 2^u S events of probability 2^-B.
  have rare : 32 * (2 ^ u * S) ≤ 2 ^ (3 * u) :=
    (mul_le_pow_add (k := 5) le_rfl sorted_le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have label_le : m + m ≤ S := (Nat.le_mul_of_pos_left _ four_pos).trans (Nat.le_mul_of_pos_right _ (by positivity))
  -- Sort the outputs by a position that the predicate depends on.
  obtain ⟨k', hk', Q, w, depends, hidden⟩ :=
    sorting u k S (3 * u) _ _ (2 * u) P (by omega) (by omega) outputs_le enough (by omega) oneWay
  -- Make the labels from the sorted outputs.
  refine neighbors (Fin m ⊕ Fin m) u k' (4 ^ k * (3 * u)) (3 * u) S s (2 * u) Q w depends (by omega) (by omega)
    (by omega) sorted_le (by simp [hS]) (by gcongr) ?_
    fun L _ C short hC => hidden L C (short.trans (Nat.pow_le_pow_right two_pos (by omega))) hC
  grw [Fintype.card_sum, Fintype.card_fin, label_le, rare]

/-- The part of Theorem 16.1 that uses one-wayness. If P is one-way on keys of 2^u bits, where u = 4d(l + 1), then some
generalized hint problem of size 2^(cu), with labels of m ≤ 2^(l + 1) bits, is not solved in size 2^E with advantage
2^-E. Sort the outputs by one position, make labels of 2m bits from them, and spend half of each label on the sum of
hidden bits. -/
theorem hard_bit_of_one_way (sorting : SortingByOnePosition) (neighbors : NeighborsGiveLabels)
    (summing : LabelsGiveHardBit) (k : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ c l₀, 0 < c ∧ ∀ (P : V k → F2) {l m E j u : ℕ}, u = 4 * d * (l + 1) →
      l₀ ≤ l → m ≤ 2 ^ (l + 1) → E + 2 * u + 5 ≤ 2 ^ l → 7 * E + c * u ≤ j →
      Inv P u (2 ^ (u + u / d)) (2 ^ j) → Hard m (2 ^ (c * u)) E := by
  obtain ⟨c₀, c₁, planting⟩ := planted_distribution_of_one_way sorting neighbors
  obtain ⟨c₂, summing⟩ := summing
  obtain ⟨c, hc⟩ : ∃ c, c = c₂ * (3 * c₁ + 2) + c₂ + 3 * c₁ + 3 * c₀ + 3 := ⟨_, rfl⟩
  refine ⟨c, 2 * k + 20, by omega, fun P l m E j u hu hl hm hE hj oneWay => ?_⟩
  have stretch : u / d = 4 * (l + 1) := by rw [hu, mul_right_comm, Nat.mul_div_cancel _ hd]
  have l_le : 4 * (l + 1) ≤ u := stretch ▸ Nat.div_le_self u d
  rw [stretch] at oneWay
  -- The planted distribution will have size at most 2^τ and be hard against size 2^K.
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = c₁ * (2 * u) + c₁ * u + 2 * u := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 7 * E + c₂ * τ + c₂ := ⟨_, rfl⟩
  -- The exponent cu pays for all three steps.
  have budget : c * u = (c₀ * (2 * u) + c₀ * u) + τ + (c₂ * τ + c₂ * u) + u := by rw [hc, hτ]; ring
  have constants : c₀ ≤ c₀ * u ∧ c₁ ≤ c₁ * u ∧ c₂ ≤ c₂ * u := by
    refine ⟨?_, ?_, ?_⟩ <;> exact Nat.le_mul_of_pos_right _ (by omega)
  have inverter_le : 2 * 2 ^ K + 2 ^ (c₁ * (2 * u) + c₁) + 2 ^ (c₀ * (2 * u) + c₀) ≤ 2 ^ j := calc
    _ ≤ 2 * 2 ^ (j - 2) + 2 ^ (j - 2) + 2 ^ (j - 2) := by gcongr <;> omega
    _ = 2 ^ (j - 2 + 2) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
  have planted := planting P (2 ^ K) (by omega) l_le (by omega) hm fun A hA => oneWay A (hA.mono inverter_le)
  have small {a : ℕ} (h : a ≤ τ) : 2 ^ a ≤ 2 ^ τ := Nat.pow_le_pow_right two_pos h
  obtain ⟨r, v, f, i₀, hr, hv, hf, hard⟩ := summing _ m _ τ E K (small (by omega)) (hm.trans (small (by omega)))
    (le_trans (by omega) (small (a := l) (by omega))) (small (by omega)) hK.ge planted
  have size_le : 2 ^ (c₂ * τ + c₂) ≤ 2 ^ (c * u) := Nat.pow_le_pow_right two_pos (by omega)
  exact ⟨r, v, f, i₀, hr.trans size_le, hv.trans size_le, hf.mono size_le, hard⟩

/-! ## Long labels from pseudorandomness

The hint problem will have 2^y hidden bits, and its solver has size 2^κ. -/

/-- The part of Theorem 16.1 that uses pseudorandomness. If P stretches keys of 2^w bits by the factor 2^z, then the sum
of ν copies doubles a seed of ν keys, with a small advantage. Iterating it gives 2^y bits. -/
theorem label_generator_of_pseudorandom (doubling : OutputsGiveStrongGenerator) (fewer : PseudorandomOutputsMonotone)
    {k w z y κ ν : ℕ} {P : V k → F2} (hk : k < w + z) (hy : 5 * (w + z) + 5 ≤ y)
    (copies : κ + 2 * y + 2 + (w + z) + 3 ≤ ν) (outputs : 2 * (ν * 2 ^ w) ≤ 2 ^ (w + z))
    (pseudorandom : PseudorandomOutputs P w (2 ^ (w + z)) (2 ^ (32 * (κ + y))) (1 / 4)) :
    LongLabels.Gen (ν * 2 ^ w) (2 ^ y) (2 ^ y * 2 ^ (5 * (w + z) + 5)) (2 ^ (κ + 5 * y + 3))
      ((2 ^ y : ℕ) * (1 / 2 ^ (κ + 2 * y + 2))) := by
  have doubles := doubling w k ν (w + z) _ _ (κ + 5 * y + 4) P (by omega) hk outputs copies (by omega)
    (fewer _ _ _ _ _ _ _ _ P outputs le_rfl le_rfl pseudorandom)
  exact long_generator_of_doubling (Nat.mul_pos (by omega) w.two_pow_pos) doubles
    (add_le_pow_succ le_rfl le_rfl (pow_add ..).ge (by omega))

/-- The conclusion of Theorem 16.1: Lemma 16.5(b) for a hard problem of size 2^a and a generator of size 2^(y + b). -/
theorem hint_hard_of_bit_and_generator {l a b y κ : ℕ} (hy : 2 ≤ y) (hab : a + b ≤ y)
    (hardBit : Hard l (2 ^ a) (κ + 3 * y + 2))
    (generator : LongLabels.Gen l (2 ^ y) (2 ^ y * 2 ^ b) (2 ^ (κ + 5 * y + 3))
      ((2 ^ y : ℕ) * (1 / 2 ^ (κ + 2 * y + 2)))) :
    ¬Notions.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ) := by
  obtain ⟨r, v, f, i₀, hr, hv, hf, hard⟩ := hardBit
  have bits_le : v ≤ 2 ^ y := hv.trans (Nat.pow_le_pow_right two_pos (by omega))
  -- The map f, the generator, and one generator for every hidden bit each have size at most 2^(2y).
  have map_le : 2 ^ a ≤ 2 ^ (2 * y) := Nat.pow_le_pow_right two_pos (by omega)
  have one_le : 2 ^ y * 2 ^ b ≤ 2 ^ (2 * y) := (pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
  have all_le : v * (2 ^ y * 2 ^ b) ≤ 2 ^ (2 * y) :=
    (mul_le_pow_add hv (pow_add ..).ge).trans (Nat.pow_le_pow_right two_pos (by omega))
  have solver_le : 2 ^ κ + v * (2 ^ y * 2 ^ b) ≤ 2 ^ (κ + 3 * y + 1) :=
    add_le_pow_succ le_rfl (Nat.pow_le_pow_right two_pos (by omega)) all_le (by omega)
  refine hint_hard_of_short_labels hf generator bits_le ?description ?distinguisher solver_le ?reduction ?advantage hard
  case description =>
    calc _ ≤ 2 ^ 2 * 2 ^ (2 * y) := by omega
      _ ≤ 2 ^ y * 2 ^ (2 * y) := by gcongr
      _ = (2 ^ y) ^ 3 := by ring
  case distinguisher =>
    have pos := Nat.two_pow_pos (κ + 3 * y + 1)
    calc _ ≤ 2 ^ (κ + 3 * y + 1) * 2 ^ (2 * y) + 3 * 2 ^ (κ + 3 * y + 1) * 2 ^ (2 * y) :=
          add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul (by omega) one_le)
      _ = 2 ^ (κ + 5 * y + 3) := by ring
  case reduction =>
    have pos := Nat.two_pow_pos κ
    rw [mul_left_comm, pow_succ]
    omega
  case advantage =>
    calc _ ≤ (1 / 2 ^ (κ + 1) : ℝ) + (2 ^ y * 2 : ℕ) * ((2 ^ y : ℕ) * (1 / 2 ^ (κ + 2 * y + 2))) := by
          gcongr 1 / 2 ^ ?_ + Nat.cast (?_ * 2) * _
          exacts [one_le_two, by omega]
      _ = 1 / (2 ^ κ : ℕ) := by
          push_cast
          field_simp
          ring

/-! ## The theorem -/

/-- A form of **Theorem 16.1.** The predicate P' gives a generator that doubles the length of its seed, and iterating it
gives 2^y bits. The predicate P gives a hard generalized hint problem whose labels are as long as that seed. Lemma
16.5(b) joins the two. -/
theorem hint_problem_hard_at_fixed_sizes (sorting : SortingByOnePosition) (neighbors : NeighborsGiveLabels)
    (summing : LabelsGiveHardBit) (doubling : OutputsGiveStrongGenerator) (fewer : PseudorandomOutputsMonotone) :
    HintHardAtFixedSizes := by
  intro k k' d d' hd hd'
  obtain ⟨c, l₀, hc, hardBit⟩ := hard_bit_of_one_way sorting neighbors summing k hd
  refine ⟨c * (4 * d * (d' + 2)) + 5 * (d' + 1) + 6, l₀ + k' + 46, by omega, fun P P' z y κ hz hy hκ secure => ?_⟩
  -- P' is used on keys of 2^w bits, which it stretches by the factor 2^z. P is used on keys of 2^u bits.
  obtain ⟨w, hw⟩ : ∃ w, w = d' * z := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 4 * d * (w + z + 1) := ⟨_, rfl⟩
  have pseudorandom := (secure w (hw ▸ Nat.le_mul_of_pos_left z hd')).2
  rw [show w / d' = z by rw [hw, Nat.mul_div_cancel_left z hd']] at pseudorandom
  have oneWay := (secure u (hu ▸ le_trans (by omega) (Nat.le_mul_of_pos_left (w + z + 1) (by omega)))).1
  -- Both keys are much shorter than the string of 2^y hidden bits.
  have u_le : u ≤ c * u := Nat.le_mul_of_pos_left u hc
  have room : c * u + (5 * (w + z) + 5) ≤ y := calc
    _ ≤ c * (4 * d * (w + z + z)) + (5 * (w + z) + 6 * z) := by rw [hu]; gcongr <;> omega
    _ = _ := by rw [hw]; ring
    _ ≤ y := hy
  -- A short label, which is a seed of the generator, consists of ν keys for P'.
  obtain ⟨ν, copies⟩ : ∃ ν, ν = κ + 2 * y + 2 + (w + z) + 3 := ⟨_, rfl⟩
  have stretch_le : 2 ^ z ≤ 2 ^ (w + z) := Nat.pow_le_pow_right two_pos (by omega)
  have outputs : 2 * (ν * 2 ^ w) ≤ 2 ^ (w + z) := calc
    _ = 2 ^ w * (2 * ν) := by ring
    _ ≤ 2 ^ (w + z) := mul_le_pow_add le_rfl (by omega)
  have generator := label_generator_of_pseudorandom doubling fewer (by omega) (by omega) copies.ge outputs pseudorandom
  have hard : Hard (ν * 2 ^ w) (2 ^ (c * u)) (κ + 3 * y + 2) :=
    hardBit P hu (by omega) (by omega) (by omega) (by omega) oneWay
  exact fun solved => hint_hard_of_bit_and_generator (by omega) room hard generator (LongLabels.hintSolved_back' solved)

end AnyPredicate
