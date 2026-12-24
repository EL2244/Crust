import DecodingToLWE.Attackers
import DecodingToLWE.Translation.LongerBlocks

/-! # Regular secrets as the paper defines them

The proof picks one entry from each of `w` equal lists, and its attackers are programs. The statements have a string of length
`n` with one 1 in each block, and their attackers are circuits. This file passes from one to the other. The number `K` bounds all
sizes. -/

noncomputable section
namespace DecodingToLWE.Attackers
open Classical Complexity Cryptography Matrix
local prefix:max "#" => Fintype.card
variable {𝒜 : Attackers} {n w q K : ℕ} [NeZero q] [Bits (ZMod q)] {V : Type} [Fintype V] [Nonempty V]

/-- From `w` equal lists to a regular secret of any length that they fit into, whatever the errors. -/
theorem decisionHard_regular {m : Type} [Fintype m] {χ : Law (m → ZMod q)} (residue : UnarySize (ZMod q) q) (pos : 0 < w)
    (fits : w * #V ≤ n) (two : 2 ≤ K) (hq : q ≤ K) (hm : #m ≤ K) (hn : n ≤ K)
    (h : letI := 𝒜.subroutines; ProgramHard (noisyKnapsack ((oneFromEach (Fin w) V).prod χ)).adv (K ^ 2000)) :
    𝒜.DecisionHard ⟨unif _, regular _ n w, χ⟩ K (1 / K) := by
  letI := 𝒜.subroutines
  have le : w ≤ n := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans fits
  have size := fits.trans hn
  -- Entry number `v` of list `i` goes to the position `i + w v`.
  have number := Fintype.equivFin V
  let place : Fin w × V ↪ Fin n :=
    (((Equiv.prodComm _ _).trans (number.prodCongr (.refl _))).trans finProdFinEquiv).toEmbedding.trans
      (Fin.castLEEmb (mul_comm w #V ▸ fits))
  have keeps (p : Fin w × V) : blockOf pos (place p) = p.1 :=
    Fin.ext ((Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt p.1.2))
  have rows := (columns_iff_rows (L' := K ^ 1500) (by positivity) (by poly)).1 h
  have longer := rows.longer_blocks (L' := (K ^ 10) ^ 100) (oneFromEach_isRegular ..) (regular_isRegular _ pos le)
    place.injective keeps (by positivity) (by poly)
  exact (indist_of_programHard (residue.samples m (Fin n)) (by poly) (by poly) longer).mono (by poly)
    (one_div_nat_le (by omega) (by poly))

/-- The case of a subset sum. -/
theorem decisionHard_regularSum {u : ℕ} (residue : UnarySize (ZMod q) q) (pos : 0 < w) (fits : w * #V ≤ n) (two : 2 ≤ K)
    (hq : q ≤ K) (hu : u ≤ K) (hn : n ≤ K)
    (h : letI := 𝒜.subroutines; ProgramHard (subsetSumIn (Fin u → ZMod q) (Fin w) V).adv (K ^ 2000)) :
    𝒜.DecisionHard (regularSum q u n w) K (1 / K) := by
  rw [subsetSumIn, knapsack_eq_noisyKnapsack] at h
  exact decisionHard_regular (χ := pure 0) residue pos fits two hq (by rwa [Fintype.card_fin]) hn h

/-- The converse, for a subset sum. -/
theorem programHard_subsetSum {u B : ℕ} [NeZero B] (residue : UnarySize (ZMod q) q) (pos : 0 < w) (two : 2 ≤ K) (hq : q ≤ K)
    (hu : u ≤ K) (hw : w ≤ K) (hB : B ≤ K) (h : 𝒜.DecisionHard (subsetSum q u w B) ((K ^ 30) ^ 100) (1 / ((K ^ 30) ^ 100 : ℕ))) :
    letI := 𝒜.subroutines; ProgramHard (subsetSumIn (Fin u → ZMod q) (Fin w) (Fin B)).adv (K ^ 20) := by
  letI := 𝒜.subroutines
  have rows : ProgramHard (noisyEquations (unif _) (regular (ZMod q) (w * B) w) (pure (0 : Fin u → ZMod q))).adv (K ^ 30) :=
    programHard_of_indist (residue.samples ..) (by poly) (by poly) h
  let place : Fin (w * B) ≃ Fin w × Fin B := ((finCongr (mul_comm w B)).trans finProdFinEquiv.symm).trans (.prodComm _ _)
  have lists := rows.longer_blocks (L' := K ^ 25) (regular_isRegular _ pos (Nat.le_mul_of_pos_right _ (NeZero.pos B)))
    (oneFromEach_isRegular ..) place.injective (fun _ => rfl) (by positivity) (by poly)
  rw [subsetSumIn, knapsack_eq_noisyKnapsack]
  exact (columns_iff_rows (χ := pure 0) (by positivity) (by poly)).2 lists

end DecodingToLWE.Attackers
