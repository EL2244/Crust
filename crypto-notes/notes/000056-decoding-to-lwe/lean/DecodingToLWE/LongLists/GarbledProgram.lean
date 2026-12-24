import DecodingToLWE.LongLists.BatchEncryption.Definition
import DecodingToLWE.LongLists.GarbledProgram.TwoCases
import DecodingToLWE.Tools.Conditioning
import DecodingToLWE.Tools.Enlarging

/-! # Subset sum is hard if seeds can be encrypted under a short key (Sections 9.2 to 9.6)

Garble the program that decrypts the seeds of its own pads. Then, step by step:
1. the real case of subset sum is dense in what a real ciphertext gives;
2. a real ciphertext cannot be told from an empty one;
3. an empty ciphertext gives a pseudorandom instance.

So the real case is dense in a pseudorandom law. By Lemma 7.4 that makes it pseudorandom: a distinguisher would find the solution,
and a solution can be checked. -/

noncomputable section
namespace DecodingToLWE.Garbling
open Classical
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {g m d n M L K a b₁ b₂ : ℕ} {H V G : Type} (digits : V ≃ (Fin m → 𝔽))

/-- The tables as messages, with `m` bits for each label. -/
def tableBits (T : Tables g H V) : Fin g → Node g H V × H × Fin m → 𝔽 := fun k i => digits (T k i.1 i.2.1) i.2.2

variable [Subroutines] [NeZero g] [Fintype H] [Nonempty H] [Fintype V] [Nonempty V]

/-- **The decryption programs.** Each leaf decrypts its label bit by bit and level by level, in `n + 1` rounds. -/
theorem exists_programs (E : BatchEncryption g (Node g H V × H × Fin m) d M L) (rounds : g * (m * 2 ^ d) = n + 1) :
    ∃ P : Vertex g H → BranchingProgram (Fin g) E.Seg E.Ct (Fin (#V * (2 ^ m * 2 ^ d))) V,
      ∀ x T, 1 / 5 ≤ (E.enc x (tableBits digits T)).pr fun ct => ∀ π, (P π).result ct x n = label T π g := by
  let decrypted (ct : E.Ct) (x : Fin g → E.Seg) : Tables g H V := fun k a h => digits.symm fun i => E.dec ct x k (a, h, i)
  have labels (π : Vertex g H) : Branching (#V * (2 ^ m * 2 ^ d)) (n + 1) fun ct x => label (decrypted ct x) π g :=
    rounds ▸ label_branching (T := decrypted)
      (fun k a h => (Shallow.branching_all (fun i => E.shallow k (a, h, i)) le_rfl).map digits.symm) π le_rfl
  choose P computes using fun π => (labels π).exists_program
  refine ⟨P, fun x T => (E.correct x _).trans (pr_mono fun ct right π => ?_)⟩
  simp only [computes, decrypted, right, tableBits, Equiv.symm_apply_apply]

/-- **Section 9.6.** The real case of subset sum, with the lists of the garbled program, is dense in a pseudorandom law. -/
theorem real_is_pseudodense [AddCommGroup G] [Finite G] [Layout G] {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (E : BatchEncryption g (Node g H V × H × Fin m) d M (K ^ b₁)) [Nonempty E.Seg]
    {P : Vertex g H → BranchingProgram (Fin g) E.Seg E.Ct Ω V}
    (correct : ∀ x T, 1 / 5 ≤ (E.enc x (tableBits digits T)).pr fun ct => ∀ π, (P π).result ct x n = label T π g)
    {𝒢 : Law (Part n g H V Ω × H × V → G)} {ν : Law G} (pads : ProgramHard (pad 𝒢 (unif _) ν).adv (K ^ b₂))
    (clean : #(listNames n g H) * ν.pr (· ≠ 0) ≤ 1 / 2) (small : Small n g K H V Ω E.Seg G) (loss : a + 100 ≤ b₁ ∧ a + 100 ≤ b₂) :
    Pseudodense (1 / 20) (subsetSumIn G (listNames n g H) (Choice V Ω E.Seg)).real (unif _) (K ^ a) :=
  have real := real_case (a := a + 2) P small pads E.key correct clean (by omega)
  have encrypted := garble_pseudodense (a := a + 2) (𝒢 := 𝒢) (ν := ν) P small
    (fun T => E.secure fun v => tableBits digits fun k node => T (v, 0, k, node)) (by omega)
  have empty := empty_case (a := a + 1) P small pads E.empty (by omega)
  (real.chain encrypted empty small.two (by norm_num)).less_dense (by norm_num)

/-- **A constant density is enough,** by Lemma 7.4, if there are so few lists that a uniform instance hardly ever has a solution.
More and longer lists then keep the problem hard. -/
theorem hard_of_pseudodense {I C : Type} [Fintype I] [Fintype C] [Nonempty C] {z J u w b : ℕ} [NeZero b]
    (h : Pseudodense (1 / 20) (subsetSumIn (Fin u → ZMod (2 ^ J)) I C).real (unif _) (K ^ a)) (two : 2 ≤ K) (pos : J ≠ 0)
    (many : #I ≤ w) (long : #C ≤ b) (sizes : 2 ^ J ≤ K ∧ u ≤ K ∧ w ≤ K ∧ b ≤ K) (polynomial : (K ^ 20) ^ 50 ≤ 2 ^ z)
    (rows : z * #I + z ≤ u) (loss : 1000 ≤ a) : ProgramHard (subsetSumMod J u w b).adv K := by
  obtain ⟨Z, dense, alike⟩ := h
  obtain ⟨_, _, hw, hb⟩ := sizes
  have := many.trans hw
  have := long.trans hb
  have rare : #C ^ #I * (K ^ 20) ^ 50 ≤ 2 ^ #(Fin u) := by
    have each : #C ≤ 2 ^ z := le_trans (by rw [← pow_mul]; poly) polynomial
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left each _) polynomial).trans ?_
    rw [← pow_mul, ← pow_add, Fintype.card_fin]
    exact Nat.pow_le_pow_right two_pos rows
  have hard : ProgramHard (subsetSumIn (Fin u → ZMod (2 ^ J)) I C).adv (K ^ 20) :=
    .subsetSum_of_dense (alike.mono (by positivity) (by rw [← pow_mul]; poly))
      (dense.mono ((inv_le_inv_nat (L' := 20) (by omega) (by poly)).trans_eq (by norm_num)))
      pos (by poly) (by poly) (by poly) rare
  exact hard.subsetSum_mono le_rfl (many.trans (Fintype.card_fin w).ge) (long.trans (ZMod.card b).ge) (by omega) (by poly)

include digits in
/-- **From batch encryption to subset sum.** Let `z` bound the size of the tree, and let the pads have lists of length z ^ R. Then
subset sum is hard with z ^ 20 lists of length z ^ (4 R + 40), provided that so many pads are likely to be free of noise. -/
theorem subsetSum_hard {z R J u w b : ℕ} [NeZero b] {ν : Law (Fin u → ZMod (2 ^ J))}
    (E : BatchEncryption g (Node g H V × H × Fin m) d (z ^ 20) (K ^ b₁))
    (pads : ∀ (S : Type) [Fintype S], #S ≤ b → ∃ 𝒢 : Law (S × H × V → _), ProgramHard (pad 𝒢 (unif _) ν).adv (K ^ b₂))
    (clean : (z ^ 20 : ℕ) * ν.pr (· ≠ 0) ≤ 1 / 2) (tree : #(Vertex g H) ≤ z) (labels : 0 < m ∧ m ≤ z ∧ 2 ^ m ≤ z ^ R)
    (depth : 2 ^ d ≤ z ^ 10) (rows : z ^ 30 ≤ u) (many : z ^ 20 ≤ w) (long : z ^ (4 * R + 40) ≤ b) (pos : J ≠ 0)
    (sizes : 2 ^ J ≤ K ∧ u ≤ K ∧ w ≤ K ∧ b ≤ K) (polynomial : (K ^ 20) ^ 50 ≤ 2 ^ z) (loss : 1100 ≤ b₁ ∧ 1100 ≤ b₂) :
    ProgramHard (subsetSumMod J u w b).adv K := by
  obtain ⟨m0, _, _⟩ := labels
  obtain ⟨n, rounds⟩ : ∃ n, g * (m * 2 ^ d) = n + 1 := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (NeZero.ne g) (by positivity))
  obtain ⟨P, correct⟩ := exists_programs digits E rounds
  have : Nonempty _ := ⟨(P leftmost).start⟩
  have : Nonempty E.Seg := E.key.nonempty.map (· 0)
  -- The sizes of the program, as powers of `z`.
  obtain ⟨_, _, _⟩ := le_of_card_vertex tree
  have := E.short
  have : #V ≤ z ^ R := by rwa [Fintype.card_congr digits, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have : n ≤ z ^ 12 := n.le_succ.trans (rounds.ge.trans (by poly))
  have few : #(listNames n g H) ≤ z ^ 20 := card_listNames.trans (by poly)
  have short : #(Choice V (Fin (#V * (2 ^ m * 2 ^ d))) E.Seg) ≤ b := le_trans (by poly) long
  have parts : #(Part n g H V (Fin (#V * (2 ^ m * 2 ^ d)))) ≤ b := le_trans (by rw [Fintype.card_congr Part.equiv]; poly) long
  have seeds : #(Address n g H V E.Seg) ≤ b := le_trans (by poly) long
  have : z ≤ b := le_trans (by poly) long
  -- So everything is small, and the chain of three steps applies.
  have ⟨_, _, hw, hb⟩ := sizes
  have two : 2 ≤ K := by omega
  obtain ⟨𝒢, pads⟩ := pads _ parts
  obtain ⟨a, ha⟩ : ∃ a, a = 1000 := ⟨_, rfl⟩
  have dense := real_is_pseudodense (a := a) digits E correct pads
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (pr_nonneg _ _)).trans clean)
    ⟨two, Gates.addsVec _ _ (by poly) (by poly), by omega, few.trans (many.trans hw), short.trans hb, seeds.trans hb⟩ (by omega)
  exact hard_of_pseudodense dense two pos (few.trans many) short sizes polynomial (le_trans (by poly) rows) ha.ge

end DecodingToLWE.Garbling
