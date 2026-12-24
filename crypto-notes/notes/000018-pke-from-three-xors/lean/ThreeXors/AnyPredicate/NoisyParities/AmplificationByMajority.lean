import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SelectingSamples
import Foundations.Prob.Characters

/-! # Amplifying a distinguisher by a majority vote

If 2^(2j+4) - 1 independent outputs of a generator are jointly pseudorandom with advantage 1/4, then one output is
pseudorandom with advantage 2^-j against smaller circuits (`pseudorandom_of_many_copies`). A distinguisher is amplified
by comparing its answer on each output with its answer on a uniform sample, and taking a majority vote.

This belongs to step 1 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke CellTable Finset

/-- One vote, from the distinguisher's answer a on the challenge and its answer b on a uniform sample. If the answers
agree, the coin c decides. -/
def comparisonVote (a b c : F2) : F2 := if a = b then c else a

/-- A vote leans toward c by half of the distinguisher's advantage toward c. In particular it is fair on a uniform
challenge. -/
theorem pr_comparisonVote {α K : Type} [Finite α] [Nonempty α] [Finite K] [Nonempty K] (D : α → F2) (Y : K → α)
    (c : F2) :
    ((unif ((α × F2) × K)).pr fun ω => comparisonVote (D (Y ω.2)) (D ω.1.1) ω.1.2 = c) =
      1 / 2 + (((unif K).pr fun k => D (Y k) = c) - (unif α).pr fun a => D a = c) / 2 := by
  classical
  have l : (law fun ω : (α × K) × F2 => (((ω.1.1, ω.2), ω.1.2) : (α × F2) × K)) = unif _ :=
    law_bijective (⟨fun ω => ((ω.1.1, ω.2), ω.1.2), fun ω => ((ω.1.1, ω.2), ω.1.2), fun _ => rfl, fun _ => rfl⟩ :
      (α × K) × F2 ≃ (α × F2) × K).bijective
  rw [← l, pr_law, pr_unif_prod]
  have e (p : α × K) : ((unif F2).pr fun b => comparisonVote (D (Y p.2)) (D p.1) b = c) =
      1 / 2 + (1 / 2) * ((if D (Y p.2) = c then (1 : ℝ) else 0) - if D p.1 = c then 1 else 0) := by
    rw [Law.pr_eq, ex_unif_F2]
    generalize D (Y p.2) = a
    generalize D p.1 = b
    have e01 : (0 : F2) ≠ 1 := by decide
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [comparisonVote, e01, e01.symm] <;> norm_num
  have e' : ((unif (α × K)).ex fun p => (unif F2).pr fun b => comparisonVote (D (Y p.2)) (D p.1) b = c) =
      (unif (α × K)).ex fun p =>
        1 / 2 + (1 / 2) * ((if D (Y p.2) = c then (1 : ℝ) else 0) - if D p.1 = c then 1 else 0) :=
    congrArg _ (funext e)
  refine e'.trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_sub, ← Law.pr_eq (unif (α × K)) fun p => D (Y p.2) = c,
    ← Law.pr_eq (unif (α × K)) fun p => D p.1 = c, pr_unif_snd (Ξ := α) fun k => D (Y k) = c,
    pr_unif_fst (Ξ := K) fun a => D a = c]
  ring

/-- Negating an odd number of votes negates their majority. -/
theorem majority_negate_of_odd {n : ℕ} (odd : n % 2 = 1) (x : Fin n → F2) :
    majority (fun i => x i + 1) = majority x + 1 := by
  classical
  have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => x i = 1
  rw [card_univ, Fintype.card_fin] at total
  have e : #{i | x i + 1 = 1} = #{i | ¬x i = 1} := congrArg _ (filter_congr fun i _ => by
    generalize x i = a; revert a; decide)
  unfold majority
  rw [Fintype.card_fin]
  simp only [e]
  by_cases h : n < 2 * #{i | x i = 1}
  · rw [ite_eq_left h, ite_eq_right (by omega)]; decide
  · rw [ite_eq_right h, ite_eq_left (by omega)]; decide

/-- The majority of an odd number of fair votes is fair. -/
theorem pr_majority_of_fair_votes {n : ℕ} (odd : n % 2 = 1) (c : F2) :
    ((unif (Fin n → F2)).pr fun x => majority x = c) = 1 / 2 := by
  have l : (law fun x : Fin n → F2 => x + fun _ => 1) = unif _ := law_add_right _
  have a : ((unif (Fin n → F2)).pr fun x => majority x = c) = (unif (Fin n → F2)).pr fun x => ¬majority x = c := by
    conv_lhs => rw [← l, pr_law]
    refine congrArg _ (funext fun x => propext ?_)
    have := majority_negate_of_odd odd x
    show majority (fun i => x i + 1) = c ↔ _
    rw [this]
    generalize majority x = a; revert a c; decide
  rw [Law.pr_not] at a
  linarith

/-- The challenges, together with the reduction's own samples and coins, form n independent trials. -/
theorem pr_majority_regroup_trials {α K : Type} [Finite α] [Nonempty α] [Finite K] [Nonempty K] {n : ℕ} (D : α → F2)
    (Y : K → α) (c : F2) :
    ((unif (Fin n → α × F2)).ex fun ξ => (law fun (k : Fin n → K) i => Y (k i)).pr fun y =>
      majority (fun i => comparisonVote (D (y i)) (D (ξ i).1) (ξ i).2) = c) =
    (unif (Fin n → (α × F2) × K)).pr fun ω =>
      majority (fun i => comparisonVote (D (Y (ω i).2)) (D (ω i).1.1) (ω i).1.2) = c := by
  have l : (law fun (p : (Fin n → α × F2) × (Fin n → K)) i => ((p.1 i, p.2 i) : (α × F2) × K)) = unif _ :=
    law_bijective
      (⟨fun p i => (p.1 i, p.2 i), fun ω => (fun i => (ω i).1, fun i => (ω i).2), fun _ => rfl, fun _ => rfl⟩ :
        (Fin n → α × F2) × (Fin n → K) ≃ (Fin n → (α × F2) × K)).bijective
  rw [← l, pr_law, pr_unif_prod]
  rfl

/-- Advantage 1/4 on 2^(2j+4) - 1 independent outputs gives advantage 2^-j on one. Otherwise the majority of the votes
would be right with probability 7/8 on real outputs, against 1/2 on uniform ones. -/
theorem pseudorandom_of_many_copies {α K : Type} [Bits α] [Finite α] [Nonempty α] [Finite K] [Nonempty K] {G : K → α}
    {j s s' : ℕ} (h : Pseudorandom s' (1 / 4) fun (k : Fin (2 ^ (2 * j + 4) - 1) → K) i => G (k i))
    (hs : 2 ^ (2 * j + 4) * (2 * j + 4 + 2) ^ 2 + (2 ^ (2 * j + 4) - 1) * (s + 1) ≤ s') :
    Pseudorandom s (1 / 2 ^ j) G := by
  classical
  intro D hD
  by_contra! gap
  rw [pr_law] at gap
  -- Choose the answer c that the distinguisher gives more often on real outputs.
  obtain ⟨c, hc⟩ : ∃ c : F2, 1 / 2 ^ j ≤ ((unif K).pr fun k => D (G k) = c) - (unif α).pr fun a => D a = c := by
    rcases lt_abs.1 gap with x | x
    · exact ⟨1, x.le⟩
    · refine ⟨0, ?_⟩
      have f (a : F2) : a = 0 ↔ ¬a = 1 := by revert a; decide
      simp only [f]
      rw [Law.pr_not, Law.pr_not]
      linarith
  -- There is an odd number of votes, and for fixed samples and coins a small circuit takes their majority.
  have e16 : 2 ^ (2 * j + 4) = 4 * (2 ^ j) ^ 2 * 4 := by ring
  have q0 : 0 < 4 * (2 ^ j) ^ 2 := by positivity
  have odd : (2 ^ (2 * j + 4) - 1) % 2 = 1 := by rw [e16]; omega
  have many : 4 * (2 ^ j) ^ 2 * 3 ≤ 2 ^ (2 * j + 4) - 1 := by rw [e16]; omega
  have circ (ξ : Fin (2 ^ (2 * j + 4) - 1) → α × F2) : HasCirc (fun y : Fin (2 ^ (2 * j + 4) - 1) → α =>
      majority fun i => comparisonVote (D (y i)) (D (ξ i).1) (ξ i).2) s' :=
    ((hasCirc_majority _).comp (HasCirc.pi_const (δ := fun _ : Fin (2 ^ (2 * j + 4) - 1) => F2) fun i =>
      HasCirc.op (fun a _ => comparisonVote a (D (ξ i).1) (ξ i).2)
        (hD.comp_proj (f := fun y : Fin (2 ^ (2 * j + 4) - 1) → α => y i) (IsProj.apply i))
        ((IsProj.const (0 : F2)).hasCirc (s := 0)))).mono (by simpa using hs)
  generalize 2 ^ (2 * j + 4) - 1 = n at *
  have key := (unif (Fin n → α × F2)).abs_ex_sub_le_const fun ξ => Indist.accept h (circ ξ) c
  have j2 := pr_majority_regroup_trials (n := n) D (fun a : α => a) c
  rw [pr_majority_regroup_trials D G c] at key
  -- On uniform challenges the votes are fair, and so is the majority.
  have un : ((unif (Fin n → α × F2)).ex fun ξ =>
      (unif (Fin n → α)).pr fun y => majority (fun i => comparisonVote (D (y i)) (D (ξ i).1) (ξ i).2) = c) = 1 / 2 := by
    refine j2.trans ?_
    have t : (law fun ω : (α × F2) × α => comparisonVote (D ω.2) (D ω.1.1) ω.1.2) = unif F2 := Law.ext_pr fun b => by
      rw [pr_law, pr_unif_eq]
      have := pr_comparisonVote D (fun a : α => a) b
      rw [sub_self] at this
      rw [this]; simp
    have l := law_pi_unif (ι := Fin n) (X := fun _ (ω : (α × F2) × α) => comparisonVote (D ω.2) (D ω.1.1) ω.1.2)
      fun _ => t
    have m := pr_majority_of_fair_votes odd c
    rw [← l, pr_law] at m
    exact m
  rw [un] at key
  -- On real outputs each vote leans toward c, so the majority misses c with probability at most 1/8.
  have mj := pr_majority_ne_le (ι := Fin n) (Ω := fun _ => (α × F2) × K)
      (X := fun _ ω => comparisonVote (D (G ω.2)) (D ω.1.1) ω.1.2) (c := c)
    (η := 1 / (2 * 2 ^ j)) (by positivity) fun _ => by
      rw [pr_comparisonVote D G c]
      have : (1 : ℝ) / (2 * 2 ^ j) = 1 / 2 ^ j / 2 := by field_simp
      linarith
  have e : (1 / (2 * 2 ^ j) : ℝ) ^ 2 = 1 / ((4 * (2 ^ j) ^ 2 : ℕ) : ℝ) := by
    push_cast; field_simp; norm_num
  have x1 : 1 / ((4 * (2 ^ j) ^ 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast q0)]; exact_mod_cast q0
  have x0 : 0 ≤ 1 / ((4 * (2 ^ j) ^ 2 : ℕ) : ℝ) := by positivity
  rw [e, Fintype.card_fin] at mj
  have b1 := (pow_le_pow_of_le_one (by linarith) (by linarith) many).trans
    ((pow_mul _ _ _).le.trans (pow_le_pow_left₀ (pow_nonneg (by linarith) _) (half_pow q0) 3))
  have b2 := mj.trans b1
  -- The gap between 7/8 and 1/2 is more than the assumed advantage.
  have nn := (unif (Fin n → (α × F2) × K)).pr_not fun ω =>
    majority (fun i => comparisonVote (D (G (ω i).2)) (D (ω i).1.1) (ω i).1.2) = c
  have b3 : ((unif (Fin n → (α × F2) × K)).pr fun ω =>
      ¬majority (fun i => comparisonVote (D (G (ω i).2)) (D (ω i).1.1) (ω i).1.2) = c) ≤ (1 / 2) ^ 3 := b2
  rw [nn] at b3
  have := (abs_le.1 key).2
  norm_num at b3 this
  linarith

end NoisyParity
