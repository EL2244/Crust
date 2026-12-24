import CircuitMinimization.Labels.HardDistribution
import CircuitMinimization.Labels.XorLemma

/-! # Pseudorandom bits that nobody can generate

The minimax theorem gives one random circuit and distribution on which every predictor fails (hard_distribution). So each label is
mildly unpredictable from the others. By the XOR lemma, nobody notices if we flip one sum of such labels over many independent
circuits. Hence all the sums look random. -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

/-- J random circuits of size s, each with 2^L points of its own, such that the sums of their labels look random given the points.
Circuits and points may depend on each other in any way, and nobody has to be able to sample them. -/
structure PseudorandomLabels (n s J L : ℕ) : Type 1 where
  Ω : Coins
  f : Ω → Fin J → V n → F2
  point : Ω → Fin (2 ^ L) → Fin J → V n
  small : ∀ ω τ, HasCirc (f ω τ) s
  random : PseudorandomGiven L point fun ω r => ∑ τ, f ω τ (point ω r τ)

section
variable {n R T : ℕ}

/-- The examples at the points x, with label number r erased. -/
def eraseLabel (f : V n → F2) (x : Fin R → V n) (r : Fin R) (i : Fin R) : V n × F2 := (x i, if i = r then 0 else f (x i))

/-- Circuits of size T that see all points and all other labels miss each label with probability at least 1/5. -/
def LabelsAreUnpredictable {Ω : Type} [Finite Ω] [Nonempty Ω] (T : ℕ) (f : Ω → V n → F2) (x : Ω → Fin R → V n) : Prop :=
  ∀ r (C : (Fin R → V n × F2) → F2), HasCirc C T → 1 / 5 ≤ (unif Ω).pr fun ω => C (eraseLabel (f ω) (x ω) r) ≠ f ω (x ω r)

/-- The other examples are part of what a predictor sees. -/
theorem labels_are_unpredictable {Ω Ξ : Coins} {f : Ω → V n → F2} {D : Ω → Ξ → V n} (few : R ≤ T)
    (hard : ∀ A : (Fin T → V n × F2) × V n → F2, HasCirc A T → 1 / 5 ≤ (unif Ω).ex fun ω => error A (f ω) (D ω)) :
    LabelsAreUnpredictable T (fun ω : Ω × (Fin R → Ξ) => f ω.1) fun ω i => D ω.1 (ω.2 i) := by
  intro r C small
  have uniform : (law fun ξ : (Fin T → Ξ) × Ξ => Function.update (fun i => ξ.1 (Fin.castLE few i)) r ξ.2) = unif (Fin R → Ξ) :=
    (law_comp (law_pair_unif (Y := fun _ (ξ : Ξ) => ξ) (law_restrict (Fin.castLE_injective few)) fun _ => law_id)
      fun p : (Fin R → Ξ) × Ξ => Function.update p.1 r p.2).trans (law_update (K := fun _ => Ξ) r)
  rw [pr_unif_prod]
  refine (hard (fun p => C fun i => if i = r then (p.2, 0) else p.1 (Fin.castLE few i)) (small.comp_proj (by fun_prop))).trans_eq
    (congrArg _ (funext fun ω => ?_))
  rw [← pr_of_law_eq uniform]
  refine congrArg _ (funext fun ξ => congrArg₂ (fun e b => C e ≠ b) (funext fun i => ?_) (by simp))
  by_cases h : i = r <;> simp [eraseLabel, h]

/-- Sums of J independent copies of unpredictable labels look random. The number M is a parameter of the XOR lemma. -/
theorem LabelsAreUnpredictable.sums_look_random {Ω : Type} [Finite Ω] [Nonempty Ω] {f : Ω → V n → F2} {x : Ω → Fin R → V n}
    (h : LabelsAreUnpredictable T f x) {J M : ℕ} (M_pos : 0 < M)
    (room : M ^ 2 * (R + (2 * R + 1) * J + 1) + 16 * (2 * M ^ 2 + 3) ^ 3 ≤ T) :
    (law fun ω : Fin J → Ω => (fun r τ => x (ω τ) r, fun r => ∑ τ, f (ω τ) (x (ω τ) r))) ≈[R, R * ((3 / 5) ^ J + J / M)]
      law fun p : (Fin J → Ω) × (Fin R → F2) => (fun r τ => x (p.1 τ) r, p.2) := by
  refine (indist_uniform_of_flips (X := fun (ω : Fin J → Ω) r τ => x (ω τ) r) (Y := fun ω r => ∑ τ, f (ω τ) (x (ω τ) r))
    (ε := (3 / 5) ^ J + J / M) (by positivity) fun r => ?_).mono le_rfl (by rw [Fintype.card_fin])
  -- The other sums are computed from the views.
  have assemble : LocalCirc (fun p : (Fin J → Fin R → V n × F2) × F2 =>
      (fun i τ => (p.1 τ i).1, fun i => if i = r then p.2 else ∑ τ, (p.1 τ i).2)) J := by
    refine (IsProj.localCirc (by fun_prop)).prodMk (LocalCirc.pi fun i => ?_)
    by_cases e : i = r
    · simp only [ite_eq_left e]; exact IsProj.localCirc (by fun_prop)
    · simp only [ite_eq_right e]; exact (LocalCirc.sum (s := 0) univ fun τ _ => IsProj.localCirc (by fun_prop)).mono (by simp)
  have flip := (xor_lemma (fun ω => eraseLabel (f ω) (x ω) r) (fun ω => f ω (x ω r)) M_pos (η := 1 / 5) (by norm_num)
    (fun C small => h r C (small.mono room)) J).map_local assemble le_rfl
  rw [law_map, law_map] at flip
  refine indist_of_eq flip (fun ω => ?_) (fun ω => ?_) ?_
  · exact Prod.ext rfl (funext fun i => by by_cases e : i = r <;> simp [eraseLabel, e])
  · exact Prod.ext rfl (funext fun i => by by_cases e : i = r <;> simp [eraseLabel, e])
  · rw [show (1 - 2 * (1 / 5) : ℝ) = 3 / 5 by norm_num]

end

/-- The error of the XOR lemma for J = 4L + 2 copies, added up over R = 2^L labels. -/
theorem error_of_labels (L : ℕ) :
    ((2 ^ L : ℕ) : ℝ) * ((3 / 5) ^ (4 * L + 2) + (4 * L + 2 : ℕ) / ((4 * L + 2) * (2 * (2 ^ L) ^ 2) : ℕ)) ≤ 1 / 2 ^ L := by
  have decay : (3 / 5 : ℝ) ^ (4 * L + 2) ≤ 1 / (2 * (2 ^ L) ^ 2) :=
    calc (3 / 5 : ℝ) ^ (4 * L + 2) = (3 / 5) ^ 2 * ((3 / 5) ^ 4) ^ L := by rw [pow_add, pow_mul, mul_comm]
      _ ≤ 1 / 2 * (1 / 2 ^ 2) ^ L := by gcongr ?_ * ?_ ^ L <;> norm_num
      _ = _ := by rw [one_div_pow, pow_right_comm, one_div_mul_one_div]
  grw [decay]
  push_cast
  exact le_of_eq (by field)

/-- **Lemma 9.4.** If learning is hard in the worst case, then there are pseudorandom labels. -/
theorem pseudorandom_labels : ∃ C, ∀ {n s L : ℕ}, 1 ≤ L → ¬HasLearner n s (2 ^ (C * L)) →
    ∃ J ≤ C * L, Nonempty (PseudorandomLabels n s J L) := by
  refine ⟨50, fun {n s L} pos hard => ⟨4 * L + 2, by omega, ?_⟩⟩
  rw [pow_mul'] at hard
  obtain ⟨Ω, Ξ, f, D, small, hard⟩ := hard_distribution hard
  have room {R : ℕ} (two : 2 ≤ R) (le : L ≤ R) : ((4 * L + 2) * (2 * R ^ 2)) ^ 2 * (R + (2 * R + 1) * (4 * L + 2) + 1) +
      16 * (2 * ((4 * L + 2) * (2 * R ^ 2)) ^ 2 + 3) ^ 3 ≤ R ^ 50 := by monomial_bound two
  have random := (labels_are_unpredictable (Nat.le_self_pow (by omega) (2 ^ L)) hard).sums_look_random (by positivity)
    (room (Nat.le_self_pow (by omega) 2) Nat.lt_two_pow_self.le)
  exact ⟨{ Ω := .of (Fin (4 * L + 2) → Ω × (Fin (2 ^ L) → Ξ))
           f := fun ω τ => f (ω τ).1
           point := fun ω r τ => D (ω τ).1 ((ω τ).2 r)
           small := fun _ _ => small _
           random := random.mono le_rfl (error_of_labels L) }⟩

end CircuitMinimization
