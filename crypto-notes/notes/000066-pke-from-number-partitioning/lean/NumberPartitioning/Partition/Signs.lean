import NumberPartitioning.Partition.SignedSums
import NumberPartitioning.Partition.Greedy
import NumberPartitioning.Background.Polynomial

/-!
# Signing the whole list (Step 2 of Section 5.4)

Correction terms of sizes about `1/2, 1/4, 1/8, …` are prepared on disjoint blocks, like a set of weights for a balance.
Every other number goes on the lighter side, which leaves an imbalance of at most 1. Then each correction term goes on the
lighter side and halves the imbalance.

The paper uses two terms of each size. We use one, and let their small errors add up.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Finset

namespace Signs
variable {κ : Type} {N t G : ℕ} (place : Fin t × κ ↪ Fin N)

/-- The signs of the `t` correction terms, at their places in the list. -/
def placed (x : Fin t → κ → Coeff 1) : Fin N → Coeff 1 := Function.extend place (fun p => x p.1 p.2) fun _ => 0

/-- A place either belongs to one correction term, or to none. -/
theorem placed_cases (i : Fin N) : (∃ j k, ∀ x, placed place x i = x j k) ∨ ∀ x, placed place x i = 0 := by
  by_cases h : ∃ p, place p = i
  · obtain ⟨p, rfl⟩ := h
    exact .inl ⟨p.1, p.2, fun x => place.injective.extend_apply _ _ p⟩
  · exact .inr fun x => Function.extend_apply' _ _ i h

/-- The final signs. The first `N` entries of `minus` say which of the unused numbers are subtracted, and the last `t` which
of the correction terms. -/
def final (x : Fin t → κ → Coeff 1) (minus : Fin (N + t) → Bool) (i : Fin N) : Coeff 1 :=
  if (placed place x i).val = 0 then (if minus (Fin.castAdd t i) then -.ofInt 1 1 else .ofInt 1 1)
  else placed place (fun j k => if minus (Fin.natAdd N j) then -x j k else x j k) i

theorem val_final_ne_zero (x : Fin t → κ → Coeff 1) (minus : Fin (N + t) → Bool) (i : Fin N) :
    (final place x minus i).val ≠ 0 := by
  have one : (Coeff.ofInt 1 1).val = 1 := rfl
  obtain ⟨j, k, eq⟩ | eq := placed_cases place i <;> simp only [final, eq] <;> split_ifs <;> simp_all

variable [Fintype κ]

/-- What goes on the balance: the numbers that no correction term uses, and then the correction terms. -/
def weights (A : Fin N → ZMod G) (x : Fin t → κ → Coeff 1) : Fin (N + t) → ℤ :=
  Fin.append (fun i => if (placed place x i).val = 0 then ((A i).val : ℤ) else 0)
    fun j => signedSum (x j) fun k => A (place (j, k))

theorem signedSum_placed (A : Fin N → ZMod G) (x : Fin t → κ → Coeff 1) :
    signedSum (placed place x) A = ∑ j, signedSum (x j) fun k => A (place (j, k)) := by
  rw [signedSum, ← sum_subset (subset_univ (univ.map place)), sum_map, Fintype.sum_prod_type]
  · simp only [placed, place.injective.extend_apply, signedSum]
  · intro i _ unused
    rw [placed, Function.extend_apply' _ _ i fun ⟨p, h⟩ => unused (mem_map.2 ⟨p, mem_univ p, h⟩), Coeff.val_zero, zero_mul]

theorem signedSum_final (A : Fin N → ZMod G) (x : Fin t → κ → Coeff 1) (minus : Fin (N + t) → Bool) :
    signedSum (final place x minus) A = ∑ i, if minus i then -weights place A x i else weights place A x i := by
  have one : (Coeff.ofInt 1 1).val = 1 := rfl
  have terms :
      ∑ j, (if minus (Fin.natAdd N j) then -weights place A x (Fin.natAdd N j) else weights place A x (Fin.natAdd N j)) =
        signedSum (placed place fun j k => if minus (Fin.natAdd N j) then -x j k else x j k) A := by
    rw [signedSum_placed]
    refine sum_congr rfl fun j _ => ?_
    rw [weights, Fin.append_right]
    split_ifs
    · simp only [signedSum, Coeff.val_neg, neg_mul, sum_neg_distrib]
    · rfl
  rw [Fin.sum_univ_add, terms, signedSum, signedSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [weights, Fin.append_left]
  generalize ((A i).val : ℤ) = a
  obtain ⟨j, k, eq⟩ | eq := placed_cases place i <;> simp only [final, eq] <;> clear terms eq <;> split_ifs <;> simp_all

/-- The signs that the greedy rule gives. -/
def greedy (A : Fin N → ZMod G) (x : Fin t → κ → Coeff 1) : Fin N → Coeff 1 :=
  final place x (Greedy.subtracts (weights place A x))

/-- After `j` correction terms the imbalance is at most `2 ^ (t - j) + j u` steps of the grid. -/
theorem natAbs_signedSum_greedy {u : ℕ} {A : Fin N → ZMod (2 ^ t)} {x : Fin t → κ → Coeff 1}
    (good : ∀ j : Fin t, IsAbout (2 ^ (t - (j + 1))) u (signedSum (x j) fun k => A (place (j, k)))) :
    (signedSum (greedy place A x) A).natAbs ≤ 1 + t * u := by
  rw [greedy, signedSum_final, Greedy.sum_eq_total]
  refine (Greedy.natAbs_total_le _ (fun n => 2 ^ (t - (n - N)) + (n - N) * u)
    (Fin.addCases (fun i => ?_) fun j => ?_) _ le_rfl).trans (by simp)
  · have := (A i).val_lt
    simp only [weights, Fin.append_left, Fin.val_castAdd, Nat.sub_eq_zero_of_le i.2.le,
      Nat.sub_eq_zero_of_le (Nat.add_one_le_of_lt i.2), Nat.sub_zero]
    split_ifs <;> omega
  · obtain ⟨lower, upper⟩ := good j
    have halves : 2 ^ (t - j) = 2 * 2 ^ (t - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    simp only [weights, Fin.append_right, Fin.val_natAdd, Nat.add_assoc N, Nat.add_sub_cancel_left, halves,
      Nat.add_one_mul j.val]
    omega

/-! ## The circuit -/

omit [Fintype κ] in
theorem hasCirc_placed {X : Type} [Bits X] {x : X → Fin t → κ → Coeff 1} {s : ℕ} {i : Fin N}
    (h : ∀ j k, HasCirc (fun v => x v j k) s) : HasCirc (fun v => placed place (x v) i) s := by
  obtain ⟨j, k, eq⟩ | eq := placed_cases place i
  exacts [(h j k).congr fun v => eq _, (IsProj.const 0).hasCirc.congr fun v => eq _]

/-- Given the correction terms, the signs take `N poly(t)` gates. -/
theorem hasCirc_greedy : ∃ c : ℕ, ∀ {κ : Type} [Fintype κ] {N t : ℕ} (place : Fin t × κ ↪ Fin N), 2 ≤ t → 1 ≤ N →
    Fintype.card κ ≤ N → N ≤ 2 ^ t →
      HasCirc (fun v : (Fin N → ZMod (2 ^ t)) × (Fin t → κ → Coeff 1) => greedy place v.1 v.2) (N * t ^ c) := by
  obtain ⟨c, one_pass⟩ := Greedy.hasCirc_subtracts
  apply Exists.intro
  intro κ _ N t place ht hN hκ short
  have hG : 2 ^ t ≤ 2 ^ (t + t + 2) := Nat.pow_le_pow_right two_pos (by omega)
  have hq : 2 ^ (t + t + 2) ≤ 2 ^ (t + t + 2) := le_rfl
  have room : 2 * (2 ^ t * 2 ^ t) < 2 ^ (t + t + 2) := by rw [← pow_add, ← pow_succ']; exact Nat.pow_lt_pow_succ one_lt_two
  have small (v : (Fin N → ZMod (2 ^ t)) × (Fin t → κ → Coeff 1)) :
      ∀ i, (weights place v.1 v.2 i).natAbs ≤ 2 ^ t * 2 ^ t := by
    refine Fin.addCases (fun i => le_trans ?_ (Nat.le_mul_self _)) fun j => ?_
    · have := (v.1 i).val_lt
      rw [weights, Fin.append_left]
      split_ifs <;> omega
    · rw [weights, Fin.append_right]
      exact (natAbs_signedSum_le _ _).trans (Nat.mul_le_mul_right _ (hκ.trans short))
  have residues (v : (Fin N → ZMod (2 ^ t)) × (Fin t → κ → Coeff 1)) :
      (fun i => (weights place v.1 v.2 i : ZMod (2 ^ (t + t + 2)))) =
        Fin.append (fun i => if (placed place v.2 i).val = 0 then ((v.1 i).val : ZMod (2 ^ (t + t + 2))) else 0)
          fun j => ((signedSum (v.2 j) fun k => v.1 (place (j, k)) : ℤ) : ZMod (2 ^ (t + t + 2))) :=
    funext <| Fin.addCases (fun i => by
      simp only [weights, Fin.append_left, apply_ite Int.cast, Int.cast_natCast, Int.cast_zero])
      fun j => by simp only [weights, Fin.append_right]
  apply HasCirc.mono
  · apply HasCirc.comp₂ (φ := final place)
    · unfold final
      circuit [hasCirc_placed, hasCirc_lookUp (Neg.neg : Coeff 1 → Coeff 1)]
    · exact hasCirc_wiring IsProj.id.snd
    · apply one_pass (Nat.le_add_left 2 (t + t)) hq room small
      apply HasCirc.congr (e := residues)
      simp only [cast_signedSum]
      apply (hasCirc_wiring (IsProj.id.fst.append IsProj.id.snd)).comp₂ (φ := Fin.append)
      · circuit [hasCirc_placed, hasCirc_natCast_val]
      · circuit [hasCirc_natCast_val]
  · polynomial [hκ, len_zmod_le hq, Coeff.len_le 1, (Coeff.card_eq (K := 1)).le]

end Signs

/-- A circuit of size `s` gives a sign to each of `N` uniform numbers of `t` bits, so that with probability `p` their sum is
at most `d` steps of the grid. -/
def PartitionsGrid (N t d : ℕ) (p : ℝ) (s : ℕ) : Prop :=
  ∃ F : (Fin N → ZMod (2 ^ t)) → Law (Fin N → Coeff 1), HasQuantumCirc F s ∧
    p ≤ (experiment F).pr fun e => (∀ i, (e.2 i).val ≠ 0) ∧ (signedSum e.2 e.1).natAbs ≤ d

/-- **Step 2.** Circuits for correction terms of all sizes, each within `u` of its aim, give a partition to within
`1 + t u`. -/
theorem signing_the_list : ∃ c : ℕ, ∀ {κ : Type} [Fintype κ] {t u s : ℕ} {φ : ℝ} (N : ℕ),
    (∀ j : Fin t, FindsSum (2 ^ t) κ (2 ^ (t - (j + 1))) u (1 - φ) s) → 2 ≤ t → 1 ≤ N → t * Fintype.card κ ≤ N → N ≤ 2 ^ t →
      PartitionsGrid N t (1 + t * u) (1 - t * φ) (t * s + N * t ^ c) := by
  obtain ⟨c, signs⟩ := Signs.hasCirc_greedy
  apply Exists.intro
  intro κ _ t u s φ N terms ht hN fits short
  choose F size often using terms
  have hκ : Fintype.card κ ≤ N := (Nat.le_mul_of_pos_left _ (by omega)).trans fits
  obtain ⟨place⟩ : Nonempty (Fin t × κ ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using fits)
  refine ⟨fun A => (Law.pi fun j => F j fun k => A (place (j, k))).map (Signs.greedy place A), ?_, ?_⟩
  · have wiring : IsProj fun (A : Fin N → ZMod (2 ^ t)) j k => A (place (j, k)) := by fun_prop
    apply (hasQuantumCirc_finish ((Shared.Quantum.HasQCirc.piMap enoughGates size).comp enoughGates (hasCirc_wiring wiring))
      (signs place ht hN hκ short)).mono
    rw [Fintype.card_fin, Nat.mul_add, Nat.mul_add]
    simp only [Nat.add_assoc]
    apply Nat.add_le_add_left
    polynomial [hκ, len_zmod_le (le_refl (2 ^ t)), Coeff.len_le 1]
  · have some_fails : ((Law.pi fun j => experiment (F j)).pr fun e =>
        ∃ j : Fin t, ¬IsAbout (2 ^ (t - (j + 1))) u (signedSum (e j).2 (e j).1)) ≤ Fintype.card (Fin t) * φ :=
      Law.pr_exists_le_card_mul_const _ fun j => by
        rw [Law.pr_pi_apply (fun j => experiment (F j)) j fun e => ¬IsAbout (2 ^ (t - (j + 1))) u (signedSum e.2 e.1),
          Law.pr_not]
        linarith [often j]
    rw [← experiments_on_blocks place.injective, Fintype.card_fin] at some_fails
    rw [sub_le_comm, ← Law.pr_not]
    refine le_trans (Law.ex_mono (unif (Fin N → ZMod (2 ^ t))) fun A => ?_) some_fails
    exact Law.pr_mono (Law.pi fun j => F j fun k => A (place (j, k))) fun x fails => not_forall.1 fun good =>
      fails ⟨Signs.val_final_ne_zero place x _, Signs.natAbs_signedSum_greedy place good⟩

end NumberPartitioning
