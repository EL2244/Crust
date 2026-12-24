import RandomWiring.Algorithms.Parities
import RandomWiring.RandomMatrix.Shares
import RandomWiring.RandomMatrix.ShortHints
import Shared.LinearAlgebra.RankNormalForm

/-!
# The hints for the wrong guesses are noise

One share of the hint for a wrong guess is lost under the true key word: changing it changes only hidden bits of the
S-box outputs. Thanks to the filler words, the visible parts of these outputs are linearly independent. So a fault in
the matrix that adds a linear function of the visible bits to the hidden ones could have made the same change, and the
solver's view has the same distribution whatever the lost shares are. This is the second half of Lemma 17.4. The paper
draws the fault at random, and we need only that it exists.
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 2048

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography

variable {F ι : Type} [Words F] [Fintype ι] {a h : ℕ} {S : Equiv.Perm F}

/-- The columns `u θ` are linearly independent even if only one bit of each word is shown. -/
abbrev Independent {Θ : Type} (shown : Fin (width F)) (u : Θ → Fin a → F) : Prop :=
  LinearIndependent F2 fun θ j => toBits (u θ j) shown

/-- A fault that keeps the visible bits can change the hidden bits of independent columns at will. -/
theorem exists_invisible_fault {Θ : Type} {hidden shown : Fin (width F)} (ne : shown ≠ hidden) {u u' : Θ → Fin a → F}
    (independent : Independent shown u) (same : ∀ θ j, visible hidden (u θ j) = visible hidden (u' θ j)) :
    ∃ U : Mixer F a, (∀ x j, visible hidden (U.symm x j) = visible hidden (x j)) ∧ ∀ θ, U (u θ) = u' θ := by
  choose flips flipped using fun θ j => visible_eq_iff.1 (same θ j)
  obtain ⟨L, maps⟩ := independent.exists_linearMap_apply_eq flips
  refine ⟨shear (fun x j => L (fun i => toBits (x i) shown) j • hiddenBit hidden) (fun x y => funext fun j => ?_)
    fun x => funext fun j => ?_, fun x j => (visible_eq_iff.2 ⟨_, rfl⟩).symm, fun θ => funext fun j => ?_⟩
  · simp [← Pi.add_def, add_smul]
  · simp [hiddenBit, ZMod.map_smul, ne, ← Pi.zero_def]
  · rw [flipped, ← maps]
    rfl

namespace Code
variable (C : Code S) (G : Block F a h → Equiv.Perm (Block F a h)) (k : Block F a h)

/-- The filler words make the outputs of the S-boxes independent. -/
theorem pr_not_independent (shown : Fin (width F)) (shares : Shares F ι a h) (y : Fin h) :
    ((unif _).pr fun filler => ¬Independent shown fun θ j => S (C.plaintext shares filler θ y j + k y j)) ≤
      2 ^ Fintype.card (Message F ι) * (1 / 2 ^ (a / 2)) := by
  classical
  let entry (filler : Message F ι → Block F a h) (θ j) : F2 :=
    toBits (S (C.plaintext shares filler θ y j + k y j)) shown
  suffices each : ∀ c : Message F ι → F2,
      ((unif _).pr fun filler => c ≠ 0 ∧ ∀ j, ∑ θ, entry filler θ j * c θ = 0) ≤ 1 / 2 ^ (a / 2) by
    refine le_trans (Law.pr_mono _ fun filler dependent => ?_) ((Law.pr_exists_le_card_mul_const _ each).trans_eq ?_)
    · obtain ⟨c, relation, nonzero⟩ := Fintype.not_linearIndependent_iff.1 dependent
      exact ⟨c, Function.ne_iff.2 nonzero, fun j => by simpa [mul_comm] using congrFun relation j⟩
    · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  intro c
  by_cases zero : c = 0
  · exact (Law.pr_eq_zero _ fun _ relation => relation.1 zero).trans_le (by positivity)
  -- Take a plaintext that occurs in the relation. Its filler words contribute `a / 2` uniform bits.
  obtain ⟨θ, occurs⟩ := Function.ne_iff.1 zero
  obtain ⟨free, distinct, other⟩ :
      ∃ free : Fin (a / 2) → Fin a, Function.Injective free ∧ ∀ i, half (free i) ≠ θ.1 := by
    rcases F2.eq_zero_or_one θ.1 with value | value
    · exact ⟨fun i => ⟨a / 2 + i, by omega⟩, fun i i' same => by simpa [Fin.ext_iff] using same, by simp [half, value]⟩
    · exact ⟨fun i => ⟨i, by omega⟩, fun i i' same => by simpa [Fin.ext_iff] using same, by simp [half, value]⟩
  have word (j : Fin a) : (law fun ω : F => toBits (S (ω + k y j)) shown) = unif F2 :=
    (law_trans (law_trans (law_add_right (k y j)) (law_bijective (toBits.bijective.comp S.bijective)))
      (law_apply (K := fun _ => F2) shown) :)
  have uniform : (law fun (x : Block F a h) i => toBits (S (x y (free i) + k y (free i))) shown) = unif _ :=
    (law_trans (law_trans (law_apply (K := fun _ => Fin a → F) y) (law_restrict distinct))
      (law_pi_unif fun i => word (free i) :) :)
  refine (isPart_update θ).pr_le fun filler => ?_
  let rest (i : Fin (a / 2)) : F2 := ∑ θ' ∈ Finset.univ.erase θ, entry filler θ' (free i) * c θ'
  refine le_trans (Law.pr_mono _ fun x relation => funext fun i => LinearBits.add_eq_zero.1 ?_)
    ((pr_unif_comp uniform (· = rest)).trans (by simp [pr_unif_eq])).le
  refine Eq.trans ?_ ((Finset.add_sum_erase _ _ (Finset.mem_univ θ)).trans (relation.2 (free i)))
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun θ' mem => ?_)
  · simp [entry, plaintext, other, F2.eq_one_of_ne_zero occurs]
  · simp only [entry, plaintext, Function.update_of_ne (Finset.ne_of_mem_erase mem)]

/-- The solver's view of the plaintexts `x`, for the mixers `α`. -/
def seen (x : Message F ι → Block F a h) (α : Fin h → Mixer F a) : View F ι a h :=
  C.view x (fun y => matrixOf (α y).symm, encrypt S G α k)

/-- The rows in the view hold the visible parts of the preimages of the unit vectors. -/
theorem seen_rows (x : Message F ι → Block F a h) (α : Fin h → Mixer F a) (y j b c) :
    (C.seen G k x α).1 y j b c = visible C.hidden ((α y).symm (flat.symm (Pi.single c 1)) j) b := by
  rw [visible, Function.update_apply]
  rfl

/-- **Rereading the matrix.** The distribution of the view depends only on the visible parts of the S-box outputs. -/
theorem law_seen {shown : Fin (width F)} (ne : shown ≠ C.hidden) {x x' : Message F ι → Block F a h}
    (independent : ∀ y, Independent shown fun θ j => S (x θ y j + k y j))
    (same : ∀ y θ j, visible C.hidden (S (x θ y j + k y j)) = visible C.hidden (S (x' θ y j + k y j))) :
    law (C.seen G k x') = law (C.seen G k x) := by
  choose U invisible changes using fun y => exists_invisible_fault ne (independent y) (same y)
  refine (law_congr fun α => Prod.ext ?_ ?_).trans (law_comp (law_mul_right U) _)
  · funext y j b c
    rw [seen_rows, seen_rows]
    exact (congrFun (invisible y ((α y).symm (flat.symm (Pi.single c 1))) j) b).symm
  · exact funext fun θ => congrArg (G k) (funext fun y => congrArg (α y) (changes y θ).symm)

/-- **Lemma 17.4.** The view and the hints are almost an instance of the hint problem whose hidden words are the key. So
a search solver finds the key. -/
theorem broken_of_searchSolver {shown : Fin (width F)} (ne : shown ≠ C.hidden) {Z : ℕ}
    (solvable : HasSearchSolver (C.labels (ι := ι) G) Z) (wide : h * 2 ^ Fintype.card (Message F ι) * 8 ≤ 2 ^ (a / 2)) :
    Broken S G Z := by
  obtain ⟨solver, size, finds⟩ := solvable
  refine ⟨(unif (Shares F ι a h)).bind fun shares => (unif _).bind fun filler => solver.map fun A input y j =>
    A (C.view (C.plaintext shares filler) input, hint shares) (y, j), ?_, fun k => ?_⟩
  · simp only [IsRandomCircuit, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨shares, -, filler, -, A, mem, rfl⟩
    exact IsProj.comp_circ (g := fun (V : Fin h × Fin a → F) y j => V (y, j)) (by fun_prop)
      ((size A mem).comp_proj ((C.isProj_view _).prodMk (.const _)))
  let V (q : Fin h × Fin a) : F := k q.1 q.2
  let fails (x : Message F ι → Block F a h) (hints : Fin h × Fin a → F → ι → F2) : ℝ :=
    (law (C.seen G k x)).ex fun ρ => solver.pr fun A => A (ρ, hints) ≠ V
  -- Adding uniform strings `δ` to the lost shares leaves the shares uniform, and makes the wrong hints noise.
  let onLost (δ : Fin h × Fin a → F → ι → F2) : Shares F ι a h := fun q ζ ζ' t => if ζ' = V q then δ q ζ t else 0
  have hints (shares δ) : hint (shares + onLost δ) = wordHints V (fun q => hint shares q (V q)) (hint shares + δ) := by
    funext q ζ t
    by_cases right : ζ = V q
    · simp [hint, onLost, wordHints, Finset.sum_add_distrib, right]
    · simp [hint, onLost, wordHints, Finset.sum_add_distrib, right, Ne.symm right]
  have good (shares filler)
      (independent : ∀ y, Independent shown fun θ j => S (C.plaintext shares filler θ y j + k y j)) :
      ((unif _).ex fun δ => fails (C.plaintext (shares + onLost δ) filler) (hint (shares + onLost δ))) ≤ 1 / 8 := by
    have unchanged (δ) : law (C.seen G k (C.plaintext (shares + onLost δ) filler)) = _ :=
      C.law_seen G k ne independent fun y θ j => by
        by_cases carries : half j = θ.1 <;> simp only [plaintext, carries, ite_true, ite_false]
        by_cases lost : θ.2.2.1 = k y j
        · rw [lost]
          exact (C.lost ..).trans (C.lost ..).symm
        · simp [onLost, V, lost]
    simp only [fails, unchanged, hints]
    rw [Law.ex_comm, ex_law]
    refine Law.ex_le_const _ fun α => le_of_eq_of_le ?_ (finds (C.seen G k (C.plaintext shares filler) α) V)
    rw [show C.labels G (C.seen G k (C.plaintext shares filler) α, V) = _ from C.labels_view G shares filler α k]
    exact ex_unif_comp (law_add_left (hint shares)) fun noise => solver.pr fun A =>
      A (C.seen G k (C.plaintext shares filler) α, wordHints V (fun q => hint shares q (V q)) noise) ≠ V
  have rare (shares : Shares F ι a h) := Law.pr_exists_le_card_mul_const _ (C.pr_not_independent k shown shares)
  have eighth : (Fintype.card (Fin h) : ℝ) * (2 ^ Fintype.card (Message F ι) * (1 / 2 ^ (a / 2))) ≤ 1 / 8 := by
    rw [Fintype.card_fin, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast wide
  let total (shares : Shares F ι a h) : ℝ := (unif _).ex fun filler => fails (C.plaintext shares filler) (hint shares)
  calc _ ≤ (unif _).ex total := Law.ex_mono _ fun shares => Law.ex_mono _ fun filler => by
        have swap (x hints) : fails x hints = solver.ex fun A => (unif _).pr fun α => A (C.seen G k x α, hints) ≠ V :=
          Law.ex_comm (unif (Fin h → Mixer F a)) solver _
        rw [swap]
        exact solver.ex_mono fun A => Law.pr_mono _ fun α wrong right => wrong (congrArg Function.curry right)
    _ = (unif _).ex fun shares => (unif _).ex fun δ => total (shares + onLost δ) := by
        rw [Law.ex_comm _ _ fun shares δ => total (shares + onLost δ),
          Law.ex_congr _ fun δ => ex_unif_comp (law_add_right (onLost δ)) total, Law.ex_const]
    _ ≤ 1 / 8 + 1 / 8 := Law.ex_le_const _ fun shares => (Law.ex_comm _ (unif _) _).trans_le <|
        (Law.ex_le_add_pr _ (by norm_num)
          (fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..)
          fun filler independent => good shares filler (not_exists_not.1 independent)).trans
          (add_le_add le_rfl ((rare shares).trans eighth))
    _ = 1 / 4 := by norm_num

end Code

/-- Pseudorandom formulas and a solver find the key, if the columns are much longer than the keys of the formula. The
number `n` bounds all other sizes. -/
theorem broken_of_solver {G : Block F a h → Equiv.Perm (Block F a h)} {μ T n l Z : ℕ} (differ : MovesDiffer S)
    (two_le : 2 ≤ width F) (Φ : KeyedFormula μ T) (solved : HintSolved l Z)
    (invert : HasCirc (fun p : Block F a h × Block F a h => (G p.1).symm p.2) n)
    (bounds : 32 ≤ n ∧ h ≤ n ∧ a ≤ n ∧ T ≤ n ∧ μ ≤ n ∧ Fintype.card F ≤ n ∧ width F ≤ n)
    (wide : h * 2 ^ (2 * Fintype.card F ^ 2 * T) * 8 ≤ 2 ^ (a / 2))
    (long : (n ^ 9) ^ 5 ≤ l) (l_le : l ≤ Z) (points : Z ^ 5 ≤ 2 ^ μ) (four_le : 4 ≤ μ) : Broken S G (Z ^ 16) := by
  obtain ⟨large, h_le, a_le, T_le, μ_le, guesses, narrow⟩ := bounds
  have short := Φ.short.trans T_le
  have n_le : n ≤ n ^ 9 := Nat.le_self_pow (by omega) n
  obtain ⟨C, hidden⟩ := exists_code differ ⟨1, two_le⟩
  refine C.broken_of_searchSolver G (shown := ⟨0, by omega⟩) (by simp [hidden])
    (hasSearchSolver Φ _ solved (C.size_labels G invert ⟨large, h_le, a_le, short, guesses, narrow⟩)
      ⟨by omega, by omega, by omega, ?_, ?_, by omega, by omega⟩ long l_le points four_le) (le_trans ?_ wide)
  · simp only [len_prod, len_fun, len_F2, len_word, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    monomial_bound large
  · simp only [Fintype.card_prod, Fintype.card_fin]
    monomial_bound large
  · refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos ?_))
    refine le_of_eq_of_le ?_ (Nat.mul_le_mul_left _ Φ.short)
    simp only [Fintype.card_prod, ZMod.card]
    ring

end RandomWiring.RandomMatrix
