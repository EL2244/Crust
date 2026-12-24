import KeysThatCompose.Background.Matching
import KeysThatCompose.Reduction.Candidates
import KeysThatCompose.Reduction.Twins.Classes
import KeysThatCompose.Reduction.Twins.Patterns

/-!
# Marks change enough blocks, or the key is easy to find (Lemma 10.2)

A block that most 3-cycles leave unchanged is symmetric in most of the letters. Anyone can find the remaining letters,
its defect, in a plaintext and in its ciphertext, and enough such sets show what the key does to the defect of a fresh
plaintext. That is all that matters, apart from the parity of the key, which we guess.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Complexity Finset

section
variable {n t : ℕ} {X : Type} [MulAction (Key n) X] {μ : Law X}

variable (n) in
/-- A permutation that carries the defects of the plaintexts to those of the ciphertexts, with any swap put in front. -/
def twinCandidates (pairs : Fin t → X × X) : List (Key n) :=
  (allOf (Fin n × Fin n)).map fun p =>
    matchColors (fun x => pattern (fun i => defect n (pairs i).1) x)
      (fun x => pattern (fun i => defect n (pairs i).2) x) * Equiv.swap p.1 p.2

/-- A permutation that preserves a coloring can be made even by swapping two letters of one color. -/
theorem exists_even_preserving [NeZero n] {K : Type} {c : Fin n → K} {h : Key n} (preserves : ∀ x, c (h x) = c x) :
    ∃ a b, Equiv.Perm.sign (h * Equiv.swap a b) = 1 ∧ ∀ x, c ((h * Equiv.swap a b) x) = c x := by
  obtain even | odd := Int.units_eq_one_or (Equiv.Perm.sign h)
  · exact ⟨0, 0, by simp [even], by simpa using preserves⟩
  obtain ⟨a, moved⟩ : ∃ a, h a ≠ a := by
    by_contra! fixes
    rw [show h = 1 from Equiv.ext fixes, Equiv.Perm.sign_one] at odd
    exact absurd odd (by decide)
  exact ⟨h a, a, by simp [odd, moved], fun x => (preserves _).trans (Equiv.apply_swap_eq_self (preserves a) x)⟩

/-- One of the candidates works on every block whose defect consists of letters with unique patterns. -/
theorem exists_mem_twinCandidates [NeZero n] (u : Fin t → X) (g : Key n) :
    ∃ g' ∈ twinCandidates n fun i => (u i, g • u i),
      ∀ y : X, ¬Confuses (fun i => defect n (u i)) (defect n y) → g' • y = g • y := by
  let c := pattern fun i => defect n (u i)
  let c' := pattern fun i => defect n (g • u i)
  have carries (x : Fin n) : c' (g x) = c x := funext fun i => by simp only [c, c', pattern, mem_defect_smul]
  obtain ⟨a, b, even, preserves⟩ := exists_even_preserving (c := c) (h := g⁻¹ * matchColors c c') fun x => by
    rw [← carries, ← Equiv.Perm.mul_apply, mul_inv_cancel_left, color_matchColors carries]
  refine ⟨matchColors c c' * Equiv.swap a b, List.mem_map.2 ⟨(a, b), mem_allOf _, rfl⟩, fun y unique => ?_⟩
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_assoc]
  exact smul_eq_of_fixes_defect even fun x hx => by_contra fun moved => unique ⟨x, hx, _, moved, (preserves x).symm⟩

/-- If marks rarely change a block, the twin classes give a short list of keys. -/
theorem isShortlist_twinCandidates (invariant : Invariant (Key n) μ) (large : 60 ≤ n)
    (rarely : (μ.pr fun u => cycle n • u ≠ u) ≤ 3 / 20) : IsShortlist μ (n ^ 2) (twinCandidates n (t := 160 * n)) := by
  have : NeZero n := ⟨by omega⟩
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let confusion (u : Fin (160 * n) → X) : ℝ :=
    μ.pr fun y => 2 * #(defect n y) ≤ n ∧ Confuses (fun i => defect n (u i)) (defect n y)
  have symmetric (π : Key n) : (μ.map (defect n)).map (·.map π.toEmbedding) = μ.map (defect n) := by
    conv_rhs => rw [← invariant π]
    refine μ.map_congr fun u => Finset.ext <| π.surjective.forall.2 fun x => ?_
    simp only [mem_map_equiv, Equiv.symm_apply_apply, mem_defect_smul]
  have seldomConfused : (μ.iid (Fin (160 * n))).ex confusion ≤ 1 / 80 := by
    have bound := mul_pr_confuses_le symmetric (160 * n)
    rw [Law.iid, Law.pi_map, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at bound
    have bound : 160 * n * (μ.iid (Fin (160 * n))).ex confusion ≤ 2 * n := bound
    exact le_of_mul_le_mul_left (by linarith) pos
  refine ⟨fun pairs => by simp [twinCandidates, sq], fun g => ?_⟩
  have works (u : Fin (160 * n) → X) :
      11 / 14 - confusion u ≤ bestAgreement μ g (twinCandidates n fun i => (u i, g • u i)) := by
    obtain ⟨g', mem, agrees⟩ := exists_mem_twinCandidates u g
    have fails : (μ.pr fun y => ¬g' • y = g • y) ≤ (μ.pr fun y => ¬2 * #(defect n y) ≤ n) + confusion u :=
      μ.pr_le_add fun y ne => by have := agrees y; tauto
    refine le_trans ?_ (le_bestAgreement μ g mem)
    rw [Law.pr_not] at fails
    rw [agreement]
    linarith [pr_large_defect_le invariant large]
  refine le_trans ?_ (Law.ex_mono _ works)
  rw [Law.ex_sub, Law.ex_const]
  linarith

/-- If marks often change a block, then by Hoeffding's bound almost every tuple is full. -/
theorem pr_not_full_le (often : 3 / 20 ≤ μ.pr fun u => cycle n • u ≠ u) :
    ((μ.iid (Coordinate n)).pr fun w => ¬Full w) ≤ Real.exp (-(n / 10)) := by
  classical
  have hoeffding := Law.hoeffding_count_lower (fun _ : Coordinate n => μ) univ (fun _ u => cycle n • u ≠ u)
    (fun _ _ => often) (ε := 1 / 20) (by norm_num)
  rw [card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hoeffding
  refine le_trans (Law.pr_mono _ fun w notFull => ?_) (hoeffding.trans (Real.exp_le_exp.2 (by linarith)))
  have few : (#(changed w) : ℝ) ≤ 2 * n := by exact_mod_cast (not_le.1 notFull).le
  exact few.trans (by linarith)

/-- **Lemma 10.2.** Either the twin classes give a short list of keys, or almost every tuple is full. -/
theorem shortlist_or_full (invariant : Invariant (Key n) μ) (large : 60 ≤ n) :
    IsShortlist μ (n ^ 2) (twinCandidates n (t := 160 * n)) ∨
      ((μ.iid (Coordinate n)).pr fun w => ¬Full w) ≤ Real.exp (-(n / 10)) :=
  (le_total _ _).imp (isShortlist_twinCandidates invariant large) pr_not_full_le

end

@[ptime] theorem ptime_twinCandidates {α : Type} {e : α → Tree} {n t : α → ℕ} {X : α → Type} [∀ a, Coded (X a)]
    [∀ a, MulAction (Key (n a)) (X a)] {pairs : ∀ a, Fin (t a) → X a × X a} (hX : PAction e (fun a => Key (n a)) X)
    (hn : PTime e n) (hpairs : PTime e pairs) : PTime e fun a => twinCandidates (n a) (pairs a) := by
  have ht : PTime e t := .of_listed_fin hpairs.listed
  have hdefect : PTime (ext e X) fun p => defect (n p.1) p.2 := by
    unfold defect AreTwins
    ptime
  unfold twinCandidates pattern
  ptime

end KeysThatCompose.Reduction
