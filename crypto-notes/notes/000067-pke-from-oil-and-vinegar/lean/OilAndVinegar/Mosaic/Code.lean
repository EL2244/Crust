import Shared.Algebra.Hamming
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-!
# Names for the keys (Sections 3.1 and 7.4)

The keys are named by words of `d` bits, any two of which differ in more than a quarter of their places. (The paper has
0.15 in place of a quarter.) A greedy search finds `exp (d / 8)` such words, in time polynomial in `2 ^ d`.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity Finset Real

/-- A word of `d` bits. -/
abbrev Word (d : ℕ) : Type := Fin d → Bool

variable {d : ℕ}

/-- The two words differ in more than a quarter of their places. -/
abbrev Far (w w' : Word d) : Prop := d < 4 * hammingDist w w'

theorem Far.symm {w w' : Word d} (h : Far w w') : Far w' w := by rwa [Far, hammingDist_comm]

/-- Go through the words, and keep each one that is far from all those kept so far. -/
def greedyCode (words : List (Word d)) : Finset (Word d) :=
  words.foldr (fun w code => if ∀ w' ∈ code, Far w w' then insert w code else code) ∅

theorem greedyCode_cons (w : Word d) (words : List (Word d)) :
    greedyCode (w :: words) =
      if ∀ w' ∈ greedyCode words, Far w w' then insert w (greedyCode words) else greedyCode words := rfl

theorem greedyCode_far (words : List (Word d)) :
    ∀ w ∈ greedyCode words, ∀ w' ∈ greedyCode words, w ≠ w' → Far w w' := by
  induction words with
  | nil => simp [greedyCode]
  | cons new words ih =>
    rw [greedyCode_cons]
    split_ifs with far
    · simp only [mem_insert]
      rintro w (rfl | old) w' (rfl | old') ne
      exacts [absurd rfl ne, far w' old', (far w old).symm, ih w old w' old' ne]
    · exact ih

/-- Every word is close to a code word, or it would have been kept. -/
theorem greedyCode_covers {words : List (Word d)} {w : Word d} (mem : w ∈ words) :
    ∃ w' ∈ greedyCode words, ¬Far w w' := by
  induction mem with
  | head words =>
    rw [greedyCode_cons]
    split_ifs with far
    · exact ⟨w, mem_insert_self .., by simp [Far]⟩
    · simpa only [not_forall, exists_prop] using far
  | tail new _ ih =>
    obtain ⟨w', kept, close⟩ := ih
    rw [greedyCode_cons]
    split_ifs
    exacts [⟨w', mem_insert_of_mem kept, close⟩, ⟨w', kept, close⟩]

/-- By Hoeffding's bound, few words are close to a given one. -/
theorem pr_not_far_le (w' : Word d) : ((unif (Word d)).pr fun w => ¬Far w w') ≤ exp (-(d / 8)) := by
  have fair (b : Bool) : 1 / 2 ≤ (unif Bool).pr (· ≠ b) := by cases b <;> simp [Law.pr_eq, ex_unif_bool]
  have hoeffding := Law.hoeffding_count_lower (ε := 1 / 4) (fun _ : Fin d => unif Bool) univ (fun r b => b ≠ w' r)
    (fun r _ => fair (w' r)) (by norm_num)
  rw [card_univ, Fintype.card_fin, show 2 * (d : ℝ) * (1 / 4) ^ 2 = d / 8 by ring, ← unif_pi] at hoeffding
  refine (Law.pr_mono _ fun w close => ?_).trans hoeffding
  have close : 4 * (hammingDist w w' : ℝ) ≤ d := by exact_mod_cast not_lt.1 close
  change (hammingDist w w' : ℝ) ≤ _
  linarith

/-- The Gilbert–Varshamov bound. -/
theorem exp_le_card_greedyCode {words : List (Word d)} (all : ∀ w, w ∈ words) : exp (d / 8) ≤ #(greedyCode words) := by
  have union_bound := (unif (Word d)).pr_exists_mem_le_card_mul (greedyCode words) fun w' _ => pr_not_far_le w'
  rwa [Law.pr_eq_one _ fun w => greedyCode_covers (all w), exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
    at union_bound

/-- Up to `exp (d / 8)` keys can be given names that are far apart, in polynomial time. -/
theorem exists_names {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Coded (J n)] {d : ℕ → ℕ} (hJ : Listed enc J)
    (hd : PTime enc d) (words : Listed enc fun n => Word (d n)) (enough : ∀ n, Fintype.card (J n) ≤ exp (d n / 8)) :
    ∃ name : ∀ n, J n → Word (d n), PTime enc name ∧ ∀ n j k, j ≠ k → Far (name n j) (name n k) := by
  have code : PTime enc fun n => greedyCode (allOf (Word (d n))) := by polytime
  obtain ⟨name, fast⟩ := hJ.exists_embedding (.coeFinset code) fun n => by
    simpa using (enough n).trans (exp_le_card_greedyCode mem_allOf)
  exact ⟨fun n j => name n j, .lam hJ fast.unlam.subtypeVal, fun n j k ne =>
    greedyCode_far _ _ (name n j).2 _ (name n k).2 (Subtype.val_injective.ne ((name n).injective.ne ne))⟩

end OilAndVinegar.Mosaic
