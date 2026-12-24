import MerkleOptimal.Background.Protocols
import MerkleOptimal.Batches.Iteration

/-!
# The attack in few batches

The list of rules depends only on the protocol. Eve applies each rule with one batch, which enlarges her sets `E_s` for
all times `s` at once. She stops if they grow beyond `L` times the bound on their mean, which adds `1 / L` to her loss.
-/

noncomputable section
namespace MerkleOptimal.Stepwise
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K}

/-- The cell at time `s`, as Eve computes it. Her sets are `X 0 ⊆ X 1 ⊆ …`, and `known` has her answers on
`cl (X T)`. -/
def cellFrom (S : Stepwise O C M K) (transcript : List M) (X : ℕ → Finset Q) (known : Q → E) (s : ℕ) : S.Cell :=
  ⟨s, transcript.take s, (O.cl (X s)).image known⟩

namespace Scales

/-- **The attack in batches**, with the given rules still to apply. -/
def attack (σ : S.Scales) (bound : ℕ) (transcript : List M) (rules : List (Party × ℕ)) (X : ℕ → Finset Q)
    (known : Q → E) : BatchAlg Q E K :=
  let cell := S.cellFrom transcript X known
  match rules with
  | [] => .ret (cell S.T).guess
  | (i, j) :: rules =>
    let X' s := X s ∪ σ.new cell i j s
    let batch := O.cl (X' S.T) \ O.cl (X S.T)
    if #(X' S.T) ≤ bound then
      .ask batch fun answers => σ.attack bound transcript rules X' (Function.updateFinset known batch answers)
    else .ret (cell S.T).guess -- She gives up.

variable (σ : S.Scales) {c : ℕ} (bound : ℕ) (rules : List (Party × ℕ)) {X : ℕ → Finset Q} {known : Q → E}

theorem atMost_attack (closure : ∀ X, #(O.cl X) ≤ c * #X) (transcript : List M) :
    (σ.attack bound transcript rules X known).AtMost rules.length (c * bound - #(O.cl (X S.T))) := by
  induction rules generalizing X known with
  | nil => exact BatchAlg.atMost_ret _ _ _
  | cons rule rules ih =>
    have count {old new : Finset Q} (within : #(old ∪ new) ≤ bound) :
        #(O.cl (old ∪ new) \ O.cl old) + #(O.cl old) = #(O.cl (old ∪ new)) ∧ #(O.cl (old ∪ new)) ≤ c * bound :=
      ⟨card_sdiff_add_card_eq_card (O.cl_mono subset_union_left), (closure _).trans (Nat.mul_le_mul_left c within)⟩
    simp only [attack]
    split_ifs with within
    · have := count within
      exact ⟨by omega, fun _ => ih.mono le_rfl (by omega)⟩
    · exact BatchAlg.atMost_ret _ _ _

theorem cellFrom_eq {F : S.Family} {e : S.Execution} (sets : ∀ s ≤ S.T, X s = F.queries e s)
    (answers : ∀ q ∈ O.cl (X S.T), known q = e.table.entry q) {s : ℕ} (le : s ≤ S.T) :
    S.cellFrom (e.messages S.T) X known s = F.cell e s := by
  rw [cellFrom, e.take_messages le, sets s le]
  exact congrArg _ (image_congr fun q hq => answers q (sets _ le_rfl ▸ O.cl_mono (F.mono e le) hq))

/-- Unless she gives up, Eve follows the family. -/
theorem run_attack (F : S.Family) (e : S.Execution) (sets : ∀ s ≤ S.T, X s = F.queries e s)
    (answers : ∀ q ∈ O.cl (X S.T), known q = e.table.entry q) (within : #((F.after σ rules).queries e S.T) ≤ bound) :
    (σ.attack bound (e.messages S.T) rules X known).run e.table.entry = ((F.after σ rules).cell e S.T).guess := by
  induction rules generalizing F X known with
  | nil => exact congrArg Cell.guess (cellFrom_eq sets answers le_rfl)
  | cons rule rules ih =>
    obtain ⟨i, j⟩ := rule
    have next s (le : s ≤ S.T) :
        X s ∪ σ.new (S.cellFrom (e.messages S.T) X known) i j s = (F.apply σ i j).queries e s :=
      congrArg₂ (· ∪ ·) (sets s le) (σ.new_congr (fun r le' => cellFrom_eq sets answers (le'.trans le)) i j)
    simp only [attack]
    rw [ite_eq_left (next _ le_rfl ▸ (card_le_card (Family.subset_after _ σ rules e _)).trans within)]
    refine ih _ next (fun q hq => ?_) within
    rw [Function.updateFinset]
    split_ifs with new
    exacts [rfl, answers q (by_contra fun old => new (mem_sdiff.2 ⟨hq, old⟩))]

/-- Her loss is that of the final family, plus the chance that she gives up, which Markov's inequality bounds. -/
theorem loss_attack_le (nothing : O.cl ∅ = ∅) (known : Q → E) :
    S.loss (fun m h => (σ.attack bound m rules (fun _ => ∅) known).run h) ≤
      ((Family.empty S).after σ rules).loss + ((Family.empty S).after σ rules).size / (bound + 1) := by
  let F := (Family.empty S).after σ rules
  have givesUp : (S.law.pr fun e => (bound + 1 : ℝ) ≤ #(F.queries e S.T)) ≤ F.size / (bound + 1) :=
    S.law.pr_ge_le (fun _ => Nat.cast_nonneg _) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl givesUp)
  rw [Stepwise.loss, Family.loss, sub_add]
  refine sub_le_sub_left (sub_le_iff_le_add.2 (S.law.pr_le_add fun e right => ?_)) _
  obtain within | beyond := le_or_gt #(F.queries e S.T) bound
  · exact .inl ((σ.run_attack _ rules (X := fun _ => ∅) _ e (fun _ _ => rfl) (by simp [nothing]) within).trans right)
  · exact .inr (mod_cast beyond)

end Scales

/-- **Theorem 5.1, given the sandwich.** Here `cl` enlarges a set by a factor of at most `c`. -/
theorem Sandwich.brokenInBatches (sandwich : S.Sandwich S.law.mass S.law.mass) (σ : S.Scales) {c : ℕ}
    (closure : ∀ X, #(O.cl X) ≤ c * #X) :
    S.BrokenInBatches (11 / σ.L) (batches := 8 * (O.J + O.β) * (S.budget .alice + S.budget .bob) * σ.L)
      (queries := c * 16 * O.J * (O.J + O.β) * σ.k * σ.L ^ 2 * S.budget .alice * S.budget .bob) := by
  -- Lemmas 11.1 and 11.2 give a short list of rules, with loss `10 / L` and few queries on average.
  obtain ⟨rules, small, few, size⟩ := (Family.empty S).exists_rules sandwich σ
  obtain ⟨arbitrary⟩ := O.law.nonempty
  let mean := 16 * O.J * (O.J + O.β) * σ.k * σ.L * S.budget .alice * S.budget .bob
  simp only [Party.sum_both, Party.other, Family.room, Family.progress_empty, Family.size_empty, Scales.meanLoad]
    at few size
  have size : ((Family.empty S).after σ rules).size ≤ mean := size.trans_eq (by simp only [mean]; push_cast; ring)
  -- Eve applies them, and stops at `L` times that average.
  refine ⟨fun m => σ.attack (σ.L * mean) m rules (fun _ => ∅) arbitrary.entry, fun m => ?_, ?_⟩
  · refine (σ.atMost_attack _ rules closure m).mono (Nat.le_floor (few.trans_eq (by ring))) ?_
    exact (Nat.sub_le _ _).trans (Nat.le_floor (le_of_eq (by simp only [mean]; push_cast; ring)))
  · refine (σ.loss_attack_le _ rules (card_eq_zero.1 (Nat.le_zero.1 (closure ∅))) _).trans ?_
    refine (add_le_add small (?_ : _ ≤ 1 / (σ.L : ℝ))).trans_eq (by ring)
    rw [div_le_div_iff₀ (by positivity) σ.L_cast_pos, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left size σ.L_cast_pos.le]

end MerkleOptimal.Stepwise
