import MaxCutOneWay.Definitions.Hardness
import MerklePuzzles.Cost.Calls
import MerklePuzzles.Merkle.Family
import MerklePuzzles.Merkle.Planting
import Shared.LinearAlgebra.Estimates

/-!
# Yao's amplification

An attacker has a small chance of solving many independent puzzles at once. To solve one puzzle, we hide it among
simulated ones, and try again until an answer checks. Few puzzles can be hard for this, since otherwise nearly every
batch would contain a hard one.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles

section
variable {Z S J V : Type} [Finite Z] [Nonempty Z] (φ : S → J → Option V) (draw : Z → S × J) {copies : ℕ}
  [NeZero copies] (attacker : (Fin copies → S × Option V) → Law (Fin copies → Z)) (T : ℕ) [NeZero T]

/-- The puzzle that is drawn from the seed `z`. -/
def puzzleOf (z : Z) : S × Option V := ((draw z).1, φ (draw z).1 (draw z).2)

/-- Hide the puzzle among simulated ones, and read a point off the attacker's answer. -/
def attempt (puzzle : S × Option V) : Law J :=
  (Merkle.oneOfMany (puzzleOf φ draw) attacker puzzle).map fun z => (draw z).2

/-- Make `T` attempts, and return the first point that has the right value. -/
def amplified (p : S × V) : Law J :=
  ((attempt φ draw attacker (p.1, some p.2)).iid (Fin T)).map fun found =>
    found ((first fun t => φ p.1 (found t) = some p.2).getD 0)

/-- One attempt on this puzzle succeeds with probability less than `1 / T`. -/
def Stubborn (d : S × J) : Prop := (attempt φ draw attacker (d.1, φ d.1 d.2)).pr (φ d.1 · = φ d.1 d.2) < 1 / T

variable {φ draw attacker T}

omit [NeZero T] in
/-- The attacker rarely solves a batch that has a stubborn puzzle, so few puzzles are stubborn. -/
theorem few_stubborn
    (inverts : (7 / 8) ^ copies + copies / T ≤ inversion (fun z i => puzzleOf φ draw (z i)) attacker) :
    (law draw).pr (Stubborn φ draw attacker T) ≤ 1 / 8 := by
  have split := Merkle.le_oneOfMany (puzzleOf φ draw) attacker (fun z => Stubborn φ draw attacker T (draw z))
    fun z z' => φ (draw z).1 (draw z').2 = φ (draw z).1 (draw z).2
  have solved : inversion (fun z i => puzzleOf φ draw (z i)) attacker ≤
      (unif Z).pr (fun z => ¬ Stubborn φ draw attacker T (draw z)) ^ copies + copies * (1 / T) := by
    refine le_trans (Law.ex_mono _ fun z => Law.pr_mono _ fun z' same i => ?_)
      (split.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun z => ?_) copies.cast_nonneg)))
    · obtain ⟨index, value⟩ := Prod.mk.inj (congrFun same i)
      rwa [index] at value
    · by_cases stubborn : Stubborn φ draw attacker T (draw z)
      · exact (Law.pr_mono _ fun _ h => h.2).trans (le_of_lt stubborn)
      · rw [Law.pr_eq_zero _ fun _ h => stubborn h.1]
        positivity
  rw [mul_one_div] at solved
  have := le_of_pow_le_pow_left₀ (NeZero.ne copies) (Law.pr_nonneg _ _) (le_of_add_le_add_right (inverts.trans solved))
  rw [Law.pr_not] at this
  rw [pr_law]
  linarith

/-- A puzzle that is not stubborn and has only one solution is usually solved. -/
theorem half_le_amplified {s : S} {x : J} {y : V} (value : φ s x = some y)
    (easy : ¬ Stubborn φ draw attacker T (s, x)) (unique : ∀ x', φ s x' = some y → x' = x) :
    1 / 2 ≤ (amplified φ draw attacker T (s, y)).pr (· = x) := by
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 (NeZero.pos T)
  simp only [Stubborn, value, not_lt, div_le_iff₀' pos] at easy
  have missed :
      (((attempt φ draw attacker (s, some y)).iid (Fin T)).pr fun found => ∀ t, ¬ φ s (found t) = some y) ≤ 1 / 2 := by
    rw [Law.pr_iid_forall _ fun x' => ¬ φ s x' = some y, Fintype.card_fin, Law.pr_not]
    refine (Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) T).trans
      ((Real.exp_le_exp.2 (neg_le_neg easy)).trans ?_)
    linarith [Real.exp_neg_le_one_sub_half (x := 1) zero_le_one le_rfl]
  rw [amplified, Law.pr_map]
  refine le_trans ?_ (Law.pr_mono _ (E := fun found : Fin T → J => ¬ ∀ t, ¬ φ s (found t) = some y) fun found hit => ?_)
  · rw [Law.pr_not]
    linarith
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (mt first_eq_none.1 hit)
    rw [ht]
    exact unique _ (first_eq_some.1 ht).1

variable [Finite S] [Nonempty S] [Fintype J] [Nonempty J]

/-- **A small chance of solving all the puzzles gives a constant chance of solving one.** -/
theorem le_recovery_amplified (injective : AlmostInjective φ (1 / 100))
    (close : Close (1 / 100) (law draw) (unif (S × J)))
    (inverts : (7 / 8) ^ copies + copies / T ≤ inversion (fun z i => puzzleOf φ draw (z i)) attacker) :
    1 / 20 ≤ recovery φ (amplified φ draw attacker T) := by
  let Collides (d : S × J) : Prop := ∃ x, d.2 ≠ x ∧ φ d.1 d.2 ≠ none ∧ φ d.1 d.2 = φ d.1 x
  let Good (d : S × J) : Prop := φ d.1 d.2 ≠ none ∧ ¬ Stubborn φ draw attacker T d ∧ ¬ Collides d
  have defined : 1 / 4 ≤ (unif (S × J)).pr fun d => φ d.1 d.2 ≠ none := by
    rw [← unif_prod_unif, Law.pr_prod']
    exact (Law.ex_const _ _).ge.trans (Law.ex_mono _ injective.defined)
  have stubborn : (unif (S × J)).pr (Stubborn φ draw attacker T) ≤ 1 / 8 + 1 / 100 :=
    (close.symm.pr_le _).trans (add_le_add (few_stubborn inverts) le_rfl)
  have collides : (unif (S × J)).pr Collides ≤ 1 / 100 := by
    have points : (0 : ℝ) < Nat.card J := Nat.cast_pos.2 Nat.card_pos
    rw [← unif_prod_unif, Law.pr_prod']
    refine Law.ex_le_const _ fun x =>
      (Law.pr_exists_le_card_mul_const (p := 1 / 100 / Nat.card J) _ fun x' => ?_).trans_eq ?_
    · by_cases same : x = x'
      · rw [Law.pr_eq_zero _ fun _ h => h.1 same]
        positivity
      · exact (Law.pr_mono _ fun _ h => h.2).trans (injective.collisions x x' same)
    · rw [← Nat.card_eq_fintype_card, mul_div_cancel₀ _ points.ne']
  have cover := ((unif (S × J)).pr_le_add (E := fun d => φ d.1 d.2 ≠ none) (F := Good)
    (G := fun d => Stubborn φ draw attacker T d ∨ Collides d) fun d h => by simp only [Good]; tauto).trans
    (add_le_add le_rfl (Law.pr_or_le ..))
  have solved : (unif (S × J)).pr Good ≤ 2 * recovery φ (amplified φ draw attacker T) := by
    rw [recovery, ← ex_unif_pair fun d : S × J =>
      (φ d.1 d.2).elim 0 fun y => (amplified φ draw attacker T (d.1, y)).pr (· = d.2), ← Law.ex_const_mul]
    refine Law.pr_le_ex _ (fun d => mul_nonneg zero_le_two ?_) fun ⟨s, x⟩ ⟨defined, easy, alone⟩ => ?_
    · cases φ d.1 d.2
      exacts [le_rfl, Law.pr_nonneg ..]
    · obtain ⟨y, value⟩ := Option.ne_none_iff_exists'.1 defined
      have := half_le_amplified value easy fun x' same =>
        by_contra fun ne => alone ⟨x', Ne.symm ne, defined, value.trans same.symm⟩
      rw [value, Option.elim_some]
      linarith
  linarith

end

/-! ## The cost -/

variable [Scale] [Model] {Z S J V : ℕ → Type} [∀ N, Stored (Z N)] [∀ N, Stored (S N)] [∀ N, Stored (J N)]
  [∀ N, Stored (V N)] [∀ N, Finite (Z N)] [∀ N, Nonempty (Z N)] [∀ N, Numbered (V N)] [Index V] {e x : ℝ}
  {φ : ∀ N, S N → J N → Option (V N)} {draw : ∀ N, Z N → S N × J N}
  {copies : ℕ → ℕ} [∀ N, NeZero (copies N)] [Param copies] [Small copies]
  {attacker : ∀ N, (Fin (copies N) → S N × Option (V N)) → Law (Fin (copies N) → Z N)}

/-- The cost is that of `T` calls to the attacker. -/
theorem samples_amplified (seeds : Drawable Z e) (indices : Sized S e) (points : Sized J 0) (values : Sized V 0)
    (hφ : Local fun N (p : S N × J N) => φ N p.1 p.2) (hdraw : Local draw) (cost : Samples e attacker)
    (T : ℕ → ℕ) [∀ N, NeZero (T N)] [Param T] [attempts : Grows T x] :
    Samples (x + e) fun N => amplified (φ N) (draw N) (attacker N) (T N) := by
  have := cost.nonneg
  have := attempts.nonneg
  have := seeds.samples.output
  -- One attempt simulates the other puzzles and calls the attacker.
  have asking := cost.call fun N (p : (S N × Option (V N)) × Fin (copies N) × (Fin (copies N) → Z N)) t =>
    if t = p.2.1 then p.1 else ((draw N (p.2.2 t)).1, φ N (draw N (p.2.2 t)).1 (draw N (p.2.2 t)).2)
  have planted : Samples e fun N => Merkle.oneOfMany (puzzleOf (φ N) (draw N)) (attacker N) :=
    Samples.draw (asking.step fun _ p z => z p.2.1)
  have one : Samples e fun N => attempt (φ N) (draw N) (attacker N) := planted.step fun N _ z => (draw N z).2
  -- Make all the attempts, and check the answers.
  have all := one.each (a := x + e) (Fast.of_local (f := fun N (p : S N × V N) (_ : Fin (T N)) => (p.1, some p.2)))
  have checking := ((Fast.firstTrue T).mono (b := x + e)).call
    fun N (p : (S N × V N) × (Fin (T N) → J N)) t => φ N p.1.1 (p.2 t) = some p.1.2
  exact all.map (checking.step fun N p t => p.2 (t.getD 0))

end MaxCutOneWay
