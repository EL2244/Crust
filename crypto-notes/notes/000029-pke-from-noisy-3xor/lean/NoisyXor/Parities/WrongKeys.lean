import NoisyXor.Parities.SquaredError
import Shared.Complexity.Math.F2
import Shared.Probability.Concentration.Hoeffding

/-! # Wrong keys make wrong predictions

Almost every key has many zeros and many ones, so a tuple reads any given pattern of bits with constant probability. Then a
key that is wrong at a single position is caught by a fraction `Ω(1 / n)` of the tuples: those that have this position at
an argument that matters. The only keys that escape are the equivalent ones. -/

noncomputable section
namespace NoisyXor.Parities.Checking
open Complexity Cryptography Finset Function

variable {k : ℕ} {X : Type} {P : Predicate k}

theorem exists_argument_that_matters (varies : ∃ z z', P z ≠ P z') : ∃ w i, Injective fun b => P (update w i b) := by
  obtain ⟨z, z', ne⟩ := varies
  by_contra none
  have idle (w i b) : P (update w i b) = P w := by
    by_contra matters
    have other : b ≠ w i := fun eq => matters (by rw [eq, update_eq_self])
    have two : ∀ b b' c : F2, b ≠ b' → c = b ∨ c = b' := by decide
    refine none ⟨w, i, fun c c' eq => ?_⟩
    rcases two _ _ c other with rfl | rfl <;> rcases two _ _ c' other with rfl | rfl <;> simp_all
  have path (S : Finset (Fin k)) : P (fun l => if l ∈ S then z l else z' l) = P z' := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S _ ih =>
      rw [← ih, ← idle (fun l => if l ∈ S then z l else z' l) i (z i)]
      exact congrArg P (funext fun l => by rcases eq_or_ne l i with rfl | ne <;> simp [*])
  exact ne (by simpa using path univ)

/-- Suppose that `x'` mostly has the bit `g b` where `x` has the bit `b`, and that the two keys agree on every tuple with
at most one exceptional position. Then they are equivalent. -/
theorem sameKey_of_agree (varies : ∃ z z', P z ≠ P z') {x x' : X → F2} {g : F2 → F2}
    (occurs : ∀ b, ∃ v, x v = b ∧ x' v = g b)
    (agree : ∀ w i v, P (update w i (x v)) = P (update (g ∘ w) i (x' v))) : SameKey P x' x := by
  obtain ⟨w₀, i, matters⟩ := exists_argument_that_matters varies
  have invariant (w : Str k) : P (g ∘ w) = P w := by
    obtain ⟨v, hx, hx'⟩ := occurs (w i)
    have := agree w i v
    rw [hx, hx', ← comp_update, update_eq_self] at this
    exact this.symm
  have injective : g 0 ≠ g 1 := fun eq => zero_ne_one <| matters <| by
    beta_reduce
    rw [← invariant, comp_update, eq, ← comp_update, invariant]
  have shift (b : F2) : g b = b + g 0 := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    exacts [(zero_add _).symm, (F2.add_one_eq_of_ne injective.symm).symm.trans (add_comm ..)]
  generalize g 0 = c at shift
  obtain rfl : g = (· + c) := funext shift
  have key (v : X) : x' v = x v + c := by
    have : x v = x' v + c := matters <| by
      beta_reduce
      rw [agree, ← invariant (update w₀ i (x' v + c)), comp_update (· + c), CharTwo.add_cancel_right]
    rw [this, CharTwo.add_cancel_right]
  rcases F2.eq_zero_or_one c with rfl | rfl
  exacts [.inl (funext fun v => (key v).trans (add_zero _)), .inr ⟨invariant, funext key⟩]

variable [Fintype X] [DecidableEq X]

/-- Each value occurs at a quarter of the positions or more. -/
def Mixed (x : X → F2) : Prop := ∀ b, Fintype.card X ≤ 4 * #{v | x v = b}

theorem pr_not_mixed {B : ℕ} (large : 8 * (B + 1) ≤ Fintype.card X) :
    ((unif (X → F2)).pr fun x => ¬Mixed x) ≤ 1 / 2 ^ B := by
  have each (b : F2) : ((unif (X → F2)).pr fun x => ¬Fintype.card X ≤ 4 * #{v | x v = b}) ≤ 1 / 2 ^ (B + 1) := by
    have tail := Law.hoeffding_count_lower (fun _ : X => unif F2) univ (fun _ c => c = b) (p := 1 / 2) (ε := 1 / 4)
      (fun _ _ => by simp [pr_unif_eq]) (by norm_num)
    have large : (8 * (B + 1 : ℕ) : ℝ) ≤ Fintype.card X := by exact_mod_cast large
    rw [card_univ] at tail
    rw [unif_fun]
    refine (Law.pr_mono _ fun x few => ?_).trans (tail.trans ?_)
    · have : (4 * #{v | x v = b} : ℝ) ≤ Fintype.card X := by exact_mod_cast (not_le.1 few).le
      linarith
    · rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc _ ≤ Real.exp 1 ^ (B + 1) := pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le _
        _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
  refine (Law.pr_mono _ fun x => not_forall.1).trans ((Law.pr_exists_le_card_mul_const _ each).trans_eq ?_)
  rw [ZMod.card, pow_succ]
  push_cast
  field_simp

variable [Nonempty X]

/-- Distinct positions are chosen one after the other, each with at least `b` choices. -/
theorem pr_distinct_in_sets {b : ℝ} (hb : 0 ≤ b) (C : Fin k → Finset X) (big : ∀ l, b + k ≤ #(C l)) :
    (b / Fintype.card X) ^ k ≤ (unif (Fin k → X)).pr fun a => Injective a ∧ ∀ l, a l ∈ C l := by
  induction k with
  | zero => rw [pow_zero, Law.pr_eq_one _ fun a => ⟨fun l => l.elim0, fun l => l.elim0⟩]
  | succ k ih =>
    push_cast at big
    rw [← law_id, law_finCons, Law.pr_bind]
    refine le_trans ?_ (Law.ex_mono _ (φ := fun v => if v ∈ C 0 then (b / Fintype.card X) ^ k else 0) fun v => ?_)
    · rw [Law.ex_ite, pr_unif_mem, mul_zero, add_zero, pow_succ']
      have : b ≤ #(C 0) := by linarith [big 0, k.cast_nonneg (α := ℝ)]
      gcongr
    split_ifs with first
    · refine (ih (fun l => (C l.succ).erase v) fun l => ?_).trans (Law.pr_mono _ fun a ⟨distinct, mem⟩ => ?_)
      · have : (#(C l.succ) : ℝ) ≤ #((C l.succ).erase v) + 1 := by
          exact_mod_cast Nat.le_add_of_sub_le pred_card_le_card_erase
        linarith [big l.succ]
      · exact ⟨Fin.cons_injective_of_injective (fun ⟨l, eq⟩ => ne_of_mem_erase (mem l) eq) distinct,
          Fin.cases first fun l => mem_of_mem_erase (mem l)⟩
    · exact Law.pr_nonneg _ _

/-- In both models, a tuple is fairly likely to have one given position, and all others in given large sets. -/
theorem pr_pattern (model : Positions) (C : Fin k → Finset X) (big : ∀ l, Fintype.card X ≤ 8 * #(C l))
    (large : 16 * (k + 1) ≤ Fintype.card X) (i : Fin k) (v : X) :
    (1 / 16) ^ k / (Fintype.card X : ℝ) ≤ (model.tuple k X).pr fun a => a i = v ∧ ∀ l ≠ i, a l ∈ C l := by
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have others := pr_distinct_in_sets (b := Fintype.card X / 16) (by positivity) (fun l => (C l).erase v) fun l => by
    have : (Fintype.card X + 16 * k : ℝ) ≤ 16 * #((C l).erase v) := by
      have := big l
      have := pred_card_le_card_erase (s := C l) (a := v)
      exact_mod_cast (by omega : Fintype.card X + 16 * k ≤ 16 * #((C l).erase v))
    linarith
  rw [div_right_comm, div_self pos.ne'] at others
  have both (E) : ((unif (Fin k → X)).pr fun a => Injective a ∧ E a) ≤ (model.tuple k X).pr E := by
    cases model
    · exact Law.pr_mono _ fun _ h => h.2
    · exact (Law.pr_mul_pr_cond ..).ge.trans (mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _))
  refine le_trans ?_ (both _)
  calc _ ≤ ((unif (Fin k → X)).pr fun a => Injective a ∧ ∀ l, a l ∈ (C l).erase v) * (unif X).pr (· = v) := by
        rw [pr_unif_eq, mul_one_div]; gcongr
    _ ≤ _ := ?_
  rw [← Law.pr_prod_and, Law.pr_prod, unif_fun, Law.iid, Law.pr_pi_update _ i]
  refine Law.ex_mono _ fun a => Law.pr_mono _ ?_
  rintro _ ⟨⟨distinct, mem⟩, rfl⟩
  simp only [mem_erase] at mem
  refine ⟨fun l l' eq => ?_, update_self .., fun l ne => by rw [update_of_ne ne]; exact (mem l).2⟩
  simp only [update_apply] at eq
  split_ifs at eq with h h' h'
  exacts [h.trans h'.symm, absurd eq.symm (mem l').1, absurd eq (mem l).1, distinct eq]

/-- **Lemma 9.7(a).** A key that is not equivalent to `x` disagrees with it on a fraction `Ω(1 / n)` of the tuples. -/
theorem pr_disagree (varies : ∃ z z', P z ≠ P z') (model : Positions) (large : 16 * (k + 1) ≤ Fintype.card X) {x x' : X → F2}
    (mixed : Mixed x) (wrong : ¬SameKey P x' x) :
    (1 / 16) ^ k / (Fintype.card X : ℝ) ≤ (model.tuple k X).pr fun a => P (x ∘ a) ≠ P (x' ∘ a) := by
  have frequent (b : F2) : ∃ c, Fintype.card X ≤ 8 * #{v | x v = b ∧ x' v = c} := by
    have split := card_filter_add_card_filter_not (s := {v | x v = b}) fun v => x' v = 1
    simp only [filter_filter, ← ne_eq, F2.ne_one_iff] at split
    have := mixed b
    by_contra none
    have := not_exists.1 none 0; have := not_exists.1 none 1
    omega
  choose g big using frequent
  by_contra rare
  refine wrong (sameKey_of_agree varies (g := g) (fun b => ?_) fun w i v => ?_)
  · obtain ⟨v, mem⟩ := card_pos.1 (show 0 < #{v | x v = b ∧ x' v = g b} by have := big b; omega)
    exact ⟨v, (mem_filter.1 mem).2⟩
  by_contra ne
  refine rare ((pr_pattern model _ (fun l => big (w l)) large i v).trans (Law.pr_mono _ fun a ⟨at_i, rest⟩ => ?_))
  simp only [mem_filter, mem_univ, true_and] at rest
  rwa [show x ∘ a = update w i (x v) from eq_update_iff.2 ⟨congrArg x at_i, fun l ne => (rest l ne).1⟩,
    show x' ∘ a = update (g ∘ w) i (x' v) from eq_update_iff.2 ⟨congrArg x' at_i, fun l ne => (rest l ne).2⟩]

theorem pr_reads (model : Positions) (large : 16 * (k + 1) ≤ Fintype.card X) {x : X → F2} (mixed : Mixed x) (i : Fin k)
    (w : Str k) : (1 / 16) ^ k / (Fintype.card X : ℝ) ≤ (model.tuple k X).pr fun a => x ∘ a = w := by
  obtain ⟨v, mem⟩ := card_pos.1 (show 0 < #{v | x v = w i} by have := mixed (w i); omega)
  refine (pr_pattern model (fun l => {v | x v = w l}) (fun l => by have := mixed (w l); omega) large i v).trans
    (Law.pr_mono _ fun a ⟨at_i, rest⟩ => funext fun l => ?_)
  rcases eq_or_ne l i with rfl | ne
  exacts [(congrArg x at_i).trans (mem_filter.1 mem).2, (mem_filter.1 (rest l ne)).2]

omit [DecidableEq X] [Nonempty X] in
/-- The predictions of `x` are at distance `γ` or more from those of every wrong key, and from those that ignore the
tuple. -/
structure StandsOut (tuple : Law (Fin k → X)) (P : Predicate k) (γ : ℝ) (x : X → F2) : Prop where
  from_keys (x' : X → F2) : ¬SameKey P x' x → γ ≤ distance tuple (fun a => P (x ∘ a)) fun a => P (x' ∘ a)
  from_noise (ν : Law F2) : γ ≤ distance tuple (fun a => P (x ∘ a)) fun _ => ν

theorem mixed_stands_out (varies : ∃ z z', P z ≠ P z') : ∃ γ > (0 : ℝ), ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (model : Positions), 16 * (k + 1) ≤ Fintype.card X →
    ∀ x, Mixed x → StandsOut (model.tuple k X) P (γ / Fintype.card X) x := by
  obtain ⟨-, i, -⟩ := exists_argument_that_matters varies
  -- Let `gap` be the least squared difference between two values of `P`.
  have : Nonempty {p : Str k × Str k // P p.1 ≠ P p.2} := let ⟨z, z', ne⟩ := varies; ⟨⟨(z, z'), ne⟩⟩
  obtain ⟨⟨⟨z, z'⟩, ne⟩, least⟩ :=
    Finite.exists_min fun p : {p : Str k × Str k // P p.1 ≠ P p.2} => ((P p.1.1).mass 1 - (P p.1.2).mass 1) ^ 2
  obtain ⟨gap, hgap⟩ : ∃ gap, gap = ((P z).mass 1 - (P z').mass 1) ^ 2 := ⟨_, rfl⟩
  have pos : 0 < gap := by
    have bit (ν : Law F2) : ν = bernoulliBit (ν.mass 1) := ν.map_eq_bernoulliBit id
    have : (P z).mass 1 - (P z').mass 1 ≠ 0 := fun eq => ne ((bit _).trans (sub_eq_zero.1 eq ▸ (bit _).symm))
    rw [hgap]; positivity
  refine ⟨gap / 4 * (1 / 16) ^ k, by positivity, fun X _ _ _ model large x mixed => ?_⟩
  have far {out : (Fin k → X) → Law F2} {E} (often : (1 / 16) ^ k / (Fintype.card X : ℝ) ≤ (model.tuple k X).pr E)
      (differ : ∀ a, E a → gap / 4 ≤ ((P (x ∘ a)).mass 1 - (out a).mass 1) ^ 2) :
      gap / 4 * (1 / 16) ^ k / Fintype.card X ≤ distance (model.tuple k X) (fun a => P (x ∘ a)) out := by
    rw [mul_div_assoc, mul_comm, ← le_div_iff₀ (by positivity)]
    exact often.trans ((Law.pr_mono _ differ).trans (Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)))
  refine ⟨fun x' wrong => far (pr_disagree varies model large mixed wrong) fun a ne => ?_, fun ν => ?_⟩
  · exact le_trans (by linarith) (hgap.trans_le (least ⟨(x ∘ a, x' ∘ a), ne⟩))
  obtain ⟨w, away⟩ : ∃ w, gap / 4 ≤ ((P w).mass 1 - ν.mass 1) ^ 2 := by
    by_contra none
    linarith [not_le.1 (not_exists.1 none z), not_le.1 (not_exists.1 none z'),
      sq_nonneg ((P z).mass 1 + (P z').mass 1 - 2 * ν.mass 1)]
  exact far (pr_reads model large mixed i w) fun a eq => eq ▸ away

end NoisyXor.Parities.Checking
